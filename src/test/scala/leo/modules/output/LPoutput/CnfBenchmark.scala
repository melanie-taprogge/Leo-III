package leo.modules.output.LPoutput

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.{Files, Path, Paths, StandardOpenOption}
import java.security.MessageDigest
import com.fasterxml.jackson.databind.{DeserializationFeature, JsonNode, ObjectMapper}
import leo.Configuration
import leo.datastructures._
import leo.datastructures.ClauseAnnotation.NoAnnotation
import leo.modules.{HOLSignature, proofOf}
import leo.modules.calculus.{CnfConj, CnfSkolem, FullCNF}
import leo.modules.control.Control
import leo.modules.input.{CLParameterParser, Input}
import leo.modules.output.LPoutput.NewLpDatastructures._
import leo.modules.prover.{RunStrategy, State}
import scala.collection.mutable
import scala.jdk.CollectionConverters._
import scala.util.control.NonFatal

/** A controlled export experiment, separate from the fixed educational witness.
  * Native clausification is shared; signatures and proof-alias tables are not.
  * This object generates certificates. Repeated timed checking belongs to ticket 03.
  */
object CnfBenchmark {
  final case class Variant(id: String, typedIntroduction: Boolean = true,
                            explicitTypes: Boolean = true, pointwise: Boolean = true,
                            reflection: Boolean = true, standaloneGeneralization: Boolean = true,
                            standaloneBoolean: Boolean = true)
  val variants: Vector[Variant] = Vector(
    Variant("baseline"), Variant("assume_introduction", typedIntroduction = false),
    Variant("implicit_formula_types", explicitTypes = false),
    Variant("rewrite_generalization", pointwise = false),
    Variant("tactic_boolean", reflection = false),
    Variant("local_generalization", standaloneGeneralization = false),
    Variant("local_boolean", standaloneBoolean = false))

  final case class Config(output: Path, inputs: Vector[Path], markers: Boolean = true,
                           selected: Vector[Variant] = variants)
  private val json = new ObjectMapper().enable(DeserializationFeature.FAIL_ON_TRAILING_TOKENS)
  private val metrics = Vector("formula_size", "formula_depth", "boolean_transformation_count",
    "universal_quantifier_count", "existential_quantifier_count", "quantifier_depth")
  private val measuredColumns = Vector("requested", "measured").flatMap(prefix => metrics.map(prefix + "_" + _))
  private val generationColumns = Vector("schema_version", "case_id", "variant_id", "status", "reason",
    "input_path", "content_sha256", "manifest_path", "family", "seed") ++ measuredColumns ++ Vector(
    "typed_introduction", "explicit_types", "pointwise_generalization", "reflective_boolean",
    "standalone_generalization", "standalone_boolean", "markers", "cnf_mode", "renaming",
    "package_path", "entry_point", "clausification_seconds", "generation_seconds",
    "final_clauses", "final_literals", "retained_inferences", "skolem_inferences", "skolem_events",
    "cnf_inferences", "conjunction_selections", "generalization_events", "boolean_bridges",
    "generalization_bridges", "auxiliary_lemmas", "max_clause_variables", "max_bridge_variables",
    "certificate_bytes", "admitted_steps", "leo_version")
  private val stepColumns = Vector("schema_version", "case_id", "variant_id", "step_id", "rule",
    "emitted", "admitted", "clause_variables", "skolem_events", "generalization_events",
    "boolean_bridges", "generalization_bridges", "auxiliary_lemmas", "max_bridge_variables")
  private val bridgeColumns = Vector("schema_version", "case_id", "variant_id", "step_id", "bridge_id",
    "kind", "ordinary_variables", "pending_variables", "context_variables", "standalone")
  private val moduleColumns = Vector("schema_version", "case_id", "variant_id", "module_path", "source_bytes")
  private val componentColumns = Vector("schema_version", "case_id", "variant_id", "component_id", "parent_id", "kind", "step_id", "bridge_id")

  private final case class CaseInput(id: String, path: Path, manifest: Option[Path], metadata: Option[JsonNode])
  private final case class Native(input: CaseInput, signature: Signature, parent: AnnotatedClause,
                                  clauses: Vector[AnnotatedClause], proof: Vector[ClauseProxy], seconds: Double) {
    val inferences: Vector[ClauseProxy] = proof.filter(_.annotation.fromRule != null)
    val stepIds: Map[Long, String] = inferences.zipWithIndex.map { case (node, i) => node.id -> f"step_${i + 1}%04d" }.toMap
    def count(rule: leo.modules.calculus.CalculusRule): Int = inferences.count(_.annotation.fromRule == rule)
  }
  private final case class Export(text: String, steps: Vector[Map[String, String]],
                                   bridges: Vector[Map[String, String]], components: Vector[Map[String, String]],
                                   encoded: Vector[LPoutput.EncodedProofStep])

  private def hash(bytes: Array[Byte]): String = MessageDigest.getInstance("SHA-256")
    .digest(bytes).map(b => f"${b & 0xff}%02x").mkString
  private def seconds(start: Long): Double = (System.nanoTime() - start) / 1e9
  private def write(path: Path, text: String): Unit = {
    Files.createDirectories(path.getParent)
    Files.writeString(path, text, UTF_8, StandardOpenOption.CREATE_NEW)
  }
  private def identity(input: CaseInput, variant: Variant): Map[String, String] =
    Map("schema_version" -> "1", "case_id" -> input.id, "variant_id" -> variant.id)

  /** Always quote cells, including diagnostics with commas/newlines. Missing
    * measurements stay empty rather than becoming misleading zeroes.
    */
  private final class Csv(path: Path, columns: Vector[String]) extends AutoCloseable {
    private val writer = Files.newBufferedWriter(path, UTF_8, StandardOpenOption.CREATE_NEW)
    private def line(values: Seq[String]): Unit = {
      writer.write(values.map(v => "\"" + v.replace("\"", "\"\"") + "\"").mkString(","))
      writer.newLine()
      writer.flush()
    }
    line(columns)
    def row(values: Map[String, String]): Unit = line(columns.map(values.getOrElse(_, "")))
    override def close(): Unit = writer.close()
  }

  private def discover(paths: Vector[Path]): Vector[Path] = paths.flatMap { path =>
    if (!Files.isDirectory(path)) Vector(path)
    else {
      val stream = Files.list(path)
      try stream.iterator().asScala.filter(Files.isRegularFile(_)).filter { file =>
        file.toString.endsWith(".json") || (file.toString.endsWith(".p") &&
          !Files.exists(file.resolveSibling(file.getFileName.toString.stripSuffix(".p") + ".json")))
      }.toVector.sortBy(_.getFileName.toString)
      finally stream.close()
    }
  }

  private def readCase(path: Path): CaseInput = {
    val absolute = path.toAbsolutePath.normalize()
    if (absolute.toString.endsWith(".json")) {
      val metadata = json.readTree(Files.readString(absolute, UTF_8))
      require(metadata.path("schema_version").asInt(-1) == 1, "Expected case manifest schema version 1")
      val id = metadata.path("case_id").asText("")
      require(id.matches("[A-Za-z0-9_-]+"), "Invalid case_id")
      val relative = Paths.get(metadata.path("input_path").asText(""))
      require(relative.toString.nonEmpty && !relative.isAbsolute, "Manifest input_path must be relative")
      CaseInput(id, absolute.getParent.resolve(relative).normalize(), Some(absolute), Some(metadata))
    } else {
      require(absolute.toString.endsWith(".p"), "Expected .p input or .json case manifest")
      // Handcrafted identity does not depend on an unsafe filename or its directory.
      val id = absolute.getFileName.toString.stripSuffix(".p").replaceAll("[^A-Za-z0-9_-]", "_")
      CaseInput(id, absolute, None, None)
    }
  }

  private def clausify(input: CaseInput): Native = {
    input.metadata.foreach { metadata =>
      require(metadata.path("content_sha256").asText("") == hash(Files.readAllBytes(input.path)),
        "Input SHA-256 differs from its manifest")
    }
    implicit val sig: Signature = Signature.freshWithHOL()
    implicit val state: State[AnnotatedClause] = State.fresh[AnnotatedClause](sig)
    state.setRunStrategy(RunStrategy.defaultStrategy.copy(renaming = false))
    val parsed = Input.parseProblemFileShallow(input.path.toString)
    require(parsed.includes.isEmpty, "Includes are outside the initial input contract")
    require(parsed.formulas.forall(_.isInstanceOf[TPTP.THFAnnotated]), "Expected monomorphic THF input")
    require(parsed.formulas.count(_.role == "axiom") == 1 &&
      parsed.formulas.forall(f => f.role == "type" || f.role == "axiom"),
      "Expected type declarations and exactly one axiom")
    val formulas = Input.processProblem(parsed.formulas)
    formulas.foreach { case (name, term, _) =>
      require(Term.wellTyped(term) && term.ty == HOLSignature.o, s"Ill-typed input: $name")
    }
    val formula = formulas.find(_._3 == Role_Axiom).get._2
    val parent = AnnotatedClause(Clause(Literal(formula, true)), NoAnnotation)
    val start = System.nanoTime()
    val clauses = Control.cnf(parent).toVector.sortBy { node =>
      (node.furtherInfo.cnfConjInfo.fold(-1)(_.idxInConj), node.id)
    }
    val duration = seconds(start)
    // Keep the premise even when clausification returns an empty conjunction.
    val proof = (Vector[ClauseProxy](parent) ++ clauses.flatMap(proofOf)).distinctBy(_.id)
    require(proof.forall(_.cl.typeVars.isEmpty), "Polymorphic input is outside the benchmark contract")
    Native(input, sig, parent, clauses, proof, duration)
  }

  /** Marker insertion operates on structured statements and tactics. The ordinary
    * renderer still owns all proof expressions; no generated proof is regex-edited.
    * A declaration owns its statement, body and finalization intervals.
    */
  private final class MarkedRenderer(input: CaseInput, variant: Variant, enabled: Boolean,
                                      sig: LpSig, options: RenderOptions) {
    val components = mutable.ArrayBuffer.empty[Map[String, String]]
    private var index = 0
    private def marker(event: String, id: String): String =
      if (!enabled) "" else s"print \"CNFBENCH 1 ${input.id} ${variant.id} $event $id\";\n"
    def region(kind: String, parent: String, step: String, bridge: String = "")(body: String => String): String = {
      if (!enabled) return body("")
      index += 1
      val id = f"component_$index%06d"
      components += identity(input, variant) ++ Map("component_id" -> id, "parent_id" -> parent,
        "kind" -> kind, "step_id" -> step, "bridge_id" -> bridge)
      marker("begin", id) + body(id) + marker("end", id)
    }
    private def typedHole(term: LpTerm[Level.Meta]): Boolean = term match {
      case LpTerm.Lam(_, body) => typedHole(body)
      case _: LpTerm.Let => true
      case _ => false
    }
    private def body(scripts: LpProofScript.Body, owner: String, step: String,
                      bridges: Map[String, (String, String)]): String = scripts.map {
      case Left(have: LpProofScript.Have) =>
        val bridge = bridges.get(have.name.value)
        region(bridge.fold("local_lemma")(_._2 + "_bridge"), owner, step, bridge.fold("")(_._1)) { id =>
          s"have ${have.name.value} : ${Renderer.ty(have.ty, options, sig)}\n{\n" +
            body(have.proofScript, id, step, bridges) + "};\n"
        }
      case Left(tactic) =>
        val application = tactic match {
          case LpProofScript.Refine(LpTerm.App(LpTerm.Const(SymRef.LP(name)), _), _) =>
            bridges.get(name.local.value)
          case _ => None
        }
        val kind = application.fold(tactic match {
          case LpProofScript.Assume(names) if names.forall(_.value.matches("[A-Z][A-Za-z0-9_]*")) => "variable_introduction"
          case _: LpProofScript.Assume => "premise_introduction"
          case LpProofScript.Refine(term, _) if typedHole(term) => "variable_introduction"
          case _ => "reconstruction"
        })(_._2 + "_bridge_application")
        region(kind, owner, step, application.fold("")(_._1))(_ => Renderer.proof(tactic, options, sig) + "\n")
      case Right(_) => throw new IllegalArgumentException("Expected structured CNF proof tactics")
    }.mkString

    def definition(definition: Stmt.Definition, owner: String, step: String,
                    bridges: Map[String, (String, String)], bridge: Option[(String, String)] = None): String = {
      if (!enabled) return Renderer.stmt(definition, sig, options)
      definition.body match {
        case Stmt.DefBody.ProofBody(scripts) =>
          region(bridge.fold("inference_declaration")(_._2 + "_bridge"), owner, step, bridge.fold("")(_._1)) { declaration =>
            val empty = Renderer.stmt(definition.copy(body = Stmt.DefBody.ProofBody(Seq.empty)), sig, options)
            val header = empty.take(empty.indexOf("\nbegin\n") + "\nbegin\n".length)
            region("statement", declaration, step)(_ => header) +
              body(scripts, declaration, step, bridges) +
              region("finalization", declaration, step)(_ => "end;\n")
          }
        case _ => Renderer.stmt(definition, sig, options)
      }
    }
  }

  private def exportVariant(native: Native, variant: Variant, markers: Boolean): Export = {
    // Signature.copy preserves native keys/definitions while isolating any exporter mutation.
    val original = LpSig.fromLeo(native.signature.copy)
    val lpSig0 = original.copy(
      termNames = original.termNames.view.mapValues(n => QName.local(n.local.value)).toMap,
      typeNames = original.typeNames.view.mapValues(n => QName.local(n.local.value)).toMap)
    val occupied = mutable.Set.from(lpSig0.reserved ++ lpSig0.termNames.values.map(_.local.value) ++
      lpSig0.typeNames.values.map(_.local.value))
    def fresh(base: String): Name = {
      val name = LpSig.freshIfNeeded(base, occupied)
      occupied += name
      Name(name)
    }
    val parent = fresh("benchmark_parent")
    val names = native.inferences.map(n => n.id -> fresh("benchmark_" + native.stepIds(n.id))).toMap
    val lpSig = lpSig0.copy(reserved = occupied.toSet)
    val options = RenderOptions(sigPrefix = false, formulaPrefix = false, explicitTypes = variant.explicitTypes)
    val renderer = new MarkedRenderer(native.input, variant, markers, lpSig, options)
    val proofObject = new LPoutput.lpProofObject
    var aliases = new LPoutput.lpProofStepInfo(mutable.HashMap(native.parent.id -> QName.local(parent.value)))
    val encoded = mutable.ArrayBuffer.empty[LPoutput.EncodedProofStep]
    val stepRows = mutable.ArrayBuffer.empty[Map[String, String]]
    val bridgeRows = mutable.ArrayBuffer.empty[Map[String, String]]
    val output = new StringBuilder
    output.append("require open Stdlib.Set Stdlib.Prop Stdlib.Classic Stdlib.FOL Stdlib.HOL Stdlib.Eq Stdlib.Impred;\n")
    output.append(LPoutput.gdvRequireOpenLine).append("\n")
    if (variant.reflection) output.append("require open Leo-III-lambdapi-lib.CNF;\n")
    output.append("\n")
    val (symbols, _, _, _) = LPoutput.generateObjectDeclaartions(native.proof, lpSig)
    output.append(symbols.toString)
    // Emit all Skolem declarations before their equalities, since definitions may
    // mention other Skolem symbols. Use the production definition encoder.
    val skolems = native.inferences.flatMap(_.furtherInfo.cnfInfo.addInfoQuants.collect {
      case info: SkolemStep => info.sko
    }).distinct
    skolems.foreach { key =>
      output.append(Renderer.stmt(Stmt.Declaration(lpSig.termNames(key).local, Seq.empty,
        LpType.El(TypeEncoding.type2LP(lpSig.orig(key)._ty))), lpSig, options))
    }
    skolems.foreach(key => output.append(Renderer.stmt(DefEncoding.encDfn(key, lpSig, isSk = true), lpSig, options)))
    output.append(Renderer.stmt(Stmt.Declaration(parent, Seq.empty,
      ClauseEncoding.clause2LP(native.parent.cl).asMl), lpSig, options))
    native.proof.filterNot(_.id == native.parent.id).foreach { node =>
      val (result, next) = LPoutput.step2LP(node, lpSig, proofObject, aliases,
        useTypedIntroduction = variant.typedIntroduction,
        enclosingNames = occupied.toSet,
        useReflectiveCnfBooleanBridges = variant.reflection,
        cnfReplayOptions = Some(ClausificationEncoding.ReplayOptions(variant.pointwise,
          variant.standaloneGeneralization, variant.standaloneBoolean)))
      aliases = next
      if (node.annotation.fromRule != null) {
        val stepId = native.stepIds(node.id)
        val infos = result.toSeq.flatMap(_.cnfBridges)
        val unavailable = result.exists(_.admittedWholesale)
        val bridgeIds = infos.zipWithIndex.map { case (info, i) =>
          info.name.value -> (f"${stepId}_bridge_${i + 1}%04d", info.kind)
        }.toMap
        infos.foreach { info =>
          bridgeRows += identity(native.input, variant) ++ Map("step_id" -> stepId,
            "bridge_id" -> bridgeIds(info.name.value)._1, "kind" -> info.kind,
            "ordinary_variables" -> info.ordinaryVariables.toString, "pending_variables" -> info.pendingVariables.toString,
            "context_variables" -> info.variableCount.toString, "standalone" -> info.standalone.toString)
        }
        stepRows += identity(native.input, variant) ++ Map("step_id" -> stepId, "rule" -> node.annotation.fromRule.name,
          "emitted" -> result.isDefined.toString, "admitted" -> result.exists(_.admittedWholesale).toString,
          "clause_variables" -> node.cl.implicitlyBound.size.toString,
          "skolem_events" -> node.furtherInfo.cnfInfo.addInfoQuants.count(_.isInstanceOf[SkolemStep]).toString,
          "generalization_events" -> node.furtherInfo.cnfInfo.addInfoQuants.count(_.isInstanceOf[MoveQuantStep]).toString,
          "boolean_bridges" -> (if (unavailable) "" else infos.count(_.kind == "boolean").toString),
          "generalization_bridges" -> (if (unavailable) "" else infos.count(_.kind == "generalization").toString),
          "auxiliary_lemmas" -> result.toSeq.map(_.auxiliaryLemmas.size).sum.toString,
          "max_bridge_variables" -> (if (unavailable) "" else infos.map(_.variableCount).maxOption.getOrElse(0).toString))
        result.foreach { step =>
          encoded += step
          val name = names(node.id)
          aliases.identicalSteps.update(node.id, QName.local(name.value))
          output.append(renderer.region("inference", "", stepId) { owner =>
            val auxiliaries = step.auxiliaryLemmas.map { lemma =>
              renderer.definition(lemma, owner, stepId, bridgeIds, bridgeIds.get(lemma.name.value))
            }.mkString
            auxiliaries + renderer.definition(Stmt.Definition(name, Seq.empty, Some(step.ty),
              Stmt.DefBody.ProofBody(step.body), modifiers = Seq(Stmt.Opaque)), owner, stepId, bridgeIds)
          })
        }
      }
    }
    Export(output.toString, stepRows.toVector, bridgeRows.toVector, renderer.components.toVector, encoded.toVector)
  }

  def run(config: Config): Unit = synchronized {
    require(config.inputs.nonEmpty && config.selected.nonEmpty, "Select at least one input and variant")
    val inputs = discover(config.inputs)
    require(inputs.nonEmpty, "No inputs found")
    // Duplicate identity is a batch-configuration error, not a second row for
    // the same case/variant. Malformed individual manifests still get failure rows.
    val prepared = inputs.map(path => path -> scala.util.Try(readCase(path)))
    val caseIds = prepared.flatMap(_._2.toOption.map(_.id))
    require(caseIds.distinct.size == caseIds.size, "Duplicate case_id in input selection")
    // A fresh root rules out stale packages or compiled objects from earlier runs.
    require(!Files.exists(config.output), "Output already exists; choose a fresh directory")
    if (!Files.isDirectory(config.output.toAbsolutePath.getParent))
      Files.createDirectories(config.output.toAbsolutePath.getParent)
    Files.createDirectory(config.output)
    val metadata = json.createObjectNode()
    metadata.put("schema_version", 1)
    metadata.put("leo_version", Configuration.VERSION)
    metadata.put("java_version", System.getProperty("java.version"))
    metadata.put("os_name", System.getProperty("os.name"))
    metadata.put("os_version", System.getProperty("os.version"))
    metadata.put("os_arch", System.getProperty("os.arch"))
    metadata.put("markers", config.markers)
    metadata.put("cnf_mode", "FullCNF")
    metadata.put("renaming", false)
    metadata.put("leo_code_source", Configuration.getClass.getProtectionDomain.getCodeSource.getLocation.toString)
    val inputsJson = metadata.putArray("input_arguments")
    config.inputs.foreach(p => inputsJson.add(p.toAbsolutePath.normalize().toString))
    val variantsJson = metadata.putArray("variant_order")
    config.selected.foreach(v => variantsJson.add(v.id))
    val dependencies = metadata.putArray("required_imports")
    dependencies.add("Stdlib.Set Prop Classic FOL HOL Eq Impred Epsilon Disj Conj String")
    dependencies.add("Leo-III-lambdapi-lib.EPrules MetaTheorems UserTactic TptpArithmatic")
    if (config.selected.exists(_.reflection)) dependencies.add("Leo-III-lambdapi-lib.CNF")
    write(config.output.resolve("batch.json"), json.writerWithDefaultPrettyPrinter().writeValueAsString(metadata) + "\n")
    val generation = new Csv(config.output.resolve("generation.csv"), generationColumns)
    val steps = new Csv(config.output.resolve("steps.csv"), stepColumns)
    val bridges = new Csv(config.output.resolve("bridges.csv"), bridgeColumns)
    val modules = new Csv(config.output.resolve("modules.csv"), moduleColumns)
    val components = new Csv(config.output.resolve("components.csv"), componentColumns)
    try prepared.foreach { case (path, parsedInput) =>
      Term.reset()
      var input = CaseInput("invalid_" + hash(path.toAbsolutePath.toString.getBytes(UTF_8)).take(16), path, None, None)
      var native: Option[Native] = None
      var common = Map("input_path" -> path.toAbsolutePath.normalize().toString)
      try {
        input = parsedInput.get
        val data = input.metadata
        common = Map("input_path" -> input.path.toString, "content_sha256" -> hash(Files.readAllBytes(input.path)),
          "manifest_path" -> input.manifest.fold("")(_.toString),
          "family" -> data.fold("handcrafted")(_.path("family").asText("")),
          "seed" -> data.fold("")(_.path("seed").asText(""))) ++
          measuredColumns.map { column =>
            val prefix = if (column.startsWith("requested_")) "requested" else "measured"
            val property = column.stripPrefix(prefix + "_")
            column -> data.fold("")(_.path(prefix + (if (prefix == "requested") "_parameters" else "_properties")).path(property).asText(""))
          }
        native = Some(clausify(input))
      } catch { case NonFatal(error) => common += "reason" -> error.toString }
      config.selected.foreach { variant =>
        val start = System.nanoTime()
        val row = identity(input, variant) ++ common ++ Map(
          "typed_introduction" -> variant.typedIntroduction.toString, "explicit_types" -> variant.explicitTypes.toString,
          "pointwise_generalization" -> variant.pointwise.toString, "reflective_boolean" -> variant.reflection.toString,
          "standalone_generalization" -> variant.standaloneGeneralization.toString,
          "standalone_boolean" -> variant.standaloneBoolean.toString,
          "markers" -> config.markers.toString,
          "cnf_mode" -> "FullCNF", "renaming" -> "false", "leo_version" -> Configuration.VERSION)
        native match {
          case None => generation.row(row ++ Map("status" -> "input_or_clausification_failed"))
          case Some(graph) =>
            val shared = Map("clausification_seconds" -> graph.seconds.toString,
              "final_clauses" -> graph.clauses.size.toString,
              "final_literals" -> graph.clauses.map(_.cl.lits.size).sum.toString,
              "retained_inferences" -> graph.inferences.size.toString,
              "skolem_inferences" -> graph.count(CnfSkolem).toString, "cnf_inferences" -> graph.count(FullCNF).toString,
              "conjunction_selections" -> graph.count(CnfConj).toString,
              "skolem_events" -> graph.inferences.flatMap(_.furtherInfo.cnfInfo.addInfoQuants).count(_.isInstanceOf[SkolemStep]).toString,
              "generalization_events" -> graph.inferences.flatMap(_.furtherInfo.cnfInfo.addInfoQuants).count(_.isInstanceOf[MoveQuantStep]).toString,
              "max_clause_variables" -> graph.proof.map(_.cl.implicitlyBound.size).maxOption.getOrElse(0).toString)
            try {
              val result = exportVariant(graph, variant, config.markers)
              val relative = Paths.get(input.id, variant.id)
              val directory = config.output.resolve(relative)
              Files.createDirectories(directory)
              val packageName = "cnf_" + input.id + "_" + variant.id
              LPoutput.createLambdapiFiles(directory, packageName, "lambdapi.pkg", "encodedProof")
              write(directory.resolve("encodedProof.lp"), result.text)
              input.manifest.foreach(p => Files.copy(p, directory.resolve("input-manifest.json")))
              result.steps.foreach(steps.row)
              result.bridges.foreach(bridges.row)
              result.components.foreach(components.row)
              val bytes = result.text.getBytes(UTF_8).length
              modules.row(identity(input, variant) ++ Map("module_path" -> relative.resolve("encodedProof.lp").toString,
                "source_bytes" -> bytes.toString))
              val admits = result.encoded.count(_.admittedWholesale)
              generation.row(row ++ shared ++ Map("status" -> (if (admits == 0) "generated" else "generated_with_admits"),
                "package_path" -> relative.toString, "entry_point" -> relative.resolve("encodedProof.lp").toString,
                "generation_seconds" -> seconds(start).toString, "certificate_bytes" -> bytes.toString,
                "reason" -> result.encoded.filter(_.admittedWholesale).map(_.comment.com).mkString("; "),
                "boolean_bridges" -> (if (admits > 0) "" else result.bridges.count(_("kind") == "boolean").toString),
                "generalization_bridges" -> (if (admits > 0) "" else result.bridges.count(_("kind") == "generalization").toString),
                "auxiliary_lemmas" -> result.encoded.map(_.auxiliaryLemmas.size).sum.toString,
                "max_bridge_variables" -> (if (admits > 0) "" else result.encoded.flatMap(_.cnfBridges).map(_.variableCount).maxOption.getOrElse(0).toString),
                "admitted_steps" -> admits.toString))
            } catch { case NonFatal(error) =>
              generation.row(row ++ shared ++ Map("status" -> "generation_failed", "reason" -> error.toString,
                "generation_seconds" -> seconds(start).toString))
            }
        }
      }
      Term.reset()
    } finally {
      Vector(generation, steps, bridges, modules, components).foreach(_.close())
      Term.reset()
    }
  }

  private[LPoutput] def verifyExportOrder(path: Path): Unit = synchronized {
    Term.reset()
    try {
      val native = clausify(readCase(path))
      val forward = variants.map(v => v.id -> exportVariant(native, v, markers = false)).toMap
      variants.reverse.foreach { variant =>
        val again = exportVariant(native, variant, markers = false)
        require(again == forward(variant.id), s"Export order changed ${variant.id}")
        require(!again.encoded.exists(_.admittedWholesale), s"Unexpected admit in ${variant.id}")
      }
    } finally Term.reset()
  }

  val usage: String = "CnfBenchmark --output NEW_DIRECTORY [--no-markers] [--variants ID,...] [--reverse-variants] INPUT.p|MANIFEST.json|DIRECTORY ..."
  def main(args: Array[String]): Unit = {
    if (args.contains("--help")) { println(usage); return }
    var output: Option[Path] = None
    var markers = true
    var selected = variants
    var reverse = false
    val inputs = mutable.ArrayBuffer.empty[Path]
    var i = 0
    while (i < args.length) {
      args(i) match {
        case "--output" => i += 1; require(i < args.length && output.isEmpty, usage); output = Some(Paths.get(args(i)))
        case "--variants" =>
          i += 1; require(i < args.length, usage)
          selected = args(i).split(",").toVector.map(id => variants.find(_.id == id).getOrElse(
            throw new IllegalArgumentException(s"Unknown variant: $id")))
          require(selected.map(_.id).distinct.size == selected.size, "Duplicate variants")
        case "--no-markers" => markers = false
        case "--reverse-variants" => reverse = true
        case option if option.startsWith("--") => throw new IllegalArgumentException(s"Unknown option: $option")
        case path => inputs += Paths.get(path)
      }
      i += 1
    }
    Configuration.init(new CLParameterParser(Array("cnf-benchmark")))
    run(Config(output.getOrElse(throw new IllegalArgumentException(usage)), inputs.toVector,
      markers, if (reverse) selected.reverse else selected))
  }
}
