package leo.modules.output.LPoutput

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files
import leo.LeoTestSuite

class CnfBenchmarkTest extends LeoTestSuite {
  private val example = """thf(a_type,type,(a:$o)).
    |thf(p_type,type,(p:$i>$o)).
    |thf(q_type,type,(q:$i>$i>$o)).
    |thf(example,axiom,(a | (! [X:$i] : ((p @ X) & (? [Y:$i] : (q @ X @ Y)))))).
    |""".stripMargin

  test("exports are independent of order on the same retained graph") {
    val input = Files.createTempFile("cnf-benchmark-order-", ".p")
    try {
      Files.writeString(input, example, UTF_8)
      CnfBenchmark.verifyExportOrder(input)
    } finally Files.deleteIfExists(input)
  }

  test("one bad input preserves its failure and does not stop the next case") {
    val root = Files.createTempDirectory("cnf-benchmark-failure-")
    val invalid = root.resolve("invalid.p")
    val valid = root.resolve("valid.p")
    Files.writeString(invalid, "This is deliberately not TPTP.", UTF_8)
    Files.writeString(valid, example, UTF_8)
    val output = root.resolve("results")
    CnfBenchmark.run(CnfBenchmark.Config(output, Vector(invalid, valid), markers = false,
      selected = Vector(CnfBenchmark.variants.head)))
    val records = Files.readString(output.resolve("generation.csv"), UTF_8)
    assert(records.contains("input_or_clausification_failed"))
    assert(records.contains("\"valid\",\"baseline\",\"generated\""))
    val proof = Files.readString(output.resolve("valid/baseline/encodedProof.lp"), UTF_8)
    assert(!proof.contains("CNFBENCH"))
    assert(!proof.contains("admit;"))
    intercept[IllegalArgumentException] {
      CnfBenchmark.run(CnfBenchmark.Config(output, Vector(valid)))
    }
  }
}
