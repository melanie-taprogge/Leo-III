package leo.datastructures

/** Identity and direct ancestry of one clausification occurrence.
  *
  * Tags use reference equality: distinct occurrences remain distinct even when
  * their formulas or parents coincide. Reuse a tag for an unchanged occurrence;
  * allocate a new tag for a transformed occurrence, a split descendant, or a
  * distribution result. Parents are its direct contributing predecessors from
  * the same clausification; an initial occurrence has no parents.
  *
  * Parent references share an immutable ancestry graph without retaining formulas
  * or copying ancestor lists. Construction must keep that graph acyclic.
  */
final class CnfTag(val parents: Vector[CnfTag])

/** One exposed conjunct in an existing recorded formula.
  *
  * The native Leo position addresses the whole formula used by the producer,
  * including its disjunction view of a multi-literal clause. Descend only through
  * outer conjunctions; a formula without an outer conjunction occupies the root.
  * Distinct positions may carry identical formulas but distinct occurrence tags.
  */
final case class CnfConjunct(tag: CnfTag, position: Position)

/** Conjunct provenance for the endpoints of an existing CNF transformation.
  *
  * The owning record supplies the before/after formulas and variable contexts.
  * Each vector lists all exposed conjunct occurrences in left-to-right order,
  * preserving duplicates. Adjacent records may share vectors and tags.
  * For the final conjunction, after must preserve the original clause sequence
  * before deduplication, so existing conjunction-selection indices remain valid.
  * Absence of recording is represented by None on the owner, not empty vectors.
  */
final case class CnfProvenance(before: Vector[CnfConjunct],
                               after: Vector[CnfConjunct])
