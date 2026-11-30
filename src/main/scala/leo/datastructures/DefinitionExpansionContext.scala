package leo.datastructures

import scala.collection.mutable

/** Per-problem memoization for DefExpSimp's fixed unfolding policy.
  * Original signature definitions are never replaced. Cached bodies remain
  * generic and are beta-normalized and eta-expanded, but never simplified.
  * Use after input definitions are loaded. Those definitions and their unfolding
  * eligibility must remain fixed for this context's lifetime. Changing them or
  * resetting the problem requires a fresh context. Fresh Skolem definitions
  * introduced during preprocessing do not invalidate existing entries.
  */
final class DefinitionExpansionContext(private val signature: Signature) {
  import DefinitionExpansionContext.CachedDefinition

  private val bodies = mutable.Map.empty[Signature.Key, CachedDefinition]

  /** Check ownership at the formula boundary without scanning definitions. */
  private[leo] def checkSignature(sig: Signature): Unit =
    require(sig eq signature, "Definition expansion context belongs to another signature")

  /** Called only after the existing traversal has checked eligibility. */
  private[leo] def expandedBody(key: Signature.Key, source: Term)(expand: => Term): Term =
    bodies.get(key) match {
      case Some(entry) => entry.expanded
      case None =>
        val expanded = expand.betaNormalize.etaExpand
        bodies.update(key, CachedDefinition(source, expanded))
        expanded
    }

  /** Immutable diagnostic view; does not expose or transfer mutable ownership. */
  private[leo] def cachedDefinitions: Map[Signature.Key, CachedDefinition] = bodies.toMap
}

object DefinitionExpansionContext {
  private[leo] final case class CachedDefinition(source: Term, expanded: Term)
}
