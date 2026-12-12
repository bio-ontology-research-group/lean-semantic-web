import Owl2Verify.SemWeb.Full.RdfSchema.Vocab
import Owl2Verify.SemWeb.Full.RdfSchema.Docs
import Owl2Verify.SemWeb.Full.RdfSchema.Closure
import Owl2Verify.SemWeb.Full.RdfSchema.Semantics
import Owl2Verify.SemWeb.Full.RdfSchema.Compare
import Owl2Verify.SemWeb.Full.RdfSchema.Claims
import Owl2Verify.SemWeb.Full.RdfSchema.Completion

/-!
  Owl2Verify.SemWeb.Full.RdfSchema

  Complete Lean translation of RDF Schema 1.1 (W3C Recommendation 25 February 2014).
  Parts: `Vocab` (terms, IRIs, statements of Sections 2, 3, 5, tables of Section 6),
  `Docs` (the two namespace documents), `Closure` (axiomatic triples of RDF 1.1 Semantics and a
  rule engine), `Semantics` (soundness of the engine against RDFS interpretations, imports the
  earlier fragment `Owl2Verify.SemWeb.RdfSemantics`), `Compare` (decidable comparisons),
  `Claims` (the prose statements as entailments), `Completion` (completion pass, December 2026:
  countermodels, consistency of the permissions, n-ary statements, rules rdfs4a/4b).
  Coverage: audit/semweb/coverage/rdf-schema.md.
-/
