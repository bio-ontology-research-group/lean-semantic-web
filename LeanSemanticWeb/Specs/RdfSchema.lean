import LeanSemanticWeb.Specs.RdfSchema.Vocab
import LeanSemanticWeb.Specs.RdfSchema.Docs
import LeanSemanticWeb.Specs.RdfSchema.Closure
import LeanSemanticWeb.Specs.RdfSchema.Semantics
import LeanSemanticWeb.Specs.RdfSchema.Compare
import LeanSemanticWeb.Specs.RdfSchema.Claims
import LeanSemanticWeb.Specs.RdfSchema.Completion

/-!
  LeanSemanticWeb.Specs.RdfSchema

  Complete Lean translation of RDF Schema 1.1 (W3C Recommendation 25 February 2014).
  Parts: `Vocab` (terms, IRIs, statements of Sections 2, 3, 5, tables of Section 6),
  `Docs` (the two namespace documents), `Closure` (axiomatic triples of RDF 1.1 Semantics and a
  rule engine), `Semantics` (soundness of the engine against RDFS interpretations, imports the
  earlier fragment `LeanSemanticWeb.Logic.RdfSemantics`), `Compare` (decidable comparisons),
  `Claims` (the prose statements as entailments), `Completion` (completion pass, December 2026:
  countermodels, consistency of the permissions, n-ary statements, rules rdfs4a/4b).
  Coverage: coverage/rdf-schema.md.
-/
