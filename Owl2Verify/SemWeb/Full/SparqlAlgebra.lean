import Owl2Verify.SemWeb.Full.SparqlAlgebra.Basic
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Algebra
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Eval
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Syntax
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Translate
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Entailment
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Examples
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Abbrev
import Owl2Verify.SemWeb.Full.SparqlAlgebra.SimpleEntailment
import Owl2Verify.SemWeb.Full.SparqlAlgebra.Completion

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra

  Complete Lean translation of Section 18 "Definition of SPARQL" of SPARQL 1.1 Query
  Language (W3C Recommendation 21 March 2013, https://www.w3.org/TR/sparql11-query/),
  with the 1.1 errata (https://www.w3.org/2013/sparql-errata) noted where they apply.

  Parts:
  * `Basic`: 18.1 initial definitions, 18.3 notation (μ0, Ω0, compatibility, merge,
    card), the expression parameter `ExprSem` (section 17 is formalised elsewhere), the
    nondeterministic choices `Choice` and their constraints;
  * `Algebra`: 18.3 BGP matching and scoping graph, 18.4 property path evaluation (ALP),
    18.5 every algebra operator and 18.5.1 the aggregate algebra and set functions, and
    the algebra expression type;
  * `Eval`: 18.6 evaluation semantics, substitute and exists;
  * `Syntax`: the abstract syntax 18.2 starts from, 18.2.1 scope;
  * `Abbrev`: 18.2.2.1, every abbreviation of section 4 (prefixed names, relative IRIs
    with RFC 3986 resolution as a parameter, literal abbreviations, blank node syntax,
    predicate-object and object lists, collections, `a`);
  * `Translate`: 18.2.2 to 18.2.5, the translation to the algebra;
  * `Entailment`: 18.7 extension conditions for entailment regimes;
  * `SimpleEntailment`: 18.7.1, condition 3 proved for simple entailment (the text's
    proof sketch);
  * `Examples`: the document's worked examples, a test-suite sample, structural facts and
    the earlier audit's findings re-derived;
  * `Completion`: checks added in the completion pass (December 2026): section 4
    examples, SERVICE (Federated Query 3), more test-suite cases.

  Coverage table: audit/semweb/coverage/sparql-algebra.md.
-/
