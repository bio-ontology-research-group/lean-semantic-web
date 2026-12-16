import Owl2Verify.SemWeb.Full.Rdf12Syntax.Base
import Owl2Verify.SemWeb.Full.Rdf12Syntax.NTriples
import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleSyntax
import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval
import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleLiteral
import Owl2Verify.SemWeb.Full.Rdf12Syntax.Examples
import Owl2Verify.SemWeb.Full.Rdf12Syntax.Diff
import Owl2Verify.SemWeb.Full.Rdf12Syntax.Xml
import Owl2Verify.SemWeb.Full.Rdf12Syntax.XmlChecks
import Owl2Verify.SemWeb.Full.Rdf12Syntax.Schema
import Owl2Verify.SemWeb.Full.Rdf12Syntax.SuiteNTriples
import Owl2Verify.SemWeb.Full.Rdf12Syntax.SuiteTurtle
import Owl2Verify.SemWeb.Full.Rdf12Syntax.MediaType
import Owl2Verify.SemWeb.Full.Rdf12Syntax.XmlEmbedded

/-!
# RDF 1.2 concrete syntaxes

Lean translation of the RDF 1.2 concrete syntax drafts (W3C Working Drafts, November and
December 2026): N-Triples and N-Quads (`NTriples`: lexer, grammar, parsing state, canonical
form), Turtle and TriG (`TurtleSyntax`: terminals and grammar with triple terms, reified triples,
annotations and version directives; `TurtleEval`: the term constructors and the expansion to
triples; `TurtleLiteral`: section 7.3 read word for word with one global state), RDF/XML
(`Xml`: the event grammar of section 6 over element trees) and RDF Schema (`Schema`: the
vocabulary statements).  `Diff` checks what changed from RDF 1.1, `Examples` and `XmlChecks` the
documents' examples, `SuiteNTriples` and `SuiteTurtle` a sample of the W3C RDF 1.2 test suite.
Coverage, choices and observations: `audit/semweb/coverage/rdf12-syntax.md`.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax

/-- The checks of the whole translation, gathered (each is proved in its part). -/
theorem main_checks :
    (Examples.isoE (Examples.ttl Examples.ttlEx26) (Examples.ttl Examples.ttlEx28) = true) ∧
    (Examples.isoE (TurtleLiteral.parseTurtleLiteral testParams Examples.ttlEx22)
      (Examples.ttl Examples.ttlEx22) = false) ∧
    (BLANK_NODE_LABEL_NT11.accepts (cps! "_:a:b") = true ∧ BLANK_NODE_LABEL.accepts (cps! "_:a:b") = false) :=
  ⟨Examples.ttl_annotations.2.1, Examples.literal_reading_differs_triple_term.1,
   Diff.bnode_colon_removed.1, Diff.bnode_colon_removed.2.1⟩

end Owl2Verify.SemWeb.Full.Rdf12Syntax
