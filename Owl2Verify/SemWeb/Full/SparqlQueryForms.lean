import Owl2Verify.SemWeb.Full.SparqlQueryForms.Basic
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Lexer
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Syntax
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Parser
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Eval
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Run
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Rules
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness
import Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSimple
import Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSyntax
import Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesPatterns
import Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesDatasets
import Owl2Verify.SemWeb.Full.SparqlQueryForms.Update
import Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesTests
import Owl2Verify.SemWeb.Full.SparqlQueryForms.LL1

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms

  Translation of SPARQL 1.1 Query Language (W3C Recommendation 21 March 2013), sections 1
  to 14 and the parts of section 19 (grammar, escapes, white space, comments, IRI references,
  blank node labels, grammar notes) not covered by the sibling modules SparqlAlgebra and
  SparqlExpressions. Self-contained: it defines its own terms, tokenizer, parser (with the
  section 4 abbreviations), a translation to the algebra (18.2) and an evaluator (18.5,
  18.6) sufficient to run every worked example of sections 2 to 14 as a `decide` check.

  Parts:
  * `Basic`: terms, graphs, datasets, solution mappings, exact numbers (1.2, 4.1);
  * `Lexer`: the terminals of 19.8 and escape processing (19.2-19.4, 19.7);
  * `Syntax`: IRI resolution (4.1.1.2, RFC 3986 5.2), abstract syntax, section 4 expansion;
  * `Parser`: the query grammar (19.8) and a reader for the Turtle-style example data;
  * `Eval`: parameters, expressions used by the examples, BGP matching, the translation of
    18.2;
  * `Run`: property path evaluation (18.4), aggregates (18.5), evaluation (18.6), datasets
    (13.2), query forms;
  * `Rules`: prose restrictions as checks (5.1.1, 10.1, 11, 11.4, 19.5, 19.6, 19.8 notes);
  * `Harness` and `Examples*`: the worked examples;
  * `Update` (completion pass): the UpdateUnit entry point of the grammar ([3], [29]-[52])
    and the restrictions of 19.6 and 19.8 notes 8-10 on update requests;
  * `ExamplesTests` (completion pass): the W3C update syntax tests (syntax-update-1, all 54)
    and syntax-BINDscope1-8;
  * `LL1` (completion pass): the grammar [1]-[138] as data and the check of 19.8 note 4
    ("The SPARQL grammar is LL(1)").

  Coverage and observations: `audit/semweb/coverage/sparql-query-forms.md`.
-/
