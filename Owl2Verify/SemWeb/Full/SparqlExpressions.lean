import Owl2Verify.SemWeb.Full.SparqlExpressions.Values
import Owl2Verify.SemWeb.Full.SparqlExpressions.Operators
import Owl2Verify.SemWeb.Full.SparqlExpressions.Functions
import Owl2Verify.SemWeb.Full.SparqlExpressions.Lexical
import Owl2Verify.SemWeb.Full.SparqlExpressions.Syntax
import Owl2Verify.SemWeb.Full.SparqlExpressions.SyntaxTop
import Owl2Verify.SemWeb.Full.SparqlExpressions.Translate
import Owl2Verify.SemWeb.Full.SparqlExpressions.Forms
import Owl2Verify.SemWeb.Full.SparqlExpressions.WellFormed
import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation
import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation2
import Owl2Verify.SemWeb.Full.SparqlExpressions.DateTimeOrder
import Owl2Verify.SemWeb.Full.SparqlExpressions.Lit
import Owl2Verify.SemWeb.Full.SparqlExpressions.Grammar
import Owl2Verify.SemWeb.Full.SparqlExpressions.Recogniser
import Owl2Verify.SemWeb.Full.SparqlExpressions.GrammarChecks
import Owl2Verify.SemWeb.Full.SparqlExpressions.GrammarChecks2
import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation3
import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation4
import Owl2Verify.SemWeb.Full.SparqlExpressions.Validation5
import Owl2Verify.SemWeb.Full.SparqlExpressions.Gaps
import Owl2Verify.SemWeb.Full.SparqlExpressions.Ll1
import Owl2Verify.SemWeb.Full.SparqlExpressions.Ll1Data
/-!
# SPARQL 1.1 Query Language, sections 15, 16, 17 and 19 (complete translation)

Module map (namespace `Owl2Verify.SemWeb.Full.SparqlExpressions`):

* `Values`: RDF terms, datatype IRIs (17.1), exact decimals, lexical-to-value mappings,
  xsd:dateTime components, the parameter structure `Params` and its laws.
* `Operators`: numeric values and promotion, effective boolean value and the error logic (17.2),
  the operator mapping table as data and its interpreter (17.3), operator extensibility (17.3.1).
* `Functions`: the expression language `Expr`, all function definitions of 17.4, the casting table
  of 17.5, extension points (17.6), and the evaluator.
* `Lexical`: the terminal productions of 19 as recognisers, escape sequences (19.2, 19.7), keywords.
* `Syntax`, `SyntaxTop`: the grammar [1]-[138] as abstract syntax types.
* `Translate`: tokens to values; the expression productions to `Expr`.
* `Forms`: solution sequences and modifiers (15), query forms (16).
* `WellFormed`: grammar notes of 19.5, 19.6, 19.8 and the restrictions of 15.1, 16.1 as predicates.
* `DateTimeOrder`: xsd:dateTime order with the implicit timezone of XPath F&O (concrete `dtCompare`).
* `Lit`, `Grammar`, `Recogniser`: keyword/punctuation enumeration, all 138 productions of 19.8 as
  EBNF data, the tokenizer (19.2 to 19.4, longest match) and a recogniser for query and update strings.
* `GrammarChecks`, `GrammarChecks2`: one accepted sample per production, the queries of the document,
  escape, white space and comment rules.
* `Validation`, `Validation2`, `Validation3`, `Validation4`, `Validation5`: the document's examples
  and the function tables, the operator table, the casting table, extensibility and the notes of 19
  as `decide` checks.

Section 18 (the algebra) is deliberately not translated here.
-/
