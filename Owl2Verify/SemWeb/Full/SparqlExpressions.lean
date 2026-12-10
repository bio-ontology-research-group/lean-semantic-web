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
* `Validation`, `Validation2`: the document's examples as `decide` checks.

Section 18 (the algebra) is deliberately not translated here.
-/
