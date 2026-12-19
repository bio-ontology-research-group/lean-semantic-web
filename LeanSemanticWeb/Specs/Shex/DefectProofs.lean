import LeanSemanticWeb.Specs.Shex.ShExCChecks3
import LeanSemanticWeb.Specs.Shex.ShExCChecks2
import LeanSemanticWeb.Specs.Shex.ShExCChecks
import LeanSemanticWeb.Specs.SparqlRl.LdPatch.Grammar
/-!
  Defect statements for the ShEx module (batch d3; ids XQS-17, -19, -25, -26, -28, -30, -38).
-/
namespace LeanSemanticWeb.Specs.Shex.DefectProofs
open LeanSemanticWeb.Specs.Shex LeanSemanticWeb.Specs.Shex.ShExC LeanSemanticWeb.Specs.Shex.ShExCChecks

/-- Helper of mine: the exact-case reading of the quoted keywords of Section 6 (a quoted string
    of the grammar matches exactly those characters). -/
def exactKeyword (w : String) : Bool := keywords.contains w

/-- XQS-17, ShEx Section 6 ([3] `"BASE" IRIREF` etc.): the printed grammar writes keywords in
    capitals and says nothing on case. Under an exact reading (my helper `exactKeyword`) `base`
    is no keyword; under the module's case-insensitive reading `base <http://a/>` is a
    directive and the document `base <http://a/> <S> { }` parses (to the same schema as the
    capitalised text); the readings differ on this input. -/
theorem xqs_17_keyword_case :
    exactKeyword "BASE" = true ∧ exactKeyword "base" = false ∧
    (parseShExC "BASE <http://a/> <S> { }").isSome = true ∧
    (parseShExC "base <http://a/> <S> { }").isSome = true ∧
    (match parseShExC "BASE <http://a/> <S> { }", parseShExC "base <http://a/> <S> { }" with
     | some a, some b => Schema.beq a b
     | _, _ => false) = true := by
  decide +kernel

/-- XQS-19, ShEx Section 6 [77] PN_LOCAL: the printed production lets a local name end in `.`
    (`ex:a.` is one prefixed name `ex:a.` in the module's lexer), while the Turtle / SPARQL
    PN_LOCAL, as transcribed in the LD Patch grammar `[168s]` (the same production borrowed
    from those languages), rejects a trailing dot. (The second defect of the entry, the
    citation of RFC 7159, is not stated.) -/
theorem xqs_19_pn_local_trailing_dot :
    lex "ex:a." = some [.pnameLn "ex" "a."] ∧
    lex "ex:a.b" = some [.pnameLn "ex" "a.b"] ∧
    LeanSemanticWeb.Specs.SparqlRl.Ebnf.recognizeAs
      LeanSemanticWeb.Specs.SparqlRl.LdPatch.Grammar.grammar 100 "PN_LOCAL" "a." = false ∧
    LeanSemanticWeb.Specs.SparqlRl.Ebnf.recognizeAs
      LeanSemanticWeb.Specs.SparqlRl.LdPatch.Grammar.grammar 100 "PN_LOCAL" "a.b" = true := by
  decide +kernel

/-- XQS-25, ShEx Section 6 [49]-[52]: read exactly as printed, the productions reject the
    document's own Values Constraint examples `[ . - <mailto:engineering->~ - <mailto:sales->~ ]`
    and `[ <mailto:sales->~ - <mailto:sales-contacts>~ ]`, which the repaired reading (the
    module's default parser) accepts. -/
theorem xqs_25_printed_exclusions_reject_examples :
    (parseShExC "<http://a/S> [ . - <http://a/b>~ - <http://a/c>~ ]").isSome = true ∧
    (parseShExCPrinted "<http://a/S> [ . - <http://a/b>~ - <http://a/c>~ ]").isNone = true ∧
    (parseShExC "<http://a/S> [ <http://a/s->~ - <http://a/s-c>~ ]").isSome = true ∧
    (parseShExCPrinted "<http://a/S> [ <http://a/s->~ - <http://a/s-c>~ ]").isNone = true := by
  decide +kernel

/-- Helper of mine: the datatypes the "returns:" clauses of [20t] DECIMAL and [21t] DOUBLE
    print, transcribed: both say xsd:double. -/
def printedReturnsDatatype : String → Option String
  | "DECIMAL" => some "xsd:double"
  | "DOUBLE" => some "xsd:double"
  | _ => none

/-- XQS-26, ShEx Section 6 [20t]: the printed clause gives a decimal literal the datatype
    xsd:double, the same as a double (`printedReturnsDatatype`), so `1.5` and `1.5e0` would be
    indistinguishable; the module (like Turtle) gives `1.5` the datatype xsd:decimal, and a
    schema whose value `1.5` has datatype xsd:double is not what the text parses to. -/
theorem xqs_26_decimal_returns_double :
    printedReturnsDatatype "DECIMAL" = printedReturnsDatatype "DOUBLE" ∧
    agree "<http://a/S> [ 1.5 ]"
      (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[{"value":"1.5","type":"http://www.w3.org/2001/XMLSchema#decimal"}]}"##) = true ∧
    agree "<http://a/S> [ 1.5 ]"
      (sch r##"{"type":"NodeConstraint","id":"http://a/S","values":[{"value":"1.5","type":"http://www.w3.org/2001/XMLSchema#double"}]}"##) = false := by
  decide +kernel

/-- XQS-28, ShEx Section 6 [50], [53], [54]: the grammar derives a numeric or datatyped
    literal as a stem (`[ 1~ ]`, a `literal` followed by `~`), while ShExJ stems are STRINGs;
    the transcribed mapping gives no schema for it, whereas the plain string stem `"1"~` and
    the plain literal value `1` are mapped. -/
theorem xqs_28_literal_stem_gap :
    (parseShExC "<http://a/S> [ \"1\"~ ]").isSome = true ∧
    (parseShExC "<http://a/S> [ 1 ]").isSome = true ∧
    (lex "<http://a/S> [ 1~ ]").isSome = true ∧
    (lex "<http://a/S> [ \"1\"^^<http://www.w3.org/2001/XMLSchema#integer>~ ]").isSome = true ∧
    (parseShExC "<http://a/S> [ 1~ ]").isNone = true ∧
    (parseShExC "<http://a/S> [ \"1\"^^<http://www.w3.org/2001/XMLSchema#integer>~ ]").isNone = true := by
  decide +kernel

/-- Helper of mine: the namespace that the "returns:" clause of [69] RDF_TYPE prints. -/
def printedRdfTypeReturn : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

/-- XQS-38, ShEx Section 6 [69]: the printed "returns" value of the keyword `a` is the RDF
    namespace IRI `...-ns#`; the document's examples (and the module) need `...-ns#type`: the
    schema `{ a . }` has the predicate `rdf:type`, and not the printed namespace IRI. -/
theorem xqs_38_rdf_type_returns_namespace :
    agree "<http://a/S> { a . }"
      (sch r##"{"type":"Shape","id":"http://a/S","expression":{"type":"TripleConstraint","predicate":"http://www.w3.org/1999/02/22-rdf-syntax-ns#type"}}"##) = true ∧
    agree "<http://a/S> { a . }"
      (sch (r##"{"type":"Shape","id":"http://a/S","expression":{"type":"TripleConstraint","predicate":"## ++ "\"" ++ printedRdfTypeReturn ++ "\"" ++ "}}")) = false := by
  decide +kernel

end LeanSemanticWeb.Specs.Shex.DefectProofs
