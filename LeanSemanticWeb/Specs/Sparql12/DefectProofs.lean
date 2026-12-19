/-
Defect statements for the SPARQL 1.2 documents (batch d2), over the transcribed `Results`,
`Protocol`, `Syntax`, `Expr`, `Algebra` and `Examples` parts of the module.
-/
import LeanSemanticWeb.Specs.Sparql12

namespace LeanSemanticWeb.Specs.Sparql12.DefectProofs
open LeanSemanticWeb.Specs.Sparql12

/-! ## SPARQL12-O15: XML results, version child element versus attribute -/

/-- Results XML 1.1 note: "the version child element early in the document" read as a first
child `<version>1.2</version>` of the document element (the note does not say more). -/
def selectXmlChild (vars : List Var) (sols : List Mu) (version : String) : Xml :=
  match selectXml vars sols none with
  | .elem n a cs => .elem n a (.elem "version" [] [.text version] :: cs)
  | t => t

/-- A consumer following 2.1: the `version` attribute of the document element. -/
def versionByAttribute : Xml → Option String
  | .elem _ attrs _ => attrs.lookup "version"
  | _ => none

/-- A consumer following the 1.1 note: a `version` child element of the document element. -/
def versionByChild : Xml → Option String
  | .elem _ _ cs => cs.findSome? fun c => match c with
      | .elem "version" _ [.text v] => some v
      | _ => none
  | _ => none

/-- SPARQL12-O15, Results XML 1.1 versus 2.1: the document announcing version 1.2 as 2.1 says
(attribute, `selectXml`) announces nothing to a consumer that follows the 1.1 note, and the
document announcing it as the 1.1 note says (child element) announces nothing to a consumer
that follows 2.1; the two documents are different XML trees. -/
theorem sparql12_o15_version_attribute_vs_child :
    versionByAttribute (selectXml [⟨"x"⟩] [] (some "1.2")) = some "1.2" ∧
    versionByChild (selectXml [⟨"x"⟩] [] (some "1.2")) = none ∧
    versionByChild (selectXmlChild [⟨"x"⟩] [] "1.2") = some "1.2" ∧
    versionByAttribute (selectXmlChild [⟨"x"⟩] [] "1.2") = none := by decide

/-! ## SPARQL12-O19: several VERSION directives -/

/-- Reading of 4.4 that takes the last VERSION directive of the prologue. -/
def lastSyntacticVersion (prologue : List PrologueItem) : Option String :=
  prologue.reverse.findSome? fun i => match i with | .version d => some d.label | _ => none

/-- SPARQL12-O19, Query 4.4 / grammar [4] Prologue: a prologue with two VERSION directives is a
`Prologue` ( `( BaseDecl | PrefixDecl | VersionDecl )*` ); "first directive" (`syntacticVersion`)
and "last directive" are both consistent with the text and select different labels, so the
Protocol 2.1 and Query 4.4 version rules also differ. -/
theorem sparql12_o19_two_version_directives :
    let prologue := [PrologueItem.version ⟨"1.1"⟩, PrologueItem.version ⟨"1.2"⟩]
    syntacticVersion prologue = some "1.1" ∧ lastSyntacticVersion prologue = some "1.2" ∧
    syntacticVersion prologue ≠ lastSyntacticVersion prologue := by decide

/-! ## SPARQL12-O10: STRDT with rdf:langString -/

/-- SPARQL12-O10, 17.4.2.15: the note "STRDT should not be called with datatypeIRI argument
rdf:langString or rdf:dirLangString" is not an error condition: `STRDT("a", rdf:langString)`
returns a literal that is not well formed (rdf:langString without language tag), while
`STRDT("a", xsd:integer)` returns a well-formed one. -/
theorem sparql12_o10_strdt_langString :
    (fStrdt (.lit (.str "a")) (.iri rdfLangString)).map
      (fun t => match t with | .lit l => l.langWf | _ => true) = some false ∧
    (fStrdt (.lit (.str "a")) (.iri rdfDirLangString)).map
      (fun t => match t with | .lit l => l.langWf | _ => true) = some false ∧
    (fStrdt (.lit (.str "a")) (.iri xsdInteger)).map
      (fun t => match t with | .lit l => l.langWf | _ => false) = some true := by decide

/-! ## SPARQL12-O26: EBV of an invalid lexical form -/

/-- SPARQL12-O26, 17.2.2 (SPARQL 1.1) versus 17.2.3 (SPARQL 1.2): the EBV of
`"abc"^^xsd:integer` is `false` in 1.1 and an error in 1.2, and so is the effect on
`FILTER(!"abc"^^xsd:integer)`: 1.1 keeps the solution (`!false`), 1.2 raises an error and drops
it. -/
theorem sparql12_o26_ebv_invalid_lexical_form :
    EBV11 toyX (int "abc") = some false ∧ EBV toyX (int "abc") = none ∧
    ebvBool toyX (int "abc") = none ∧
    (EBV11 toyX (int "abc")).map (!·) = some true := by decide +kernel

/-! ## SPARQL12-O29: JSON table versus example 5.2 -/

/-- Example 5.2 as printed: the object literal carries an explicit xsd:string datatype. -/
def example52 : Json := .obj [("type", .str "triple"), ("value", .obj [
    ("subject", .obj [("type", .str "uri"), ("value", .str "http://example.org/alice")]),
    ("predicate", .obj [("type", .str "uri"), ("value", .str "http://example.org/name")]),
    ("object", .obj [("type", .str "literal"), ("value", .str "Alice"),
      ("datatype", .str "http://www.w3.org/2001/XMLSchema#string")])])]

/-- The `datatype` member of the object literal of an encoded triple term. -/
def objectDatatype (j : Json) : Option String :=
  (((j.get? "value").bind (·.get? "object")).bind (·.get? "datatype")).bind Json.str?

/-- SPARQL12-O29, JSON 3.2.2 vs 5.2: the example's JSON for the triple term
`<<( alice name "Alice" )>>` is not the encoding the 3.2.2 table gives for the same term (the
table writes an xsd:string literal without datatype), yet it decodes to the same term. -/
theorem sparql12_o29_example_differs_from_table :
    objectDatatype (termJson aliceTT) = none ∧
    objectDatatype example52 = some "http://www.w3.org/2001/XMLSchema#string" ∧
    jsonTerm 5 example52 = some aliceTT ∧ jsonTerm 5 (termJson aliceTT) = some aliceTT := by
  decide

/-! ## SPARQL12-O24: Aggregation without its distinct argument -/

def psiDup : List Mu :=
  [[(V "x", int "1"), (V "y", int "2")], [(V "x", int "1"), (V "y", int "2")]]

/-- 18.6.2 evaluation of AggregateJoin when `eval(D(G), Aggregation(exprlist, func, scalarvals,
Grp), μctx)` is applied literally: the formula has no `distinct` argument, so the flag of
`Aggregation(args, R, distinct, scalarvals, Grp)` (18.3.4.1) cannot reach the set function. -/
def aggJoinNoDistinct (keys : List Expr) (a : Alg)
    (aggs : List (Var × Option (List Expr) × SetFn × Bool × Option String)) : Alg :=
  .aggJoin keys a (aggs.map fun (v, args, fn, _, sep) => (v, args, fn, false, sep))

/-- SPARQL12-O24, 18.3.4.1 vs 18.6.2: `COUNT(DISTINCT ?y)` over a group with two equal `?y`
values is 1 when the distinct flag reaches the set function (as 18.3.4.1 produces it), and 2
when `Aggregation` is evaluated with the four arguments of 18.6.2. -/
theorem sparql12_o24_aggregation_drops_distinct :
    evalQuery toyC ⟨[], []⟩ 10
      (.aggJoin [.var (V "x")] (.ms psiDup) [(V "c", some [.var (V "y")], .count, true, none)]) =
      [[(V "c", int "1")]] ∧
    evalQuery toyC ⟨[], []⟩ 10
      (aggJoinNoDistinct [.var (V "x")] (.ms psiDup) [(V "c", some [.var (V "y")], .count, true, none)]) =
      [[(V "c", int "2")]] := by decide +kernel

/-! ## SPARQL12-O25: OrderBy without D and G -/

def Pa : Term := ex "a"
def Pb : Term := ex "b"
def psiAB : List Mu := [[(V "x", Pa)], [(V "x", Pb)]]

/-- ORDER BY (IF(EXISTS { ?x :p :c }, 1, 2)) -/
def cmpEx : List (Expr × Bool) :=
  [(.ifE (.exists (.join .ctx (.bgp [⟨.var (V "x"), .term (ex "p"), .term (ex "c")⟩])))
      (.const (int "1")) (.const (int "2")), true)]

def D1 : Dataset := ⟨[(Pa, ex "p", ex "c")], []⟩
def D2 : Dataset := ⟨[(Pb, ex "p", ex "c")], []⟩

/-- SPARQL12-O25, 18.6 `OrderBy(Ψ, condition)`: with the same solution sequence Ψ and the same
comparator, whose expression contains EXISTS, the result of OrderBy differs with the dataset,
so the operator as written (two arguments, no D, G, μctx) does not determine its value. -/
theorem sparql12_o25_orderby_depends_on_dataset :
    evalQuery toyC D1 10 (.orderBy (.ms psiAB) cmpEx) = [[(V "x", Pa)], [(V "x", Pb)]] ∧
    evalQuery toyC D2 10 (.orderBy (.ms psiAB) cmpEx) = [[(V "x", Pb)], [(V "x", Pa)]] := by
  decide +kernel

end LeanSemanticWeb.Specs.Sparql12.DefectProofs
