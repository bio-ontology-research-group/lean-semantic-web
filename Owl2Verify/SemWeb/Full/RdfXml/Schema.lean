import Owl2Verify.SemWeb.Full.RdfXml.Examples
import Owl2Verify.SemWeb.Full.RdfXml.Suite

/-!
# RDF 1.1 XML Syntax: Appendix C.1, the RELAX NG Compact schema (informative)

Source: "RDF 1.1 XML Syntax", W3C Recommendation 25 February 2014, Appendix C.1 ("This section
is non-normative ... an example schema in RELAX NG Compact ... The RNGC schema has been updated
to attempt to match the grammar but this has not been checked or used to validate RDF/XML").

The schema is transcribed definition by definition as a validator of the input Information
Set (`Item`), not through a general RELAX NG engine.  The RELAX NG semantics used are the ones
the schema relies on (RELAX NG Specification, OASIS 2001, sections 6.2 and 7):
* attributes are matched as an unordered set, each attribute by exactly one attribute pattern;
  `p?` allows at most one, `(a | b | c)?` at most one of the three, `propertyAttr*` any number;
* namespace declarations are not attributes;
* comments and processing instructions are not part of the data model; white-space-only text
  between elements is ignored ("RELAXNG does this by default, ignoring whitespace separating
  tags", as the schema's comments say), and an element whose content is only white space
  matches an empty content pattern;
* `"Literal"` etc. are values of the built-in datatype `token` (compared after white space
  collapsing); `text`, `string` and `URI-reference` accept any string; `xsd:NMTOKEN` is XML 1.0
  production [7] Nmtoken;
* `any = mixed { element * { attribute * { text }*, any }* }` accepts any content.

Recursion is structural on the Infoset tree.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

namespace Rng

/-! ## Name classes -/

/-- `local:*` with `namespace local = ""`: names with no namespace. -/
def isLocal (n : Option String) : Bool := n.isNone || n == some ""

/-- RDF local names excluded from `nodeElement` (`rdf:RDF | rdf:ID | rdf:about | rdf:parseType |
rdf:resource | rdf:nodeID | rdf:datatype | rdf:li | rdf:aboutEach | rdf:aboutEachPrefix |
rdf:bagID`). -/
def nodeExcl : List String :=
  ["RDF", "ID", "about", "parseType", "resource", "nodeID", "datatype", "li", "aboutEach",
   "aboutEachPrefix", "bagID"]

/-- RDF local names excluded from the seven property element definitions (as `nodeExcl` but
with `rdf:Description` instead of `rdf:li`). -/
def propExcl : List String :=
  ["RDF", "ID", "about", "parseType", "resource", "nodeID", "datatype", "Description",
   "aboutEach", "aboutEachPrefix", "bagID"]

/-- RDF local names excluded from `propertyAttr` (both `rdf:li` and `rdf:Description`). -/
def propAttrExcl : List String :=
  ["RDF", "ID", "about", "parseType", "resource", "nodeID", "datatype", "li", "Description",
   "aboutEach", "aboutEachPrefix", "bagID"]

/-- `element * - ( local:* | rdf:RDF | ... | rdf:bagID )` of `nodeElement` (no `xml:*`). -/
def nodeName (n : Option String) (l : String) : Bool :=
  !isLocal n && !(n == some rdfNS && nodeExcl.contains l)

/-- `element * - ( local:* | rdf:RDF | ... | rdf:bagID | xml:* )` of the property element
definitions. -/
def propName (n : Option String) (l : String) : Bool :=
  !isLocal n && n != some xmlNS && !(n == some rdfNS && propExcl.contains l)

/-- `attribute * - ( local:* | rdf:RDF | ... | rdf:bagID | xml:* )` of `propertyAttr`. -/
def propAttrName (a : AttrII) : Bool :=
  !isLocal a.namespaceName && a.namespaceName != some xmlNS &&
    !(a.namespaceName == some rdfNS && propAttrExcl.contains a.localName)

/-! ## Datatypes -/

/-- XML 1.0 [7] `Nmtoken ::= (NameChar)+` (NameChar includes `:`): `IDsymbol = xsd:NMTOKEN`. -/
def isNmtoken (s : String) : Bool := !s.isEmpty && s.toList.all fun c => isNCNameChar c || c == ':'

/-- White space collapsing of the `token` datatype. -/
def collapse (s : String) : List Char :=
  let ws := (s.toList.map fun c => if isXmlSpaceChar c then ' ' else c).splitOn ' '
  ((ws.filter (!·.isEmpty)).intersperse [' ']).flatten

/-- A `token` value pattern such as `"Literal"`. -/
def tokenIs (v : String) (s : String) : Bool := collapse s == v.toList

/-! ## Attribute patterns -/

/-- An attribute pattern `attribute ns:local { value }`. -/
structure NamedAttr where
  ns : String
  localName : String
  value : String → Bool

/-- Does attribute `a` match the named attribute pattern `p`? -/
def NamedAttr.matches (p : NamedAttr) (a : AttrII) : Bool :=
  a.namespaceName == some p.ns && a.localName == p.localName && p.value a.normalizedValue

/-- The attribute part of a definition: optional named attributes, required named attributes,
groups `(a | b | c)?` of which at most one may occur, and whether `propertyAttr*` occurs. -/
structure AttrSpec where
  optional : List NamedAttr := []
  required : List NamedAttr := []
  atMostOne : List (List NamedAttr) := []
  wild : Bool := false

/-- RELAX NG attribute matching for an `AttrSpec`: every attribute is matched by one pattern,
every required pattern matches one attribute, and each group matches at most one attribute.
(The named patterns and `propertyAttr` never overlap: all named ones are `rdf:` or `xml:`
names that `propertyAttr` excludes.) -/
def AttrSpec.ok (sp : AttrSpec) (as : List AttrII) : Bool :=
  let all := sp.optional ++ sp.required ++ sp.atMostOne.flatten
  (as.all fun a => all.any (·.matches a) || (sp.wild && propAttrName a)) &&
  (sp.required.all fun p => as.any p.matches) &&
  (sp.atMostOne.all fun g => (as.filter fun a => g.any (·.matches a)).length ≤ 1)

/-- `xmllang = attribute xml:lang { text }`. -/
def xmllang : NamedAttr := ⟨xmlNS, "lang", fun _ => true⟩
/-- `xmlbase = attribute xml:base { text }`. -/
def xmlbase : NamedAttr := ⟨xmlNS, "base", fun _ => true⟩
/-- `idAttr = attribute rdf:ID { IDsymbol }`. -/
def idAttr : NamedAttr := ⟨rdfNS, "ID", isNmtoken⟩
/-- `nodeIdAttr = attribute rdf:nodeID { IDsymbol }`. -/
def nodeIdAttr : NamedAttr := ⟨rdfNS, "nodeID", isNmtoken⟩
/-- `aboutAttr = attribute rdf:about { URI-reference }` (`URI-reference = string`). -/
def aboutAttr : NamedAttr := ⟨rdfNS, "about", fun _ => true⟩
/-- `resourceAttr = attribute rdf:resource { URI-reference }`. -/
def resourceAttr : NamedAttr := ⟨rdfNS, "resource", fun _ => true⟩
/-- `datatypeAttr = attribute rdf:datatype { URI-reference }`. -/
def datatypeAttr : NamedAttr := ⟨rdfNS, "datatype", fun _ => true⟩
/-- `parseLiteral = attribute rdf:parseType { "Literal" }`. -/
def parseLiteral : NamedAttr := ⟨rdfNS, "parseType", tokenIs "Literal"⟩
/-- `parseResource = attribute rdf:parseType { "Resource" }`. -/
def parseResource : NamedAttr := ⟨rdfNS, "parseType", tokenIs "Resource"⟩
/-- `parseCollection = attribute rdf:parseType { "Collection" }`. -/
def parseCollection : NamedAttr := ⟨rdfNS, "parseType", tokenIs "Collection"⟩
/-- `parseOther = attribute rdf:parseType { text }`. -/
def parseOther : NamedAttr := ⟨rdfNS, "parseType", fun _ => true⟩

/-- `RDF`: `xmllang?, xmlbase?`. -/
def rdfAttrs : AttrSpec := { optional := [xmllang, xmlbase] }
/-- `nodeElement`: `(idAttr | nodeIdAttr | aboutAttr )?, xmllang?, xmlbase?, propertyAttr*`. -/
def nodeAttrs : AttrSpec :=
  { optional := [xmllang, xmlbase], atMostOne := [[idAttr, nodeIdAttr, aboutAttr]], wild := true }
/-- `resourcePropertyElt`: `idAttr?, xmllang?, xmlbase?`. -/
def resourceAttrs : AttrSpec := { optional := [idAttr, xmllang, xmlbase] }
/-- `literalPropertyElt`: `idAttr?, datatypeAttr?, xmllang?, xmlbase?`. -/
def literalAttrs : AttrSpec := { optional := [idAttr, datatypeAttr, xmllang, xmlbase] }
/-- `parseTypeLiteralPropertyElt`: `idAttr?, parseLiteral, xmllang?, xmlbase?`. -/
def ptLiteralAttrs : AttrSpec := { optional := [idAttr, xmllang, xmlbase], required := [parseLiteral] }
/-- `parseTypeResourcePropertyElt`: `idAttr?, parseResource, xmllang?, xmlbase?`. -/
def ptResourceAttrs : AttrSpec :=
  { optional := [idAttr, xmllang, xmlbase], required := [parseResource] }
/-- `parseTypeCollectionPropertyElt`: `idAttr?, xmllang?, xmlbase?, parseCollection`. -/
def ptCollectionAttrs : AttrSpec :=
  { optional := [idAttr, xmllang, xmlbase], required := [parseCollection] }
/-- `parseTypeOtherPropertyElt`: `idAttr?, xmllang?, xmlbase?, parseOther`. -/
def ptOtherAttrs : AttrSpec := { optional := [idAttr, xmllang, xmlbase], required := [parseOther] }
/-- `emptyPropertyElt`: `idAttr?, (resourceAttr | nodeIdAttr | datatypeAttr )?, xmllang?,
xmlbase?, propertyAttr*`. -/
def emptyAttrs : AttrSpec :=
  { optional := [idAttr, xmllang, xmlbase],
    atMostOne := [[resourceAttr, nodeIdAttr, datatypeAttr]], wild := true }

/-! ## Content -/

/-- Items that element-only content ignores: white-space-only text, comments, processing
instructions, other unmapped items. -/
def ignorable : Item → Bool
  | .chars s => s.toList.all isXmlSpaceChar
  | .element .. => false
  | _ => true

/-- Items allowed by the `text` pattern: anything but an element. -/
def notElement : Item → Bool
  | .element .. => false
  | _ => true

mutual
/-- `nodeElement = element * - (...) { (idAttr | nodeIdAttr | aboutAttr )?, xmllang?,
xmlbase?, propertyAttr*, propertyEltList }`. -/
def nodeElement : Item → Bool
  | .element _ l n _ as _ cs => nodeName n l && nodeAttrs.ok as && propertyEltList cs
  | _ => false

/-- `propertyEltList = propertyElt*` (white space between tags ignored). -/
def propertyEltList : List Item → Bool
  | [] => true
  | i :: is => (ignorable i || propertyElt i) && propertyEltList is

/-- `nodeElementList = nodeElement*`. -/
def nodeElementList : List Item → Bool
  | [] => true
  | i :: is => (ignorable i || nodeElement i) && nodeElementList is

/-- Content `nodeElement` (of `resourcePropertyElt`): exactly one element, matching
nodeElement, with ignorable items around it. -/
def oneNodeElement : List Item → Bool
  | [] => false
  | i :: is => if ignorable i then oneNodeElement is else nodeElement i && is.all ignorable

/-- `propertyElt = resourcePropertyElt | literalPropertyElt | parseTypeLiteralPropertyElt |
parseTypeResourcePropertyElt | parseTypeCollectionPropertyElt | parseTypeOtherPropertyElt |
emptyPropertyElt`, each with its name class, attributes and content (`nodeElement`, `text`,
`literal` = `any`, `propertyEltList`, `nodeElementList`, `any`, empty). -/
def propertyElt : Item → Bool
  | .element _ l n _ as _ cs =>
    propName n l && (
      (resourceAttrs.ok as && oneNodeElement cs) ||
      (literalAttrs.ok as && cs.all notElement) ||
      ptLiteralAttrs.ok as ||
      (ptResourceAttrs.ok as && propertyEltList cs) ||
      (ptCollectionAttrs.ok as && nodeElementList cs) ||
      ptOtherAttrs.ok as ||
      (emptyAttrs.ok as && cs.all ignorable))
  | _ => false
end

/-- `RDF = element rdf:RDF { xmllang?, xmlbase?, nodeElementList }`. -/
def rdfElement : Item → Bool
  | .element _ l n _ as _ cs => n == some rdfNS && l == "RDF" && rdfAttrs.ok as && nodeElementList cs
  | _ => false

/-- `start = doc`, `doc = RDF | nodeElement`, applied to the document element. -/
def valid (d : DocumentII) : Bool :=
  match d.documentElement with
  | some e => rdfElement e || nodeElement e
  | none => false

end Rng

/-! ## Checks -/

/-- Accepted by the grammar of section 7 (with the test parameters). -/
def grammarAccepts (d : DocumentII) : Bool :=
  match parse testParams d with
  | .ok _ => true
  | .error _ => false

/-- The schema accepts the complete documents among the examples of section 2 (Examples 1, 2
and 4–20; Example 3 is not a document). -/
theorem schema_accepts_examples :
    ([example01, example02, example04, example05, example06, example07, example08, example09,
      example10, example11, example12, example13, example14, example15, example16, example17,
      example18, example19, example20].all Rng.valid) = true := by
  decide +kernel

/-- Places where the schema and the grammar agree: both reject rdf:li as a node element,
rdf:aboutEach, a property element with both rdf:resource and parseType Literal, and two of
rdf:ID / rdf:nodeID / rdf:about on one node element. -/
theorem schema_agrees_on_errors :
    let d1 := rdfT "rdf-containers-syntax-vs-schema/error002" [rE "li" [] []]
    let d2 := rdfT "rdfms-abouteach/error002" [
      rE "Description" [rA "aboutEachPrefix" "http://example.org/"] []]
    let d3 := emptyPropDoc "rdfms-empty-property-elements/error001"
      (rndE "someProperty" [rA "parseType" "Literal", rA "resource" (randNS ++ "foo")] [])
    let d4 := rdfT "rdfms-syntax-incomplete/error005" [
      rE "Description" [rA "nodeID" "a", rA "about" "http://example.org/"] []]
    [Rng.valid d1, grammarAccepts d1, Rng.valid d2, grammarAccepts d2,
      Rng.valid d3, grammarAccepts d3, Rng.valid d4, grammarAccepts d4] =
    [false, false, false, false, false, false, false, false] := by
  decide +kernel

/-- Observation RDFXML-16: the informative schema and the normative grammar disagree.
(a) Unqualified `about` (6.1.4 reads it as rdf:about): grammar accepts, schema rejects.
(b) White space inside an empty property element with rdf:resource (RDFXML-15): grammar
rejects, schema accepts (RELAX NG ignores the white space).
(c) An element without namespace (RDFXML-7): grammar accepts, schema rejects (`local:*`).
(d) rdf:ID="333" (an NMTOKEN, not an NCName): grammar rejects (7.2.34), schema accepts.
(e) For contrast, xml:lang on rdf:RDF is accepted by both. -/
theorem schema_vs_grammar :
    let a := rdfT "own/unq" [rE "Description" [bareA "about" "http://example.org/x"] []]
    let b := rdfT "own/wsr" [rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [rA "resource" "http://example.org/y"] [tx " "]])]
    let c := rdfT "own/nons" [rE "Description" [rA "about" "http://example.org/x"] (ind [
      .element none "p" none [] [] "" [tx "v"]])]
    let d := rdfT "rdfms-rdf-id/error001" [rE "Description" [rA "ID" "333-555-666"] []]
    let e := rdfDoc "http://example.org/d" [xA "lang" "en"] [
      rE "Description" [rA "about" "http://example.org/x"] []]
    (grammarAccepts a, Rng.valid a) = (true, false) ∧
    (grammarAccepts b, Rng.valid b) = (false, true) ∧
    (grammarAccepts c, Rng.valid c) = (true, false) ∧
    (grammarAccepts d, Rng.valid d) = (false, true) ∧
    (grammarAccepts e, Rng.valid e) = (true, true) := by
  decide +kernel

/-- RELAX NG name classes and datatypes on single values. -/
theorem schema_lexical_examples :
    Rng.isNmtoken "333-555-666" = true ∧ Rng.isNmtoken "q:name" = true ∧
    Rng.isNmtoken "a/b" = false ∧ Rng.isNmtoken "" = false ∧
    Rng.tokenIs "Literal" " Literal " = true ∧ Rng.tokenIs "Literal" "literal" = false ∧
    Rng.nodeName (some rdfNS) "Description" = true ∧ Rng.nodeName (some rdfNS) "li" = false ∧
    Rng.propName (some rdfNS) "li" = true ∧ Rng.propName (some xmlNS) "x" = false ∧
    Rng.nodeName none "p" = false := by
  decide

end Owl2Verify.SemWeb.Full.RdfXml
