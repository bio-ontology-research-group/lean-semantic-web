import Owl2Verify.SemWeb.Full.RdfXml.Model
import Owl2Verify.SemWeb.Full.RdfXml.Grammar
import Owl2Verify.SemWeb.Full.RdfXml.Harness
import Owl2Verify.SemWeb.Full.RdfXml.Examples
import Owl2Verify.SemWeb.Full.RdfXml.Suite
import Owl2Verify.SemWeb.Full.RdfXml.Suite2
import Owl2Verify.SemWeb.Full.RdfXml.Completion
import Owl2Verify.SemWeb.Full.RdfXml.Schema

/-!
# RDF 1.1 XML Syntax: complete Lean translation (entry module)

"RDF 1.1 XML Syntax", W3C Recommendation 25 February 2014,
<https://www.w3.org/TR/rdf-syntax-grammar/>.

Parts:
* `RdfXml/Model.lean`: sections 3, 5 (namespace and vocabulary, identifiers, resolving IRIs,
  constraint data), 6 (Information Set input, events, Infoset-to-event mapping, N-Triples
  `string-value` accessors); a sample RFC 3986 resolver;
* `RdfXml/Grammar.lean`: section 7 (every production with its action, reification and list
  expansion rules, grammar start), section 5.5 conformance; the total executable
  transformation `parse` from a document information item to triples;
* `RdfXml/Harness.lean`: test parameters, transcription builders, isomorphism certificate;
* `RdfXml/Examples.lean`: Examples 1–20 of section 2;
* `RdfXml/Suite.lean`: a sample of the official RDF/XML test suite (positive and negative);
* `RdfXml/Suite2.lean`: the rest of the suite but two cases (completion pass), and an
  exclusive-canonical instance of the XML-literal parameter;
* `RdfXml/Completion.lean`: items added by the completion pass (BLANK_NODE_LABEL and the label
  proofs, the strict reading of §5.1, NFC as a parameter, the informative notes, §8 with the
  Letter class as a parameter);
* `RdfXml/Schema.lean`: Appendix C.1, the informative RELAX NG schema, as a validator.

This module adds structural facts stated or relied on by the document.  Coverage table:
`audit/semweb/coverage/rdf-xml.md`.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-! ## Facts about the IRI sets of 7.2.2 – 7.2.7 -/

/-- 7.2.3 "All the syntax terms from the RDF vocabulary in section 5.1 which are used in
RDF/XML": syntaxTerms are exactly the §5.1 "Syntax names". -/
theorem syntaxTerms_eq_syntaxNames :
    (syntaxTerms.all fun u => (syntaxNames.map rdf).contains u) = true ∧
    ((syntaxNames.map rdf).all fun u => syntaxTerms.contains u) = true := by
  constructor <;> decide

/-- 7.2.4 oldTerms are not in the RDF 1.1 vocabulary of §5.1 ("withdrawn from the
language"). -/
theorem oldTerms_not_vocabulary :
    (["aboutEach", "aboutEachPrefix", "bagID"].all fun n => !isRdfVocabularyName n) = true := by
  decide

/-- Every property attribute URI is a property element URI (7.2.7 removes one more name than
7.2.6). -/
theorem propertyAttributeURI_sub_propertyElementURI (u : String)
    (h : isPropertyAttributeURI u = true) : isPropertyElementURI u = true := by
  unfold isPropertyAttributeURI at h
  unfold isPropertyElementURI
  revert h
  cases coreSyntaxTerms.contains u <;> cases (u == rdf "Description") <;>
    cases (u == rdf "li") <;> cases oldTerms.contains u <;> simp

/-- The differences between the three sets, on the names that distinguish them: rdf:li is a
property element but neither a node element nor a property attribute; rdf:Description is a
node element only; rdf:type is all three. -/
theorem uri_sets_distinguished :
    isNodeElementURI (rdf "li") = false ∧ isPropertyElementURI (rdf "li") = true ∧
    isPropertyAttributeURI (rdf "li") = false ∧
    isNodeElementURI (rdf "Description") = true ∧ isPropertyElementURI (rdf "Description") = false ∧
    isNodeElementURI (rdf "type") = true ∧ isPropertyElementURI (rdf "type") = true ∧
    isPropertyAttributeURI (rdf "type") = true := by
  decide

/-- No coreSyntaxTerm and no oldTerm is allowed anywhere as an element or attribute name. -/
theorem core_and_old_terms_excluded :
    ((coreSyntaxTerms ++ oldTerms).all fun u =>
      !isNodeElementURI u && !isPropertyElementURI u && !isPropertyAttributeURI u) = true := by
  decide

/-! ## Vocabulary, identifiers, namespaces -/

/-- §5.1 `_n`: "n is a decimal integer greater than zero with no leading zeros". -/
theorem membership_names :
    isMembershipName "_1" = true ∧ isMembershipName "_10" = true ∧
    isMembershipName "_0" = false ∧ isMembershipName "_01" = false ∧
    isMembershipName "_" = false ∧ isMembershipName "_1a" = false := by
  decide

/-- 7.4 list expansion produces membership property names, in order. -/
theorem listExpand_examples :
    listExpand 1 = (rdf "_1", 2) ∧ listExpand 2 = (rdf "_2", 3) ∧ listExpand 10 = (rdf "_10", 11) := by
  decide

/-- §5.1: the RDF namespace itself is not forbidden; extensions of it are. -/
theorem forbidden_namespace_examples :
    isForbiddenNamespace rdfNS = false ∧ isForbiddenNamespace (rdfNS ++ "x") = true ∧
    isForbiddenNamespace "http://www.w3.org/1999/02/22-rdf-syntax-ns" = false := by
  decide

/-- 7.2.34 rdf-id on the values used by the test suite. -/
theorem ncname_examples :
    isNCName "frag" = true ∧ isNCName "a.b-c_d" = true ∧ isNCName "_x" = true ∧
    isNCName "333-555-666" = false ∧ isNCName "_:bnode" = false ∧ isNCName "q:name" = false ∧
    isNCName "a/b" = false ∧ isNCName "" = false ∧
    isNCName (String.ofList [Char.ofNat 0x301, 'b', 'b']) = false := by
  decide

/-- 7.2.12 ws. -/
theorem ws_examples : isWs " \n\t\r" = true ∧ isWs "" = false ∧ isWs " a " = false := by decide

/-- §6.1.4: the URI accessor of unqualified attributes. -/
theorem attribute_uri_examples :
    (AttributeEvent.mk "about" none "x").uri? = some (rdf "about") ∧
    (AttributeEvent.mk "type" none "x").uri? = some (rdf "type") ∧
    (AttributeEvent.mk "nodeID" none "x").uri? = none ∧
    (AttributeEvent.mk "datatype" none "x").uri? = none ∧
    (AttributeEvent.mk "p" (some "http://e/") "x").uri? = some "http://e/p" := by
  decide

/-- §6.1.2: `xml:lang` sets the language and is removed with the other reserved names
(`xml:base`, `xml:space`, unprefixed `xml...`); other attributes stay. -/
theorem attribute_events_example :
    attributeEvents [xA "lang" "en", xA "base" "http://b/", xA "space" "preserve",
      bareA "xmlfoo" "1", rA "about" "http://x/"] = [⟨"about", some rdfNS, "http://x/"⟩] ∧
    xmlLangOf [xA "lang" "en", rA "about" "http://x/"] = some "en" := by
  decide

/-- §6 "Element information items with reserved XML Names ... are not mapped to data model
element events"; comments and processing instructions are not mapped; adjacent character
items form one text event. -/
theorem mapChildren_examples :
    (mapChildren [nsE "xml" xmlNS "x" [] [], .comment "c", .pi "t" "d", tx "a", tx "b"]).length = 1 ∧
    (mapChildren [tx "a", .comment "c", tx "b"]).length = 2 := by
  decide

/-! ## Events and actions -/

/-- 7.3: four triples, all about `r`. -/
theorem reification_shape (r : Term) (t : Triple) :
    (reificationTriples r t).length = 4 ∧ (reificationTriples r t).all (·.s == r) = true := by
  simp [reificationTriples]

/-- §6.3.3 `generated-blank-node-id()` returns a fresh identifier and advances the counter. -/
theorem genBNode_spec (st : St) :
    genBNode st = .ok (.bnode (.gen st.next), { st with next := st.next + 1 }) := rfl

/-- §6.1.6 – 6.1.9 `string-value` accessors on the four kinds of term. -/
theorem stringValue_examples :
    (Term.iri "http://e/a b").stringValue = "<http://e/a\\u0020b>" ∧
    (Term.bnode (.gen 3)).stringValue = "_:g3" ∧
    (Term.bnode (.named "abc")).stringValue = "_:nabc_" ∧
    (Term.plain "say \"hi\"\n" "").stringValue = "\"say \\\"hi\\\"\\n\"" ∧
    (Term.plain "chat" "fr").stringValue = "\"chat\"@fr" ∧
    (Term.typed "1" (xsdNS ++ "int")).stringValue = "\"1\"^^<http://www.w3.org/2001/XMLSchema#int>" := by
  decide

/-- §5.2 / §6.1.8 Note: RDF 1.1 datatypes of the literal events. -/
theorem datatype_examples :
    (Term.plain "a" "").datatype? = some (xsdNS ++ "string") ∧
    (Term.plain "a" "en").datatype? = some (rdf "langString") ∧
    (Term.typed "a" (rdf "XMLLiteral")).datatype? = some (rdf "XMLLiteral") := by
  decide

/-- 7.2.14: the property element alternatives are decided by parseType and content; with no
parseType, empty content is emptyPropertyElt, one text event literalPropertyElt, one node
element (with white space around) resourcePropertyElt. -/
theorem propKind_examples :
    propKind none [] = some .emptyPropertyElt ∧
    propKind none [.text "x"] = some .literalPropertyElt ∧
    propKind none [.text " ", .elem none "a" none [] [] "" [], .text " "] =
      some .resourcePropertyElt ∧
    propKind none [.text "x", .elem none "a" none [] [] "" []] = none ∧
    propKind (some "Literal") [] = some .parseTypeLiteralPropertyElt ∧
    propKind (some "literal") [] = some .parseTypeOtherPropertyElt := by
  decide

/-! ## Section 4: MIME type, file extension, Macintosh file type -/

/-- §4 "The Internet media type / MIME type for RDF/XML is application/rdf+xml". -/
def mediaType : String := "application/rdf+xml"
/-- §4 "It is recommended that RDF/XML files have the extension ".rdf" (all lowercase)". -/
def fileExtension : String := ".rdf"
/-- §4 "a file type of "rdf " (all lowercase, with a space character as the fourth letter)". -/
def macFileType : String := "rdf "

/-! ## Section 8: graphs that cannot be serialised -/

/-- §8 recommended split of a property IRI into namespace name and local name: "split it after
the last XML non-NCName character, ensuring that the first character of the name is a Letter or
'_'. If the URI ends in a non-NCName character then throw a "this graph cannot be serialized in
RDF/XML" exception".  `none` = cannot be serialised.  ("Letter or '_'" is read as an NCName
start character.) -/
def qnameSplit (iri : String) : Option (String × String) :=
  let r := iri.toList.reverse
  let localRev := r.takeWhile isNCNameChar
  let nsPart := (r.drop localRev.length).reverse
  let local0 := localRev.reverse
  let skipped := local0.takeWhile fun c => !isNCNameStartChar c
  match local0.drop skipped.length with
  | [] => none
  | l => some (String.ofList (nsPart ++ skipped), String.ofList l)

/-- §8 "There are some RDF Graphs ... that cannot be serialized in RDF/XML. These are those that:
Use property names that cannot be turned into XML namespace-qualified names. Use inappropriate
reserved names as properties (For example, a property with the same URI as any of the
syntaxTerms production). Use the rdf:HTML datatype". -/
def serializable (g : List Triple) : Bool :=
  g.all fun t =>
    (qnameSplit t.p).isSome && !syntaxTerms.contains t.p &&
    (match t.o with | .typed _ d => d != rdf "HTML" | _ => true)

/-- `qnameSplit` is the instance of the parameterised split of `Completion.lean` that reads
"Letter or '_'" as an NCName start character. -/
theorem qnameSplit_eq_with (iri : String) :
    qnameSplit iri = qnameSplitWith isNCNameStartChar iri := rfl

/-- `serializable` is the corresponding instance of `serializableWith`. -/
theorem serializable_eq_with (g : List Triple) :
    serializable g = serializableWith isNCNameStartChar g := rfl

theorem serializable_examples :
    qnameSplit "http://example.org/stuff/1.0/editor" = some ("http://example.org/stuff/1.0/", "editor") ∧
    qnameSplit "http://example.org/a/" = none ∧
    qnameSplit "http://example.org/1abc" = some ("http://example.org/1", "abc") ∧
    serializable [T (I "http://e/x") (rdf "li") (L "v")] = false ∧
    serializable [T (I "http://e/x") "http://e/p" (TL "<b/>" (rdf "HTML"))] = false ∧
    serializable [T (I "http://e/x") "http://e/p" (L "v")] = true := by
  decide

/-! ## Observations reproduced on the model (see the coverage file) -/

/-- RDFXML-4 (7.2.21): an empty property element whose only attribute is `rdf:datatype`
is not a literal: read literally, the action gives a fresh blank node and drops the datatype. -/
theorem obs_empty_datatype : checkPos (rdfT "own/dt" [
    rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [rA "datatype" (xsdNS ++ "string")] []])]) [("b", G 0)] [
    T (I "http://example.org/x") (egNS ++ "p") (B "b")] = true := by decide +kernel

/-- RDFXML-5 (7.2.16 vs 2.14): the `rdf:datatype` value is not resolved against the base
(section 7 takes precedence over section 2, which says it is). -/
theorem obs_datatype_not_resolved : checkPos (baseT "own/dt2" "http://example.org/base/" [
    rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [rA "datatype" "#t"] [tx "v"]])]) [] [
    T (I "http://example.org/x") (egNS ++ "p") (TL "v" "#t")] = true := by decide +kernel

/-- RDFXML-6 (6.1.5): a comment inside literal text splits it into two text events, and then no
property element production matches. -/
theorem obs_comment_splits_text : checkNeg (rdfT "own/cm" [
    rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [] [tx "ab", .comment "c", tx "cd"]])]) = true := by decide +kernel

/-- RDFXML-7 (6.1.2): an element without namespace gives a relative IRI as predicate. -/
theorem obs_no_namespace_element : checkPos (rdfT "own/nons" [
    rE "Description" [rA "about" "http://example.org/x"] (ind [
      .element none "p" none [] [] "" [tx "v"]])]) [] [
    T (I "http://example.org/x") "p" (L "v")] = true := by decide +kernel

/-- RDFXML-15 (7.2.14): white-space-only content together with `rdf:resource` matches no
property element production. -/
theorem obs_ws_with_resource : checkNeg (rdfT "own/wsr" [
    rE "Description" [rA "about" "http://example.org/x"] (ind [
      egE "p" [rA "resource" "http://example.org/y"] [tx " "]])]) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.RdfXml
