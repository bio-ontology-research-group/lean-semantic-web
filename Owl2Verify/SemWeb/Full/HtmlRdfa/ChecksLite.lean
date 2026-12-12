/-
RDFa Lite 1.1 and XHTML+RDFa 1.1: the documents' examples and conformance rules, checked by kernel
evaluation.
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Lite
import Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml

namespace Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksLite

open Owl2Verify.SemWeb.Full.HtmlRdfa Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml

/-! ## RDFa Lite 1.1 -/

def runAt (addr : IRI) (root : Node) : Graph :=
  match processHtml P { root, address := addr } with
  | some r => r.graph
  | none => []

def liteP (attrs : Attrs) (cs : List Node) : Node := el (hs% "html") [] [el (hs% "body") [] [el (hs% "p") attrs cs]]

/-- Example 4. -/
def lite4 : Node :=
  liteP [hat% "vocab" "http://schema.org/", hat% "resource" "#manu", hat% "typeof" "Person"] [
    htx% "My name is ", el (hs% "span") [hat% "property" "name"] [htx% "Manu Sporny"],
    htx% " and you can give me a ring via ", el (hs% "span") [hat% "property" "telephone"] [htx% "1-800-555-0199"],
    el (hs% "img") [hat% "property" "image", hat% "src" "http://manu.sporny.org/images/manu.png"] []]

/-- Example 5 (Example 4 plus a prefix). -/
def lite5 : Node :=
  liteP [hat% "vocab" "http://schema.org/", hat% "prefix" "ov: http://open.vocab.org/terms/", hat% "resource" "#manu", hat% "typeof" "Person"] [
    htx% "My name is ", el (hs% "span") [hat% "property" "name"] [htx% "Manu Sporny"],
    el (hs% "img") [hat% "property" "image", hat% "src" "http://manu.sporny.org/images/manu.png"] [],
    htx% " My favorite animal is the ", el (hs% "span") [hat% "property" "ov:preferredAnimal"] [htx% "Liger"]]

def manu : Resource := .iri (hs% "http://example.org/people#manu")

/-- §2.2: "If we assume that the markup above can be found at http://example.org/people, then the
identifier for the thing is the address, plus the value in the resource attribute. Therefore,
the identifier for the thing on the page would be: http://example.org/people#manu." §2.3: the
`ov` prefix gives the term `preferredAnimal` of the Open Vocabulary. -/
def chk_lite_examples : Bool :=
  (runAt (hs% "http://example.org/people") lite4).contains ⟨manu, rdfType, .res (.iri (schema "Person"))⟩ &&
  (runAt (hs% "http://example.org/people") lite4).contains ⟨manu, schema "name", lit (hs% "Manu Sporny")⟩ &&
  (runAt (hs% "http://example.org/people") lite4).contains
    ⟨manu, schema "image", hiri% "http://manu.sporny.org/images/manu.png"⟩ &&
  (runAt (hs% "http://example.org/people") lite5).contains
    ⟨manu, hs% "http://open.vocab.org/terms/preferredAnimal", lit (hs% "Liger")⟩ &&
  -- §2.3: "RDFa 1.1 Lite also pre-defines a number of useful and popular prefixes, such as dc,
  -- foaf, and schema"
  (lookupM rdfa11Prefixes (hs% "dc")).isSome && (lookupM rdfa11Prefixes (hs% "foaf")).isSome &&
  (lookupM rdfa11Prefixes (hs% "schema")).isSome
theorem chk_lite_examples_holds : chk_lite_examples = true := by decide +kernel

def htmlHost : LiteHost :=
  { onlyMandatoryFacilities := fun _ => true,
    authorizes := fun e a => (a == hs% "href" && (e == hs% "a" || e == hs% "link")) || (a == hs% "src" && e == hs% "img") ||
      ((a == hs% "rel" || a == hs% "rev") && (e == hs% "a" || e == hs% "link")),
    xmlBased := false }

def xmlHost : LiteHost := { htmlHost with xmlBased := true }

/-- §3.1. -/
def chk_lite_conformance : Bool :=
  label htmlHost lite4 == .rdfaLite11 &&
  label htmlHost lite5 == .rdfaLite11 &&
  -- @about is an RDFa Core attribute outside RDFa Lite: "MUST be referred to as a conforming RDFa
  -- 1.1 document"
  label htmlHost (liteP [hat% "about" "#x", hat% "property" "name"] []) == .rdfa11 &&
  -- @src only where the host authorizes it (not on `p`): neither label applies
  label htmlHost (liteP [hat% "src" "x.png"] []) == .none &&
  -- @rel with a CURIE is allowed but warned about; a link type is not
  liteWarnings htmlHost (el (hs% "a") [hat% "rel" "dc:license", hat% "href" "x"] []) != [] &&
  liteWarnings htmlHost (el (hs% "a") [hat% "rel" "next", hat% "href" "x"] []) == [] &&
  -- XML host: xmlns: must not declare a prefix that a CURIE uses
  label xmlHost (liteP [hat% "xmlns:ov" "http://open.vocab.org/terms/", hat% "property" "ov:x"] []) != .rdfaLite11 &&
  label htmlHost (liteP [hat% "xmlns:ov" "http://open.vocab.org/terms/", hat% "property" "ov:x"] []) == .rdfaLite11 &&
  label xmlHost (liteP [hat% "prefix" "ov: http://open.vocab.org/terms/", hat% "property" "ov:x"] []) == .rdfaLite11
theorem chk_lite_conformance_holds : chk_lite_conformance = true := by decide +kernel


/-! ## XHTML+RDFa 1.1 -/

/-- XHTML+RDFa Example 1 (the root element). -/
def xex1 : Node :=
  el (hs% "html") [hat% "xmlns" "http://www.w3.org/1999/xhtml", hat% "version" "XHTML+RDFa 1.1",
      hat% "xmlns:xsi" "http://www.w3.org/2001/XMLSchema-instance",
      hat% "xsi:schemaLocation" "http://www.w3.org/1999/xhtml http://www.w3.org/MarkUp/SCHEMA/xhtml-rdfa-2.xsd",
      hat% "lang" "en", hat% "xml:lang" "en"] [
    el (hs% "head") [] [el (hs% "title") [] [htx% "Virtual Library"]],
    el (hs% "body") [] [el (hs% "p") [] [htx% "Moved to ", el (hs% "a") [hat% "href" "http://example.org/"] [htx% "example.org"], htx% "."]]]

def runX (root : Node) : Option Result :=
  processHtml P { root, mediaType := mediaXhtml, doctype := some doctypeRdfa11, address := docIRI }

def xgraph (root : Node) : Graph := match runX root with | some r => r.graph | none => []

def chk_xhtml : Bool :=
  xhtmlRootConforms xex1 &&
  xhtmlTreeOk (fun _ a => a == hs% "xmlns:xsi" || a == hs% "xsi:schemaLocation" || a == hs% "version") xex1 &&
  !xhtmlRootConforms (el (hs% "html") [] []) &&
  -- the DOCTYPE of Appendix C selects the XHTML+RDFa 1.1 rules
  (runX xex1).map (·.ruleSet) == some .xhtml1Rdfa11 &&
  -- §3: the xhtml-rdfa-1.1 initial context makes the link types terms
  xgraph (el (hs% "html") [] [el (hs% "body") [] [el (hs% "a") [hat% "rel" "next", hat% "href" "http://e/n"] []]]) ==
    [⟨.iri docIRI, hs% "http://www.w3.org/1999/xhtml/vocab#next", hiri% "http://e/n"⟩] &&
  -- head/body rule
  xgraph (el (hs% "html") [] [el (hs% "body") [hat% "typeof" "http://e/T"] []]) ==
    [⟨.iri docIRI, rdfType, hiri% "http://e/T"⟩] &&
  -- no @datetime typing and no property copying in XHTML+RDFa 1.1
  xgraph (el (hs% "html") [] [el (hs% "body") [] [el (hs% "span") [hat% "property" "http://e/p", hat% "datetime" "2012"] [htx% "x"]]]) ==
    [⟨.iri docIRI, hs% "http://e/p", lit (hs% "x")⟩] &&
  -- §3 @version
  xhtmlVersionRuleSet (some (hs% "XHTML+RDFa 1.0")) == .xhtml1Rdfa10 &&
  xhtmlVersionRuleSet (some (hs% "XHTML+RDFa 9")) == .xhtml1Rdfa11 &&
  -- §5.1 lists exactly the attributes HTML+RDFa §4 allows for full RDFa
  metainformationAttributes.length == fullAttributes.length &&
  fullAttributes.all (fun a => metainformationAttributes.any (fun p => p.1 == a)) &&
  -- §4 `lang` and `xml:lang` must agree
  !xhtmlTreeOk (fun _ _ => false) (el (hs% "p") [hat% "lang" "en", hat% "xml:lang" "de"] [])
theorem chk_xhtml_holds : chk_xhtml = true := by decide +kernel

/-! ## HTML+RDFa §3.1 item 3 (`@xml:base` in XHTML5) and item 6 (processor graph triples) -/

def xmlBaseDoc : Node :=
  el (hs% "html") [hat% "xml:base" "http://other.example/"] [el (hs% "body") [] [
    el (hs% "span") [hat% "property" "http://e/p"] [htx% "x"]]]

/-- "For XHTML5+RDFa 1.1 documents, base can also be set using the @xml:base attribute"; in
non-XML mode it cannot. -/
def chk_xml_base : Bool :=
  (match processHtml P { root := xmlBaseDoc, mediaType := mediaXhtml, address := docIRI } with
   | some r => r.ruleSet == .xhtml5Rdfa11 && r.graph == [⟨.iri (hs% "http://other.example/"), hs% "http://e/p", lit (hs% "x")⟩]
   | none => false) &&
  (match processHtml P { root := xmlBaseDoc, address := docIRI } with
   | some r => r.graph == [⟨.iri docIRI, hs% "http://e/p", lit (hs% "x")⟩]
   | none => false)
theorem chk_xml_base_holds : chk_xml_base = true := by decide +kernel

/-- Item 6: "the processor MUST generate an appropriate rdfa:PrefixRedefinition warning and place
the associated triples into the processor graph". -/
def chk_processor_graph : Bool :=
  (msgTriples (warnings (el (hs% "html") [hat% "prefix" "dc: http://example.org/dc#"] []))).any
    (fun t => t.p == rdfType && t.o == .res (.iri (hs% "http://www.w3.org/ns/rdfa#PrefixRedefinition")))
theorem chk_processor_graph_holds : chk_processor_graph = true := by decide +kernel

end Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksLite
