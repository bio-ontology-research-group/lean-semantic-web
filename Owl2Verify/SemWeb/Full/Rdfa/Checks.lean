/-
Further checks for the completion pass: the XSD lexical recognisers, the HTML+RDFa host rules
(rule set selection, @datetime, PrefixRedefinition, the @rel/@rev filter with @property,
namespace-preserving XML literals), the stronger entailment regime, XML well-formedness and the
appendix A schema patterns. Every statement is a Boolean computed by kernel evaluation.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Suite
import Owl2Verify.SemWeb.Full.Rdfa.Schema

namespace Owl2Verify.SemWeb.Full.Rdfa.Checks
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.Suite

set_option maxRecDepth 200000

def B0 : Str := cs% "http://example.org/doc.html"

def runH (src : Str) (o : Options := Options.official) : Result :=
  match parseHtml src with
  | some r => processHtml HH B0 r o
  | none => ⟨[], [], 0⟩

/-! ## XSD lexical forms (XML Schema 1.1 Part 2) -/

def chk_xsd : Bool :=
  isDate (cs% "2012-03-18") && isDate (cs% "2012-02-29") && !isDate (cs% "2011-02-29") &&
  !isDate (cs% "2012-02-30") && isDate (cs% "2012-03-18Z") && isDate (cs% "2012-03-18+03:00") &&
  !isDate (cs% "2012-3-18") && isDate (cs% "-0001-12-31") &&
  isTime (cs% "00:00:00") && isTime (cs% "24:00:00") && !isTime (cs% "24:00:01") &&
  isTime (cs% "13:20:00.5Z") && !isTime (cs% "25:00:00") && !isTime (cs% "12:60:00") &&
  isDateTime (cs% "2012-03-18T00:00:00Z") && !isDateTime (cs% "2012-03-18 00:00:00") &&
  isDuration (cs% "P1Y2M3DT4H5M6S") && isDuration (cs% "PT0S") && isDuration (cs% "-P1D") &&
  !isDuration (cs% "P") && !isDuration (cs% "PT") && !isDuration (cs% "P1YT") &&
  isGYear (cs% "2012") && !isGYear (cs% "12") && isGYearMonth (cs% "2012-03") && !isGYearMonth (cs% "2012-13") &&
  datetimeDatatype (cs% "2012-03-18") == some (xsdName (cs% "date")) &&
  datetimeDatatype (cs% "00:00:00") == some (xsdName (cs% "time")) &&
  datetimeDatatype (cs% "P1D") == some (xsdName (cs% "duration")) &&
  datetimeDatatype (cs% "2012") == some (xsdName (cs% "gYear")) &&
  datetimeDatatype (cs% "2012-03") == some (xsdName (cs% "gYearMonth")) &&
  datetimeDatatype (cs% "tomorrow") == none
theorem chk_xsd_holds : chk_xsd = true := by decide +kernel

/-! ## HTML+RDFa §3.1: choice of the processing rules -/

def chk_ruleset : Bool :=
  selectRuleSet (cs% "text/html") none none == .html5Rdfa11 &&
  selectRuleSet (cs% "application/xhtml+xml") none none == .xhtml5Rdfa11 &&
  selectRuleSet (cs% "application/xhtml+xml") (some doctypeRdfa10) none == .xhtml1Rdfa10 &&
  selectRuleSet (cs% "application/xhtml+xml") (some doctypeRdfa11) none == .xhtml1Rdfa11 &&
  selectRuleSet (cs% "application/xhtml+xml") (some (cs% "html")) none == .xhtml5Rdfa11 &&
  selectRuleSet (cs% "application/xhtml+xml") none (some (cs% "XHTML+RDFa 1.0")) == .xhtml1Rdfa10 &&
  selectRuleSet (cs% "application/xml") none none == .xmlRdfa
theorem chk_ruleset_holds : chk_ruleset = true := by decide +kernel

/-! ## Host rules -/

/-- §3.1: a prefix redefined from the initial context or an ancestor yields a
`rdfa:PrefixRedefinition` warning in the processor graph. -/
def srcRedef : Str := cs% r#"<html prefix="foaf: http://xmlns.com/foaf/0.1/"><body><p prefix="foaf: http://example.org/other#" property="foaf:name">x</p></body></html>"#
def chk_prefix_redefinition : Bool :=
  (runH srcRedef).messages.any (fun m => match m.cls with | .PrefixRedefinition => true | _ => false) &&
  !(runH (cs% r#"<html prefix="ex: http://example.org/"><body><p property="ex:p">x</p></body></html>"#)).messages.any
    (fun m => match m.cls with | .PrefixRedefinition => true | _ => false)
theorem chk_prefix_redefinition_holds : chk_prefix_redefinition = true := by decide +kernel

/-- §3.1: a `rel` with no CURIE and no absolute IRI is ignored when `property` is present, so
the `href` becomes the object of the property. -/
def srcRelFilter : Str := cs% r#"<html><body><a rel="nofollow" property="http://example.org/p" href="http://example.org/o">text</a></body></html>"#
def chk_rel_filter : Bool :=
  ask (runH srcRelFilter).output [(.any, u% "http://example.org/p", u% "http://example.org/o")]
theorem chk_rel_filter_holds : chk_rel_filter = true := by decide +kernel

/-- §3.1: "the non-CURIE and non-URI @rel and @rev values are ignored". A term of the initial
context (`license`) is neither a CURIE nor an IRI, so it is dropped as well when `@property` is
present; only the CURIE `ex:q` stays (review XMAP-13; the input is the reviewer's). Without
`@property` the term `license` is used as usual (control). -/
def srcRelFilterTerms : Str := cs% r##"<html prefix="ex: http://example.org/"><body><a about="#s" rel="license ex:q stylesheet" property="ex:p" href="http://example.org/h">t</a></body></html>"##
def srcRelNoProperty : Str := cs% r##"<html prefix="ex: http://example.org/"><body><a about="#s" rel="license ex:q" href="http://example.org/h">t</a></body></html>"##
def chk_rel_filter_terms : Bool :=
  ask (runH srcRelFilterTerms).output
    [(u% "http://example.org/doc.html#s", u% "http://example.org/q", u% "http://example.org/h"),
     (u% "http://example.org/doc.html#s", u% "http://example.org/p", l% "t")]
    [(.any, xhv% "license", .any), (.any, xhv% "stylesheet", .any)] &&
  ask (runH srcRelNoProperty).output
    [(u% "http://example.org/doc.html#s", xhv% "license", u% "http://example.org/h"),
     (u% "http://example.org/doc.html#s", u% "http://example.org/q", u% "http://example.org/h")]
theorem chk_rel_filter_terms_holds : chk_rel_filter_terms = true := by decide +kernel

/-- §3.1 head/body rule with a hanging `@rel` on `html` (review XMAP-8; the input is the
reviewer's). The text does not say whether the head/body branch replaces the RDFa Core step 5
branch that sets the skip flag, or only fixes the new subject (Observation 25). The model takes
the first reading ("first check"): `head` and `body` are not skipped, so they complete the
incomplete triple with the blank node of step 10, and the `div` with `@about="#x"` does not
receive it. Under the other reading (pyRdfa3) the result would be `<doc> ex:p <doc#x>`. -/
def srcHeadBodyHanging : Str := cs% r##"<html rel="http://example.org/p"><head></head><body><div about="#x"></div></body></html>"##
def chk_headbody_hanging_rel : Bool :=
  ask (runH srcHeadBodyHanging).output
    [(u% "http://example.org/doc.html", u% "http://example.org/p", v% "b")]
    [(.any, u% "http://example.org/p", u% "http://example.org/doc.html#x")]
theorem chk_headbody_hanging_rel_holds : chk_headbody_hanging_rel = true := by decide +kernel

/-- §3.1: `base`; `lang` on the `html` element is the language of literals. -/
def srcBaseLang : Str := cs% r#"<html lang="fr"><head><base href="http://base.example/dir/"/></head><body><p about="x" property="http://example.org/p">chat</p></body></html>"#
def chk_base_lang : Bool :=
  ask (runH srcBaseLang).output [(u% "http://base.example/dir/x", u% "http://example.org/p", pLitL (cs% "chat") (cs% "fr"))]
theorem chk_base_lang_holds : chk_base_lang = true := by decide +kernel

/-! ## §3.4 XML literals keep the in-scope namespaces -/

def srcXmlLit : Str := cs% r#"<html xmlns:ex="http://example.org/ns#"><body><p property="http://example.org/p" datatype="rdf:XMLLiteral"><ex:b>t</ex:b></p></body></html>"#
def chk_xml_literal_ns : Bool :=
  ask (runH srcXmlLit).output
    [(.any, u% "http://example.org/p", pTyped (cs% "<ex:b xmlns:ex=\"http://example.org/ns#\">t</ex:b>") (rdfNS ++ cs% "XMLLiteral"))]
theorem chk_xml_literal_ns_holds : chk_xml_literal_ns = true := by decide +kernel

/-! ## Property copying (§3.5) -/

def srcCopy : Str := cs% r#"<html><body>
<div resource="http://example.org/pat" typeof="rdfa:Pattern"><span property="http://example.org/p">v</span></div>
<div about="http://example.org/a" property="rdfa:copy" resource="http://example.org/pat"></div>
</body></html>"#
def chk_copy : Bool :=
  ask (runH srcCopy).output [(u% "http://example.org/a", u% "http://example.org/p", l% "v")]
theorem chk_copy_holds : chk_copy = true := by decide +kernel

/-! ## §10.1.1 stronger regime, scm rules -/

def sg : Graph :=
  [ ⟨.iri (cs% "A"), .iri rdfsSubClassOf, .res (.iri (cs% "B"))⟩, ⟨.iri (cs% "B"), .iri rdfsSubClassOf, .res (.iri (cs% "C"))⟩,
    ⟨.iri (cs% "P"), .iri owlEquivalentProperty, .res (.iri (cs% "Q"))⟩ ]
def chk_scm : Bool :=
  let g := closure strongerRules 10 sg
  g.contains ⟨.iri (cs% "A"), .iri rdfsSubClassOf, .res (.iri (cs% "C"))⟩ &&
  g.contains ⟨.iri (cs% "P"), .iri rdfsSubPropertyOf, .res (.iri (cs% "Q"))⟩ &&
  g.contains ⟨.iri (cs% "Q"), .iri rdfsSubPropertyOf, .res (.iri (cs% "P"))⟩ &&
  !(closure allRules 10 sg).contains ⟨.iri (cs% "A"), .iri rdfsSubClassOf, .res (.iri (cs% "C"))⟩
theorem chk_scm_holds : chk_scm = true := by decide +kernel

/-! ## XML well-formedness (§4.3) -/

def chk_xml_wf : Bool :=
  (xmlWfNode Examples.X (.element (cs% "a") [(cs% "x", cs% "1")] [.text (cs% "t")])).isEmpty &&
  !(xmlWfNode Examples.X (.element (cs% "a") [(cs% "x", cs% "1"), (cs% "x", cs% "2")] [])).isEmpty &&
  !(xmlWfNode Examples.X (.element (cs% "1a") [] [])).isEmpty &&
  !(xmlWfNode Examples.X (.element (cs% "a") [(cs% "x", cs% "<")] [])).isEmpty &&
  !(xmlWfNode Examples.X (.text [Char.ofNat 0])).isEmpty
theorem chk_xml_wf_holds : chk_xml_wf = true := by decide +kernel

/-! ## Appendix A.1 / A.2 -/

theorem chk_schema_holds : chk_schema_a1 Examples.X = true := by decide +kernel
theorem chk_agree_curie : agreeCURIE Examples.X = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Checks
