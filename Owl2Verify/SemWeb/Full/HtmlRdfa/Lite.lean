/-
RDFa Lite 1.1 - Second Edition (W3C Recommendation 17 March 2015), https://www.w3.org/TR/rdfa-lite/,
and XHTML+RDFa 1.1 - Third Edition (W3C Recommendation 17 March 2015),
https://www.w3.org/TR/xhtml-rdfa/ : Lean translation (secondary documents of this module).

RDFa Lite: §2 (the five attributes, informative) and §3.1 (document conformance).
XHTML+RDFa: §2.1 (document conformance), §3 (processing rules; `xhtmlRules` in `Html.lean`),
§4 (the document type: module list, `@lang`), §5 (the Metainformation Attributes collection).
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Html

namespace Owl2Verify.SemWeb.Full.HtmlRdfa

/-! ## RDFa Lite 1.1 §3.1 Document Conformance -/

/-- The attributes RDFa Core defines (RDFa Core §5), including the optional `@href` and `@src`. -/
def rdfaCoreAttributes : List Str := fullAttributes ++ [hs% "href", hs% "src"]

mutual
/-- Attributes of a subtree, with the element they occur on. -/
def allAttrs : Node → List (Str × Str × Str)
  | .text _ => []
  | .element n as cs => as.map (fun kv => (n, kv.1, kv.2)) ++ allAttrsList cs
def allAttrsList : List Node → List (Str × Str × Str)
  | [] => []
  | c :: cs => allAttrs c ++ allAttrsList cs
end

/-- What RDFa Lite §3.1 delegates to the host language. -/
structure LiteHost where
  /-- "It MUST only require the facilities described as mandatory in its Host Language." -/
  onlyMandatoryFacilities : Node → Bool
  /-- "when the Host Language authorizes the usage of those attributes" (`@href`, `@src`, and
  `@rel`/`@rev` as host attributes), per element. -/
  authorizes : Str → Str → Bool
  /-- Is the host XML-based? -/
  xmlBased : Bool
  /-- "All RDFa attributes SHOULD be used in a way that is conformant with [rdfa-core]". -/
  coreConformantUse : Node → Bool := fun _ => true
  /-- "the usage of rel and rev SHOULD be restricted to non-RDFa usage patterns, as defined by the
  Host Language": whether a `@rel`/`@rev` value is an RDFa usage pattern.  The default reads a
  value with a CURIE or IRI token (a colon) as RDFa usage (Observation 21). -/
  rdfaUsagePattern : Str → Bool := fun v => (tokens v).any (fun t => (splitColon t).isSome)

/-- "It MUST NOT use any additional RDFa attributes other than vocab, typeof, property, resource,
and prefix; it may also use href and src, when the Host Language authorizes the usage of those
attributes." `@rel`/`@rev` are RDFa attributes; they may appear only as host attributes ("even
if authorized by the Host Language, the usage of rel and rev SHOULD be restricted to non-RDFa
usage patterns"). -/
def liteAttributeOk (h : LiteHost) (elem attr : Str) : Bool :=
  if liteAttributes.contains attr then true
  else if attr == hs% "href" || attr == hs% "src" || attr == hs% "rel" || attr == hs% "rev" then h.authorizes elem attr
  else !rdfaCoreAttributes.contains attr

/-- A `@rel`/`@rev` value used in an RDFa pattern: some token is a CURIE or an IRI (contains a
colon). Host link types (`next`, `stylesheet`) are the non-RDFa usage. (The host language's
definition of "non-RDFa usage patterns" is delegated; this is the approximation.) -/
def relRevRdfaUsage (v : Str) : Bool := (tokens v).any (fun t => (splitColon t).isSome)

/-- Prefixes used in CURIEs of the RDFa Lite attributes of a subtree. -/
def curiePrefixesUsed (n : Node) : List Str :=
  (allAttrs n).flatMap (fun (_, k, v) =>
    if k == hs% "typeof" || k == hs% "property" || k == hs% "resource" then
      (tokens v).filterMap (fun t => match splitColon t with
        | some (p, r) => if p.isEmpty || (hs% "//").isPrefixOf r then none else some (lower p)
        | none => none)
    else [])

/-- "In XML-based languages, a document MAY still be labeled as a conforming RDFa Lite 1.1
document as long as the usage of the xmlns attribute is not used to declare CURIE prefixes": no
`xmlns:p` declares a prefix that a CURIE uses. -/
def xmlnsNotForCuries (n : Node) : Bool :=
  let used := curiePrefixesUsed n
  (allAttrs n).all (fun (_, k, _) => !(isXmlnsAttr k && used.contains (lower (k.drop 6))))

/-- RDFa Lite 1.1 §3.1, the MUST conditions. -/
def liteConforming (h : LiteHost) (root : Node) : Bool :=
  h.onlyMandatoryFacilities root &&
  (allAttrs root).all (fun (e, k, _) => liteAttributeOk h e k) &&
  (!h.xmlBased || xmlnsNotForCuries root)

/-- §3.1, the SHOULD conditions, as warnings. -/
def liteWarnings (h : LiteHost) (root : Node) : List Str :=
  ((allAttrs root).filterMap (fun (_, k, v) =>
    if (k == hs% "rel" || k == hs% "rev") && h.rdfaUsagePattern v then some (hs% "RDFa usage of @" ++ k) else none)) ++
  (if h.coreConformantUse root then [] else [hs% "RDFa attributes not used as RDFa Core prescribes"])

/-- A conforming RDFa 1.1 document (the label of §3.1's last paragraph): it uses RDFa Core's
attributes, with `@href`/`@src`/`@rel`/`@rev` where the host authorizes them (the full document
conformance of RDFa Core is not modelled). -/
def rdfa11Conforming (h : LiteHost) (root : Node) : Bool :=
  h.onlyMandatoryFacilities root &&
  (allAttrs root).all (fun (e, k, _) =>
    fullAttributes.contains k || ((k == hs% "href" || k == hs% "src" || k == hs% "rel" || k == hs% "rev") && h.authorizes e k) ||
    !rdfaCoreAttributes.contains k)

/-- "If additional non-RDFa Lite attributes are used from the RDFa Core 1.1 specification, the
document MUST be referred to as a conforming RDFa 1.1 document." -/
inductive Label where
  | rdfaLite11
  | rdfa11
  | none
  deriving DecidableEq, Repr

def label (h : LiteHost) (root : Node) : Label :=
  if liteConforming h root then .rdfaLite11 else if rdfa11Conforming h root then .rdfa11 else .none

theorem liteAttributeOk_core (h : LiteHost) (e k : Str) (hk : liteAttributeOk h e k = true) :
    (fullAttributes.contains k || ((k == hs% "href" || k == hs% "src" || k == hs% "rel" || k == hs% "rev") && h.authorizes e k) ||
      !rdfaCoreAttributes.contains k) = true := by
  unfold liteAttributeOk at hk
  cases h1 : liteAttributes.contains k with
  | true =>
    have : fullAttributes.contains k = true := by
      simp only [fullAttributes, List.contains_append, h1, Bool.true_or]
    simp only [this, Bool.true_or]
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hk
    cases h2 : (k == hs% "href" || k == hs% "src" || k == hs% "rel" || k == hs% "rev") with
    | true =>
      simp only [h2, ↓reduceIte] at hk
      simp only [hk, Bool.and_self, Bool.or_true, Bool.true_or]
    | false =>
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hk
      simp only [hk, Bool.or_true]

/-- RDFa Lite §3.1: "All conforming RDFa Lite 1.1 documents MAY be referred to as conforming RDFa
1.1 documents." -/
theorem lite_is_rdfa11 (h : LiteHost) (root : Node) (hl : liteConforming h root = true) :
    rdfa11Conforming h root = true := by
  unfold liteConforming at hl
  unfold rdfa11Conforming
  simp only [Bool.and_eq_true] at hl
  obtain ⟨⟨hm, ha⟩, _⟩ := hl
  simp only [hm, Bool.true_and]
  rw [List.all_eq_true] at ha ⊢
  intro x hx
  exact liteAttributeOk_core h x.1 x.2.1 (ha x hx)

/-! ## XHTML+RDFa 1.1 - Third Edition -/

def xhtmlNamespace : IRI := hs% "http://www.w3.org/1999/xhtml"

/-- The local part of a qualified name. -/
def localPart (n : Str) : Str := match splitColon n with | some (_, l) => l | none => n

/-- XHTML+RDFa §2.1 items 2 and 3: "The local part of the root element of the document MUST be
html"; "The start tag of the root element of the document MUST explicitly contain a default
namespace declaration for the XHTML namespace". (Item 4: "There MAY Be a @version attribute on
the html element with the value "XHTML+RDFa 1.1"" restricts nothing.) -/
def xhtmlRootConforms : Node → Bool
  | .element n as _ => localPart n == hs% "html" && as.get? (hs% "xmlns") == some xhtmlNamespace
  | .text _ => false

/-- XHTML+RDFa §2.1 item 1: "The document MUST conform to the constraints expressed in the
schemas in Appendix A - XHTML+RDFa XML Schema and Appendix B - XHTML+RDFa Document Type
Definition." Validation against the schemas is a parameter (Appendices A and B are not
transcribed: they are XHTML Modularization drivers). -/
structure XhtmlSchemas where
  validates : Node → Bool

/-- XHTML+RDFa §2.1: "A strictly conforming XHTML+RDFa document". -/
def xhtmlStrictlyConforming (s : XhtmlSchemas) (root : Node) : Bool :=
  s.validates root && xhtmlRootConforms root

/-- XHTML+RDFa §3: "If the value matches that of a defined version of XHTML+RDFa, then the
processing rules for that version MUST be used. If the value does not match a defined version,
or there is no @version attribute, then the processing rules for the most recent version of
XHTML+RDFa must be used." -/
def xhtmlVersionRuleSet (v : Option Str) : RuleSet :=
  match v with
  | some s => if s == hs% "XHTML+RDFa 1.0" then .xhtml1Rdfa10 else .xhtml1Rdfa11
  | none => .xhtml1Rdfa11

/-- XHTML+RDFa §4: the modules of the document type and their elements ("listed here for
information purposes"). Modules that add only attributes are listed with no elements. -/
def xhtmlRdfaModules : List (Str × List Str) := [
  (hs% "Structure", [hs% "body", hs% "head", hs% "html", hs% "title"]),
  (hs% "Text", [hs% "abbr", hs% "acronym", hs% "address", hs% "blockquote", hs% "br", hs% "cite", hs% "code",
    hs% "dfn", hs% "div", hs% "em", hs% "h1", hs% "h2", hs% "h3", hs% "h4", hs% "h5", hs% "h6", hs% "kbd",
    hs% "p", hs% "pre", hs% "q", hs% "samp", hs% "span", hs% "strong", hs% "var"]),
  (hs% "Hypertext", [hs% "a"]),
  (hs% "List", [hs% "dl", hs% "dt", hs% "dd", hs% "ol", hs% "ul", hs% "li"]),
  (hs% "Object", [hs% "object", hs% "param"]),
  (hs% "Presentation", [hs% "b", hs% "big", hs% "hr", hs% "i", hs% "small", hs% "sub", hs% "sup", hs% "tt"]),
  (hs% "Edit", [hs% "del", hs% "ins"]),
  (hs% "Bidirectional Text", [hs% "bdo"]),
  (hs% "Forms", [hs% "button", hs% "fieldset", hs% "form", hs% "input", hs% "label", hs% "legend",
    hs% "select", hs% "optgroup", hs% "option", hs% "textarea"]),
  (hs% "Table", [hs% "caption", hs% "col", hs% "colgroup", hs% "table", hs% "tbody", hs% "td", hs% "tfoot",
    hs% "th", hs% "thead", hs% "tr"]),
  (hs% "Image", [hs% "img"]),
  (hs% "Client-side Image Map", [hs% "area", hs% "map"]),
  (hs% "Server-side Image Map", []),
  (hs% "Intrinsic Events", []),
  (hs% "Metainformation", [hs% "meta"]),
  (hs% "Scripting", [hs% "noscript", hs% "script"]),
  (hs% "Stylesheet", [hs% "style"]),
  (hs% "Style Attribute", []),
  (hs% "Target", []),
  (hs% "Link", [hs% "link"]),
  (hs% "Base", [hs% "base"]),
  (hs% "Metainformation Attributes", []),
  (hs% "Ruby Annotation", [hs% "ruby", hs% "rbc", hs% "rtc", hs% "rb", hs% "rt", hs% "rp"])]

def xhtmlRdfaElements : List Str := xhtmlRdfaModules.flatMap (·.2)

/-- XHTML+RDFa §5.1 "Metainformation Attribute Collection": attribute and datatype. -/
def metainformationAttributes : List (Str × Str) := [
  (hs% "about", hs% "SafeCURIEorCURIEorIRI"),
  (hs% "content", hs% "CDATA"),
  (hs% "datatype", hs% "TERMorCURIEorAbsIRI"),
  (hs% "inlist", hs% "CDATA"),
  (hs% "prefix", hs% "NCName ': ' IRI"),
  (hs% "property", hs% "TERMorCURIEorAbsIRIs"),
  (hs% "rel", hs% "TERMorCURIEorAbsIRIs"),
  (hs% "resource", hs% "SafeCURIEorCURIEorIRI"),
  (hs% "rev", hs% "TERMorCURIEorAbsIRIs"),
  (hs% "typeof", hs% "TERMorCURIEorAbsIRIs"),
  (hs% "vocab", hs% "IRI")]

/-- XHTML+RDFa Appendix A.1 (normative), the attribute declarations of the XML Schema module
`xhtml-metaAttributes-2.xsd`, as printed: attribute name and type. -/
def metaAttributesSchema : List (Str × Str) := [
  (hs% "about", hs% "xh11d:SafeCURIEorCURIEorIRI"),
  (hs% "content", hs% "xh11d:CDATA"),
  (hs% "datatype", hs% "xh11d:TERMorCURIEoAbsIRI"),
  (hs% "inlist", hs% "xh11d:CDATA"),
  (hs% "typeof", hs% "xh11d:TERMorCURIEoAbsIRIs"),
  (hs% "prefix", hs% "xh11d:PREFIX"),
  (hs% "property", hs% "xh11d:TERMorCURIEoAbsIRIs"),
  (hs% "rel", hs% "xh11d:TERMorCURIEoAbsIRIs"),
  (hs% "resource", hs% "xh11d:SafeCURIEorCURIEorIRI"),
  (hs% "rev", hs% "xh11d:TERMorCURIEoAbsIRIs"),
  (hs% "vocab", hs% "xs:anyURI")]

/-- The attribute group `xhtml.metaAttributes.attrib` of A.1: the same eleven attributes, untyped. -/
def metaAttributesGroup : List Str :=
  [hs% "about", hs% "content", hs% "datatype", hs% "inlist", hs% "typeof", hs% "prefix",
   hs% "property", hs% "rel", hs% "resource", hs% "rev", hs% "vocab"]

/-- The schema declares exactly the attributes of the §5.1 collection, and the group lists them. -/
theorem metaAttributesSchema_names :
    (metaAttributesSchema.map (·.1)).Perm (metainformationAttributes.map (·.1)) ∧
    metaAttributesGroup = metaAttributesSchema.map (·.1) := by
  decide +kernel

/-- XHTML+RDFa §4: "@about, @content, @datatype, @inlist, @typeof, @prefix, @property, @rel,
@resource, @rev, @vocab are available on all elements"; "@href is available on all elements";
`lang` is added to the I18N collection (with `xml:lang`). Other attributes follow XHTML
Modularization (parameter). -/
def xhtmlAttributeAllowed (modularization : Str → Str → Bool) (elem attr : Str) : Bool :=
  metainformationAttributes.any (fun p => p.1 == attr) || attr == hs% "href" ||
  attr == hs% "lang" || attr == hs% "xml:lang" || modularization elem attr

mutual
/-- XHTML+RDFa §4: "When both lang and xml:lang are specified on the same element, they MUST have
the same value"; every element is one of the document type. -/
def xhtmlTreeOk (modularization : Str → Str → Bool) : Node → Bool
  | .text _ => true
  | .element n as cs =>
    xhtmlRdfaElements.contains (localPart n) && langConsistent as &&
      as.all (fun kv => isNsDeclName kv.1 || xhtmlAttributeAllowed modularization (localPart n) kv.1) &&
      xhtmlTreeOkList modularization cs
def xhtmlTreeOkList (modularization : Str → Str → Bool) : List Node → Bool
  | [] => true
  | c :: cs => xhtmlTreeOk modularization c && xhtmlTreeOkList modularization cs
end

end Owl2Verify.SemWeb.Full.HtmlRdfa
