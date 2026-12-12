import Owl2Verify.SemWeb.Full.Grddl.Basic
/-!
  Owl2Verify.SemWeb.Full.Grddl.Discovery

  The rules of GRDDL that find transformations inside a document, as total executable
  functions over the XPath model of `Grddl.Basic`:

  * Section 2, `#rule_GRDDL_transformation`: the `grddl:transformation` attribute on the root
    element of any XML document.
  * Section 4, `#rule_metadata_profile_name`: metadata profile names of an XHTML document.
  * Section 4, `#rule_tlrel`: `a` and `link` elements with `rel` containing `transformation`
    in a document carrying the GRDDL profile.
  * Section 3, the "other means" of recognising an RDF/XML document used by `#rule_rdfxbase`.
  * Representations of an information resource (media type plus XPath root node).
-/

namespace Owl2Verify.SemWeb.Full.Grddl

/-! ## Section 2: `#rule_GRDDL_transformation` -/

/-- The attribute matched by the XPath expression of Section 2,
`/*/@*[local-name()="transformation" and namespace-uri()="http://www.w3.org/2003/g/data-view#"]`. -/
def grddlTransformationAttr : QName := ⟨dataViewNs, "transformation"⟩

/-- Section 2, `#rule_GRDDL_transformation`: "Given an XPath root node N with root element E,
if the expression /*/@*[local-name()="transformation" and namespace-uri()=
"http://www.w3.org/2003/g/data-view#"] matches an attribute of an element E, then for each
space-separated token REF in the value of that attribute, the resource identified by the
absolute form ... of REF with respect to the base IRI ... of E is a GRDDL transformation of
N."  The list of those IRIs, in attribute-value order. -/
def attrTransformations (r : Resolver) (d : Doc) : List IRI :=
  match attrValue d.attrs grddlTransformationAttr with
  | some v => (spaceTokens v).map (r.resolve (d.rootBase r))
  | none => []

/-! ## Section 4: metadata profiles and `#rule_tlrel` -/

/-- The `head` children of the root element, with their base IRIs. -/
def Doc.heads (r : Resolver) (d : Doc) : List ElemInfo :=
  (childElems d.children).filterMap fun (q, as, cs) =>
    if isXhtml q "head" then some ⟨q, as, cs, xmlBaseStep r (d.rootBase r) as⟩ else none

/-- Section 4, `#rule_metadata_profile_name`: "Given an XPath root node N of an XHTML document
(that is, an XML document whose root element has a local name of html and a namespace name of
http://www.w3.org/1999/xhtml) for each space-separated token REF in the value of the profile
attribute of the head element E, the absolute form of REF with respect to the base IRI of E
is a metadata profile name of N."  (The mechanical rule selects `head` children of the `html`
root element; the base IRI of E includes an XHTML `base` element, see `Doc.contentBase`.) -/
def profileNames (r : Resolver) (d : Doc) : List IRI :=
  if d.IsXhtml then
    (d.heads r).flatMap fun e =>
      match attrValue e.attrs ⟨"", "profile"⟩ with
      | some v => (spaceTokens v).map (r.resolve e.base)
      | none => []
  else []

/-- "N has metadata profile name http://www.w3.org/2003/g/data-view" (Section 4). -/
def hasGrddlProfile (r : Resolver) (d : Doc) : Bool := (profileNames r d).contains dataViewProfile

/-- The link relation token of Section 4 and Section 9 (`transformation`). Matching is
case-sensitive, as in the mechanical rule (`list:member "transformation"`). -/
def transformationRel : String := "transformation"

/-- An `a` or `link` element in the XHTML namespace whose `rel` attribute "has transformation
as one of its space separated values"; its `href` value. -/
def tlrelHref (e : ElemInfo) : Option String :=
  if isXhtml e.name "a" || isXhtml e.name "link" then
    match attrValue e.attrs ⟨"", "rel"⟩, attrValue e.attrs ⟨"", "href"⟩ with
    | some rel, some href => if (spaceTokens rel).contains transformationRel then some href else none
    | _, _ => none
  else none

/-- Section 4, `#rule_tlrel`: "Given XPath root node N, if N has metadata profile name
http://www.w3.org/2003/g/data-view, then for each a and link descendant element E whose rel
attribute has transformation as one of its space separated values the resource identified by
the absolute form of the href attribute with respect to the base IRI of E is a GRDDL
transformation of N."  The IRIs in document order. -/
def tlrelTransformations (r : Resolver) (d : Doc) : List IRI :=
  if hasGrddlProfile r d then
    (d.elements r).filterMap fun e => (tlrelHref e).map (r.resolve e.base)
  else []

/-- Section 5 (informative description): a profile document marks its profile
transformation with "a link of type profileTransformation". Used only by the example
`glean-profile` transformation of the test cases. -/
def relHrefs (r : Resolver) (d : Doc) (rel : String) : List IRI :=
  (d.elements r).filterMap fun e =>
    if isXhtml e.name "a" || isXhtml e.name "link" then
      match attrValue e.attrs ⟨"", "rel"⟩, attrValue e.attrs ⟨"", "href"⟩ with
      | some rv, some href =>
        if (spaceTokens rv).contains rel then some (r.resolve e.base href) else none
      | _, _ => none
    else none

/-! ## Representations and RDF/XML recognition (Section 3) -/

/-- A representation of an information resource ([WEBARCH] 2.2): its media type and, when it
is an XML document, the XPath root node. -/
structure Rep where
  mediaType : String
  doc : Doc
  deriving Repr

/-- Section 3, after `#rule_rdfxbase`: "a root element whose local name is RDF and whose
namespace URI is http://www.w3.org/1999/02/22-rdf-syntax-ns# is such a means". -/
def Doc.HasRdfRoot (d : Doc) : Bool := d.name == ⟨rdfNs, "RDF"⟩

/-- Section 3: the representation is identified as RDF/XML, by the media type
`application/rdf+xml` or by an `rdf:RDF` root element. (Whether it is CONFORMING RDF/XML is
decided by the RDF/XML parser parameter, which returns `none` otherwise.) -/
def Rep.IsRdfXml (p : Rep) : Bool := p.mediaType == "application/rdf+xml" || p.doc.HasRdfRoot

end Owl2Verify.SemWeb.Full.Grddl
