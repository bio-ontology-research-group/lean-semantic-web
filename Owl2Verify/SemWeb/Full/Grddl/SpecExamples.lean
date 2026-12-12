import Owl2Verify.SemWeb.Full.Grddl.TestKit
/-!
  Owl2Verify.SemWeb.Full.Grddl.SpecExamples

  The worked examples of the GRDDL Recommendation, checked against the model:

  * Section 2: `titleauthor.html` and its two transformations; the `glean_title.xsl` result.
  * Section 3: the P3Q namespace document; the XML Schema namespace document of the purchase
    order, together with Section 7's protocol trace for `po-doc.xml`.
  * Section 4: the Dublin Core example and the "Multiple transformations in XHTML" example.

  Expected values are the ones the document states. Transformations are run by the
  stand-ins of `Grddl.TestKit`; where the document gives the output of a transformation, that
  output is the stand-in's behaviour and the check is about discovery, base IRIs and merging.
-/

namespace Owl2Verify.SemWeb.Full.Grddl.SpecExamples

open Owl2Verify.SemWeb.Full.Grddl Owl2Verify.SemWeb.Full.Grddl.TestKit

/-- The GRDDL working group's test directory. -/
def td : String := "http://www.w3.org/2001/sw/grddl-wg/td/"
/-- Dublin Core elements namespace. -/
def dc : String := "http://purl.org/dc/elements/1.1/"

/-! ## Section 2: `titleauthor.html` -/

/-- Section 2: "this XML document, located at
http://www.w3.org/2001/sw/grddl-wg/td/titleauthor.html, is linked to two GRDDL
transformations" (the attribute value spans a line break and tabs in the document). -/
def titleAuthorDoc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩
    [gtx "glean_title.xsl\n\t\t\thttp://www.w3.org/2001/sw/grddl-wg/td/getAuthor.xsl"]
    [xh "head" [] [xh "title" [] [txt "Are You Experienced?"]]]
    [td ++ "titleauthor.html"]

/-- Section 2: the document "is linked to the transformation identified by
http://www.w3.org/2001/sw/grddl-wg/td/getAuthor.xsl" and, resolving `glean_title.xsl`
against the base URI, "to the GRDDL transformation identified by the absolute form,
http://www.w3.org/2001/sw/grddl-wg/td/glean_title.xsl". -/
theorem sec2_titleauthor_transformations :
    attrTransformations simpleR titleAuthorDoc =
      [td ++ "glean_title.xsl", td ++ "getAuthor.xsl"] := by decide +kernel

/-- Section 2: the space-separated tokens of the attribute value (`#stok`). -/
theorem sec2_titleauthor_tokens :
    spaceTokens "glean_title.xsl\n\t\t\thttp://www.w3.org/2001/sw/grddl-wg/td/getAuthor.xsl" =
      ["glean_title.xsl", "http://www.w3.org/2001/sw/grddl-wg/td/getAuthor.xsl"] := by
  decide +kernel

/-- Section 2: the RDF/XML document `glean_title.xsl` computes ("rdf:about=""", "dc:title"). -/
def gleanTitleOut : Doc :=
  rdfDoc [rdfE "Description" [about ""] [.elem ⟨dc, "title"⟩ [] [txt "Are You Experienced?"]]]

/-- The Web of the Section 2 example. -/
def webTA : Web where
  res := simpleR
  reps := table [(td ++ "titleauthor.html", [xmlRep titleAuthorDoc]),
                 (td ++ "glean_title.xsl", [xmlRep (xslDoc "glean_title")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("glean_title", gleanTitleOut)] (fun _ _ => none)
  other := fun _ _ => none

/-- The graph of Section 2: the relative `rdf:about=""` is resolved against "the base IRI of
the source document", i.e. `titleauthor.html`. -/
def titleGraph : Graph :=
  [⟨.iri (td ++ "titleauthor.html"), .iri (dc ++ "title"), .plain "Are You Experienced?" ""⟩]

/-- Section 2: "The graph serialized by that document is a GRDDL result of the resource
identified by http://www.w3.org/2001/sw/grddl-wg/td/titleauthor.html." -/
theorem sec2_titleauthor_result : IsResult webTA (td ++ "titleauthor.html") titleGraph :=
  agentResults_sound webTA {} 0 [] _ _ (by decide +kernel)

/-! ## Section 3: the P3Q namespace document -/

/-- The P3Q namespace name. -/
def p3qNs : IRI := "http://www.w3.org/2004/01/rdxh/p3q-ns-example"

/-- Section 3: the P3Q namespace document ("relates the grokP3Q.xsl transformation to all P3Q
documents"). -/
def p3qNsDoc : Doc :=
  mkDoc ⟨rdfNs, "RDF"⟩ []
    [rdfE "Description" [about p3qNs]
      [.elem ⟨dataViewNs, "namespaceTransformation"⟩
        [resource "http://www.w3.org/2004/01/rdxh/grokP3Q.xsl"] []]]
    [p3qNs]

/-- Section 3: a privacy policy in P3Q (the document gives no location; this one is made up). -/
def p3qPolicy : Doc :=
  mkDoc ⟨p3qNs, "POLICIES"⟩ [] [.elem ⟨p3qNs, "EXPIRY"⟩ [a "max-age" "604800"] []]
    ["http://example.org/a-p3q-policy"]

/-- The Web of the P3Q example. -/
def webP3Q : Web where
  res := simpleR
  reps := table [(p3qNs, [rdfRep p3qNsDoc])]
  rdfParse := toyRdfParse simpleR
  xslt := fun _ _ => none
  other := fun _ _ => none

/-- Section 3: "every document whose root namespace name is ...p3q-ns-example has
grokP3Q.xsl as a GRDDL transformation implicitly" (`#rule_nstx` with `#rule_rdfxbase`). -/
theorem sec3_p3q : IsTx webP3Q p3qPolicy "http://www.w3.org/2004/01/rdxh/grokP3Q.xsl" :=
  agentTxs_sound webP3Q {} 1 _ _ (by decide +kernel)

/-! ## Section 3 (XML Schema namespace document) and Section 7 (protocol trace) -/

/-- The purchase-order namespace. -/
def poNs : IRI := "http://www.w3.org/2003/g/po-ex"
/-- XML Schema namespace. -/
def xsdNs : IRI := "http://www.w3.org/2001/XMLSchema"
/-- The `poF:` namespace of the trace's output. -/
def poF : IRI := "http://www.w3.org/2003/g/po-ex#"

/-- Section 7: `http://www.w3.org/2003/g/po-doc.xml` ("has no explicit transformation
markup"). -/
def poDoc : Doc :=
  mkDoc ⟨poNs, "purchaseOrder"⟩ [a "orderDate" "1999-10-20"]
    [.elem ⟨poNs, "shipTo"⟩ [a "country" "US"]
      [.elem ⟨poNs, "name"⟩ [] [txt "Alice Smith"],
       .elem ⟨poNs, "street"⟩ [] [txt "123 Maple Street"]]]
    ["http://www.w3.org/2003/g/po-doc.xml"]

/-- Sections 3 and 7: the namespace document, an XML Schema with a `data-view:transformation`
attribute and embedded RDF naming `grokPO.xsl`. -/
def poSchema : Doc :=
  mkDoc ⟨xsdNs, "schema"⟩ [a "targetNamespace" poNs, gtx "http://www.w3.org/2003/g/embeddedRDF.xsl"]
    [.elem ⟨xsdNs, "annotation"⟩ []
      [.elem ⟨xsdNs, "appinfo"⟩ []
        [rdfE "RDF" []
          [rdfE "Description" [about poNs]
            [.elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "grokPO.xsl"] []]]]]]
    [poNs]

/-- Section 7: the cached XML Schema namespace document, which "shows no associated GRDDL
transformation". -/
def xsdNsDoc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ [] [xh "head" [] [xh "title" [] [txt "XML Schema"]]] [xsdNs]

/-- Section 7: the RDF/XML `grokPO.xsl` yields on `po-doc.xml` (the part the trace shows). -/
def grokPOOut : Doc :=
  rdfDoc [rdfE "Description" []
    [.elem ⟨poF, "city"⟩ [] [txt "Mill Valley"], .elem ⟨poF, "state"⟩ [] [txt "CA"],
     .elem ⟨poF, "zip"⟩ [] [txt "90952"], .elem ⟨poF, "street"⟩ [] [txt "123 Maple Street"],
     .elem ⟨poF, "name"⟩ [] [txt "Alice Smith"]]]

/-- The Web of the trace. -/
def webPO : Web where
  res := simpleR
  reps := table [("http://www.w3.org/2003/g/po-doc.xml", [xmlRep poDoc]),
                 (poNs, [xmlRep poSchema]),
                 (xsdNs, [⟨"text/html", xsdNsDoc⟩]),
                 ("http://www.w3.org/2003/g/embeddedRDF.xsl", [xmlRep (xslDoc "embeddedRDF")]),
                 ("http://www.w3.org/2003/g/grokPO.xsl", [xmlRep (xslDoc "grokPO")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("grokPO", grokPOOut)]
    (fun id src => if id == "embeddedRDF" then some (embeddedRdf simpleR src) else none)
  other := fun _ _ => none

/-- Section 7: "The XML document that comes back has no explicit transformation markup". -/
theorem sec7_po_no_markup :
    attrTransformations simpleR poDoc = [] ∧ tlrelTransformations simpleR poDoc = [] := by
  decide +kernel

/-- Section 7: applying `embeddedRDF.xsl` to the namespace document "yields ...
`<rdf:Description rdf:about="http://www.w3.org/2003/g/po-ex"> <data-view:namespaceTransformation
rdf:resource="http://www.w3.org/2003/g/grokPO.xsl"/>`" (the relative `grokPO.xsl` resolved
against the namespace document). -/
theorem sec7_po_namespace_result :
    IsResult webPO poNs
      [⟨.iri poNs, .iri nsTransformationP, .iri "http://www.w3.org/2003/g/grokPO.xsl"⟩] :=
  agentResults_sound webPO {} 1 [] _ _ (by decide +kernel)

/-- Section 7: "which tells us that .../grokPO.xsl is a transformation for all documents in
the .../po-ex namespace"; it is the only one found for `po-doc.xml`. -/
theorem sec7_po_transformations :
    agentTxs webPO {} 2 poDoc = ["http://www.w3.org/2003/g/grokPO.xsl"] := by decide +kernel

/-- The graph of the trace's final output (blank node 0 for `rdf:nodeID="hOhqYGhx9"`). -/
def poGraph : Graph :=
  [⟨.bnode 0, .iri (poF ++ "city"), .plain "Mill Valley" ""⟩,
   ⟨.bnode 0, .iri (poF ++ "state"), .plain "CA" ""⟩,
   ⟨.bnode 0, .iri (poF ++ "zip"), .plain "90952" ""⟩,
   ⟨.bnode 0, .iri (poF ++ "street"), .plain "123 Maple Street" ""⟩,
   ⟨.bnode 0, .iri (poF ++ "name"), .plain "Alice Smith" ""⟩]

/-- Section 7: "Applying this transformation to po-doc.xml yields RDF/XML; we parse this to an
RDF graph ... and return the graph as a GRDDL result of po-doc.xml". The agent with two
levels of recursion returns exactly that graph. -/
theorem sec7_po_agent : agentMerged webPO {} 2 "http://www.w3.org/2003/g/po-doc.xml" = some poGraph := by
  decide +kernel

/-- ... and it is a GRDDL result. -/
theorem sec7_po_result : IsResult webPO "http://www.w3.org/2003/g/po-doc.xml" poGraph :=
  agentMerged_sound webPO {} 2 _ _ sec7_po_agent

/-- With one level of recursion the namespace document is consulted but its own namespace
transformation is not, so nothing is found: the recursion depth matters. -/
theorem sec7_po_agent_shallow :
    agentMerged webPO {} 0 "http://www.w3.org/2003/g/po-doc.xml" = none := by decide +kernel

/-! ## Section 4: valid XHTML -/

/-- Section 4, "An example Dublin Core META transformation" (the document gives no location;
this one is made up). -/
def dcDoc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "title" [] [txt "Some Document"],
       xh "link" [a "rel" "transformation", a "href" "http://www.w3.org/2000/06/dc-extract/dc-extract.xsl"] [],
       xh "meta" [a "name" "DC.Subject", a "content" "ADAM; Simple Search; Index+; prototype"] []]]
    ["http://example.org/some-document"]

/-- Section 4: the document "explicitly uses the GRDDL profile and links to an XSLT
transformation". -/
theorem sec4_dc_transformation :
    profileNames simpleR dcDoc = [dataViewProfile] ∧
    tlrelTransformations simpleR dcDoc = ["http://www.w3.org/2000/06/dc-extract/dc-extract.xsl"] := by
  decide +kernel

/-- Section 4: "This is what the data looks like in RDF/XML" (`dc:subject`). -/
def dcOut : Doc :=
  rdfDoc [rdfE "Description" [about ""]
    [.elem ⟨dc, "subject"⟩ [] [txt "ADAM; Simple Search; Index+; prototype"]]]

/-- The Web of the Dublin Core example. -/
def webDC : Web where
  res := simpleR
  reps := table [("http://example.org/some-document", [xmlRep dcDoc]),
                 ("http://www.w3.org/2000/06/dc-extract/dc-extract.xsl", [xmlRep (xslDoc "dc-extract")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("dc-extract", dcOut)] (fun _ _ => none)
  other := fun _ _ => none

/-- Section 4: the GRDDL result of the Dublin Core example. -/
theorem sec4_dc_result :
    IsResult webDC "http://example.org/some-document"
      [⟨.iri "http://example.org/some-document", .iri (dc ++ "subject"),
        .plain "ADAM; Simple Search; Index+; prototype" ""⟩] :=
  agentResults_sound webDC {} 0 [] _ _ (by decide +kernel)

/-- Section 4, "Multiple transformations in XHTML": Joe Lambda's home page (the document gives
no location; this one is made up). -/
def joeDoc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "title" [] [txt "Joe Lambda's Home page [an example of RDF in XHTML]"],
       xh "link" [a "rel" "transformation", a "href" "http://www.w3.org/2003/12/rdf-in-xhtml-xslts/grokFOAF.xsl"] [],
       xh "link" [a "rel" "transformation", a "href" "http://www.w3.org/2003/12/rdf-in-xhtml-xslts/grokCC.xsl"] [],
       xh "link" [a "rel" "transformation", a "href" "http://www.w3.org/2003/12/rdf-in-xhtml-xslts/grokGeoURL.xsl"] []]]
    ["http://example.org/joe"]

/-- Section 4: "multiple instances of these elements must be used to assert multiple links":
three links, three transformations. -/
theorem sec4_multiple :
    tlrelTransformations simpleR joeDoc =
      ["http://www.w3.org/2003/12/rdf-in-xhtml-xslts/grokFOAF.xsl",
       "http://www.w3.org/2003/12/rdf-in-xhtml-xslts/grokCC.xsl",
       "http://www.w3.org/2003/12/rdf-in-xhtml-xslts/grokGeoURL.xsl"] := by decide +kernel

/-- Section 4: without the GRDDL profile the same links are not GRDDL transformations
(`#rule_tlrel` requires the profile). -/
theorem sec4_multiple_needs_profile :
    tlrelTransformations simpleR { joeDoc with children :=
      [xh "head" [] [xh "link" [a "rel" "transformation", a "href" "x.xsl"] []]] } = [] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Grddl.SpecExamples
