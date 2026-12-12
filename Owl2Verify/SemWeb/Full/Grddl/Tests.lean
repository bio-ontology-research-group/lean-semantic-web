import Owl2Verify.SemWeb.Full.Grddl.SpecExamples
/-!
  Owl2Verify.SemWeb.Full.Grddl.Tests

  A sample of the GRDDL Test Cases (W3C Recommendation 11 September 2007), each named by its
  test identifier (`http://www.w3.org/2001/sw/grddl-wg/td/grddl-tests#ID`). Inputs are
  transcribed from the saved input files (text nodes that are only white space are left
  out); expected graphs are transcribed from the saved output files, read with the input
  document's IRI as base (the convention of the test driver). Transformations are run by the
  stand-ins of `Grddl.TestKit`, each hand-translated from the saved stylesheet.
-/

namespace Owl2Verify.SemWeb.Full.Grddl.Tests

open Owl2Verify.SemWeb.Full.Grddl Owl2Verify.SemWeb.Full.Grddl.TestKit

/-- The test directory. -/
def td : String := "http://www.w3.org/2001/sw/grddl-wg/td/"

/-- The merged agent output is isomorphic (by the renaming `f`) to `H`. -/
def mergedIsoBy (W : Web) (P : Policy) (n : Nat) (ir : IRI) (f : Nat → Nat) (H : Graph) : Bool :=
  match agentMerged W P n ir with
  | some G => IsoBy f G H
  | none => false

/-- A check of `mergedIsoBy` gives a GRDDL result isomorphic to `H`. -/
theorem result_of_mergedIsoBy (W : Web) (P : Policy) (n : Nat) (ir : IRI) (f : Nat → Nat)
    (H : Graph) (h : mergedIsoBy W P n ir f H = true) : ∃ G, IsResult W ir G ∧ Iso G H := by
  unfold mergedIsoBy at h
  split at h
  · rename_i G hG
    exact ⟨G, agentMerged_sound W P n ir G hG, f, h⟩
  · cases h

/-- Some graph the agent computes (before merging) is isomorphic by `f` to `H`. -/
def someIsoBy (W : Web) (P : Policy) (n : Nat) (ir : IRI) (f : Nat → Nat) (H : Graph) : Bool :=
  (agentResults W P n [] ir).any fun G => IsoBy f G H

theorem result_of_someIsoBy (W : Web) (P : Policy) (n : Nat) (ir : IRI) (f : Nat → Nat)
    (H : Graph) (h : someIsoBy W P n ir f H = true) : ∃ G, IsResult W ir G ∧ Iso G H := by
  unfold someIsoBy at h
  rw [List.any_eq_true] at h
  obtain ⟨G, hG, hiso⟩ := h
  exact ⟨G, agentResults_sound W P n [] ir G hG, f, hiso⟩

/-- `rdf:value`. -/
def rdfValue : IRI := rdfNs ++ "value"
/-- `rdfs:comment`. -/
def rdfsComment : IRI := "http://www.w3.org/2000/01/rdf-schema#comment"
/-- An `rdf:RDF` output with one `rdf:Description rdf:value="..."` (blank node). -/
def valueOut (v : String) : Doc := rdfDoc [rdfE "Description" [an rdfNs "value" v] []]
/-- The policy without loop detection. -/
def noLoop : Policy := { loopCheck := false }

/-! ## Localized tests (`grddl-profile`, `xml`) -/

/-- `#xmlWithGrddlAttribute` (P3P work-alike): the attribute on the root element names
`grokPolicy.xsl`, resolved against the document. -/
def xmlWithGrddlAttribute : Doc :=
  mkDoc ⟨"http://www.w3.org/2002/01/P3Pv1", "POLICIES"⟩ [gtx "grokPolicy.xsl"]
    [.elem ⟨"http://www.w3.org/2002/01/P3Pv1", "EXPIRY"⟩ [a "max-age" "604800"] []]
    [td ++ "xmlWithGrddlAttribute.xml"]

theorem test_xmlWithGrddlAttribute :
    attrTransformations simpleR xmlWithGrddlAttribute = [td ++ "grokPolicy.xsl"] := by
  decide +kernel

/-- `#spaces-in-rel`: "The rel attribute can take multiple values". Five links, with
`transformation` as the only, first, last, middle and duplicated token; two other `a`
elements without `rel`. -/
def spacesInRel : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "title" [] [txt "Input for white-space in rel attribute test"]],
     xh "body" []
      [xh "p" [] [txt "In the HTML 4.01 specification, we can read\nabout\nthe\n",
        xh "a" [a "href" "https://www.w3.org/TR/html401/struct/links.html#adef-rel"] [txt "\nrel\n"]],
       xh "ul" []
        [xh "li" [] [xh "a" [a "href" "spaces-in-rel.sxsl?only", a "rel" "transformation"] []],
         xh "li" [] [xh "a" [a "href" "spaces-in-rel.sxsl?first", a "rel" "transformation other"] []],
         xh "li" [] [xh "a" [a "href" "spaces-in-rel.sxsl?last", a "rel" "other transformation"] []],
         xh "li" [] [xh "a" [a "href" "spaces-in-rel.sxsl?middle", a "rel" "other transformation another"] []],
         xh "li" [] [xh "a" [a "href" "spaces-in-rel.sxsl?duplicate",
                            a "rel" "other transformation another transformation"] []]],
       xh "p" [] [xh "a" [a "href" "http://validator.w3.org/check?uri=referer"] []]]]
    [td ++ "spaces-in-rel.html"]

/-- `#spaces-in-rel`: the expected output has one value per link ("only", "first", "last",
"middle", "duplicate"), so each of the five links names a transformation, once. -/
theorem test_spaces_in_rel :
    tlrelTransformations simpleR spacesInRel =
      [td ++ "spaces-in-rel.sxsl?only", td ++ "spaces-in-rel.sxsl?first",
       td ++ "spaces-in-rel.sxsl?last", td ++ "spaces-in-rel.sxsl?middle",
       td ++ "spaces-in-rel.sxsl?duplicate"] := by decide +kernel

/-- `#inline`: "uses an inline GRDDL transformation reference (i.e. within an a element)
... the rel attribute can take multiple space-separated values" (`rel="GRDDL\n
transformation"`). -/
def inlineDoc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"] [xh "title" [] [txt "My Title Here"]],
     xh "body" [] [xh "p" [] [xh "a" [a "rel" "GRDDL\n      transformation", a "href" "inline.xsl"] [txt "inline.xsl"]]]]
    [td ++ "inline.html"]

theorem test_inline : tlrelTransformations simpleR inlineDoc = [td ++ "inline.xsl"] := by
  decide +kernel

/-- `#xhtmlWithMoreThanOneProfile`: "the GRDDL profile is present, but between 2 other
non-dereferencable profiles"; a `stylesheet` link is not a transformation. -/
def moreThanOneProfile : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.example.org/NotAGrddlProfile http://www.w3.org/2003/g/data-view http://www.example.org/AnotherUndereferencableProfile"]
      [xh "link" [a "type" "text/css", a "rel" "stylesheet", a "href" "https://www.w3.org/StyleSheets/base"] [],
       xh "link" [a "rel" "transformation", a "href" "simpleTransform.xsl"] [],
       xh "link" [a "rel" "transformation", a "href" "getAuthor.xsl"] []]]
    [td ++ "xhtmlWithMoreThanOneProfile.html"]

theorem test_moreThanOneProfile :
    profileNames simpleR moreThanOneProfile =
      ["http://www.example.org/NotAGrddlProfile", dataViewProfile,
       "http://www.example.org/AnotherUndereferencableProfile"] ∧
    tlrelTransformations simpleR moreThanOneProfile =
      [td ++ "simpleTransform.xsl", td ++ "getAuthor.xsl"] := by decide +kernel

/-! ## `#xhtmlWithGrddlEnabledProfileAndADisabledInBodyTransform` (`other-profile`) -/

/-- The input: a profile `grddlProfile.html` but not the GRDDL profile; an in-body link with
`rel="transformation"` that must therefore be ignored. -/
def disabledInBody : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "grddlProfile.html"]
      [xh "title" [] [txt "XHTML document with a profile GRDDL-enabled and a disabled in-body transform"],
       xh "link" [a "type" "text/css", a "rel" "stylesheet", a "href" "https://www.w3.org/StyleSheets/base"] []],
     xh "body" []
      [xh "p" [] [xh "a" [a "href" "simpleTransform.xsl"] [txt "simple XSLT style sheet transformation"],
                  xh "a" [a "href" "getAuthor.xsl", a "rel" "transformation"] [txt "slighly less one"]]]]
    [td ++ "xhtmlWithGrddlEnabledProfileAndADisabledInBodyTransform.html"]

/-- The profile document `grddlProfile.html` (GRDDL profile, `glean-profile` transformation,
a `profileTransformation` link to `simpleTransform.xsl`). -/
def grddlProfileDoc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "title" [] [txt "A GRDDL-enabled profile for XHTML "],
       xh "link" [a "rel" "transformation", a "href" "https://www.w3.org/2003/g/glean-profile"] []],
     xh "body" []
      [xh "p" [] [xh "a" [a "href" "simpleTransform.xsl", a "rel" "profileTransformation"] [txt "given XSLT style sheet"]]]]
    [td ++ "grddlProfile.html"]

/-- The Web of this test. -/
def webDisabled : Web where
  res := simpleR
  reps := table
    [(td ++ "xhtmlWithGrddlEnabledProfileAndADisabledInBodyTransform.html", [⟨"text/html", disabledInBody⟩]),
     (td ++ "grddlProfile.html", [⟨"text/html", grddlProfileDoc⟩]),
     ("https://www.w3.org/2003/g/glean-profile", [xmlRep (xslDoc "glean-profile")]),
     (td ++ "simpleTransform.xsl", [xmlRep (xslDoc "simpleTransform")]),
     (td ++ "getAuthor.xsl", [xmlRep (xslDoc "getAuthor")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf []
    (fun id src => if id == "glean-profile" then some (gleanProfile simpleR src)
                   else if id == "simpleTransform" then some (simpleTransform src) else none)
  other := fun _ _ => none

/-- The in-body link is disabled (no GRDDL profile); the profile document names
`simpleTransform.xsl` through `profileTransformation`. -/
theorem test_disabledInBody_txs :
    tlrelTransformations simpleR disabledInBody = [] ∧
    profileNames simpleR disabledInBody = [td ++ "grddlProfile.html"] ∧
    agentTxs webDisabled {} 1 disabledInBody = [td ++ "simpleTransform.xsl"] := by decide +kernel

/-- Expected output: `<> dc:title "XHTML document with a profile GRDDL-enabled and a disabled
in-body transform"`. -/
def disabledInBodyOut : Graph :=
  [⟨.iri (td ++ "xhtmlWithGrddlEnabledProfileAndADisabledInBodyTransform.html"),
    .iri "http://purl.org/dc/elements/1.1/title",
    .plain "XHTML document with a profile GRDDL-enabled and a disabled in-body transform" ""⟩]

theorem test_disabledInBody :
    ∃ G, IsResult webDisabled (td ++ "xhtmlWithGrddlEnabledProfileAndADisabledInBodyTransform.html") G ∧
      Iso G disabledInBodyOut :=
  result_of_mergedIsoBy _ {} 1 _ id _ (by decide +kernel)

/-! ## `#two-transforms` (`merge`, `ns`) -/

/-- The input: the `g:transformation` attribute is on a child element, not on the root ("an
in-body transformation, which has not been added to the root element"). -/
def twoTransformsDoc : Doc :=
  mkDoc ⟨td ++ "two-transforms-ns#", "three"⟩ []
    [.elem ⟨td ++ "two-transforms-ns#", "second"⟩ [gtx "three"] []]
    [td ++ "two-transforms"]

/-- The namespace document (retrieved without the fragment): `rdf:about="#"` with two
`namespaceTransformation`s, `one` and `two`. -/
def twoTransformsNs : Doc :=
  mkDoc ⟨rdfNs, "RDF"⟩ []
    [rdfE "Description" [about "#"]
      [.elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "one"] [],
       .elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "two"] []]]
    [td ++ "two-transforms-ns"]

/-- The Web of this test (`one` and `two` are served as XSLT by content negotiation). -/
def webTwo : Web where
  res := simpleR
  reps := table [(td ++ "two-transforms", [xmlRep twoTransformsDoc]),
                 (td ++ "two-transforms-ns#", [rdfRep twoTransformsNs]),
                 (td ++ "one", [xmlRep (xslDoc "one")]),
                 (td ++ "two", [xmlRep (xslDoc "two")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("one", valueOut "one"), ("two", valueOut "two")] (fun _ _ => none)
  other := fun _ _ => none

/-- Expected output: two blank nodes with `rdf:value` "one" and "two". -/
def twoTransformsOut : Graph :=
  [⟨.bnode 0, .iri rdfValue, .plain "one" ""⟩, ⟨.bnode 1, .iri rdfValue, .plain "two" ""⟩]

theorem test_two_transforms_attr : attrTransformations simpleR twoTransformsDoc = [] := by
  decide +kernel

theorem test_two_transforms :
    ∃ G, IsResult webTwo (td ++ "two-transforms") G ∧ Iso G twoTransformsOut :=
  result_of_mergedIsoBy _ {} 1 _ id _ (by decide +kernel)

/-! ## `#loopx1`, `#loopx2`, `#loopx3`, `#loopx` (namespace loop) -/

/-- The input `loopx`: its own namespace document, with `embeddedRDF.xsl` and embedded RDF
naming `loopx.xsl` as namespace transformation. -/
def loopxDoc : Doc :=
  mkDoc ⟨td ++ "loopx", "loop"⟩ [gtx "http://www.w3.org/2003/g/embeddedRDF.xsl"]
    [rdfE "RDF" [] [rdfE "Description" [about ""]
      [.elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "loopx.xsl"] []]]]
    [td ++ "loopx"]

/-- The Web of the loop tests. `loopx.xsl` outputs `<> g:namespaceTransformation
<loopy.xsl>`; `loopy.xsl` outputs `<> g:namespaceTransformation <one>`; `one` (served as
`one.xsl`) outputs `[] rdf:value "one"`. -/
def webLoop : Web where
  res := simpleR
  reps := table [(td ++ "loopx", [xmlRep loopxDoc]),
                 ("http://www.w3.org/2003/g/embeddedRDF.xsl", [xmlRep (xslDoc "embeddedRDF")]),
                 (td ++ "loopx.xsl", [xmlRep (xslDoc "loopx")]),
                 (td ++ "loopy.xsl", [xmlRep (xslDoc "loopy")]),
                 (td ++ "one", [xmlRep (xslDoc "one")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf
    [("loopx", rdfDoc [rdfE "Description" [about ""]
        [.elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "loopy.xsl"] []]]),
     ("loopy", rdfDoc [rdfE "Description" [about ""]
        [.elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "one"] []]]),
     ("one", valueOut "one")]
    (fun id src => if id == "embeddedRDF" then some (embeddedRdf simpleR src) else none)
  other := fun _ _ => none

/-- `<loopx> g:namespaceTransformation <o>`. -/
def nsT (o : IRI) : Triple := ⟨.iri (td ++ "loopx"), .iri nsTransformationP, .iri o⟩

/-- `loopx-output1`. -/
def loopOut1 : Graph := [nsT (td ++ "loopx.xsl")]
/-- `loopx-output2`. -/
def loopOut2 : Graph := [nsT (td ++ "loopx.xsl"), nsT (td ++ "loopy.xsl")]
/-- `loopx-output3` as saved (third object `one.xsl`). -/
def loopOut3File : Graph := [nsT (td ++ "loopx.xsl"), nsT (td ++ "loopy.xsl"), nsT (td ++ "one.xsl")]
/-- `loopx-output` as saved. -/
def loopOutFile : Graph := loopOut3File ++ [⟨.bnode 0, .iri rdfValue, .plain "one" ""⟩]
/-- `loopx-output3` with the object that `loopy.xsl` actually emits (`one`, Observation 7). -/
def loopOut3 : Graph := [nsT (td ++ "loopx.xsl"), nsT (td ++ "loopy.xsl"), nsT (td ++ "one")]
/-- `loopx-output` with `one` for `one.xsl`. -/
def loopOut : Graph := loopOut3 ++ [⟨.bnode 0, .iri rdfValue, .plain "one" ""⟩]

/-- `#loopx1`: "A GRDDL aware agent that never considers GRDDL results of IR, when computing
the GRDDL results for IR, may produce this output": the agent with loop detection gives
`loopx-output1` whatever its recursion depth. -/
theorem test_loopx1 :
    mergedIsoBy webLoop {} 1 (td ++ "loopx") id loopOut1 = true ∧
    mergedIsoBy webLoop {} 4 (td ++ "loopx") id loopOut1 = true := by decide +kernel

/-- `#loopx2`: without loop detection, one level of recursion gives `loopx-output2`. -/
theorem test_loopx2 : mergedIsoBy webLoop noLoop 1 (td ++ "loopx") id loopOut2 = true := by
  decide +kernel

/-- `#loopx3` and `#loopx`: two and three levels give the saved outputs with `one` in place
of `one.xsl`. -/
theorem test_loopx3_loopx :
    mergedIsoBy webLoop noLoop 2 (td ++ "loopx") id loopOut3 = true ∧
    mergedIsoBy webLoop noLoop 3 (td ++ "loopx") id loopOut = true := by decide +kernel

/-- All four outputs (with `one`) are GRDDL results of `loopx`. -/
theorem test_loopx_results :
    (∃ G, IsResult webLoop (td ++ "loopx") G ∧ Iso G loopOut1) ∧
    (∃ G, IsResult webLoop (td ++ "loopx") G ∧ Iso G loopOut2) ∧
    (∃ G, IsResult webLoop (td ++ "loopx") G ∧ Iso G loopOut3) ∧
    (∃ G, IsResult webLoop (td ++ "loopx") G ∧ Iso G loopOut) :=
  ⟨result_of_mergedIsoBy _ {} 1 _ id _ (by decide +kernel),
   result_of_mergedIsoBy _ noLoop 1 _ id _ (by decide +kernel),
   result_of_mergedIsoBy _ noLoop 2 _ id _ (by decide +kernel),
   result_of_mergedIsoBy _ noLoop 3 _ id _ (by decide +kernel)⟩

/-- The saved `loopx-output3` is not what the agent computes at depth 0 to 4: no computed
graph contains the triple with object `one.xsl` (Observation 7). -/
theorem test_loopx3_file_mismatch :
    [0, 1, 2, 3, 4].all (fun n =>
      (agentResults webLoop noLoop n [] (td ++ "loopx")).all fun G => !G.contains (nsT (td ++ "one.xsl"))) = true := by
  decide +kernel

/-! ## `#grddlonrdf` and `#grddlonrdf-xmlmediatype` (`xml`, `merge`, `rdfx-base`) -/

/-- foaf / contact namespaces. -/
def foaf : IRI := "http://xmlns.com/foaf/0.1/"
/-- The album. -/
def album : IRI := "http://musicbrainz.org/mm-2.1/album/6b050dcf-7ab1-456d-9e1b-c3c41c18eed2"
/-- The artist. -/
def artist : IRI := "http://musicbrainz.org/mm-2.1/artist/33b3c323-77c2-417c-a5b4-af7e6a111cc9"

/-- The input: an RDF/XML document carrying a `data-view:transformation` attribute. -/
def grddlOnRdf : Doc :=
  mkDoc ⟨rdfNs, "RDF"⟩ [gtx "foaf2con.xsl"]
    [rdfE "Description" [about album]
      [.elem ⟨foaf, "maker"⟩ []
        [.elem ⟨foaf, "Agent"⟩ [about artist]
          [.elem ⟨foaf, "name"⟩ [] [txt "The Jimi Hendrix Experience"]]]]]
    [td ++ "grddlonrdf.rdf"]

/-- The Web; `mt` is the media type the document is served with. -/
def webOnRdf (mt : String) : Web where
  res := simpleR
  reps := table [(td ++ "grddlonrdf.rdf", [⟨mt, grddlOnRdf⟩]),
                 (td ++ "foaf2con.xsl", [xmlRep (xslDoc "foaf2con")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [] (fun id src => if id == "foaf2con" then some (foaf2con simpleR src) else none)
  other := fun _ _ => none

/-- `grddlonrdf-output1.rdf` (the transformation's graph). -/
def onRdfOut1 : Graph :=
  [⟨.iri artist, .iri (rdfNs ++ "type"), .iri "http://www.w3.org/2000/10/swap/pim/contact#SocialEntity"⟩]
/-- `grddlonrdf-output2.rdf` (the document's own graph). -/
def onRdfOut2 : Graph :=
  [⟨.iri album, .iri (foaf ++ "maker"), .iri artist⟩,
   ⟨.iri artist, .iri (rdfNs ++ "type"), .iri (foaf ++ "Agent")⟩,
   ⟨.iri artist, .iri (foaf ++ "name"), .plain "The Jimi Hendrix Experience" ""⟩]
/-- `grddlonrdf-output3.rdf` ("merge of the graph given by the source document with the graph
given by the result of the GRDDL transformation"). -/
def onRdfOut3 : Graph := onRdfOut2 ++ onRdfOut1

/-- `#grddlonrdf`: "there are three distinct and equally valid output graphs for this test";
all three are GRDDL results, the agent's merged output is the third. -/
theorem test_grddlonrdf :
    someIsoBy (webOnRdf "application/rdf+xml") {} 0 (td ++ "grddlonrdf.rdf") id onRdfOut1 = true ∧
    someIsoBy (webOnRdf "application/rdf+xml") {} 0 (td ++ "grddlonrdf.rdf") id onRdfOut2 = true ∧
    mergedIsoBy (webOnRdf "application/rdf+xml") {} 0 (td ++ "grddlonrdf.rdf") id onRdfOut3 = true := by
  decide +kernel

/-- `#grddlonrdf-xmlmediatype`: the same document served as `application/xml` is still
recognised as RDF/XML by its `rdf:RDF` root (Section 3, "other means"). -/
theorem test_grddlonrdf_xmlmediatype :
    mergedIsoBy (webOnRdf "application/xml") {} 0 (td ++ "grddlonrdf.rdf") id onRdfOut3 = true := by
  decide +kernel

/-! ## `#sq2` (`ns`, `rdfx-base`) -/

/-- The input `sq2.xml`: an empty element in namespace `.../sq2ns#`. -/
def sq2Doc : Doc := mkDoc ⟨td ++ "sq2ns#", "foo"⟩ [] [] [td ++ "sq2.xml"]

/-- The namespace document: `<.../sq2ns#> dataview:namespaceTransformation <sq1t.xsl>`. -/
def sq2NsDoc : Doc :=
  mkDoc ⟨rdfNs, "RDF"⟩ []
    [rdfE "Description" [about (td ++ "sq2ns#")]
      [.elem ⟨dataViewNs, "namespaceTransformation"⟩ [resource "sq1t.xsl"] []]]
    [td ++ "sq2ns"]

/-- The Web; `sq1t.xsl` outputs `<> dc:description "an sq1 document"`. -/
def webSq2 : Web where
  res := simpleR
  reps := table [(td ++ "sq2.xml", [xmlRep sq2Doc]), (td ++ "sq2ns#", [rdfRep sq2NsDoc]),
                 (td ++ "sq1t.xsl", [xmlRep (xslDoc "sq1t")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("sq1t", rdfDoc [rdfE "Description" [about ""]
    [.elem ⟨"http://purl.org/dc/elements/1.1/", "description"⟩ [] [txt "an sq1 document"]]])]
    (fun _ _ => none)
  other := fun _ _ => none

/-- `sq2-output.rdf`: `<sq2.xml> dc:description "an sq1 document"`. -/
def sq2Out : Graph :=
  [⟨.iri (td ++ "sq2.xml"), .iri "http://purl.org/dc/elements/1.1/description", .plain "an sq1 document" ""⟩]

theorem test_sq2 : ∃ G, IsResult webSq2 (td ++ "sq2.xml") G ∧ Iso G sq2Out :=
  result_of_mergedIsoBy _ {} 1 _ id _ (by decide +kernel)

/-! ## Base IRI tests `#xmlbase1` to `#xmlbase4`, `#htmlbase1`, `#htmlbase3` -/

/-- `base/xmlWithBase` (`xml:base` on the root) or `base/xmlWithoutBase`, retrieved through
the redirect chain `chain`. -/
def xmlBaseDoc (withBase : Bool) (chain : List IRI) : Doc :=
  mkDoc ⟨"http://www.example.org", "foo"⟩
    ((if withBase then [an xmlNs "base" (td ++ "xmlWithBase")] else []) ++ [gtx "whichdir.xsl"]) []
    chain

/-- `whichdir.xsl` in `td/` and in `td/base/`: each reports its directory. -/
def whichdirOut (dir : String) : Doc :=
  rdfDoc [rdfE "Description" [about ""]
    [.elem ⟨"http://www.w3.org/2000/01/rdf-schema#", "comment"⟩ [] [txt ("Transformed by stylesheet from " ++ dir)]]]

/-- The Web of the base tests: the documents are served at the last IRI of their chain. -/
def webBase (docs : List (IRI × Rep)) : Web where
  res := simpleR
  reps := table (docs.map (fun (i, r) => (i, [r])) ++
    [(td ++ "whichdir.xsl", [xmlRep (xslDoc "whichdir-td")]),
     (td ++ "base/whichdir.xsl", [xmlRep (xslDoc "whichdir-base")])])
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("whichdir-td", whichdirOut "/2001/sw/grddl-wg/td/"),
                  ("whichdir-base", whichdirOut "/2001/sw/grddl-wg/td/base/")] (fun _ _ => none)
  other := fun _ _ => none

/-- `xmlWithBase-output`. -/
def xmlWithBaseOut : Graph :=
  [⟨.iri (td ++ "xmlWithBase"), .iri rdfsComment, .plain "Transformed by stylesheet from /2001/sw/grddl-wg/td/" ""⟩]
/-- `xmlWithoutBase-output`. -/
def xmlWithoutBaseOut : Graph :=
  [⟨.iri (td ++ "base/xmlWithoutBase"), .iri rdfsComment, .plain "Transformed by stylesheet from /2001/sw/grddl-wg/td/base/" ""⟩]

/-- `#xmlbase1`: "The root element assigns the base URI using the mechanism described in XML
Base". -/
theorem test_xmlbase1 :
    mergedIsoBy (webBase [(td ++ "base/xmlWithBase", xmlRep (xmlBaseDoc true [td ++ "base/xmlWithBase"]))])
      {} 0 (td ++ "base/xmlWithBase") id xmlWithBaseOut = true := by decide +kernel

/-- `#xmlbase2`: "a base URI for the relative reference is recursively discovered to be the
URI used to retrieve the input document". -/
theorem test_xmlbase2 :
    mergedIsoBy (webBase [(td ++ "base/xmlWithoutBase", xmlRep (xmlBaseDoc false [td ++ "base/xmlWithoutBase"]))])
      {} 0 (td ++ "base/xmlWithoutBase") id xmlWithoutBaseOut = true := by decide +kernel

/-- `#xmlbase3`: redirected from `td/xmlWithBase`; the `xml:base` attribute still decides. -/
theorem test_xmlbase3 :
    mergedIsoBy (webBase [(td ++ "xmlWithBase", xmlRep (xmlBaseDoc true [td ++ "xmlWithBase", td ++ "base/xmlWithBase"]))])
      {} 0 (td ++ "xmlWithBase") id xmlWithBaseOut = true := by decide +kernel

/-- `#xmlbase4`: redirected from `td/xmlWithoutBase`: "The base URI of the document is the
target URI of the last redirection step". -/
theorem test_xmlbase4 :
    mergedIsoBy (webBase [(td ++ "xmlWithoutBase", xmlRep (xmlBaseDoc false [td ++ "xmlWithoutBase", td ++ "base/xmlWithoutBase"]))])
      {} 0 (td ++ "xmlWithoutBase") id xmlWithoutBaseOut = true := by decide +kernel

/-- `base/xhtmlWithBaseElement`, retrieved through `chain` (the base element's `href` is
written `http:` as in the expected output; the saved copy says `https:`, Observation 8). -/
def htmlBaseDoc (chain : List IRI) : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "base" [a "href" (td ++ "xhtmlWithBaseElement")] [],
       xh "title" [] [txt "XHTML document with a base element"]],
     xh "body" [] [xh "p" [] [xh "a" [a "rel" "transformation", a "href" "whichdir.xsl"] [txt "whichdir.xsl"]]]]
    chain

/-- `xhtmlWithBaseElement-output`. -/
def htmlWithBaseOut : Graph :=
  [⟨.iri (td ++ "xhtmlWithBaseElement"), .iri rdfsComment, .plain "Transformed by stylesheet from /2001/sw/grddl-wg/td/" ""⟩]

/-- `#htmlbase1`: the `base` element decides both the transformation's IRI and the base of the
result. -/
theorem test_htmlbase1 :
    mergedIsoBy (webBase [(td ++ "base/xhtmlWithBaseElement", ⟨"text/html", htmlBaseDoc [td ++ "base/xhtmlWithBaseElement"]⟩)])
      {} 0 (td ++ "base/xhtmlWithBaseElement") id htmlWithBaseOut = true := by decide +kernel

/-- `#htmlbase3`: the same document reached by a redirect gives the same result. -/
theorem test_htmlbase3 :
    mergedIsoBy (webBase [(td ++ "xhtmlWithBaseElement", ⟨"text/html", htmlBaseDoc [td ++ "xhtmlWithBaseElement", td ++ "base/xhtmlWithBaseElement"]⟩)])
      {} 0 (td ++ "xhtmlWithBaseElement") id htmlWithBaseOut = true := by decide +kernel

/-! ## Multiple representations (`#multipleRepresentations`, 2, 3) -/

/-- Two representations of one resource, an XHTML one using `#rule_tlrel` and an SVG one using
`#rule_GRDDL_transformation` (contents reduced to the GRDDL markup). -/
def multiWeb (reps : List Rep) : Web where
  res := simpleR
  reps := table [(td ++ "multipleRepresentations", reps),
                 (td ++ "h.xsl", [xmlRep (xslDoc "h")]), (td ++ "s.xsl", [xmlRep (xslDoc "s")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("h", valueOut "html"), ("s", valueOut "svg")] (fun _ _ => none)
  other := fun _ _ => none

/-- The XHTML representation. -/
def multiHtml : Rep :=
  ⟨"text/html", mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "link" [a "rel" "transformation", a "href" "h.xsl"] []]] [td ++ "multipleRepresentations"]⟩

/-- The SVG representation. -/
def multiSvg : Rep :=
  ⟨"image/svg+xml", mkDoc ⟨"http://www.w3.org/2000/svg", "svg"⟩ [gtx "s.xsl"] [] [td ++ "multipleRepresentations"]⟩

/-- `#multipleRepresentations3`: "This GRDDL result is the merge of the previous two": an
agent that retrieves both representations computes the merge of the two single-representation
results. -/
theorem test_multipleRepresentations :
    mergedIsoBy (multiWeb [multiHtml]) {} 0 (td ++ "multipleRepresentations") id
      [⟨.bnode 0, .iri rdfValue, .plain "html" ""⟩] = true ∧
    mergedIsoBy (multiWeb [multiSvg]) {} 0 (td ++ "multipleRepresentations") id
      [⟨.bnode 0, .iri rdfValue, .plain "svg" ""⟩] = true ∧
    mergedIsoBy (multiWeb [multiHtml, multiSvg]) {} 0 (td ++ "multipleRepresentations") id
      [⟨.bnode 0, .iri rdfValue, .plain "html" ""⟩, ⟨.bnode 1, .iri rdfValue, .plain "svg" ""⟩] = true := by
  decide +kernel

/-- Retrieving both representations loses none of the single-representation results
(`IsResult.mono`). -/
theorem multi_extends : (multiWeb [multiHtml]).Extends (multiWeb [multiHtml, multiSvg]) := by
  refine ⟨rfl, rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun ir => ?_⟩
  by_cases h : ir = td ++ "multipleRepresentations"
  · subst h; exact ⟨[multiSvg], rfl⟩
  · refine ⟨[], ?_⟩
    have h' : (td ++ "multipleRepresentations" == ir) = false := by
      simpa [beq_iff_eq] using fun e => h e.symm
    simp only [multiWeb, table, List.append_nil, List.find?, h']

/-! ## `#unknown-media-type` and `#error1` (informative) -/

/-- `#unknown-media-type`: a transformation whose output the agent cannot parse; the agent
computes no result. (The test's expected output is the empty graph, `empty.rdf`; the rules
of the Recommendation derive no result here, Observation 9.) -/
def webUnknown : Web where
  res := simpleR
  reps := table [(td ++ "unknown-media-type.xml", [xmlRep (mkDoc ⟨"http://example.org/", "doc"⟩ [gtx "unknown.xsl"] [] [td ++ "unknown-media-type.xml"])]),
                 (td ++ "unknown.xsl", [xmlRep (xslDoc "unknown")])]
  rdfParse := toyRdfParse simpleR
  xslt := xsltOf [("unknown", { name := ⟨"", "x-no-such-type"⟩, attrs := [], children := [] })] (fun _ _ => none)
  other := fun _ _ => none

theorem test_unknown_media_type : agentMerged webUnknown {} 0 (td ++ "unknown-media-type.xml") = none := by
  decide +kernel

/-! ## Security tests (informative) -/

/-- The operations used by `#security1` (document('file:...')), `#security2`
(document('http:...')), `#security3` (xsl:result-document), `#security4` (document(...
unparsed-text(...))), `#security6` (Saxon `system-property` extension). -/
def securityTestOps : List (String × List XsltOp) :=
  [("security1", [.document]), ("security2", [.document]), ("security3", [.resultDocument]),
   ("security4", [.document, .unparsedText]), ("security6", [.extension "saxon:system-property"])]

/-- Each security test uses an operation that the strict sandbox disables, so the sandboxed
processor refuses to run it (`sandboxed_refuses`). -/
theorem security_tests_refused :
    securityTestOps.all (fun (_, ops) => ops.any fun op => !(Sandbox.strict 1000 1000).enabled op) = true := by
  decide +kernel

/-- `#security1` to `#security4` use operations Section 8 lists as dangerous. -/
theorem security_tests_dangerous :
    (securityTestOps.take 4).all (fun (_, ops) => ops.any XsltOp.Dangerous) = true := by decide

end Owl2Verify.SemWeb.Full.Grddl.Tests
