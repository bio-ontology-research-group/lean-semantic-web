import LeanSemanticWeb.Specs.Grddl.Tests
/-!
  LeanSemanticWeb.Specs.Grddl.DefectProofs

  Statements of audit defects GRDDL-O1, O3, O5, O7, O8 over the existing translation.
-/

namespace LeanSemanticWeb.Specs.Grddl.DefectProofs

open LeanSemanticWeb.Specs.Grddl LeanSemanticWeb.Specs.Grddl.TestKit
open LeanSemanticWeb.Specs.Grddl.Tests

/-! ## GRDDL-O1: the `#rule_tlrel` mechanical rule has an unclosed predicate -/

/-- Section 4, `#rule_tlrel`, mechanical rule: the XPath string exactly as printed. -/
def tlrelXPath : String :=
  ".//*[namespace-uri()=\"http://www.w3.org/1999/xhtml\" and\n        (local-name() = \"a\"\n         or local-name() = \"link\")"

/-- Helper defined here (not part of the module): the bracket depth `[` / `]` and parenthesis
depth `(` / `)` of an XPath string outside string literals, or `none` if a closer comes
before its opener. -/
def depths : List Char → Bool → Int → Int → Option (Int × Int)
  | [], _, b, p => some (b, p)
  | c :: cs, inStr, b, p =>
    if c == '"' then depths cs (!inStr) b p
    else if inStr then depths cs inStr b p
    else if c == '[' then depths cs inStr (b + 1) p
    else if c == ']' then (if b ≤ 0 then none else depths cs inStr (b - 1) p)
    else if c == '(' then depths cs inStr b (p + 1)
    else if c == ')' then (if p ≤ 0 then none else depths cs inStr b (p - 1))
    else depths cs inStr b p

/-- GRDDL-O1, Section 4: the printed XPath of the `#rule_tlrel` mechanical rule opens one `[`
that is never closed (parentheses are balanced), so it is not a well-formed XPath expression.
Uses the helper `depths` defined in this file. -/
theorem grddl_o1_tlrel_xpath_unclosed :
    depths tlrelXPath.toList false 0 0 = some (1, 0) := by decide +kernel

/-- GRDDL-O1: with the missing `]` appended the string is balanced (the intended reading). -/
theorem grddl_o1_tlrel_xpath_repaired :
    depths (tlrelXPath ++ "]").toList false 0 0 = some (0, 0) := by decide +kernel

/-! ## GRDDL-O3: two base functions in the two mechanical rules -/

/-- Helper defined here: the `fn:base-uri` reading of `#rule_metadata_profile_name`'s
mechanical rule (`?E fn:base-uri ?BASE`). XPath's `base-uri` knows `xml:base` and the document
URI only, not the XHTML `base` element: it starts at the entity base (not `Doc.contentBase`). -/
def profileNamesFnBaseUri (r : Resolver) (d : Doc) : List IRI :=
  if d.IsXhtml then
    let rootB := xmlBaseStep r d.entityBase d.attrs
    (childElems d.children).flatMap fun (q, as, _) =>
      if isXhtml q "head" then
        match attrValue as ⟨"", "profile"⟩ with
        | some v => (spaceTokens v).map (r.resolve (xmlBaseStep r rootB as))
        | none => []
      else []
  else []

/-- An XHTML document retrieved at `http://w.example/doc` whose head has a relative profile
name `p` and a `base` element with `href="http://b.example/"`. -/
def o3Doc : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "p"] [xh "base" [a "href" "http://b.example/"] []],
     xh "body" [] [xh "a" [a "rel" "transformation", a "href" "t.xsl"] []]]
    ["http://w.example/doc"]

/-- GRDDL-O3, Section 4: for one document, the `fn:base-uri` reading of the profile-name rule
gives `http://w.example/p`, while the module's reading (same base as the `gspec:htmlBase` of
`#rule_tlrel`, including the `base` element) gives `http://b.example/p`: the two rules'
"base IRI of E" differ. Uses the helper `profileNamesFnBaseUri`. -/
theorem grddl_o3_profile_base_differs :
    profileNamesFnBaseUri simpleR o3Doc = ["http://w.example/p"] ∧
    profileNames simpleR o3Doc = ["http://b.example/p"] ∧
    profileNamesFnBaseUri simpleR o3Doc ≠ profileNames simpleR o3Doc := by
  decide +kernel

/-- GRDDL-O3, Section 4: in the same document the `#rule_tlrel` link `t.xsl` is resolved with
the `base` element (when the document carries the GRDDL profile), so with the `fn:base-uri`
reading a `base` element would move link targets but not profile names. -/
theorem grddl_o3_link_uses_base_element :
    tlrelTransformations simpleR
      (mkDoc ⟨xhtmlNs, "html"⟩ []
        [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
           [xh "base" [a "href" "http://b.example/"] []],
         xh "body" [] [xh "a" [a "rel" "transformation", a "href" "t.xsl"] []]]
        ["http://w.example/doc"]) = ["http://b.example/t.xsl"] := by
  decide +kernel

/-! ## GRDDL-O5: `transformationProperty` marked functional -/

/-- GRDDL-O5, Section 9: the vocabulary markup of the module gives `transformationProperty`
the class `functionalProperty`, but `HasTP` (the prose reading: "at least one
transformationProperty") lets a transformation with one representation have two distinct
properties `xsltRep tx 0` and `other tx`; so the property is not functional in the model.
Depends on the module's encoding of properties as `TPId`. -/
theorem grddl_o5_not_functional (W : Web) (tx : IRI) (h : 0 < (W.reps tx).length) :
    VTerm.transformationProperty.kind = .functionalProperty ∧
    HasTP W tx (.xsltRep tx 0) ∧ HasTP W tx (.other tx) ∧
    TPId.xsltRep tx 0 ≠ TPId.other tx := by
  refine ⟨rfl, ⟨rfl, h⟩, rfl, ?_⟩
  intro h'; cases h'

/-! ## GRDDL-O7: loopx3 expected output (existing) -/

/-- GRDDL-O7, test cases `loopx3`/`loopx`: existing theorem; the saved expected outputs list
`one.xsl`, and no computed graph at depth 0 to 4 contains that triple. -/
theorem grddl_o7_existing :
    [0, 1, 2, 3, 4].all (fun n =>
      (agentResults webLoop noLoop n [] (td ++ "loopx")).all fun G =>
        !G.contains (nsT (td ++ "one.xsl"))) = true :=
  test_loopx3_file_mismatch

/-! ## GRDDL-O8: `https` base element against `http` expected output -/

/-- `base/xhtmlWithBaseElement` as served today: the `base` element's `href` is `https:`. -/
def htmlBaseDocHttps (chain : List IRI) : Doc :=
  mkDoc ⟨xhtmlNs, "html"⟩ []
    [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"]
      [xh "base" [a "href" ("https://www.w3.org/2001/sw/grddl-wg/td/xhtmlWithBaseElement")] [],
       xh "title" [] [txt "XHTML document with a base element"]],
     xh "body" [] [xh "p" [] [xh "a" [a "rel" "transformation", a "href" "whichdir.xsl"] [txt "whichdir.xsl"]]]]
    chain

/-- The web of `test_htmlbase1`, plus the `https` copy of `whichdir.xsl` (so the transformation
can be found at its `https` address). -/
def webHttps : Web :=
  let W := webBase [(td ++ "base/xhtmlWithBaseElement",
    ⟨"text/html", htmlBaseDocHttps [td ++ "base/xhtmlWithBaseElement"]⟩)]
  { W with reps := fun i =>
      if i == "https://www.w3.org/2001/sw/grddl-wg/td/whichdir.xsl"
      then [xmlRep (xslDoc "whichdir-td")] else W.reps i }

/-- GRDDL-O8, test `htmlbase1`: with the `base` element as served (`https`), the agent's result
is no longer isomorphic to the expected `xhtmlWithBaseElement-output` (subject `http://...`);
it is isomorphic to the same graph with an `https` subject. Compare `test_htmlbase1`. -/
theorem grddl_o8_https_base_breaks_expected_output :
    mergedIsoBy webHttps {} 0 (td ++ "base/xhtmlWithBaseElement") id htmlWithBaseOut = false ∧
    mergedIsoBy webHttps {} 0 (td ++ "base/xhtmlWithBaseElement") id
      [⟨.iri "https://www.w3.org/2001/sw/grddl-wg/td/xhtmlWithBaseElement", .iri rdfsComment,
        .plain "Transformed by stylesheet from /2001/sw/grddl-wg/td/" ""⟩] = true := by
  decide +kernel

end LeanSemanticWeb.Specs.Grddl.DefectProofs
