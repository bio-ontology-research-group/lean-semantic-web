import Owl2Verify.SemWeb.Full.Powder.Theorems

/-!
# POWDER Formal Semantics: the document's examples and the checks built on them

Expected values are transcribed from FORMAL (regular expressions copied mechanically from the
saved text of the Recommendation).  Where the document's example differs from what its own
algorithm text produces, both are stated: the check shows the difference, and the coverage
file records it as an observation.
-/

namespace Owl2Verify.SemWeb.Full.Powder.ExamplesFormal

open Owl2Verify.SemWeb.Full.Powder

/-! ## Helpers -/

/-- Same set of statements (order and repetition ignored). -/
def sameSet (a b : List SAxiom) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- Every statement of `a` occurs in `b`. -/
def subsetOf (a b : List SAxiom) : Bool := a.all (b.contains ·)

def exV (s : String) : String := "http://example.org/vocab#" ++ s
def ds (n : Nat) : CName := .node ("descriptorset_" ++ toString n)
def ts (n : Nat) : CName := .node ("tagset_" ++ toString n)

/-- The namespace written in the examples' `rdf:datatype` attributes. -/
def xsdDatatypesString : String := "http://www.w3.org/2001/XMLSchema-datatypes#string"

mutual
def CE.mapV (f : Value → Value) : CE → CE
  | .named c => .named c
  | .hasValue p v => .hasValue p (f v)
  | .inter es => .inter (CE.mapVList f es)
  | .union es => .union (CE.mapVList f es)
  | .compl e => .compl (CE.mapV f e)
  | .someDT p q => .someDT p q
def CE.mapVList (f : Value → Value) : List CE → List CE
  | [] => []
  | e :: es => CE.mapV f e :: CE.mapVList f es
end

/-- Replace the datatype IRI `...XMLSchema-datatypes#string` of the examples by `xsd:string`. -/
def fixDt (a : SAxiom) : SAxiom :=
  let f : Value → Value := fun
    | .typed s dt => if dt == xsdDatatypesString then .typed s xsdString else .typed s dt
    | v => v
  match a with
  | .equiv c e => .equiv c (CE.mapV f e)
  | .sub c e => .sub c (CE.mapV f e)
  | a => a

/-- Literal as written in the examples. -/
def exLit (r : String) : Value := .typed r xsdDatatypesString

/-! ## FORMAL 4.1 -/

/-- FORMAL 4.1: `<includehosts>example.com example.org </includehosts>` gives the variable
`(example\.com|example\.org)` (seen inside the example regular expression). -/
theorem formal41_list : listToRegex "example.com example.org " = "(example\\.com|example\\.org)" := by
  decide +kernel

/-- FORMAL 4.1: the full restriction value of the example. -/
theorem formal41_restriction :
    constraintToBase asciiParams (.list .include .hosts "example.com example.org ") =
      [.regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.com|example\\.org)(\\:([0-9]+))?\\/"] := by
  decide +kernel

/-- FORMAL 4.2 (first example): the POWDER-BASE string printed there has `(:([0-9]+))?` where
Table 3 has `(\:([0-9]+))?`; the transformation follows Table 3. -/
theorem formal42_text_differs :
    constraintToBase asciiParams (.list .include .hosts "example.com example.org") ≠
      [.regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.com|example\\.org)(:([0-9]+))?\\/"] := by
  decide +kernel

/-! ## Example 4-1 -/

def ex41 : IriSet := [.list .include .hosts "example.com example.org",
  .list .include .ports "80 8080 8081 8082"]

/-- Example 4-1, POWDER to POWDER-BASE. -/
theorem example41 : irisetToBase asciiParams ex41 =
    [.regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.com|example\\.org)(\\:([0-9]+))?\\/",
     .regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)*[^\\:\\/\\?\\#\\@]+\\:(80|8080|8081|8082)\\/"] := by
  decide +kernel

/-! ## Example 4-2 (FORMAL 4.2.1) -/

def ex42 : IriSet := [.list .include .hosts "example.org",
  .querycontains .include "id=123456&group=abcdefg" none]

/-- Example 4-2: the host regex is as printed; the two query regexes follow the algorithm text
(`d` and `q` inserted as they are), which leaves `&` unescaped where the example writes `\&`. -/
theorem example42 : irisetToBase asciiParams ex42 =
    [.regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org)(\\:([0-9]+))?\\/",
     .regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*&)?id=123456(&|$)",
     .regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*&)?group=abcdefg(&|$)"] := by
  decide +kernel

theorem example42_differs_from_printed : irisetToBase asciiParams ex42 ≠
    [.regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org)(\\:([0-9]+))?\\/",
     .regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*\\&)?id=123456(\\&|$)",
     .regex .include "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*\\&)?group=abcdefg(\\&|$)"] := by
  decide +kernel

/-- The printed and the algorithmic query regexes accept the same IRIs on the 2.1.2-style
examples (lenient engine): `\&` and `&` both denote the ampersand. -/
theorem example42_same_meaning :
    (lenientEngine.matchesRe "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*\\&)?id=123456(\\&|$)" "http://www.example.org/a?group=abcdefg&id=123456",
     lenientEngine.matchesRe "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]*)(\\:([0-9]+))?\\/[^\\?\\#]*\\?([^\\#]*&)?id=123456(&|$)" "http://www.example.org/a?group=abcdefg&id=123456") = (true, true) := by
  decide +kernel

/-! ## Example 4-3 (FORMAL 4.2.2) -/

/-- Example 4-3 by the algorithm of 4.2.2: `p` becomes `\:8080` ("else let p be \:p"). -/
theorem example43 : iriPatternRegex "http://*.example.org:8080" =
    some "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)+example.org\\:8080" := by
  decide +kernel

/-- The string printed in Example 4-3 lacks the backslash before `:8080`. -/
theorem example43_differs_from_printed :
    iriPatternRegex "http://*.example.org:8080" ≠
      some "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)+example.org:8080" := by
  decide +kernel

/-- "the IRI set defined here is 'all resources on all subdomains of example.org (but not on
example.org) accessed via HTTP through port 8080'" — but the expression has no boundary after
the host or port (lenient engine). -/
theorem example43_meaning :
    (lenientEngine.matchesRe "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)+example.org\\:8080" "http://www.example.org:8080/",
     lenientEngine.matchesRe "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)+example.org\\:8080" "http://example.org:8080/",
     lenientEngine.matchesRe "^http\\:\\/\\/([^\\:\\/\\?\\#\\@]+\\.)+example.org\\:8080" "http://www.example.org:80800/") =
    (true, false, true) := by
  decide +kernel

/-! ## Example 4-4: POWDER → POWDER-BASE → POWDER-S -/

def colorP : String := exV "color"
def shapeP : String := exV "shape"
def finishP : String := exV "finish"

def ex44 : Doc where
  attributions := [[.issuedby "http://authority.example.org/company.rdf#me",
    .issued "2007-12-14T00:00:00"]]
  items := [.dr {
    irisets := [[.list .include .hosts "example.com example.org",
      .list .exclude .ports "8080 8081 8082"]]
    descriptorsets := [{ items := [.prop colorP (.plain "red" none), .prop shapeP (.plain "square" none),
      .displaytext "Everything on example.org and example.com is red and square" none,
      .displayicon "http://example.org/icon.png"] }] }]

def ex44HostRe : String :=
  "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.com|example\\.org)(\\:([0-9]+))?\\/"
def ex44PortRe : String :=
  "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)*[^\\:\\/\\?\\#\\@]+\\:(8080|8081|8082)\\/"

def ex44BaseIriset : IriSet := [.regex .include ex44HostRe, .regex .exclude ex44PortRe]

/-- The POWDER-BASE document of Example 4-4. -/
def ex44Base : Doc := { ex44 with items := [.dr { (match ex44.items with
    | [.dr r] => r | _ => { irisets := [] }) with irisets := [ex44BaseIriset] }] }

/-- Example 4-4, first step: exactly the printed POWDER-BASE document. -/
theorem example44_base : toBase asciiParams ex44 = ex44Base := by decide +kernel

/-- Example 4-4, POWDER-S as printed (lines 8-48), with the literal datatype written there. -/
def ex44S : List SAxiom :=
  [ .ontAnnot (wdrs "issuedby") (.res "http://authority.example.org/company.rdf#me"),
    .ontAnnot (wdrs "issued") (.plain "2007-12-14" none),
    .equiv (irisetName 1) (.inter [.hasValue matchesP (exLit ex44HostRe),
      .hasValue notmatchesP (exLit ex44PortRe)]),
    .sub (ds 1) (.inter [.hasValue colorP (.plain "red" none), .hasValue shapeP (.plain "square" none)]),
    .annot (ds 1) (wdrs "text") (.plain "Everything on example.org and example.com is red and square" none),
    .annot (ds 1) (wdrs "logo") (.res "http://example.org/icon.png"),
    .sub (irisetName 1) (.named (ds 1)) ]

/-- The printed POWDER-S with `xsd:string` as datatype and the `issued` value of the input. -/
def ex44SFixed : List SAxiom :=
  (ex44S.map fixDt).map fun
    | .ontAnnot p (.plain "2007-12-14" none) => .ontAnnot p (.plain "2007-12-14T00:00:00" none)
    | a => a

/-- The printed POWDER-S, corrected in the two places, written out. -/
def ex44SCorrected : List SAxiom :=
  [ .ontAnnot (wdrs "issuedby") (.res "http://authority.example.org/company.rdf#me"),
    .ontAnnot (wdrs "issued") (.plain "2007-12-14T00:00:00" none),
    .equiv (irisetName 1) (.inter [.hasValue matchesP (reLit ex44HostRe),
      .hasValue notmatchesP (reLit ex44PortRe)]),
    .sub (ds 1) (.inter [.hasValue colorP (.plain "red" none), .hasValue shapeP (.plain "square" none)]),
    .annot (ds 1) (wdrs "text") (.plain "Everything on example.org and example.com is red and square" none),
    .annot (ds 1) (wdrs "logo") (.res "http://example.org/icon.png"),
    .sub (irisetName 1) (.named (ds 1)) ]

theorem example44_corrected : (ex44SFixed == ex44SCorrected) = true := by decide +kernel

/-- Example 4-4, second step: the transform differs from the printed POWDER-S ... -/
theorem example44_S_differs : (toS ex44Base == ex44S) = false := by decide +kernel

/-- ... only in the datatype IRI and in the `issued` value (`2007-12-14T00:00:00` in the input,
`2007-12-14` in the printed output). -/
theorem example44_S_fixed : (toS ex44Base == ex44SCorrected) = true := by decide +kernel

/-- Example 4-4, semantics: under the semantic extension (lenient engine), any interpretation
satisfying the POWDER-S document makes `http://www.example.com/foo`, if that is the resource's
only name, red. -/
theorem example44_entails {D : Type} (I : Interp D) (pat : String → String → Bool)
    (hSE : SE lenientEngine I) (hsat : satDoc I pat ex44SCorrected)
    (hu : UniqueName I "http://www.example.com/foo") :
    I.IEXT (I.IS colorP) (I.IS "http://www.example.com/foo") (I.val (.plain "red" none)) := by
  have hEq := hsat _ (.tail _ (.tail _ (.head _)))
  have hSub2 := hsat _ (.tail _ (.tail _ (.tail _ (.head _))))
  have hSub1 := hsat _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have hin : ext I pat (irisetCE ex44BaseIriset) (I.IS "http://www.example.com/foo") :=
    (iriset_ext_iff hSE hu ex44BaseIriset (by decide +kernel)).2 (by decide +kernel)
  have hc := (sat_equiv hEq _).2 hin
  have hd := sat_sub hSub1 hc
  have hx := sat_sub hSub2 hd
  rw [ext_inter, extAll_cons, ext_hasValue] at hx
  exact hx.1

/-- The same document read with the regular-expression syntax FORMAL 1.1 actually names
(XQuery 7.6.1, strict escapes): the template is not a well-formed regular expression ... -/
theorem example44_strict_invalid : strictSyntax ex44HostRe = .invalid := by decide +kernel

/-- ... because it uses escapes that are not XSD `SingleCharEsc` (`\:`, `\/`, `\#`, `\@`). -/
theorem example44_nonXsdEscape : hasNonXsdEscape ex44HostRe.toList = true := by decide +kernel

/-- Consequently, under the semantic extension with the strict engine, the IRI set class of
Example 4-4 is empty: nothing is described. -/
theorem example44_strict_empty {D : Type} (I : Interp D) (pat : String → String → Bool)
    (hSE : SE strictEngine I) (x : D) : ¬ ext I pat (irisetCE ex44BaseIriset) x := by
  intro h
  rw [irisetCE] at h
  simp only [ex44BaseIriset, List.filterMap_cons, restrOf, List.filterMap_nil, ext_inter,
    extAll_cons] at h
  exact (illformed_empty hSE (by decide +kernel) x).1 h.1

/-! ## Examples 3-1 to 3-12: descriptor and tag sets, multiple DRs, ordered lists -/

/-- A DR with one IRI set and one anonymous descriptor set. -/
def dr1 (s : IriSet) (items : List Descriptor) : DR := ⟨[s], [{ items := items }], []⟩

/-- A descriptor set with an `xml:id`. -/
def dsId (i : String) (items : List Descriptor) : DescriptorSet := { xmlId := some i, items := items }

/-- Stand-in for an elided IRI set ("all resources specified by <iriset>.1.</iriset>"). -/
def stub (n : String) : IriSet := [.regex .include n]

def ex31 : Doc where
  attributions := [[.issuedby "http://example.org/me"]]
  items := [.dr {
    irisets := [stub "…"]
    descriptorsets := [{ items := [.prop finishP (.res (exV "shiny")), .prop shapeP (.plain "square" none)] }]
    tagsets := [⟨[.tag "red", .tag "light"]⟩] }]

/-- Example 3-2 (class axioms). -/
def ex32 : List SAxiom :=
  [ .equiv (irisetName 1) (irisetCE (stub "…")),
    .sub (ds 1) (.inter [.hasValue finishP (.res (exV "shiny")), .hasValue shapeP (.plain "square" none)]),
    .sub (ts 1) (.inter [.hasValue (wdrs "tag") (.plain "red" none), .hasValue (wdrs "tag") (.plain "light" none)]),
    .sub (irisetName 1) (.named (ds 1)),
    .sub (irisetName 1) (.named (ts 1)) ]

theorem example32 : sameSet ((toS ex31).filter (fun | .ontAnnot _ _ => false | _ => true)) ex32 = true := by
  decide +kernel

def ex33 : Doc where
  attributions := [[.issuedby "http://example.org/me"]]
  items := [.dr {
    irisets := [stub ".1.", stub ".2."]
    descriptorsets := [{ xmlId := some "silver", items := [.prop finishP (.res (exV "shiny"))] }] }]

/-- Example 3-4: two IRI sets, one descriptor set with `xml:id` (becomes `rdf:ID="silver"`). -/
def ex34 : List SAxiom :=
  [ .equiv (irisetName 1) (irisetCE (stub ".1.")),
    .equiv (irisetName 2) (irisetCE (stub ".2.")),
    .sub (.iri "#silver") (.inter [.hasValue finishP (.res (exV "shiny"))]),
    .sub (irisetName 1) (.named (.iri "#silver")),
    .sub (irisetName 2) (.named (.iri "#silver")) ]

theorem example34 : sameSet ((toS ex33).filter (fun | .ontAnnot _ _ => false | _ => true)) ex34 = true := by
  decide +kernel

def ex35 : Doc where
  attributions := [[.issuedby "http://example.org/me"]]
  items := [.dr (dr1 (stub ".1.") [.prop shapeP (.plain "square" none)]),
            .dr (dr1 (stub ".2.") [.prop finishP (.res (exV "shiny"))])]

/-- Example 3-6: two DRs, simultaneously asserted. -/
def ex36 : List SAxiom :=
  [ .equiv (irisetName 1) (irisetCE (stub ".1.")),
    .sub (ds 1) (.inter [.hasValue shapeP (.plain "square" none)]),
    .sub (irisetName 1) (.named (ds 1)),
    .equiv (irisetName 2) (irisetCE (stub ".2.")),
    .sub (ds 2) (.inter [.hasValue finishP (.res (exV "shiny"))]),
    .sub (irisetName 2) (.named (ds 2)) ]

theorem example36 : sameSet ((toS ex35).filter (fun | .ontAnnot _ _ => false | _ => true)) ex36 = true := by
  decide +kernel

def ex37 : Doc where
  attributions := [[.issuedby "http://example.org/me"]]
  items := [.ol [
    dr1 (stub ".1.") [.prop shapeP (.plain "square" none)],
    dr1 (stub ".2.") [.prop shapeP (.plain "round" none)],
    dr1 (stub ".3.") [.prop shapeP (.plain "triangular" none)]]]

/-- Examples 3-8 and 3-8b: the ordered list, with the `_not` classes as unions of
`notmatchesregex` restrictions; no `iriset_3_not`. -/
def ex38 : List SAxiom :=
  [ .equiv (irisetName 1) (irisetCE (stub ".1.")),
    .equiv (irisetNotName 1) (.union [.hasValue notmatchesP (reLit ".1.")]),
    .sub (ds 1) (.inter [.hasValue shapeP (.plain "square" none)]),
    .sub (irisetName 1) (.named (ds 1)),
    .equiv (irisetName 2) (.inter [irisetCE (stub ".2."), .named (irisetNotName 1)]),
    .equiv (irisetNotName 2) (.union [.hasValue notmatchesP (reLit ".2.")]),
    .sub (ds 2) (.inter [.hasValue shapeP (.plain "round" none)]),
    .sub (irisetName 2) (.named (ds 2)),
    .equiv (irisetName 3) (.inter [irisetCE (stub ".3."), .named (irisetNotName 1), .named (irisetNotName 2)]),
    .sub (ds 3) (.inter [.hasValue shapeP (.plain "triangular" none)]),
    .sub (irisetName 3) (.named (ds 3)) ]

theorem example38 : sameSet ((toS ex37).filter (fun | .ontAnnot _ _ => false | _ => true)) ex38 = true := by
  decide +kernel

/-- Example 3-10: `typeof` is intersected with the property restrictions. -/
theorem example310 :
    (setAxioms false (ds 1) [.typeof (exV "Conformance_Class"), .prop shapeP (.plain "square" none)] ==
      [.sub (ds 1) (.inter [.named (.iri (exV "Conformance_Class")), .hasValue shapeP (.plain "square" none)])]) = true := by
  decide +kernel

/-- FORMAL 3.2.2 "If used directly, the rdf:type property will be treated in the same way as
the typeof element". -/
theorem rdftype_same_as_typeof :
    (setAxioms false (ds 1) [.prop rdfType (.res (exV "C"))] ==
      setAxioms false (ds 1) [.typeof (exV "C")]) = true := by
  decide +kernel

/-- Example 3-11: an external descriptor set is used directly in the sub-class assertion. -/
theorem example311 :
    subsetOf [.sub (irisetName 1) (.named (.iri "http://remote.example.org/powder2.xml#d1"))]
      (toS ⟨[[.issuedby "http://example.org/me"]], [],
             [.dr ⟨[stub ".1."], [{ src := some "http://remote.example.org/powder2.xml#d1" }], []⟩]⟩) = true := by
  decide +kernel

def ex312Items : List Descriptor :=
  [.label "Tags for the London landmark" none, .tag "London", .tag "Swiss Re", .tag "gherkin",
   .seealso "http://encyclopaedia.example.com/gherkin.html", .seealso "http://photo.example.com/gherkin.jpg",
   .comment "Tags are linked to specific resources that contextualize them" none]

/-- Example 3-12 as printed: the restrictions are on `http://www.w3.org/2007/05/powder#tag`. -/
def ex312Printed (tagP : String) : List SAxiom :=
  [ .annot (ts 1) rdfsLabel (.plain "Tags for the London landmark" none),
    .sub (ts 1) (.inter [.hasValue tagP (.plain "London" none), .hasValue tagP (.plain "Swiss Re" none),
      .hasValue tagP (.plain "gherkin" none)]),
    .annot (ts 1) rdfsSeeAlso (.res "http://encyclopaedia.example.com/gherkin.html"),
    .annot (ts 1) rdfsSeeAlso (.res "http://photo.example.com/gherkin.jpg"),
    .annot (ts 1) rdfsComment (.plain "Tags are linked to specific resources that contextualize them" none) ]

/-- The text of 3.3 says `wdrs:tag`; the printed Example 3-12 uses the `wdr` namespace. -/
theorem example312 :
    (sameSet (tagListAxioms {} [⟨ex312Items⟩]).1 (ex312Printed (nsWdr ++ "tag")),
     sameSet (tagListAxioms {} [⟨ex312Items⟩]).1 (ex312Printed (wdrs "tag"))) = (false, true) := by
  decide +kernel

/-- Example 4-5: direct descriptions get `rdf:ID` classes and no IRI-set subsumption. -/
theorem example45 :
    sameSet (toS ⟨[[.issuedby "http://example.org/me"]], [],
                   [.descriptorset (dsId "square"
                     [.prop finishP (.res (exV "shiny")), .prop shapeP (.plain "square" none)])]⟩)
      [.ontAnnot (wdrs "issuedby") (.res "http://example.org/me"),
       .sub (.iri "#square") (.inter [.hasValue finishP (.res (exV "shiny")), .hasValue shapeP (.plain "square" none)])] = true := by
  decide +kernel

/-! ## Example 4-6: abouthosts -/

def ex46 : Doc where
  attributions := [[.issuedby "http://authority.example.org/company.rdf#me", .abouthosts "example.org example.com"]]
  items := [
    .dr (dr1 [.list .include .hosts "square.example.org"] [.prop shapeP (.plain "square" none)]),
    .dr (dr1 [.list .include .hosts "round.example.com"] [.prop shapeP (.plain "round" none)]),
    .descriptorset (dsId "silver" [.prop finishP (.res (exV "shiny")), .prop shapeP (.plain "square" none)])]

/-- Example 4-6, POWDER-BASE: the aboutregex is as printed (line 3). -/
theorem example46_base :
    (toBase asciiParams ex46).aboutregex =
      some "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org|example\\.com)(\\:([0-9]+))?\\/" := by
  decide +kernel

def ex46About : String :=
  "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org|example\\.com)(\\:([0-9]+))?\\/"

/-- Example 4-6, POWDER-S class axioms with the aboutset intersected into every descriptor set
class; the printed `aboutset` regex says `example\.net` instead of `example\.com` (line 18). -/
def ex46S (aboutRe : String) : List SAxiom :=
  [ .equiv aboutsetName (.inter [.hasValue matchesP (reLit aboutRe)]),
    .equiv (irisetName 1) (.inter [.hasValue matchesP (reLit "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(square\\.example\\.org)(\\:([0-9]+))?\\/")]),
    .sub (ds 1) (.inter [.named aboutsetName, .hasValue shapeP (.plain "square" none)]),
    .sub (irisetName 1) (.named (ds 1)),
    .equiv (irisetName 2) (.inter [.hasValue matchesP (reLit "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(round\\.example\\.com)(\\:([0-9]+))?\\/")]),
    .sub (ds 2) (.inter [.named aboutsetName, .hasValue shapeP (.plain "round" none)]),
    .sub (irisetName 2) (.named (ds 2)),
    .sub (.iri "#silver") (.inter [.named aboutsetName, .hasValue finishP (.res (exV "shiny")), .hasValue shapeP (.plain "square" none)]) ]

theorem example46_S :
    (sameSet ((powderToS asciiParams ex46).filter (fun | .ontAnnot _ _ => false | _ => true))
        (ex46S "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.org|example\\.net)(\\:([0-9]+))?\\/"),
     sameSet ((powderToS asciiParams ex46).filter (fun | .ontAnnot _ _ => false | _ => true))
        (ex46S ex46About)) = (false, true) := by
  decide +kernel

/-! ## Examples 2-1 and 2-2: attribution -/

/-- Example 2-1: generic attribution children become ontology annotations; the printed output
gives `ex:property3` the value of `ex:property2` (`http://example.org/foo.rdf#frag`) instead of
its own `src` (`http://example.com/bar.rdf#frag`). -/
theorem example21 :
    (toS ⟨[[.other (exV "property1") (.plain "value" none),
          .other (exV "property2") (.res "http://example.org/foo.rdf#frag"),
          .other (exV "property3") (.res "http://example.com/bar.rdf#frag")]], [], []⟩ ==
      [.ontAnnot (exV "property1") (.plain "value" none),
       .ontAnnot (exV "property2") (.res "http://example.org/foo.rdf#frag"),
       .ontAnnot (exV "property3") (.res "http://example.org/foo.rdf#frag")]) = false := by
  decide +kernel

/-- Example 2-2: the attribution elements map one to one; the printed output has `issued`
`2008-12-23T00:00:00` for the input `2007-12-23T00:00:00`. -/
def ex22 : Doc where
  attributions := [[.issuedby "http://example.org/company.rdf#me", .issued "2007-12-23T00:00:00",
    .validfrom "2008-01-01T00:00:00", .validuntil "2008-12-31T23:59:59",
    .certifiedby "http://authority.example/powder.xml", .supportedby "http://service.example.com?id=abc"]]
  items := []

def ex22S (issued : String) : List SAxiom :=
  [ .ontAnnot (wdrs "issuedby") (.res "http://example.org/company.rdf#me"),
    .ontAnnot (wdrs "issued") (.plain issued none),
    .ontAnnot (wdrs "validfrom") (.plain "2008-01-01T00:00:00" none),
    .ontAnnot (wdrs "validuntil") (.plain "2008-12-31T23:59:59" none),
    .ontAnnot (wdrs "certifiedby") (.res "http://authority.example/powder.xml"),
    .ontAnnot (wdrs "supportedby") (.res "http://service.example.com?id=abc") ]

theorem example22 :
    (toS ex22 == ex22S "2008-12-23T00:00:00", toS ex22 == ex22S "2007-12-23T00:00:00") = (false, true) := by
  decide +kernel

/-- FORMAL 2.2: `more` becomes `rdfs:seeAlso` of the ontology header. -/
theorem more_seeAlso :
    toS ⟨[], ["http://another.example.com/powder2.xml"], []⟩ ==
      [.ontAnnot rdfsSeeAlso (.res "http://another.example.com/powder2.xml")] := by
  decide +kernel

/-- FORMAL 4.3 test for documents using the extension: Example 4-4's POWDER-S uses it, the
attribution-only Example 2-2 does not. -/
theorem uses_extension : (usesExtension (toS ex44Base), usesExtension (toS ex22)) = (true, false) := by
  decide +kernel

/-! ## A model in which one resource has two names (the `owl:sameAs` case) -/

/-- Domain of the model: URI-named resources and literal values. -/
inductive Dom where
  | uri (s : String)
  | lit (v : Value)
  deriving DecidableEq

/-- `u2` is a second name of the resource named `u1`. -/
def nm (u1 u2 : String) (s : String) : Dom := if s = u2 then .uri u1 else .uri s

/-- The right-hand side of FORMAL 4.3 for a given outcome `b` of matching. -/
def rhs (eng : RegexEngine) (u1 u2 : String) (b : Bool) (reg : String) (x : Dom) : Prop :=
  eng.wf reg = true ∧ ∃ u, eng.matchesRe reg u = b ∧ nm u1 u2 u = x

/-- The interpretation: `IEXT` of the two POWDER properties is defined by FORMAL 4.3. -/
def twoNames (eng : RegexEngine) (u1 u2 : String) : Interp Dom where
  IS := nm u1 u2
  LV := .lit
  IEXT p x y :=
    if p = .uri matchesP then ∃ reg, y = .lit (reLit reg) ∧ rhs eng u1 u2 true reg x
    else if p = .uri notmatchesP then ∃ reg, y = .lit (reLit reg) ∧ rhs eng u1 u2 false reg x
    else False
  IC _ _ := False

theorem lit_reLit_inj {a b : String} (h : Dom.lit (reLit a) = Dom.lit (reLit b)) : a = b := by
  injection h with h
  injection h

/-- The model satisfies the semantic extension whenever the second name is not one of the two
POWDER property IRIs. -/
theorem twoNames_SE (eng : RegexEngine) (u1 u2 : String) (h1 : matchesP ≠ u2)
    (h2 : notmatchesP ≠ u2) : SE eng (twoNames eng u1 u2) := by
  intro x reg
  have hm : (twoNames eng u1 u2).IS matchesP = .uri matchesP := by
    simp [twoNames, nm, h1]
  have hn : (twoNames eng u1 u2).IS notmatchesP = .uri notmatchesP := by
    simp [twoNames, nm, h2]
  have hne : (Dom.uri notmatchesP = Dom.uri matchesP) = False := by
    simp [matchesP, notmatchesP, wdrs]
  have key : ∀ (b : Bool) (reg : String) (x : Dom),
      (∃ r, Dom.lit (reLit reg) = Dom.lit (reLit r) ∧ rhs eng u1 u2 b r x) ↔ rhs eng u1 u2 b reg x := by
    intro b reg x
    constructor
    · intro ⟨r, hr, h⟩; rw [lit_reLit_inj hr]; exact h
    · intro h; exact ⟨reg, rfl, h⟩
  have hne' : ¬ (Dom.uri notmatchesP = Dom.uri matchesP) := by rw [hne]; exact id
  constructor
  · rw [hm]; dsimp only [twoNames]; simp only [↓reduceIte]; exact key true reg x
  · rw [hn]; dsimp only [twoNames]; simp only [hne', ↓reduceIte]; exact key false reg x

def hostRe : String :=
  "\\:\\/\\/(([^\\/\\?\\#]*)\\@)?([^\\:\\/\\?\\#\\@]+\\.)?(example\\.com)(\\:([0-9]+))?\\/"

/-- FORMAL 3.1 / Example 3-8 claim exclusivity of ordered-list classes.  In a model of the
semantic extension in which `http://www.example.net/` is a second name of the resource named
`http://www.example.com/`, that resource is both in the IRI-set class of
`includehosts example.com` and in its `_not` class, so it falls under the first DR of an ordered
list and under every later DR whose own IRI set it matches. -/
theorem two_names_breaks_exclusivity (pat : String → String → Bool) :
    ∃ (D : Type) (I : Interp D) (x : D), SE lenientEngine I ∧
      ext I pat (irisetCE [.regex .include hostRe]) x ∧ ext I pat (notCE [.regex .include hostRe]) x := by
  refine ⟨Dom, twoNames lenientEngine "http://www.example.com/" "http://www.example.net/",
    Dom.uri "http://www.example.com/", ?_, ?_⟩
  · exact twoNames_SE _ _ _ (by decide) (by decide)
  · have hSE := twoNames_SE lenientEngine "http://www.example.com/" "http://www.example.net/"
      (by decide) (by decide)
    have := two_names_iriset_and_not (pat := pat) hSE (r := hostRe)
      (u1 := "http://www.example.com/") (u2 := "http://www.example.net/")
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by simp [twoNames, nm])
    simpa [twoNames, nm] using this

end Owl2Verify.SemWeb.Full.Powder.ExamplesFormal
