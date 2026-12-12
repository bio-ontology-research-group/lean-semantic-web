import Owl2Verify.SemWeb.Full.WebRfcs.Linking
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.LinkingExamples

  RFC 8288: the structural facts of 3.3 (one link per relation type, all sharing context, target
  and attributes), and every example of 3.5 checked against the normative reading
  (`linksOfField`) and Appendix B, plus the token / quoted-string equivalence of Section 3, the
  cardinality rules of 3.3 / 3.4.1, `title*` (3.4.1), the anchor rule of 3.2, the `#rule`
  with empty elements, and the effect of erratum 9381 on the last example of 3.5.
  Expected values are taken from the prose of 3.5 ("indicates that ...").
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.Linking

/-! ## Structural facts -/

/-- 3.3: "When this occurs, it establishes multiple links that share the same context, target,
and target attributes." -/
theorem links_share (d : Delegates) (base : List Char) (ctx : Option (List Char)) (lv : LinkValue)
    (x : Link) (hx : x ∈ linksOfValue d base ctx lv) :
    x.target = d.resolve base lv.target ∧ x.attrs = targetAttrs d lv ∧
    x.context = (match firstParam lv.params "anchor" with
      | some p => some (d.resolve base ((p.value.map ParamValue.value).getD []))
      | none => ctx) := by
  unfold linksOfValue at hx
  simp only at hx
  split at hx
  · rename_i ts _
    simp only [List.mem_map] at hx
    obtain ⟨t, _, rfl⟩ := hx
    exact ⟨rfl, rfl, rfl⟩
  · simp at hx

/-- 3.3: one link per relation type of the `rel` value. -/
theorem links_count (d : Delegates) (base : List Char) (ctx : Option (List Char)) (lv : LinkValue)
    (ts : List RelationType) (h : relTypesOf d lv = some ts) :
    (linksOfValue d base ctx lv).length = ts.length := by
  unfold linksOfValue; simp [h]

/-- 3.3 "The rel parameter MUST be present": a link-value without `rel` conveys no link. -/
theorem no_rel_no_link (d : Delegates) (base : List Char) (ctx : Option (List Char)) (lv : LinkValue)
    (h : firstParam lv.params "rel" = none) : linksOfValue d base ctx lv = [] := by
  unfold linksOfValue relTypesOf; simp [h]

/-- 3.2 "link applications MUST NOT process the link without applying the anchor": an
application that ignores anchored links yields no link with a context other than the default. -/
theorem ignoring_anchor (d : Delegates) (base : List Char) (ctx : Option (List Char)) (lv : LinkValue)
    (x : Link) (hx : x ∈ linksIgnoringAnchored d base ctx lv) : x.context = ctx := by
  unfold linksIgnoringAnchored at hx
  split at hx
  · simp at hx
  · rename_i h
    have h' : firstParam lv.params "anchor" = none := by
      cases hh : firstParam lv.params "anchor" <;> simp_all
    have := (links_share d base ctx lv x hx).2.2
    rw [h'] at this; exact this

/-- 2.1: registered and extension relation types are never equivalent. -/
theorem reg_ext_distinct (a b : List Char) :
    (RelationType.registered a).eqv (.extension b) = false := rfl

/-! ## The examples of 3.5 -/

/-- The representation URL used for the examples ("this resource"). -/
def base : List Char := "http://example.com/TheBook/chapter3".toList

/-- Normative links of one field value with the reference delegates. -/
def L (v : String) : Option (List Link) := linksOfField refDelegates base (some base) v.toList

/-- A link with the default context. -/
def mk (rel : RelationType) (target : String) (attrs : List (String × String)) : Link :=
  { context := some base, relType := rel, target := target.toList,
    attrs := attrs.map fun p => (p.1.toList, p.2.toList) }

/-- 3.5: "indicates that "chapter2" is previous to this resource in a logical navigation path". -/
theorem ex_previous :
    L "<http://example.com/TheBook/chapter2>; rel=\"previous\"; title=\"previous chapter\"" =
      some [mk (.registered "previous".toList) "http://example.com/TheBook/chapter2"
        [("title", "previous chapter")]] := by decide +kernel

/-- 3.5: "indicates that the root resource ("/") is related to this resource with the extension
relation type "http://example.net/foo"". -/
theorem ex_extension :
    L "</>; rel=\"http://example.net/foo\"" =
      some [mk (.extension "http://example.net/foo".toList) "http://example.com/" []] := by
  decide +kernel

/-- 3.5: "the linked copyright terms only apply to the portion of the document indicated by the
... fragment identifier "foo"": the context is this resource with fragment `#foo`. -/
theorem ex_anchor :
    L "</terms>; rel=\"copyright\"; anchor=\"#foo\"" =
      some [{ context := some "http://example.com/TheBook/chapter3#foo".toList,
              relType := .registered "copyright".toList, target := "http://example.com/terms".toList,
              attrs := [] }] := by decide +kernel

/-- 3.5: "both links have titles encoded in UTF-8, both use the German language ("de"), and the
second link contains the Unicode code point U+00E4". -/
theorem ex_title_star :
    L "</TheBook/chapter2>; rel=\"previous\"; title*=UTF-8'de'letztes%20Kapitel, </TheBook/chapter4>; rel=\"next\"; title*=UTF-8'de'n%c3%a4chstes%20Kapitel" =
      some [mk (.registered "previous".toList) "http://example.com/TheBook/chapter2" [("title", "letztes Kapitel")],
            mk (.registered "next".toList) "http://example.com/TheBook/chapter4" [("title", "nächstes Kapitel")]] ∧
    refDecodeExtValue "UTF-8'de'n%c3%a4chstes%20Kapitel".toList =
      some ("nächstes Kapitel".toList, some "de".toList) := by decide +kernel

/-- 3.5: "the link to "http://example.org/" has the registered relation type "start" and the
extension relation type "http://example.net/relation/other"". -/
theorem ex_two_rels :
    L "<http://example.org/>; rel=\"start http://example.net/relation/other\"" =
      some [mk (.registered "start".toList) "http://example.org/" [],
            mk (.extension "http://example.net/relation/other".toList) "http://example.org/" []] := by
  decide +kernel

/-- 3.5: "this header field ... is equivalent to these" two fields. -/
theorem ex_combined :
    L "<https://example.org/>; rel=\"start\", <https://example.org/index>; rel=\"index\"" =
      (do let a ← L "<https://example.org/>; rel=\"start\""
          let b ← L "<https://example.org/index>; rel=\"index\""
          pure (a ++ b)) ∧
    (L "<https://example.org/>; rel=\"start\", <https://example.org/index>; rel=\"index\"").map List.length = some 2 := by
  decide +kernel

/-! ## Appendix B on the same examples -/

/-- Appendix B with the reference delegates, `title*`-style forms supported. -/
def B (step18 : Bool) (headers : List (String × String)) : List BLink :=
  b1 refDelegates (fun _ => true) step18 base (some base) (headers.map fun h => (h.1.toList, h.2.toList))

/-- Appendix B on the first four examples agrees with the normative reading. -/
theorem appB_examples :
    B false [("Link", "<http://example.com/TheBook/chapter2>; rel=\"previous\"; title=\"previous chapter\"")] =
      [{ target := "http://example.com/TheBook/chapter2".toList, relType := "previous".toList,
         context := some base, attrs := [("title".toList, "previous chapter".toList)] }] ∧
    B false [("Link", "</terms>; rel=\"copyright\"; anchor=\"#foo\"")] =
      [{ target := "http://example.com/terms".toList, relType := "copyright".toList,
         context := some "http://example.com/TheBook/chapter3#foo".toList, attrs := [] }] ∧
    B false [("Link", "</TheBook/chapter2>; rel=\"previous\"; title*=UTF-8'de'letztes%20Kapitel")] =
      [{ target := "http://example.com/TheBook/chapter2".toList, relType := "previous".toList,
         context := some base, attrs := [("title".toList, "letztes Kapitel".toList)] }] ∧
    B false [("link", "<http://example.org/>; rel=\"start http://example.net/relation/other\"")] =
      [{ target := "http://example.org/".toList, relType := "start".toList, context := some base, attrs := [] },
       { target := "http://example.org/".toList, relType := "http://example.net/relation/other".toList,
         context := some base, attrs := [] }] := by decide +kernel

/-- The last example of 3.5 under Appendix B as published: the combined field yields only the
first link (B.3 step 12 stops before the comma and B.2 step 2.2 then sees "," instead of "<"),
while the two separate fields yield both.  With erratum 9381's step 18 the combined field
yields both.  (Observation 7.) -/
theorem appB_combined_field :
    (B false [("Link", "<https://example.org/>; rel=\"start\", <https://example.org/index>; rel=\"index\"")]).length = 1 ∧
    (B false [("Link", "<https://example.org/>; rel=\"start\""),
              ("Link", "<https://example.org/index>; rel=\"index\"")]).length = 2 ∧
    (B true [("Link", "<https://example.org/>; rel=\"start\", <https://example.org/index>; rel=\"index\"")]).length = 2 := by
  decide +kernel

/-! ## Further checks -/

/-- Section 3: "the following parameters are equivalent: x=y x="y"". -/
theorem token_quoted_equiv :
    L "<http://a.example/>; rel=next; x=y" = L "<http://a.example/>; rel=\"next\"; x=\"y\"" := by
  decide +kernel

/-- 3.3 "occurrences after the first MUST be ignored by parsers" (rel); 3.4.1 the same for
`title`, `type` and `media`, while `hreflang` may repeat ("Multiple hreflang attributes ...
indicate that multiple languages are available"). -/
theorem cardinality :
    L "<http://a.example/>; rel=next; rel=prev; title=A; title=B; hreflang=de; hreflang=fr; type=\"text/html\"; type=\"text/plain\"" =
      some [{ context := some base, relType := .registered "next".toList, target := "http://a.example/".toList,
              attrs := [("title".toList, "A".toList), ("hreflang".toList, "de".toList),
                        ("hreflang".toList, "fr".toList), ("type".toList, "text/html".toList)] }] := by
  decide +kernel

/-- 3.4.1 "If both the title and title* link-params appear in a link, applications SHOULD use
the title* link-param's value"; 3.4.2 the same for extension attributes, with fallback when
decoding fails. -/
theorem star_forms :
    L "<http://a.example/>; rel=next; title=\"T\"; title*=UTF-8'en'T%C3%A9" =
      some [{ context := some base, relType := .registered "next".toList, target := "http://a.example/".toList,
              attrs := [("title".toList, "Té".toList)] }] ∧
    L "<http://a.example/>; rel=next; ex=\"plain\"; ex*=bogus" =
      some [{ context := some base, relType := .registered "next".toList, target := "http://a.example/".toList,
              attrs := [("ex".toList, "plain".toList)] }] := by decide +kernel

/-- RFC 7230 7: "a recipient MUST accept empty list elements"; the grammar rejects a missing
`<`, an `=` without a value and an unterminated quoted string. -/
theorem grammar :
    (parseLinkField refDelegates " , ,<http://a.example/>; rel=x ,".toList).map List.length = some 1 ∧
    parseLinkField refDelegates "http://a.example/; rel=x".toList = none ∧
    parseLinkField refDelegates "<http://a.example/>; rel=".toList = none ∧
    parseLinkField refDelegates "<http://a.example/>; rel=\"x".toList = none ∧
    (parseLinkField refDelegates "<http://a.example/> ; rel = \"x\\\"y\" ; flag".toList) =
      some [{ target := "http://a.example/".toList,
              params := [{ name := "rel".toList, value := some (.quoted "x\"y".toList) },
                         { name := "flag".toList, value := none }] }] := by decide +kernel

/-- A link-value to render. -/
def lvRender : LinkValue :=
  { target := "http://example.com/TheBook/chapter2".toList,
    params := [{ name := "rel".toList, value := some (.token "previous".toList) },
               { name := "title".toList, value := some (.quoted "previous \"chapter\"".toList) }] }

/-- Rendering then parsing a link-value gives it back (example 1 of 3.5 and a parameter with a
quote). -/
theorem render_parse : parseLinkField refDelegates (renderLinkField [lvRender]) = some [lvRender] := by
  decide +kernel

/-- Sender rules: example 1 of 3.5 satisfies them; two `rel` parameters or none violate them. -/
theorem sender_rules :
    ((parseLinkField refDelegates "<http://example.com/TheBook/chapter2>; rel=\"previous\"; title=\"previous chapter\"".toList).map
      (List.all · (senderOk refDelegates))) = some true ∧
    ((parseLinkField refDelegates "<http://a.example/>; rel=a; rel=b".toList).map
      (List.all · (senderOk refDelegates))) = some false ∧
    ((parseLinkField refDelegates "<http://a.example/>; title=a".toList).map
      (List.all · (senderOk refDelegates))) = some false := by decide +kernel

/-- 2.1.1 / 3.3: a registered relation type is lower case by the ABNF (`LOALPHA`), so a field
with `rel="Next"` conveys no link under the normative grammar, while Appendix B lower-cases it
and the comparison rule of 2.1.1 is case-insensitive.  (Observation 12; erratum 9091,
"Reported".) -/
theorem uppercase_rel :
    L "<http://a.example/>; rel=\"Next\"" = some [] ∧
    B false [("Link", "<http://a.example/>; rel=\"Next\"")] =
      [{ target := "http://a.example/".toList, relType := "next".toList, context := some base, attrs := [] }] ∧
    (RelationType.registered "Next".toList).eqv (.registered "next".toList) = true := by
  decide +kernel

/-- 3.3 `rev`: the reverse reading of `rev="made"`. -/
theorem rev_reading :
    (match parseLinkField refDelegates "<mailto:a@example.org>; rev=made".toList with
      | some [lv] => revLinks refDelegates base (some base) lv
      | _ => []) =
      [{ context := some "mailto:a@example.org".toList, relType := .registered "made".toList,
         target := base, attrs := [] }] := by decide +kernel

end Owl2Verify.SemWeb.Full.WebRfcs.Linking
