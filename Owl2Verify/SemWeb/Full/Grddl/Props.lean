import Owl2Verify.SemWeb.Full.Grddl.TestKit
/-!
  Owl2Verify.SemWeb.Full.Grddl.Props

  Structural facts the document states or relies on, and checks of the "Base IRI
  considerations" appendix.
-/

namespace Owl2Verify.SemWeb.Full.Grddl.Props

open Owl2Verify.SemWeb.Full.Grddl Owl2Verify.SemWeb.Full.Grddl.TestKit

/-! ## Discovery rules -/

/-- `#rule_metadata_profile_name` applies only to XHTML documents. -/
theorem profileNames_nonXhtml (r : Resolver) (d : Doc) (h : d.IsXhtml = false) :
    profileNames r d = [] := by
  simp [profileNames, h]

/-- `#rule_tlrel` needs the GRDDL profile. -/
theorem tlrel_needs_profile (r : Resolver) (d : Doc) (h : hasGrddlProfile r d = false) :
    tlrelTransformations r d = [] := by
  simp [tlrelTransformations, h]

/-- Hence a non-XHTML document has no `#rule_tlrel` transformations. -/
theorem tlrel_nonXhtml (r : Resolver) (d : Doc) (h : d.IsXhtml = false) :
    tlrelTransformations r d = [] := by
  apply tlrel_needs_profile
  simp [hasGrddlProfile, profileNames_nonXhtml r d h]

/-- `#rule_GRDDL_transformation` reads only the root element's attribute: without it there is
no transformation by that rule. -/
theorem attr_none (r : Resolver) (d : Doc) (h : attrValue d.attrs grddlTransformationAttr = none) :
    attrTransformations r d = [] := by
  simp [attrTransformations, h]

/-- For a document that is not XHTML, the children do not influence
`#rule_GRDDL_transformation` (only the root element's attributes and the entity base do). -/
theorem attr_children_irrelevant (r : Resolver) (d : Doc) (cs : List Node)
    (h : d.IsXhtml = false) :
    attrTransformations r { d with children := cs } = attrTransformations r d := by
  have h' : ({ d with children := cs } : Doc).IsXhtml = false := h
  simp [attrTransformations, Doc.rootBase, Doc.contentBase, h, h', Doc.entityBase]

/-- One transformation per token: the number of transformations found by the attribute rule
is the number of space-separated tokens. -/
theorem attr_count (r : Resolver) (d : Doc) (v : String)
    (h : attrValue d.attrs grddlTransformationAttr = some v) :
    (attrTransformations r d).length = (spaceTokens v).length := by
  simp [attrTransformations, h]

/-! ## Results -/

/-- `#rule_merge` with `F = G`: a result merged with itself is a result. -/
theorem merge_self (W : Web) (ir : IRI) (G : Graph) (h : IsResult W ir G) :
    IsResult W ir (merge G G) := .merge h h

/-- `#rule_rdfxbase` and `#rule_merge` together: if an RDF/XML representation also names a
transformation (test `#grddlonrdf`), the merge of both graphs is a result. -/
theorem rdfx_and_tx (W : Web) (ir : IRI) (p : Rep) (tx : IRI) (tp : TPId) (F G : Graph)
    (hp : p ∈ W.reps ir) (hx : p.IsRdfXml = true)
    (hF : W.rdfParse p.doc p.doc.entityBase = some F) (ht : IsTx W p.doc tx)
    (htp : HasTP W tx tp) (hG : tpApply W tp p.doc = some G) :
    IsResult W ir (merge F G) :=
  .merge (.rdfxbase hp hx hF) (.result hp ht htp hG)

/-- Nothing retrievable, nothing derivable: an IRI without representations has no GRDDL
result (every rule needs a representation, and `#rule_merge` needs results). -/
theorem no_reps_no_result (W : Web) (ir : IRI) (h : W.reps ir = []) :
    ∀ (G : Graph), IsResult W ir G → False
  | _, .result hp _ _ _ => by rw [h] at hp; cases hp
  | _, .merge h1 _ => no_reps_no_result W ir h _ h1
  | _, .rdfxbase hp _ _ => by rw [h] at hp; cases hp

/-! ## Appendix: Base IRI considerations -/

/-- RFC 3986 5.1.3: "if the retrieval was the result of a redirected request, the last URI used
... is the base URI". -/
theorem base_redirect :
    ({ retrieval := ["http://a.example/x", "http://b.example/y"] } : DocEntity).base =
      some "http://b.example/y" := by decide

/-- RFC 3986 5.1.2 precedes 5.1.3. -/
theorem base_encapsulating :
    ({ encapsulating := some "http://e.example/", retrieval := ["http://a.example/x"] } : DocEntity).base =
      some "http://e.example/" := by decide

/-- RFC 3986 5.1.4: the application default when nothing else applies, which some agents
"may treat ... as an error". -/
theorem base_default :
    ({ appDefault := some "http://d.example/" } : DocEntity).base = some "http://d.example/" ∧
    ({ appDefault := some "http://d.example/" } : DocEntity).baseStrict true = none := by decide

/-- Appendix, "The base IRI of other XML documents": "When there is no xml:base attribute on the
root element, even if there is such an attribute on a descendent element, then section 5.1.1
of RFC 3986 does not apply": the root base is the retrieval IRI. -/
theorem base_descendant_xmlbase_ignored :
    (mkDoc ⟨"http://example.org/", "r"⟩ []
      [.elem ⟨"http://example.org/", "c"⟩ [an xmlNs "base" "http://other.example/"] []]
      ["http://w.example/doc"]).rootBase simpleR = "http://w.example/doc" := by decide +kernel

/-- ... while `xml:base` on the root element sets it (RFC 3986 5.1.1). -/
theorem base_root_xmlbase :
    (mkDoc ⟨"http://example.org/", "r"⟩ [an xmlNs "base" "http://other.example/dir/"] []
      ["http://w.example/doc"]).rootBase simpleR = "http://other.example/dir/" := by decide +kernel

/-- Descendant `xml:base` attributes do set the base of the descendants ([XMLBASE]), which
`#rule_tlrel` uses for each `a` / `link` element. -/
theorem base_descendant_tlrel :
    tlrelTransformations simpleR
      (mkDoc ⟨xhtmlNs, "html"⟩ []
        [xh "head" [a "profile" "http://www.w3.org/2003/g/data-view"] [],
         xh "body" [an xmlNs "base" "http://other.example/dir/"]
           [xh "a" [a "rel" "transformation", a "href" "t.xsl"] []]]
        ["http://w.example/doc"]) = ["http://other.example/dir/t.xsl"] := by decide +kernel

/-! ## Section 2 `#stok` checks -/

/-- Leading, trailing and repeated white space of all four kinds produce no empty tokens. -/
theorem stok_whitespace :
    spaceTokens " \t a\r\n\n b  c \t" = ["a", "b", "c"] ∧ spaceTokens " \t\r\n" = [] := by
  decide +kernel

/-- Other characters (here a no-break space, U+00A0) are not separators. -/
theorem stok_nbsp : spaceTokens "a b" = ["a b"] := by decide +kernel

end Owl2Verify.SemWeb.Full.Grddl.Props
