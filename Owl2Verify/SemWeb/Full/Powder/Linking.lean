import Owl2Verify.SemWeb.Full.Powder.Processor

/-!
# POWDER: linking resources to documents (DR 4.1, 4.4) and the iriset traversal policy (FORMAL 3)
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-! ## FORMAL 3: traversal policy for several iriset elements

"A POWDER processor is free to choose any traversal policy for treating multiple iriset
elements in a DR: first match wins, last match wins, shortest iriset first, and so on, as long
as all iriset elements are tried before deciding that DR does not apply to a candidate
resource."  A policy is an ordering of the sets; the decision is the same for every ordering. -/

theorem traversal_policy_free (cp : CanonParams) (eng : RegexEngine) (sets sets' : List IriSet)
    (h : sets.Perm sets') (iri : String) :
    memberAny cp eng sets iri = memberAny cp eng sets' iri := by
  unfold memberAny
  cases hb : sets.any (fun s => member cp eng s iri) <;>
    cases hb' : sets'.any (fun s => member cp eng s iri) <;> try rfl
  · exfalso
    have := (List.any_eq_true.1 hb')
    obtain ⟨s, hs, hm⟩ := this
    have := List.any_eq_false.1 hb s (h.symm.mem_iff.1 hs)
    simp_all
  · exfalso
    obtain ⟨s, hs, hm⟩ := List.any_eq_true.1 hb
    have := List.any_eq_false.1 hb' s (h.mem_iff.1 hs)
    simp_all

/-- The decision "DR does not apply" requires that every iriset has been tried. -/
theorem not_in_scope_iff_all_fail (cp : CanonParams) (eng : RegexEngine) (sets : List IriSet)
    (iri : String) :
    memberAny cp eng sets iri = false ↔ ∀ s ∈ sets, member cp eng s iri = false := by
  unfold memberAny
  constructor
  · intro h s hs; have := List.any_eq_false.1 h s hs; simpa using this
  · intro h; exact List.any_eq_false.2 (fun s hs => by simp [h s hs])

/-! ## DR 4.1.1 / 4.1.2: link elements -/

/-- A `link` element (HTML, XHTML or ATOM). -/
structure LinkElem where
  rel : List String
  href : String
  type : Option String := none
  deriving Repr, DecidableEq

/-- The head of an (X)HTML document: the `profile`, the `meta` name/content pairs and links. -/
structure HtmlHead where
  profile : Option String := none
  metas : List (String × String) := []
  links : List LinkElem := []
  deriving Repr, DecidableEq

def powderProfile : String := "http://www.w3.org/2007/11/powder-profile"

/-- The IRI of the `describedby` relation in ATOM (DR 4.1.2): the relative URI `describedby`
resolved against `http://www.iana.org/assignments/relation/`. -/
def atomDescribedby : String := "http://www.iana.org/assignments/relation/describedby"

/-- DR 4.1.1: "The relationship type is defined in the POWDER profile document, which should
therefore be referenced in the head tag" (when a `describedby` link is used);
"Any attribution data encoded in meta tags within an HTML document should be the same as that in
the POWDER document": each `wdr.issuedby` meta tag equals the document's `issuedby`. -/
def htmlLinkShould (h : HtmlHead) (d : Doc) : Prop :=
  ((∃ l ∈ h.links, "describedby" ∈ l.rel) → h.profile = some powderProfile) ∧
  (∀ c, ("wdr.issuedby", c) ∈ h.metas → AttrItem.issuedby c ∈ d.attribution)

/-- DR 4.1.1, "in case of discrepancy, the POWDER document should be taken as more
authoritative": the attribution value of the document wins. -/
def authoritativeIssuedby (h : HtmlHead) (d : Doc) : Option String :=
  (d.attribution.findSome? fun | .issuedby s => some s | _ => none).orElse fun _ =>
    h.metas.findSome? fun (n, c) => if n = "wdr.issuedby" then some c else none

/-- DR 4.1.3 (informative section): the HTTP header `Link: <powder.xml>; rel="describedby"
type="application/powder+xml"` has the same semantics as the HTML link of Example 4-1. -/
def linkHeaderToElem (href : String) : LinkElem :=
  { rel := ["describedby"], href := href, type := some "application/powder+xml" }

/-- Example 4-1 head. -/
def example41 : HtmlHead :=
  { profile := some powderProfile
    metas := [("wdr.issuedby", "http://authority.example.org/company.rdf#me")]
    links := [{ rel := ["describedby"], href := "powder.xml", type := some "application/powder+xml" }] }

theorem example41_header : linkHeaderToElem "powder.xml" = { rel := ["describedby"], href := "powder.xml", type := some "application/powder+xml" } := by decide

theorem example41_should :
    htmlLinkShould example41
      { attributions := [[.issuedby "http://authority.example.org/company.rdf#me"]], items := [] } := by
  refine ⟨fun _ => rfl, ?_⟩
  intro c hc
  simp [example41] at hc
  subst hc
  simp [Doc.attribution]

/-! ## DR 4.4: publishing -/

/-- DR 4.4: "if a POWDER document is edited, it SHOULD be made available at a new IRI".  A
repository is a list of publications (IRI, document); two publications with different documents
have different IRIs. -/
def newIriOnEdit (repo : List (String × Doc)) : Prop :=
  ∀ p ∈ repo, ∀ q ∈ repo, p.2 ≠ q.2 → p.1 ≠ q.1

end Owl2Verify.SemWeb.Full.Powder
