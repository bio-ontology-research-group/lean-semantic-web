import Owl2Verify.SemWeb.Full.OrgDcat.DcatExamples
/-!
  Owl2Verify.SemWeb.Full.OrgDcat.Gaps

  DCAT 3, 6.4.19, 6.8.5, 6.8.7 (usage notes of `dcterms:license` and `dcterms:rights`):
  "Providing license or rights information for a Dataset that is different from information
  provided for a Distribution of that Dataset SHOULD be avoided."  The check `licenseConflicts`
  of `Dcat` compares single values; this file states the sentence on the sets of values.
-/

namespace Owl2Verify.SemWeb.Full.OrgDcat.Dcat

open Owl2Verify.SemWeb.Full.OrgDcat

/-- Two value lists have the same members. -/
def sameValues (a b : List Term) : Bool := a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

/-- The sentence as a check: for every distribution `d` of a dataset `ds` and each of the
    properties `dcterms:license` and `dcterms:rights`, when both give values, the values of the
    dataset are the values of the distribution. -/
def licenseDiffers (g : Graph) : List Violation :=
  ["dcterms:license", "dcterms:rights"].flatMap fun p =>
    (g.filter (·.p == "dcat:distribution")).filterMap fun t =>
      let a := g.objs t.s p
      let b := g.objs t.o p
      if a.isEmpty || b.isEmpty || sameValues a b then none
      else some { kind := "license-differs", subject := t.s, detail := p }

/-- A dataset and its distribution with the same licence are fine; with two different licences
    the information differs; a licence on the distribution only (the recommended place) is fine. -/
theorem licenseDiffers_examples :
    licenseDiffers [⟨.iri "ds", "dcat:distribution", .iri "d"⟩,
        ⟨.iri "ds", "dcterms:license", .iri "A"⟩, ⟨.iri "d", "dcterms:license", .iri "A"⟩] = [] ∧
    (licenseDiffers [⟨.iri "ds", "dcat:distribution", .iri "d"⟩,
        ⟨.iri "ds", "dcterms:license", .iri "A"⟩, ⟨.iri "d", "dcterms:license", .iri "B"⟩]).length = 1 ∧
    licenseDiffers [⟨.iri "ds", "dcat:distribution", .iri "d"⟩,
        ⟨.iri "d", "dcterms:license", .iri "B"⟩] = [] ∧
    licenseDiffers exRights = [] := by decide +kernel

end Owl2Verify.SemWeb.Full.OrgDcat.Dcat
