import Owl2Verify.SemWeb.Full.ShapeSyntax.ShapeMapExamples
/-!
# ShapeMap and SHACLC: items that need an argument or a check of the printed text

* ShapeMap Sec. 3: `appInfo` is "an application-specific JSON-LD structure"; what a JSON-LD
  structure is belongs to JSON-LD, and is the argument `isJsonLd`.
* ShapeMap Sec. 4: the printed rule for the object of the SPARQL triple pattern P says
  "otherwise P's subject is A's object".  Read as printed, P's subject would have to equal two
  different things; `printed_rule_inconsistent` proves it.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace ShapeMap

/-- Sec. 3: the `appInfo` member of an association, when present, is a JSON-LD structure
(`isJsonLd` is the argument standing for the JSON-LD specification). -/
def ShapeAssociation.appInfoOk (isJsonLd : Json → Bool) (a : ShapeAssociation) : Bool :=
  a.appInfo.all isJsonLd

/-- Every association of a ShapeMap has a JSON-LD `appInfo` or none. -/
def ShapeMapT.appInfoOk (isJsonLd : Json → Bool) (m : ShapeMapT) : Bool :=
  m.all (ShapeAssociation.appInfoOk isJsonLd)

theorem appInfo_absent_ok (isJsonLd : Json → Bool) (a : ShapeAssociation)
    (h : a.appInfo = none) : a.appInfoOk isJsonLd = true := by
  simp [ShapeAssociation.appInfoOk, h]

/-- Sec. 4 as printed: the positions that P's subject is said to be.  "If A's subject is a focus
selector or a wildcard, P's subject is a fresh variable, otherwise P's subject is A's subject"
and "If A's object is a focus selector or a wildcard, P's object is a fresh variable, otherwise
P's subject is A's object". -/
def printedSubject (A : TriplePattern) : List SPos :=
  (match A.subj with | .term t => [SPos.term t] | _ => [SPos.var 0]) ++
  (match A.obj with | .term t => [SPos.term t] | _ => [])

/-- Read as printed, P's subject must equal two different things whenever A's object is a term
that is not A's subject (in particular whenever A's subject is the focus or a wildcard). -/
theorem printed_rule_inconsistent (A : TriplePattern) (t : Term) (ho : A.obj = .term t)
    (hs : A.subj ≠ .term t) : ∃ x ∈ printedSubject A, ∃ y ∈ printedSubject A, x ≠ y := by
  cases hsj : A.subj with
  | term u =>
    have hu : u ≠ t := fun h => hs (by rw [hsj, h])
    refine ⟨.term u, ?_, .term t, ?_, ?_⟩
    · simp [printedSubject, hsj]
    · simp [printedSubject, hsj, ho]
    · intro h; cases h; exact hu rfl
  | focus =>
    refine ⟨.var 0, ?_, .term t, ?_, ?_⟩
    · simp [printedSubject, hsj]
    · simp [printedSubject, hsj, ho]
    · intro h; cases h
  | wildcard =>
    refine ⟨.var 0, ?_, .term t, ?_, ?_⟩
    · simp [printedSubject, hsj]
    · simp [printedSubject, hsj, ho]
    · intro h; cases h

end ShapeMap
end Owl2Verify.SemWeb.Full.ShapeSyntax
