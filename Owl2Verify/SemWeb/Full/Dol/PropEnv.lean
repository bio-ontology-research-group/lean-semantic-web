import Owl2Verify.SemWeb.Full.Dol.PropLogic
/-!
  Owl2Verify.SemWeb.Full.Dol.PropEnv

  A heterogeneous logical environment with the single logic of Definition 3 (propositional
  logic over a finite universe `U` of symbols), one language and one serialization, and the
  logic-specific parameters of 10.3 for it. Used to validate the semantics of clause 10 on the
  propositional examples of annex M.

  Choices for this example instance (not requirements of the standard): the error logic of
  `Γ∅` is the propositional logic itself; one-signature symbol maps (`makeMorphism`), module
  extraction, alignment bridge theories and colimits are not provided (`none`).
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-- The IRI of the propositional logic used in annex M (`log:Propositional`). -/
def propLogicIRI : String := "http://purl.net/DOL/logics/Propositional"

/-- The heterogeneous logical environment with propositional logic only. -/
def plEnv (U : List String) : HetLogicEnv where
  Lang := Unit
  Logic := Unit
  Ser := Unit
  decLang := inferInstance
  decLogic := inferInstance
  decSer := inferInstance
  inst := fun _ => PL U
  incl := fun _ => PLincl U
  logicName := fun _ => propLogicIRI
  langs := [()]
  logics := [()]
  supportsLogic := fun _ _ => true
  supportsSer := fun _ _ => true
  defaultLogic := fun _ => ()
  defaultSer := fun _ => ()
  logicDefaultLang := fun _ => ()
  logicDefaultSer := fun _ => ()
  errorLang := ()
  errorLogic := ()
  errorSer := ()
  resolveLang := fun _ => some ()
  resolveLogic := fun s => if s == propLogicIRI then some () else none
  resolveSer := fun _ => some ()
  namedComor := fun _ => none
  defaultComor := fun _ _ => some (Comorphism.id _)
  namedMorph := fun _ => none
  defaultProj := fun _ _ => some (InstMorphism.id _)
  instUnion := fun _ _ => some ⟨(), Comorphism.id _, Comorphism.id _⟩

/-- The symbol map of `makeMorphism2` for PL: `p ↦ r(p)` on the source signature. -/
def plMapFun (U : List String) (S : PSig U) (r : List (String × String)) (p : String) : String :=
  if S.1 p then ((r.find? (·.1 == p)).map (·.2)).getD p else p

/-- `makeMorphism2` for PL: defined when the map is functional, its sources are in `Σ` and the
    induced map sends `Σ` into `Σ'`. -/
def plMakeMorphism2 (U : List String) (S S' : PSig U) (r : List (String × String)) :
    Option (PMor U S S') :=
  if h : (U.all fun p => !S.1 p || S'.1 (plMapFun U S r p)) = true then
    some ⟨plMapFun U S r, fun p hp => by
      rw [List.all_eq_true] at h
      have := h p (S.2 p hp); simpa [hp] using this,
      fun p hp => by simp [plMapFun, hp]⟩
  else none

theorem plMakeMorphism2_spec (U : List String) (S S' : PSig U) (r : List (String × String))
    (σ : PMor U S S') (h : plMakeMorphism2 U S S' r = some σ)
    (hf : (r.all fun q => S.1 q.1 && (r.find? (·.1 == q.1)).map (·.2) == some q.2) = true) :
    ∀ p ∈ r, σ.1 p.1 = p.2 := by
  unfold plMakeMorphism2 at h
  split at h
  · cases h
    intro p hp
    rw [List.all_eq_true] at hf
    have := hf p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    simp [plMapFun, this.1, this.2]
  · cases h

/-- PL: the symbol of a signature with a given name. -/
def plSymOf (U : List String) (S : PSig U) (n : String) : Option String :=
  if S.1 n then some n else none

theorem plSymOf_spec (U : List String) (S : PSig U) (n s : String) (h : plSymOf U S n = some s) :
    S.1 s = true ∧ s = n := by
  unfold plSymOf at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

/-- PL: the smallest sub-signature of `S` containing the given symbols. -/
def plSubsigOf (U : List String) (S : PSig U) (syms : List String) : Option (PSig U) :=
  if h : (syms.all fun s => S.1 s) = true then
    some ⟨fun s => syms.contains s, fun s hs => by
      rw [List.all_eq_true] at h
      exact S.2 s (h s (by simpa using hs))⟩
  else none

theorem plSubsigOf_spec (U : List String) (S : PSig U) (syms : List String) (S' : PSig U)
    (h : plSubsigOf U S syms = some S') :
    (∀ s, S'.1 s = true → S.1 s = true) ∧ (∀ s ∈ syms, S'.1 s = true) ∧
    ∀ S'' : PSig U, (∀ s, S''.1 s = true → S.1 s = true) → (∀ s ∈ syms, S''.1 s = true) →
      ∀ s, S'.1 s = true → S''.1 s = true := by
  unfold plSubsigOf at h
  split at h
  · rename_i hall
    cases h
    rw [List.all_eq_true] at hall
    refine ⟨fun s hs => hall s (by simpa using hs), fun s hs => by simpa using hs,
      fun S'' _ hc s hs => hc s (by simpa using hs)⟩
  · cases h

/-- PL: functionality check of a symbol map. -/
def plFunctional (S : PSig U) (r : List (String × String)) : Bool :=
  r.all fun q => S.1 q.1 && (r.find? (·.1 == q.1)).map (·.2) == some q.2

/-- PL `makeMorphism2` with the functionality check. -/
def plMM2 (U : List String) (S S' : PSig U) (r : List (String × String)) : Option (PMor U S S') :=
  if plFunctional S r = true then plMakeMorphism2 U S S' r else none

theorem plMM2_spec (U : List String) (S S' : PSig U) (r : List (String × String))
    (σ : PMor U S S') (h : plMM2 U S S' r = some σ) : ∀ p ∈ r, σ.1 p.1 = p.2 := by
  unfold plMM2 at h
  split at h
  · exact plMakeMorphism2_spec U S S' r σ h (by assumption)
  · cases h

/-- PL `sameName`. -/
def plSameName (U : List String) (A B : PSig U) : List (String × String) :=
  (U.filter fun s => A.1 s && B.1 s).map fun s => (s, s)

theorem plSameName_spec (U : List String) (A B : PSig U) (p : String × String)
    (hp : p ∈ plSameName U A B) : A.1 p.1 = true ∧ B.1 p.2 = true ∧ p.1 = p.2 := by
  simp only [plSameName, List.mem_map, List.mem_filter, Bool.and_eq_true] at hp
  obtain ⟨s, ⟨_, h1, h2⟩, rfl⟩ := hp
  exact ⟨h1, h2, rfl⟩

/-- The parameters of 10.3 for the propositional environment. -/
def plParams (U : List String) : HetParams (plEnv U) where
  semBasic := fun _ _ _ S b => (plBasic U S b).map fun ⟨S', h, fs⟩ => ⟨S', h, fun ψ => ψ.1 ∈ fs⟩
  semNative := fun _ _ _ _ => none
  extToCurrent := fun _ => some ((), (), ())
  symName := fun _ (s : String) => s
  symOf := fun _ => plSymOf U
  symOf_spec := fun _ S n s h => plSymOf_spec U S n s h
  symByName := fun _ n => some n
  symByName_spec := fun _ n s h => by cases h; rfl
  subsigOf := fun _ => plSubsigOf U
  subsigOf_spec := fun _ S syms S' h => plSubsigOf_spec U S syms S' h
  makeMorphism := fun _ _ _ => none
  makeMorphism_spec := fun _ _ _ _ _ h => by cases h
  makeMorphism2 := fun _ => plMM2 U
  makeMorphism2_spec := fun _ S S' r σ h => plMM2_spec U S S' r σ h
  depletingModule := fun _ _ _ _ => none
  depletingModule_spec := fun _ _ _ _ _ _ h => by cases h
  sameName := fun _ => plSameName U
  sameName_spec := fun _ A B p hp => plSameName_spec U A B p hp
  relativize := fun _ T => T
  theoryOfCorrespondences := fun _ _ _ _ _ => none
  colimit := fun _ => none
  fetch := fun _ => none

end Owl2Verify.SemWeb.Full.Dol
