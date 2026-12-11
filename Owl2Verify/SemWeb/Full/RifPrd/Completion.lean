import Owl2Verify.SemWeb.Full.RifPrd.Bounded
import Owl2Verify.SemWeb.Full.RifPrd.ModelTheory

/-!
# RIF-PRD Part 12 (completion pass, December 2026): items closed or added

* §4.1.2 / §8.5.2: the priority range −10,000 … 10,000 on the abstract syntax
  (`Sentence.prioritiesInRange`).
* §3.1.3: the literal reading of "partially ordered by b < b' iff v ∈ Var(p')"
  (`declsPartiallyOrderedLit`), and the proof that it fails for every frame binding (observation
  O5).
* §4.2.2: the operational semantics of a rule set is the semantics of its NORMALISED rule set
  (`PRDFinalFacts`), following the review of observation O3 (NRULE-15).
* §4.2.3 Definition (labeled terminal transition system) (`LTTS`), and the fact that the final
  states of rif:forwardChaining have no transition (`fcFinal_terminal`).
* §5.1.3 Definition (Well-formed RIF-PRD document), with the recursion through imported documents
  (`DocWF`, an inductive definition), and §5.2 the semantics of a document, with the renaming of
  rif:local constants quantified existentially instead of fixed (`DocumentSemantics`).
* §12.3 Definition (Herbrand interpretation), literal (`IsHerbrandLit`), with the proof that no
  semantic structure satisfies it (observation O15).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### §4.1.2 / §8.5.2 priority range -/

section Prio
variable {C : Type}

mutual
/-- §8.5.2 "zero or one Priority sub-element that contains exactly one signed integer between
-10,000 and 10,000" (and Appendix 13, `xs:minInclusive value="-10000"`, `xs:maxInclusive
value="10000"`), for every group of a sentence. -/
def Sentence.prioritiesInRange : Sentence C → Bool
  | .rule _ => true
  | .group _ p ss =>
      (match p with
       | some i => decide (-10000 ≤ i ∧ i ≤ 10000)
       | none => true) && Sentence.prioritiesInRangeL ss
/-- Over a list of sentences. -/
def Sentence.prioritiesInRangeL : List (Sentence C) → Bool
  | [] => true
  | s :: ss => Sentence.prioritiesInRange s && Sentence.prioritiesInRangeL ss
end

/-- The priority range for a group (top-level group and every nested group). -/
def Group.prioritiesInRange (g : Group C) : Bool := g.toSentence.prioritiesInRange

/-- A well-formed group whose priorities can be serialised (§4.1.4 with the range of §8.5.2). -/
def Group.wellFormedSerialisable [DecidableEq C] (P : BindingPatterns C) (E : ExtSchemas C)
    (g : Group C) : Bool :=
  g.wellFormed P E && g.prioritiesInRange

end Prio

/-! ### §3.1.3 the literal reading of the partial order on action variable declarations -/

section Order
variable {C : Type} [DecidableEq C]

/-- §3.1.3 "the action variable declarations, if any, are partially ordered by the ordering
defined as follows: b[1] < b[2] if and only if v[1] ∈ Var(p[2])", read literally: `<` itself is a
(strict) partial order, i.e. irreflexive and transitive on the declarations of the block. -/
def declsPartiallyOrderedLit (ds : List (Var × Binding C)) : Bool :=
  ds.all (fun b => !declLt b b) &&
  ds.all fun a => ds.all fun b => ds.all fun c => !(declLt a b && declLt b c) || declLt a c

theorem mem_slotVars_of_val {v : Var} : ∀ (s : List (Term C × Term C)),
    (∃ kv ∈ s, kv.2 = .var v) → v ∈ slotVars s
  | [], ⟨_, h, _⟩ => by simp at h
  | (k, w) :: s, ⟨kv, hkv, he⟩ => by
      simp only [List.mem_cons] at hkv
      simp only [slotVars, List.mem_append]
      rcases hkv with rfl | hkv
      · simp only at he; subst he; left; right; simp [Term.vars]
      · right; exact mem_slotVars_of_val s ⟨kv, hkv, he⟩

/-- Observation O5: under the literal reading, every block with a frame binding (v o[s->v]) —
which a well-formed declaration must have, "v ∈ {t[1] ... t[n]}" — violates the condition, because
v ∈ Var(o[s->v]) makes b < b. -/
theorem declsPartiallyOrderedLit_frame (v : Var) (o : Term C) (s : List (Term C × Term C))
    (hv : ∃ kv ∈ s, kv.2 = .var v) (ds : List (Var × Binding C)) :
    declsPartiallyOrderedLit ((v, .frame o s) :: ds) = false := by
  have h : declLt (v, Binding.frame o s) (v, Binding.frame o s) = true := by
    simp only [declLt, Binding.vars, List.contains_iff_mem, List.mem_append]
    right; exact mem_slotVars_of_val s hv
  simp [declsPartiallyOrderedLit, h]

end Order

/-! ### §4.2.2 the semantics is defined on the normalised rule set -/

section Norm
variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- §4.2.2 "the operational semantics of rules and rule sets is specified ... for rules ... that
have been normalized": F[R,w,c,h] for rif:forwardChaining and the default halting test is the set
of final fact bases of the production rule system of the normalised rule set (rules with a
disjunctive condition split into one rule per disjunct, §4.2.2 step 2, each keeping the priority
of the rule it replaces; compound actions are expanded in `ActionInst`). All ground terms are
candidate values (`univ`). -/
def PRDFinalFacts (isIri : C → Bool) (RS : List (RuleEntry C)) (w w' : List (GAtom C)) : Prop :=
  FinalFacts B univ isIri (normalizeRuleSet RS) w w'

end Norm

/-! ### §4.2.3 labeled terminal transition systems -/

section LTTS

/-- §4.2.3 Definition (labeled terminal transition system): "a structure {C, L, →, T}, where C is
a set of elements, c, called configurations, or states; L is a set of elements, a, called labels,
or actions; → ⊆ C × L × C is the transition relation; T ⊆ C is the set of final states". States
and labels are the types `Cf` and `Lb`. -/
structure LTTS (Cf Lb : Type) where
  step : Cf → Lb → Cf → Prop
  final : Cf → Prop

/-- "T = {c ∈ C | ∀ a ∈ L, ∀ c' ∈ C, (c, a, c') ∉ →}": the defining property of the final states of
an LTTS. -/
def LTTS.FinalIsTerminal {Cf Lb : Type} (T : LTTS Cf Lb) : Prop :=
  ∀ c, T.final c ↔ ∀ a c', ¬ T.step c a c'

variable {C : Type} [DecidableEq C] (B : Builtins C)

/-- §4.2.4 the RIF-PRD production rule system as an LTTS: states are system states with their
history, labels sequences of ground atomic actions, the transition relation of §4.2.4 for
rif:forwardChaining, and the final states of §4.2.6. -/
def fcLTTS (U : GTerm C → Prop) (isIri : C → Bool) (RS : List (RuleEntry C)) :
    LTTS (Hist C) (List (GAction C)) where
  step := FCStep B U isIri RS
  final := FCFinal (relCS B U RS)

/-- A final state of rif:forwardChaining (§4.2.6) has no outgoing transition: the inclusion
T ⊆ {c | no transition} of the LTTS definition holds. (The converse inclusion fails when a
non-final state has no action instance, observation O13.) -/
theorem fcFinal_terminal (U : GTerm C → Prop) (isIri : C → Bool) (RS : List (RuleEntry C))
    (h : Hist C) (hf : FCFinal (relCS B U RS) h) :
    ∀ a h', ¬ FCStep B U isIri RS h a h' := by
  intro a h' hs
  cases hs with
  | step hnh _ _ _ => exact hnh hf

end LTTS

/-! ### §5.1.3 well-formed documents, §5.2 semantics of documents -/

section Docs
variable {C : Type} [DecidableEq C]

/-- The context occurrences of constants in the top-level group of a document. -/
def Document.occ (D : Document C) : List (C × Ctx) :=
  match D.group with
  | some g => Sentence.occL g.sentences
  | none => []

/-- §5.1.3 Definition (Well-formed RIF-PRD document), recursively:
* "the locator IRI provided by all the import directives in D, if any, identify well-formed
  RIF-PRD documents" — for the one-argument import directives, the only ones RIF-PRD gives a
  meaning to (§5.1.1); see observation O16 for the two-argument ones;
* "D contains a well-formed group or no group at all";
* "D has only one associated conflict resolution strategy";
* "every non-rif:local constant that occurs in D or in one of the documents imported by D, occurs in
  the same context in D and in all the documents imported by D".
The definition is inductive (least fixed point): a document that imports itself, directly or not,
is never well formed (observation O17). `isLocal` (rif:local constants) and `res` (dereferencing
locators) are PARAMETERS. -/
inductive DocWF (P : BindingPatterns C) (E : ExtSchemas C) (fc : C) (isLocal : C → Bool)
    (res : Resolver C) : Document C → Prop
  | mk {D : Document C} :
      (∀ i ∈ D.imports, i.profile = none → (res i.locator).isSome = true) →
      (∀ i ∈ D.imports, i.profile = none → ∀ D', res i.locator = some D' →
        DocWF P E fc isLocal res D') →
      (∀ g, D.group = some g → g.wellFormed P E = true) →
      (∀ s1 s2, AssocStrategy fc res D s1 → AssocStrategy fc res D s2 → s1 = s2) →
      (∀ D1 D2, (D1 = D ∨ Imported res D D1) → (D2 = D ∨ Imported res D D2) →
        ∀ c k1 k2, isLocal c = false → (c, k1) ∈ D1.occ → (c, k2) ∈ D2.occ → k1 = k2) →
      DocWF P E fc isLocal res D

/-- A document without import directives imports nothing. -/
theorem not_imported_of_nil (res : Resolver C) {D : Document C} (h : D.imports = []) :
    ∀ D', ¬ Imported res D D' := by
  intro D' hi
  cases hi with
  | direct hm => simp [Document.directImports, h] at hm
  | trans hm _ => simp [Document.directImports, h] at hm

/-- For a document without imports, well-formedness is: a well-formed group (or none) and unique
contexts of its non-local constants. -/
theorem docWF_of_no_imports (P : BindingPatterns C) (E : ExtSchemas C) (fc : C)
    (isLocal : C → Bool) (res : Resolver C) (D : Document C) (h : D.imports = [])
    (hg : ∀ g, D.group = some g → g.wellFormed P E = true)
    (hc : ∀ c k1 k2, isLocal c = false → (c, k1) ∈ D.occ → (c, k2) ∈ D.occ → k1 = k2) :
    DocWF P E fc isLocal res D := by
  have hn := not_imported_of_nil res h
  refine .mk (by simp [h]) (by simp [h]) hg ?_ ?_
  · intro s1 s2 h1 h2
    rcases h1 with ⟨g1, hg1, rfl⟩ | ⟨D', hi, _⟩
    · rcases h2 with ⟨g2, hg2, rfl⟩ | ⟨D', hi, _⟩
      · rw [hg1] at hg2; cases hg2; rfl
      · exact (hn _ hi).elim
    · exact (hn _ hi).elim
  · intro D1 D2 h1 h2
    rcases h1 with rfl | h1
    · rcases h2 with rfl | h2
      · exact hc
      · exact (hn _ h2).elim
    · exact (hn _ h1).elim

/-- §5.2 Operational semantics of RIF-PRD documents: w' is a final state of facts of D from w iff
for SOME list `imps` enumerating the imported documents once each, and SOME renaming `ren` of the
rif:local constants that "ensure[s] that the same symbol does not occur in two different component
rule sets", w' is a final state of the production rule system of "the union of the rule sets
represented by the top-level groups in D and the imported documents", normalised (§4.2.2) and
evaluated with rif:forwardChaining and the default halting test. The associated strategy must be
rif:forwardChaining (`fc`), the only strategy with a normative meaning; for any other strategy the
semantics is left undetermined (`False`). -/
def DocumentSemantics (B : Builtins C) (isIri : C → Bool) (fc : C) (isLocal : C → Bool)
    (res : Resolver C) (D : Document C) (w w' : List (GAtom C)) : Prop :=
  (∀ s, AssocStrategy fc res D s → s = fc) ∧
  ∃ (imps : List (Document C)) (ren : Nat → C → C),
    imps.Nodup ∧ ImportsAre res D imps ∧ RenamesLocalsApart isLocal ren ∧
    PRDFinalFacts B isIri (documentRuleSet ren (D :: imps)) w w'

end Docs

/-! ### §12.3 Herbrand interpretations, literal definition -/

section Herbrand
variable {C : Type}

/-- §12.3 Definition (Herbrand interpretation), literally: "A semantic structure, I, is a Herbrand
interpretation, if the set of all the ground formulas which are true with respect to I (that is, of
which I is a model), is a subset of the corresponding Herbrand base, B[I]" (the Herbrand base being
"the set of all the well-formed ground atomic formulas"; well-formedness is not even required
here). -/
def IsHerbrandLit (S : SemStruct C) : Prop :=
  ∀ φ : Formula C, φ.isGround = true → Models S φ → ∃ g : GAtom C, φ = .atomic g.toAtomic

/-- Observation O15: no semantic structure is a Herbrand interpretation in the literal sense, since
the ground formula And() "is treated as a tautology" (true in every structure) but is not an atomic
formula. The translation therefore reads "ground formulas" as "ground atomic formulas" and uses
`IsHerbrand` (domain = ground terms). -/
theorem no_herbrand_literal (S : SemStruct C) : ¬ IsHerbrandLit S := by
  intro h
  obtain ⟨g, hg⟩ := h (.and []) (by rfl) (TVal_and_nil S S.IV)
  cases hg

end Herbrand

end Owl2Verify.SemWeb.Full.RifPrd
