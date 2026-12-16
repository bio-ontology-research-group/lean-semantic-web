import Owl2Verify.SemWeb.Full.Ontolex.Vocab
import Owl2Verify.SemWeb.Full.Ontolex.Axioms
import Owl2Verify.SemWeb.Full.Ontolex.Semantics
import Owl2Verify.SemWeb.Full.Ontolex.Modules
import Owl2Verify.SemWeb.Full.Ontolex.ExamplesCore
import Owl2Verify.SemWeb.Full.Ontolex.ExamplesSynsem
import Owl2Verify.SemWeb.Full.Ontolex.ExamplesVartransLime
import Owl2Verify.SemWeb.Full.Ontolex.Gaps

/-!
  Owl2Verify.SemWeb.Full.Ontolex
  Umbrella module for the Lean translation of the Lexicon Model for Ontologies
  (OntoLex-lemon), W3C Ontology-Lexicon Community Group, Final Community Group Report,
  10 May 2016 (https://www.w3.org/2016/05/ontolex/).  Coverage:
  `audit/semweb/coverage/ontolex.md`.

  This file adds one global fact: the ontology has a model (the empty one), so its axioms
  contain no outright contradiction.
-/

namespace Owl2Verify.SemWeb.Full.Ontolex

/-- The interpretation with one element and no property instances. -/
def emptyI : Interp where
  Δ := Unit
  den _ := ()
  rel _ _ _ := False
  dt _ _ := True

/-- Axioms that hold in `emptyI`: all except equivalences with a class expression that could
    be satisfied without property instances, and chains of length 0. -/
def Ax.okEmpty : Ax → Bool
  | .equivClass _ (.minQ (_ + 1) _ _) => true
  | .equivClass _ _ => false
  | .chain [] _ => false
  | _ => true

theorem Ax.sat_emptyI : ∀ (a : Ax), a.okEmpty = true → a.sat emptyI
  | .subClass _ _, _ => fun _ hx => hx.elim
  | .equivClass c d, h => by
    cases d with
    | minQ n p e =>
      cases n with
      | zero => simp [Ax.okEmpty] at h
      | succ n =>
        intro x
        refine ⟨fun hx => hx.elim, fun ⟨l, _, hl, hall⟩ => ?_⟩
        match l, hl with
        | y :: _, _ => exact (hall y (List.mem_cons_self ..)).1.elim
    | _ => simp [Ax.okEmpty] at h
  | .domain _ _, _ => fun _ _ h => h.elim
  | .range _ _, _ => fun _ _ h => h.elim
  | .subProp _ _, _ => fun _ _ h => h.elim
  | .inverse _ _, _ => fun _ _ => ⟨fun h => h.elim, fun h => h.elim⟩
  | .functional _, _ => fun _ _ _ h => h.elim
  | .invFunctional _, _ => fun _ _ _ h => h.elim
  | .symmetric _, _ => fun _ _ h => h.elim
  | .chain ps _, h => by
    cases ps with
    | nil => simp [Ax.okEmpty] at h
    | cons q qs => exact fun _ _ ⟨_, hm, _⟩ => hm.elim
  | .subPropOfChain _ _, _ => fun _ _ h => h.elim

/-- The OntoLex-lemon ontology (all 176 axioms) is consistent. -/
theorem ontology_consistent : Consistent ontology [] := by
  have hall : ∀ a ∈ ontology, a.okEmpty = true := by decide +kernel
  exact ⟨emptyI, fun a ha => Ax.sat_emptyI a (hall a ha), fun _ h => nomatch h⟩

end Owl2Verify.SemWeb.Full.Ontolex
