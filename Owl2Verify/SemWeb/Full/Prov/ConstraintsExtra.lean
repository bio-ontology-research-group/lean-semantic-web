import Owl2Verify.SemWeb.Full.Prov.ConstraintsExamples
/-!
  Owl2Verify.SemWeb.Full.Prov.ConstraintsExtra

  Completion pass (December 2026) for PROV-CONSTRAINTS:
  * §2.5 Table 2 (informative index of the inferences and constraints per type and relation),
    transcribed and checked against the rule data;
  * §3 compliance clauses with formal content (validity and equivalence checkers must give the
    answers of the normal-form procedure);
  * §5 (introduction) the application of an inference, checked on a case;
  * §6.2 (introduction) `follows` as the inverse of `precedes`;
  * §7.2 document equivalence with an exact search for the bundle permutation (the first pass
    matched greedily), with a proof that the search is exactly the text's "there exists a
    permutation P".
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints

open Owl2Verify.SemWeb.Full.Prov

/-! ## §2.5 Table 2: summary of inferences and constraints -/

/-- A Table 2 row: type or relation, the numbers of the inferences and constraints listed for it
(in the order printed), and the component number. -/
structure Table2Row where
  concept : Dm.Concept
  rules : List Nat
  component : Nat
deriving DecidableEq, Repr

/-- PROV-CONSTRAINTS §2.5 Table 2, every row as printed (note: "Influence" has a row in
component 2, "No specific constraints", and another in component 3). -/
def table2 : List Table2Row :=
  [ ⟨.entity, [7, 21, 22, 54, 55], 1⟩,
    ⟨.activity, [8, 22, 28, 29, 54, 55], 1⟩,
    ⟨.generation, [6, 15, 23, 24, 34, 36, 37, 39, 41, 42, 43, 44, 45, 47, 48, 49, 53, 50], 1⟩,
    ⟨.usage, [6, 15, 23, 33, 37, 38, 41, 53, 50], 1⟩,
    ⟨.communication, [5, 15, 23, 35, 53, 50], 1⟩,
    ⟨.start, [9, 15, 23, 26, 28, 30, 33, 34, 35, 31, 43, 47, 53, 50], 1⟩,
    ⟨.end, [10, 15, 23, 27, 29, 30, 33, 34, 35, 32, 44, 47, 53, 50], 1⟩,
    ⟨.invalidation, [15, 23, 25, 36, 38, 40, 43, 44, 46, 47, 48, 49, 53, 50], 1⟩,
    ⟨.derivation, [11, 15, 23, 41, 42, 50], 2⟩,
    ⟨.revision, [12], 2⟩,
    ⟨.quotation, [], 2⟩,
    ⟨.primarySource, [], 2⟩,
    ⟨.influence, [], 2⟩,
    ⟨.agent, [22, 54], 3⟩,
    ⟨.attribution, [13, 15, 23, 48, 53, 50], 3⟩,
    ⟨.association, [15, 23, 47, 53, 50], 3⟩,
    ⟨.delegation, [14, 15, 23, 49, 53, 50], 3⟩,
    ⟨.influence, [15, 23], 3⟩,
    ⟨.bundleConstructor, [], 4⟩,
    ⟨.bundleType, [], 4⟩,
    ⟨.alternate, [16, 17, 18, 50], 5⟩,
    ⟨.specialization, [19, 20, 21, 45, 46, 52, 50], 5⟩,
    ⟨.collection, [], 6⟩,
    ⟨.membership, [56, 50], 6⟩ ]

/-- The PROV-CONSTRAINTS relation of a PROV-DM type or relation. -/
def conceptRel : Dm.Concept → Option Rel
  | .entity => some .entity | .activity => some .activity | .agent => some .agent
  | .generation => some .wasGeneratedBy | .usage => some .used
  | .communication => some .wasInformedBy | .start => some .wasStartedBy
  | .end => some .wasEndedBy | .invalidation => some .wasInvalidatedBy
  | .derivation => some .wasDerivedFrom | .attribution => some .wasAttributedTo
  | .association => some .wasAssociatedWith | .delegation => some .actedOnBehalfOf
  | .influence => some .wasInfluencedBy | .alternate => some .alternateOf
  | .specialization => some .specializationOf | .membership => some .hadMember
  | _ => none

/-- The §6.3 type of a PROV-DM type (Constraints 50, 54-56 speak about types). -/
def conceptPType : Dm.Concept → Option PType
  | .entity => some .entity | .activity => some .activity | .agent => some .agent
  | .collection => some .collection | .emptyCollection => some .emptyCollection
  | _ => none

/-- All relation atoms of the rules with number `n` (hypotheses and conclusions). -/
def atomsOf (n : Nat) : List (Atom Nat) :=
  ((inferences natK).filter (·.num == n)).flatMap (fun r => r.hyps ++ r.concl) ++
  ((uniqueness (C := Nat)).filter (·.num == n)).flatMap (·.hyps) ++
  ((orderings (C := Nat)).filter (·.num == n)).flatMap (·.hyps) ++
  ((typing50 natK).filter (·.num == n)).flatMap (·.hyps) ++
  ((impossibilities (C := Nat) ++ typeImpossibilities).filter
    (fun (t : Impossibility Nat) => t.num == n)).flatMap (fun (t : Impossibility Nat) => t.hyps)

/-- All type atoms of the rules with number `n`. -/
def typesOf (n : Nat) : List PType :=
  ((typing50 natK).filter (·.num == n)).flatMap (fun t => t.concl.map (·.2)) ++
  ((impossibilities (C := Nat) ++ typeImpossibilities).filter
    (fun (t : Impossibility Nat) => t.num == n)).flatMap
    (fun (t : Impossibility Nat) => t.typeHyps.map (fun (p : PTerm Nat × PType) => p.2))

/-- Rule `n` mentions concept `c`: an atom of its relation, a key constraint on it, a type
atom of its type, (Revision) a derivation atom with `prov:type='prov:Revision'`, or
(Generation, Usage) a derivation atom whose generation or usage argument is not `-` (as in
Constraint 41, which orders the generation and usage events of a derivation). -/
def mentions (n : Nat) (c : Dm.Concept) : Bool :=
  (atomsOf n).any (fun a => conceptRel c == some a.rel ||
      (c == .revision && a.rel == .wasDerivedFrom && a.attrs == .has natK.provType natK.revision) ||
      -- the generation and usage of a derivation, wasDerivedFrom(id; e2,e1,a,g2,u1)
      (c == .generation && a.rel == .wasDerivedFrom && (a.args[4]?.any (· != .ph))) ||
      (c == .usage && a.rel == .wasDerivedFrom && (a.args[5]?.any (· != .ph)))) ||
  (typesOf n).any (fun t => conceptPType c == some t) ||
  (keys.any (fun k => k.num == n && conceptRel c == some k.rel))

/-- Every inference or constraint that Table 2 lists for a type or relation mentions it in the
transcribed rules, with one exception: Constraint 48 (wasAttributedTo-ordering) is listed for
Invalidation, but its two rules (text: "wasAttributedTo(_at; e,ag,_attrs) and
wasGeneratedBy(gen1; ag,...) and wasGeneratedBy(gen2; e,...)" and "... wasStartedBy(start1;
ag,...) and wasGeneratedBy(gen2; e,...)") contain no invalidation.  Every number in Table 2 is
a rule number 5-56. -/
theorem table2_sound_except_con48 :
    (table2.flatMap (fun r => (r.rules.filter (fun n => !mentions n r.concept)).map
      (fun n => (r.concept, n)))) = [(.invalidation, 48)] ∧
    table2.all (fun r => r.rules.all (fun n => 5 ≤ n && n ≤ 56)) = true := by decide +kernel

/-- The number of a PROV-DM component (Table 3 of PROV-DM). -/
def componentNum : Dm.Component → Nat
  | .entitiesActivities => 1 | .derivations => 2 | .agentsResponsibilityInfluence => 3
  | .bundles => 4 | .alternate => 5 | .collections => 6

/-- Table 2's components agree with PROV-DM Table 6 (`Dm.Concept.component`), and the only
concept with two rows is Influence (components 2 and 3, the second agreeing with Table 6). -/
theorem table2_components :
    (table2.filter (fun r => r.component != componentNum r.concept.component)).map (·.concept) =
      [.influence] ∧
    (table2.filter (·.concept == .influence)).map (fun r => (r.component, r.rules)) =
      [(2, []), (3, [15, 23])] := by decide

/-- Rules that mention a relation, by the text of their boxes, without being listed in its
row: Inference 7 concludes `wasGeneratedBy(_gen; e,...)` and `wasInvalidatedBy(_inv; e,...)`
(not in the Generation and Invalidation rows); Inference 11 concludes `wasGeneratedBy(gen;
e2,a,...)` and `used(use; a,e1,...)` (not in Generation, Usage); Constraint 48's second rule has
`wasStartedBy(start1; ag,...)` (not in Start); Constraint 49's second rule has
`wasStartedBy(start1; ag1,...)` and `wasEndedBy(end2; ag2,...)` (not in Start, End). -/
theorem table2_omissions :
    [(7, Dm.Concept.generation), (7, .invalidation), (11, .generation), (11, .usage),
     (48, .start), (49, .start), (49, .end)].all (fun (n, c) =>
      mentions n c && !(table2.any (fun r => r.concept == c && r.rules.contains n))) = true := by
  decide +kernel

/-! ## §3 Compliance with this document -/

section Compliance
variable {C : Type} [DecidableEq C]

/-- §3 "If checking validity or equivalence, the results MUST be the same as would be obtained
by computing normal forms as defined in this specification": a validity checker is compliant
when it accepts exactly the valid instances and rejects exactly the invalid ones (relative to
the rule order `R`, see Observation 1). -/
def CompliantValidityChecker (R : Rules C) (check : Instance C → Bool) : Prop :=
  ∀ I, (check I = true → Valid R I) ∧ (check I = false → Invalid R I)

/-- §3, equivalence: a compliant equivalence checker agrees with `Equivalent` for the chosen
relation on invalid instances. -/
def CompliantEquivalenceChecker (R : Rules C) (eqInvalid : Instance C → Instance C → Prop)
    (check : Instance C → Instance C → Bool) : Prop :=
  ∀ I J, check I J = true ↔ Equivalent R eqInvalid I J

/-- A checker that answers like the normal-form procedure with enough fuel for every input is
compliant ("Applications that explicitly compute normal forms ... are by definition
compliant"). -/
theorem compliant_of_fuel (R : Rules C) (fuel : Instance C → Nat × Nat)
    (h : ∀ I, (validateInstance R (fuel I).1 (fuel I).2 I).isValid = true ∨
      (validateInstance R (fuel I).1 (fuel I).2 I).isInvalid = true) :
    CompliantValidityChecker R
      (fun I => (validateInstance R (fuel I).1 (fuel I).2 I).isValid) := by
  intro I
  refine ⟨fun hv => ⟨_, _, hv⟩, fun hv => ?_⟩
  rcases h I with h1 | h1
  · simp only at hv; rw [h1] at hv; exact absurd hv (by decide)
  · exact ⟨_, _, h1⟩

end Compliance

/-! ## §5 applying an inference; §6.2 follows -/

open Examples in
/-- §5 "If so [the conclusion is satisfied], application of the inference has no effect on the
instance. If not, then a copy the conclusion should be added": Inference 8
(activity-start-end) adds a start and an end to `activity(a,t1,t2)`, and a second application
adds nothing. -/
theorem apply_inference8 :
    let I := expandInstance [s .activity [c .a, l .t1, l .t2]]
    let J := applyInference inf8 I
    J.length = 3 ∧ applyInference inf8 J = J := by decide

/-- §6.2 "follows is defined as the inverse of precedes": the edges of the ordering graph read
backwards. -/
def followsEdges {C} (E : List (Edge C)) : List (Edge C) := E.map (fun (u, o, v) => (v, o, u))

/-- Reading every edge backwards twice gives the graph back (follows is the inverse of
precedes). -/
theorem followsEdges_involutive {C} (E : List (Edge C)) : followsEdges (followsEdges E) = E := by
  induction E with
  | nil => rfl
  | cons e E ih => simp [followsEdges] at *; exact ih

/-! ## §7.2 document equivalence: exact search for the permutation -/

/-- Is there a reordering of `ys` that matches `xs` element by element under `p`?  Tries every
candidate for each element (no greedy choice). -/
def permMatchB {α β} [DecidableEq β] (p : α → β → Bool) : List α → List β → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => ys.any (fun y => p x y && permMatchB p xs (ys.erase y))

theorem permMatchB_sound {α β} [DecidableEq β] (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β), permMatchB p xs ys = true →
      ∃ l, List.Perm l ys ∧ Forall2 (fun x y => p x y = true) xs l := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => exact ⟨[], List.Perm.refl _, trivial⟩
    | cons _ _ => simp [permMatchB] at h
  | cons x xs ih =>
    intro ys h
    simp only [permMatchB, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨y, hy, hpxy, hrest⟩ := h
    obtain ⟨l, hl, hf⟩ := ih _ hrest
    exact ⟨y :: l, (hl.cons y).trans (List.perm_cons_erase hy).symm, hpxy, hf⟩

theorem permMatchB_complete {α β} [DecidableEq β] (p : α → β → Bool) :
    ∀ (xs : List α) (ys : List β) (l : List β), List.Perm l ys →
      Forall2 (fun x y => p x y = true) xs l → permMatchB p xs ys = true := by
  intro xs
  induction xs with
  | nil =>
    intro ys l hp hf
    cases l with
    | nil =>
      have : ys = [] := hp.symm.eq_nil
      subst this; rfl
    | cons _ _ => exact absurd hf (by simp [Forall2])
  | cons x xs ih =>
    intro ys l hp hf
    cases l with
    | nil => exact absurd hf (by simp [Forall2])
    | cons y l =>
      obtain ⟨hpxy, hf'⟩ := hf
      have hy : y ∈ ys := hp.subset (List.mem_cons_self ..)
      have hp' : List.Perm l (ys.erase y) := (hp.trans (List.perm_cons_erase hy)).cons_inv
      simp only [permMatchB, List.any_eq_true, Bool.and_eq_true]
      exact ⟨y, hy, hpxy, ih _ _ hp' hf'⟩

section Docs
variable {C : Type} [DecidableEq C]

/-- Bundle `bi = b'P(i)` and `Ii` equivalent to `I'P(i)`. -/
def bundleMatchB (R : Rules C) (rounds merges : Nat) (x y : C × Instance C) : Bool :=
  decide (x.1 = y.1) && equivalentB R rounds merges x.2 y.2 == some true

/-- §7.2 "Two (valid) PROV documents (I0,[b1=I1,...,bn=In]) and (I'0,[b1'=I'1,...,b'm=I'm]) are
equivalent if I0 is equivalent to I'0 and n = m and there exists a permutation P : {1..n} ->
{1..n} such that for each i, bi = b'P(i) and Ii is equivalent to I'P(i)."  Exact search for P. -/
def equivalentDocExactB (R : Rules C) (rounds merges : Nat) (D E : PDocument C) : Bool :=
  equivalentB R rounds merges D.toplevel E.toplevel == some true &&
  D.bundles.length == E.bundles.length &&
  permMatchB (bundleMatchB R rounds merges) D.bundles E.bundles

/-- The exact checker is the text's definition (with the executable instance equivalence). -/
theorem equivalentDocExactB_iff (R : Rules C) (rounds merges : Nat) (D E : PDocument C) :
    equivalentDocExactB R rounds merges D E = true ↔
      equivalentB R rounds merges D.toplevel E.toplevel = some true ∧
      D.bundles.length = E.bundles.length ∧
      ∃ l, List.Perm l E.bundles ∧
        Forall2 (fun x y => bundleMatchB R rounds merges x y = true) D.bundles l := by
  simp only [equivalentDocExactB, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, permMatchB_sound _ _ _ h3⟩
  · rintro ⟨h1, h2, l, hl, hf⟩
    exact ⟨⟨h1, h2⟩, permMatchB_complete _ _ _ l hl hf⟩

end Docs

open Examples in
/-- §7.2 on the examples: reversing the bundles keeps equivalence; renaming a bundle or
changing a bundle's content breaks it; documents with different numbers of bundles are not
equivalent. -/
theorem document_equivalence_exact :
    equivalentDocExactB R 10 60 (doc1 .b2)
      { (doc1 .b2) with bundles := (doc1 .b2).bundles.reverse } = true ∧
    equivalentDocExactB R 10 60 (doc1 .b2) (doc1 .b1) = false ∧
    equivalentDocExactB R 10 60 (doc1 .b2)
      { (doc1 .b2) with bundles := [(.b1, expandInstance [s .entity [c .e]]),
                                    (.b2, expandInstance [s .entity [c .e2]])] } = false ∧
    equivalentDocExactB R 10 60 (doc1 .b2)
      { (doc1 .b2) with bundles := (doc1 .b2).bundles.take 1 } = false := by decide

end Owl2Verify.SemWeb.Full.Prov.Constraints
