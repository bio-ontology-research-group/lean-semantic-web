import Owl2Verify.SemWeb.Full.Prov.Normalise
/-!
  Owl2Verify.SemWeb.Full.Prov.ConstraintsExamples

  Validation of the PROV-CONSTRAINTS translation against the document's own examples and
  stated facts, all checked by `decide` (kernel evaluation of the executable normaliser and
  validity checker), and a re-statement of the earlier audit's finding VOC-1 (normal forms are
  not unique up to isomorphism) on the full rule set.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints.Examples

set_option maxRecDepth 100000
open Owl2Verify.SemWeb.Full.Prov.Constraints

/-- Constants of the examples. -/
inductive X where
  | a | a0 | a1 | a2 | a3 | e | e0 | e1 | e2 | ag | bob | c | g | u | id | id1
  | t1 | t2 | t3 | provType | revision | emptyCollection | person | location | paris | color
  | red | k1 | v1 | k2 | v2 | b1 | b2
deriving DecidableEq, Repr

def K : ProvConsts X := ⟨.provType, .revision, .emptyCollection⟩
def R : Rules X := provRules K

@[reducible] def c (x : X) : Term X := .const x
@[reducible] def l (x : X) : Term X := .lit x
/-- A compact statement with omitted identifier and attributes. -/
@[reducible] def s (r : Rel) (args : List (Term X)) (at' : Attrs X := []) : SurfaceStmt X :=
  ⟨r, none, args, if at'.isEmpty then none else some at'⟩
/-- A compact statement with identifier. -/
@[reducible] def si (r : Rel) (i : X) (args : List (Term X)) (at' : Attrs X := []) : SurfaceStmt X :=
  ⟨r, some (c i), args, if at'.isEmpty then none else some at'⟩

def nf (I : List (SurfaceStmt X)) : NormResult X := normalise R 10 60 I
def val (I : List (SurfaceStmt X)) : Validity X := validate R 10 60 I

def nfGet : NormResult X → Instance X
  | .ok I => I
  | _ => []

/-! ## §4 unification -/

/-- §4: two distinct constants do not unify; a variable unifies with anything; the placeholder
unifies only with itself or a variable. -/
theorem unification_cases :
    unify (c .e1) (c .e2) = none ∧ unify (Term.var 3) (c .e1) = some [(3, c .e1)] ∧
    unify (c .e1) (Term.var 3) = some [(3, c .e1)] ∧ unify (Term.ph : Term X) .ph = some [] ∧
    unify (Term.ph) (c .e1) = none ∧ unify (Term.var 2 : Term X) (.var 2) = some [] := by decide

/-! ## §5.1 Definitions 1-4 -/

/-- Definition 1 + Definition 4: `used(a, e)` becomes `used(x0; a, e, x1)`. -/
theorem def1_def4_used :
    expandInstance [s .used [c .a, c .e]] = [⟨.used, [.var 0, c .a, c .e, .var 1], []⟩] := by decide

/-- Definition 1: `r(-; a1,...,an)` has a fresh identifier as well. -/
theorem def1_placeholder_id :
    expandInstance [⟨.wasGeneratedBy, some .ph, [c .e, c .a, l .t1], none⟩] =
      [⟨.wasGeneratedBy, [.var 0, c .e, c .a, l .t1], []⟩] := by decide

/-- Definitions 2-4: `activity(a)` becomes `activity(a, x0, x1, [])`. -/
theorem def2_def3_activity :
    expandInstance [s .activity [c .a]] = [⟨.activity, [c .a, .var 0, .var 1], []⟩] := by decide

/-- Definition 3 + Table 3: `wasDerivedFrom(e2, e1)` keeps its three non-expandable `-`. -/
theorem def3_derivation_short :
    expandInstance [s .wasDerivedFrom [c .e2, c .e1]] =
      [⟨.wasDerivedFrom, [.var 0, c .e2, c .e1, .ph, .ph, .ph], []⟩] := by decide

/-- Definition 4 (wasDerivedFrom clauses): with the activity given, generation and usage are
expanded. -/
theorem def4_derivation_with_activity :
    expandInstance [s .wasDerivedFrom [c .e2, c .e1, c .a, .ph, .ph]] =
      [⟨.wasDerivedFrom, [.var 0, c .e2, c .e1, c .a, .var 1, .var 2], []⟩] := by decide

/-- Table 3: the plan of `wasAssociatedWith` is not expandable, the agent is. -/
theorem table3_association :
    expandInstance [s .wasAssociatedWith [c .a, .ph, .ph]] =
      [⟨.wasAssociatedWith, [.var 0, c .a, .var 1, .ph], []⟩] := by decide

/-! ## §6.1 merging examples -/

/-- §6.1: "wasGeneratedBy(id1; e,a,-,[prov:location="Paris"]) wasGeneratedBy(-; e,a,-,[color="Red"])
When the uniqueness and key constraints are applied, the instance is normalized to the following
form: wasGeneratedBy(id1; e,a,_t,[prov:location="Paris",color="Red"])".  The normal form has
exactly one generation; it has identifier id1, entity e, activity a, an existential time, and
both attributes. -/
def mergeGen : List (SurfaceStmt X) :=
  [si .wasGeneratedBy .id1 [c .e, c .a, .ph] [(.location, .paris)],
   ⟨.wasGeneratedBy, some .ph, [c .e, c .a, .ph], some [(.color, .red)]⟩]

theorem merge_generation_example :
    (match nf mergeGen with
     | .ok I => (I.filter (·.rel == .wasGeneratedBy)).map (fun st =>
         (st.args.take 3, (st.args[3]?).map (fun t => (Term.vars t).length),
          setEqB st.attrs [(.location, .paris), (.color, .red)]))
     | _ => []) = [([c .id1, c .e, c .a], some 1, true)] := by decide

/-- §6.1: "activity(a,2011-11-16T16:00:00,_t1,[a=1]) and activity(a,_t2,2011-11-16T18:00:00,[b=2])
... The merge of these two statements ... is activity(a,2011-11-16T16:00:00,2011-11-16T18:00:00,
[a=1,b=2])." -/
theorem merge_activity_example :
    (match nf [s .activity [c .a, l .t1, .ph] [(.k1, .v1)], s .activity [c .a, .ph, l .t2] [(.k2, .v2)]] with
     | .ok I => (I.filter (·.rel == .activity)).map (fun st =>
         (st.args, setEqB st.attrs [(.k1, .v1), (.k2, .v2)]))
     | _ => []) = [([c .a, l .t1, l .t2], true)] := by decide

/-- Constraint 22/28: conflicting start times are a merge failure, so the instance is invalid. -/
theorem conflicting_times_invalid :
    (val [s .activity [c .a, l .t1, .ph], s .activity [c .a, l .t2, .ph]]) matches
      .normalisationFails := by decide

/-! ## §5.2 wasInformedBy is not transitive -/

/-- §5.2 "We cannot infer wasInformedBy(a3,a1) from these statements alone": the normal form of
`wasInformedBy(a2,a1), wasInformedBy(a3,a2)` has no communication from a1 to a3. -/
theorem informedBy_not_transitive :
    (nfGet (nf [s .wasInformedBy [c .a2, c .a1], s .wasInformedBy [c .a3, c .a2]])).any
      (fun st => st.rel == .wasInformedBy && st.args.drop 1 == [c .a3, c .a1]) = false := by decide

/-! ## §6.4 examples and the discussion of Constraint 55 -/

/-- §6.4 "wasInfluencedBy(id;e2,e1) wasDerivedFrom(id;e2,e1) This satisfies the disjointness
constraint." -/
theorem influence_derivation_same_id_valid :
    (val [si .wasInfluencedBy .id [c .e2, c .e1], si .wasDerivedFrom .id [c .e2, c .e1]]).isValid
      = true := by decide

/-- §6.4 "wasInfluencedBy(id; e2,e1) This is valid". -/
theorem lone_influence_valid : (val [si .wasInfluencedBy .id [c .e2, c .e1]]).isValid = true := by
  decide

/-- §6.4 "one can assert both entity(a1) and agent(a1) in a valid PROV instance.  Similarly ...
one can assert both activity(a1) and agent(a1) in a valid PROV instance." -/
theorem entity_agent_valid :
    (val [s .entity [c .a1], s .agent [c .a1]]).isValid = true ∧
    (val [s .activity [c .a1], s .agent [c .a1]]).isValid = true := by decide

/-- §6.4 "disjointness can be ensured by explicitly asserting the agent as both agent and entity,
and applying Constraint 55": agent(Bob,[type=Person]), entity(Bob), activity(Bob) is invalid. -/
theorem bob_entity_activity_invalid :
    (val [s .agent [c .bob] [(.provType, .person)], s .entity [c .bob], s .activity [c .bob]])
      matches .typeDisjointness := by decide

/-- Constraint 52: specializationOf(e,e) is invalid. -/
theorem specialization_reflexive_invalid :
    (val [s .specializationOf [c .e, c .e]]) matches .impossible := by decide

/-- Constraint 51: a derivation with a generation but no activity is invalid. -/
theorem unspecified_derivation_invalid :
    (val [s .wasDerivedFrom [c .e2, c .e1, .ph, c .g, .ph]]) matches .impossible := by decide

/-- Constraint 56: an empty collection with a member is invalid. -/
theorem empty_collection_member_invalid :
    (val [s .entity [c .c] [(.provType, .emptyCollection)], s .hadMember [c .c, c .e]])
      matches .typeDisjointness := by decide

/-- Constraint 42: mutual derivation of two declared entities gives a strict cycle. -/
theorem derivation_cycle_invalid :
    (val [s .entity [c .e1], s .entity [c .e2], s .wasDerivedFrom [c .e2, c .e1],
      s .wasDerivedFrom [c .e1, c .e2]]) matches .orderingCycle := by decide

/-- Constraint 53 (identifier shared by a usage and a generation): invalid.  The violation is
already detected during normalisation (Inference 15 gives two wasInfluencedBy statements with
the same identifier and swapped arguments, whose merge fails). -/
theorem property_overlap_invalid :
    (val [si .used .id [c .a, c .e], si .wasGeneratedBy .id [c .e, c .a]]).isInvalid = true := by
  decide

/-- Constraint 54: an identifier used for an entity and a usage is invalid. -/
theorem object_property_overlap_invalid :
    (val [s .entity [c .id], si .used .id [c .a, c .e]]) matches .impossible := by decide

/-- Constraint 37: an entity generated by an activity and used before (an ordering that cannot
be expressed directly, since times are irrelevant) — here a consistent history: valid. -/
theorem generation_usage_valid :
    (val [s .entity [c .e], s .activity [c .a1], s .activity [c .a2],
      s .wasGeneratedBy [c .e, c .a1], s .used [c .a2, c .e]]).isValid = true := by decide

/-! ## §7.1 equivalence -/

/-- Reordering statements preserves equivalence; renaming existential identifiers (here both
sides have omitted identifiers) preserves equivalence. -/
theorem equivalence_reorder :
    equivalentB R 10 60 (expandInstance [s .used [c .a, c .e], s .entity [c .e]])
      (expandInstance [s .entity [c .e], s .used [c .a, c .e]]) = some true := by decide

/-- "Replacing two different names with equal names, however, can change the meaning": two
usages with distinct unknown identifiers are not equivalent to one usage. -/
theorem equivalence_distinct_names :
    equivalentB R 10 60
      (expandInstance [si .used .id [c .a, c .e], si .used .id1 [c .a, c .e1]])
      (expandInstance [si .used .id [c .a, c .e], si .used .id [c .a, c .e1]]) = some false := by
  decide

/-! ## §7.2 documents -/

/-- A document whose bundle names repeat is not valid; with distinct names it is. -/
def doc1 (b : X) : PDocument X :=
  { toplevel := expandInstance [s .entity [c .b1]],
    bundles := [(.b1, expandInstance [s .entity [c .e]]), (b, expandInstance [s .entity [c .e1]])] }

theorem document_validity :
    validDocB R 10 60 (doc1 .b2) = true ∧ validDocB R 10 60 (doc1 .b1) = false := by decide

/-- §7.2 document equivalence up to permutation of bundles. -/
theorem document_equivalence :
    equivalentDocB R 10 60 (doc1 .b2)
      { (doc1 .b2) with bundles := (doc1 .b2).bundles.reverse } = true := by decide

/-! ## Appendix A: weak acyclicity of Inferences 5-21 -/

/-- Appendix A: "the definitions, inferences, and uniqueness and key constraints are weakly
acyclic" — the inferences, as transcribed, are weakly acyclic (dependency graph over term
positions; attribute positions are not term positions). -/
theorem inferences_weakly_acyclic : weaklyAcyclicB (inferences K) = true := by decide

/-- Sanity check of the checker: the document's non-terminating example "R(x,y) ⇒ ∃z.
R(x,z) ∧ R(z,y)" (here with relation alternateOf) is not weakly acyclic. -/
theorem nonterminating_example_not_wa :
    weaklyAcyclicB [(⟨0, "R", [mk .alternateOf [vv 0, vv 1]],
      [mk .alternateOf [vv 0, vv 2], mk .alternateOf [vv 2, vv 1]]⟩ : Inference X)] = false := by
  decide

/-! ## Re-statement of the earlier audit's VOC-1 on the full rule set -/

/-- The witness of VOC-1 (audit/semweb/vocabularies.md): `wasInformedBy(a2,a1); used(a2,e0);
wasStartedBy(a3,e0,a1)`. -/
def voc1 : List (SurfaceStmt X) :=
  [s .wasInformedBy [c .a2, c .a1], s .used [c .a2, c .e0], s .wasStartedBy [c .a3, c .e0, c .a1]]

/-- The same rules with Inference 9 applied first in each round (a legal order: §7.1 says the
algorithm "terminates, independently of the order in which inferences and constraints are
applied"). -/
def R9 : Rules X := { R with inferences := inf9 :: (inferences K).filter (fun r => r.num != 9) }

/-- VOC-1 on the full model: the instance is valid under both orders, both runs reach a normal
form, and the two normal forms are not isomorphic (12 vs 8 statements).  Hence "unique (up to
isomorphism) normal form" (§7.1) fails for the document's own procedure, and the equivalence of
§7.1 depends on the rule order. -/
theorem voc1_full_model :
    (val voc1).isValid = true ∧ (validate R9 10 60 voc1).isValid = true ∧
    (match normalise R 10 60 voc1, normalise R9 10 60 voc1 with
     | .ok I, .ok J => (I.length, J.length, isoB I J)
     | _, _ => (0, 0, true)) = (12, 8, false) := by decide

/-- Both runs return normal forms (no rule applicable), by the soundness theorem. -/
theorem voc1_both_normal :
    (match normalise R 10 60 voc1, normalise R9 10 60 voc1 with
     | .ok I, .ok J => isNormalB R I && isNormalB R9 J
     | _, _ => false) = true := by decide

/-! ## §8 Glossary (normative definitions of order-theoretic terms) -/

namespace Glossary
variable {X : Type} (R : X → X → Prop)

/-- "antisymmetric: ... if x R y and y R x then x = y." -/
def Antisymmetric : Prop := ∀ x y, R x y → R y x → x = y
/-- "asymmetric: ... x R y and y R x do not hold for any elements x, y of X." -/
def Asymmetric : Prop := ∀ x y, R x y → ¬ R y x
/-- "reflexive: ... for any element x of X, we have x R x." -/
def Reflexive : Prop := ∀ x, R x x
/-- "irreflexive: ... x R x does not hold for any element x of X." -/
def Irreflexive : Prop := ∀ x, ¬ R x x
/-- "symmetric: ... if x R y then y R x." -/
def Symmetric : Prop := ∀ x y, R x y → R y x
/-- "transitive: ... if x R y and y R z then x R z." -/
def Transitive : Prop := ∀ x y z, R x y → R y z → R x z
/-- "An equivalence relation is a relation that is reflexive, symmetric, and transitive." -/
def EquivalenceRel : Prop := Reflexive R ∧ Symmetric R ∧ Transitive R
/-- "A partial order is a relation that is reflexive, antisymmetric, and transitive." -/
def PartialOrder : Prop := Reflexive R ∧ Antisymmetric R ∧ Transitive R
/-- "A preorder is a relation that is reflexive and transitive." -/
def Preorder : Prop := Reflexive R ∧ Transitive R
/-- "A strict partial order is a relation that is irreflexive, asymmetric and transitive." -/
def StrictPartialOrder : Prop := Irreflexive R ∧ Asymmetric R ∧ Transitive R
/-- "A strict preorder is a relation that is irreflexive and transitive." -/
def StrictPreorder : Prop := Irreflexive R ∧ Transitive R

/-- A strict preorder is already asymmetric, so the two strict notions of the glossary coincide. -/
theorem strictPreorder_iff_strictPartialOrder : StrictPreorder R ↔ StrictPartialOrder R := by
  constructor
  · intro ⟨hi, ht⟩
    exact ⟨hi, fun x y hxy hyx => hi x (ht x y x hxy hyx), ht⟩
  · intro ⟨hi, _, ht⟩
    exact ⟨hi, ht⟩
end Glossary

end Owl2Verify.SemWeb.Full.Prov.Constraints.Examples
