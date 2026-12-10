import Owl2Verify.SemWeb.Full.Prov.ConstraintsBasic
/-!
  Owl2Verify.SemWeb.Full.Prov.ConstraintsRules

  PROV-CONSTRAINTS Sections 5.2-5.5 (Inferences 5-21) and Section 6 (Constraints 22-56) as
  data, plus the informative Tables 1 and 2 of Section 2 where they carry formal content.
  Every numbered item of the document appears below with its number and name.

  Reading choices (all recorded in audit/semweb/coverage/prov.md, "Observations"):
  * Conclusion attribute lists `[]` hold in any statement that has at least those attributes
    (Appendix A's attribute(id,k,v) reading); `entity(e)` in Inference 16 matches any attribute
    list; `[prov:type='prov:Revision']` (Inference 12) and `[prov:type='prov:EmptyCollection']`
    (Constraint 50) are read as "contains this pair".
  * The duplicated `_attrs` in Constraint 28 are two distinct anonymous variables.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Constraints

/-- The PROV constants that rules mention: the attribute `prov:type` and the values
`'prov:Revision'` (Inference 12) and `'prov:EmptyCollection'` (Constraint 50). -/
structure ProvConsts (C : Type) where
  provType : C
  revision : C
  emptyCollection : C

section Rules
variable {C : Type}

/-- Rule variable / non-placeholder rule variable / atom constructors. -/
@[reducible] def vv (x : Nat) : PTerm C := .v x
@[reducible] def nn (x : Nat) : PTerm C := .nv x
@[reducible] def mk (r : Rel) (args : List (PTerm C)) (a : APat C := .any) : Atom C := ⟨r, args, a⟩

/-! ### §5.2 Entities and Activities -/

/-- Inference 5 (communication-generation-use-inference): "IF wasInformedBy(_id; a2,a1,_attrs)
THEN there exist e, _gen, _t1, _use, and _t2, such that wasGeneratedBy(_gen; e,a1,_t1,[]) and
used(_use; a2,e,_t2,[]) hold." -/
def inf5 : Inference C :=
  ⟨5, "communication-generation-use-inference",
   [mk .wasInformedBy [vv 0, vv 1, vv 2]],
   [mk .wasGeneratedBy [vv 4, vv 3, vv 2, vv 5] .empty, mk .used [vv 6, vv 1, vv 3, vv 7] .empty]⟩

/-- Inference 6 (generation-use-communication-inference): "IF wasGeneratedBy(_gen;
e,a1,_t1,_attrs1) and used(_use; a2,e,_t2,_attrs2) hold THEN there exists _id such that
wasInformedBy(_id; a2,a1,[])". -/
def inf6 : Inference C :=
  ⟨6, "generation-use-communication-inference",
   [mk .wasGeneratedBy [vv 0, vv 1, vv 2, vv 3], mk .used [vv 4, vv 5, vv 1, vv 6]],
   [mk .wasInformedBy [vv 7, vv 5, vv 2] .empty]⟩

/-- Inference 7 (entity-generation-invalidation-inference): "IF entity(e,_attrs) THEN there exist
_gen, _a1, _t1, _inv, _a2, and _t2 such that wasGeneratedBy(_gen; e,_a1,_t1,[]) and
wasInvalidatedBy(_inv; e,_a2,_t2,[])." -/
def inf7 : Inference C :=
  ⟨7, "entity-generation-invalidation-inference",
   [mk .entity [vv 0]],
   [mk .wasGeneratedBy [vv 1, vv 0, vv 2, vv 3] .empty,
    mk .wasInvalidatedBy [vv 4, vv 0, vv 5, vv 6] .empty]⟩

/-- Inference 8 (activity-start-end-inference): "IF activity(a,t1,t2,_attrs) THEN there exist
_start, _e1, _a1, _end, _a2, and _e2 such that wasStartedBy(_start; a,_e1,_a1,t1,[]) and
wasEndedBy(_end; a,_e2,_a2,t2,[])." -/
def inf8 : Inference C :=
  ⟨8, "activity-start-end-inference",
   [mk .activity [vv 0, vv 1, vv 2]],
   [mk .wasStartedBy [vv 3, vv 0, vv 4, vv 5, vv 1] .empty,
    mk .wasEndedBy [vv 6, vv 0, vv 7, vv 8, vv 2] .empty]⟩

/-- Inference 9 (wasStartedBy-inference): "IF wasStartedBy(_id; _a,e1,a1,_t,_attrs), THEN there
exist _gen and _t1 such that wasGeneratedBy(_gen; e1,a1,_t1,[])." -/
def inf9 : Inference C :=
  ⟨9, "wasStartedBy-inference",
   [mk .wasStartedBy [vv 0, vv 1, vv 2, vv 3, vv 4]],
   [mk .wasGeneratedBy [vv 5, vv 2, vv 3, vv 6] .empty]⟩

/-- Inference 10 (wasEndedBy-inference): "IF wasEndedBy(_id; _a,e1,a1,_t,_attrs), THEN there
exist _gen and _t1 such that wasGeneratedBy(_gen; e1,a1,_t1,[])." -/
def inf10 : Inference C :=
  ⟨10, "wasEndedBy-inference",
   [mk .wasEndedBy [vv 0, vv 1, vv 2, vv 3, vv 4]],
   [mk .wasGeneratedBy [vv 5, vv 2, vv 3, vv 6] .empty]⟩

/-! ### §5.3 Derivations -/

/-- Inference 11 (derivation-generation-use-inference): "In this inference, none of a, gen2 or
use1 can be placeholders -.  IF wasDerivedFrom(_id; e2,e1,a,gen2,use1,_attrs), THEN there exists
_t1 and _t2 such that used(use1; a,e1,_t1,[]) and wasGeneratedBy(gen2; e2,a,_t2,[])." -/
def inf11 : Inference C :=
  ⟨11, "derivation-generation-use-inference",
   [mk .wasDerivedFrom [vv 0, vv 1, vv 2, nn 3, nn 4, nn 5]],
   [mk .used [vv 5, vv 3, vv 2, vv 6] .empty, mk .wasGeneratedBy [vv 4, vv 1, vv 3, vv 7] .empty]⟩

/-- Inference 12 (revision-is-alternate-inference): "In this inference, any of _a, _g or _u MAY
be placeholders.  IF wasDerivedFrom(_id; e2,e1,_a,_g,_u,[prov:type='prov:Revision']), THEN
alternateOf(e2,e1)." -/
def inf12 (K : ProvConsts C) : Inference C :=
  ⟨12, "revision-is-alternate-inference",
   [mk .wasDerivedFrom [vv 0, vv 1, vv 2, vv 3, vv 4, vv 5] (.has K.provType K.revision)],
   [mk .alternateOf [vv 1, vv 2] .empty]⟩

/-! ### §5.4 Agents -/

/-- Inference 13 (attribution-inference): "IF wasAttributedTo(_att; e,ag,_attrs) THEN there exist
a, _t, _gen, _assoc, _pl, such that wasGeneratedBy(_gen; e,a,_t,[]) and wasAssociatedWith(_assoc;
a,ag,_pl,[])." -/
def inf13 : Inference C :=
  ⟨13, "attribution-inference",
   [mk .wasAttributedTo [vv 0, vv 1, vv 2]],
   [mk .wasGeneratedBy [vv 5, vv 1, vv 3, vv 4] .empty,
    mk .wasAssociatedWith [vv 6, vv 3, vv 2, vv 7] .empty]⟩

/-- Inference 14 (delegation-inference): "IF actedOnBehalfOf(_id; ag1, ag2, a, _attrs) THEN there
exist _id1, _pl1, _id2, and _pl2 such that wasAssociatedWith(_id1; a, ag1, _pl1, []) and
wasAssociatedWith(_id2; a, ag2, _pl2, [])." -/
def inf14 : Inference C :=
  ⟨14, "delegation-inference",
   [mk .actedOnBehalfOf [vv 0, vv 1, vv 2, vv 3]],
   [mk .wasAssociatedWith [vv 4, vv 3, vv 1, vv 5] .empty,
    mk .wasAssociatedWith [vv 6, vv 3, vv 2, vv 7] .empty]⟩

/-- Inference 15 (influence-inference), ten clauses, e.g. "IF wasGeneratedBy(id; e,a,_t,attrs)
THEN wasInfluencedBy(id; e, a, attrs)."  Clause list in document order:
generation, usage, communication, start, end, invalidation, derivation (_a,_g,_u MAY be
placeholders), attribution, association (_pl MAY be a placeholder), delegation. -/
def inf15 : List (Inference C) :=
  let infl (a b : Nat) : List (Atom C) := [mk .wasInfluencedBy [vv 0, vv a, vv b] (.var 0)]
  [ ⟨15, "influence-inference (generation)",
      [mk .wasGeneratedBy [vv 0, vv 1, vv 2, vv 3] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (usage)",
      [mk .used [vv 0, vv 1, vv 2, vv 3] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (communication)",
      [mk .wasInformedBy [vv 0, vv 1, vv 2] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (start)",
      [mk .wasStartedBy [vv 0, vv 1, vv 2, vv 3, vv 4] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (end)",
      [mk .wasEndedBy [vv 0, vv 1, vv 2, vv 3, vv 4] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (invalidation)",
      [mk .wasInvalidatedBy [vv 0, vv 1, vv 2, vv 3] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (derivation)",
      [mk .wasDerivedFrom [vv 0, vv 1, vv 2, vv 3, vv 4, vv 5] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (attribution)",
      [mk .wasAttributedTo [vv 0, vv 1, vv 2] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (association)",
      [mk .wasAssociatedWith [vv 0, vv 1, vv 2, vv 3] (.var 0)], infl 1 2⟩,
    ⟨15, "influence-inference (delegation)",
      [mk .actedOnBehalfOf [vv 0, vv 1, vv 2, vv 3] (.var 0)], infl 1 2⟩ ]

/-! ### §5.5 Alternate and Specialized Entities -/

/-- Inference 16 (alternate-reflexive): "IF entity(e) THEN alternateOf(e,e)."  (Reading: any
attribute list; see the module note.) -/
def inf16 : Inference C :=
  ⟨16, "alternate-reflexive", [mk .entity [vv 0]], [mk .alternateOf [vv 0, vv 0] .empty]⟩

/-- Inference 17 (alternate-transitive): "IF alternateOf(e1,e2) and alternateOf(e2,e3) THEN
alternateOf(e1,e3)." -/
def inf17 : Inference C :=
  ⟨17, "alternate-transitive", [mk .alternateOf [vv 0, vv 1], mk .alternateOf [vv 1, vv 2]],
   [mk .alternateOf [vv 0, vv 2] .empty]⟩

/-- Inference 18 (alternate-symmetric): "IF alternateOf(e1,e2) THEN alternateOf(e2,e1)." -/
def inf18 : Inference C :=
  ⟨18, "alternate-symmetric", [mk .alternateOf [vv 0, vv 1]], [mk .alternateOf [vv 1, vv 0] .empty]⟩

/-- Inference 19 (specialization-transitive): "IF specializationOf(e1,e2) and
specializationOf(e2,e3) THEN specializationOf(e1,e3)." -/
def inf19 : Inference C :=
  ⟨19, "specialization-transitive",
   [mk .specializationOf [vv 0, vv 1], mk .specializationOf [vv 1, vv 2]],
   [mk .specializationOf [vv 0, vv 2] .empty]⟩

/-- Inference 20 (specialization-alternate-inference): "IF specializationOf(e1,e2) THEN
alternateOf(e1,e2)." -/
def inf20 : Inference C :=
  ⟨20, "specialization-alternate-inference", [mk .specializationOf [vv 0, vv 1]],
   [mk .alternateOf [vv 0, vv 1] .empty]⟩

/-- Inference 21 (specialization-attributes-inference): "IF entity(e1, attrs) and
specializationOf(e2,e1), THEN entity(e2, attrs)." -/
def inf21 : Inference C :=
  ⟨21, "specialization-attributes-inference",
   [mk .entity [vv 0] (.var 0), mk .specializationOf [vv 1, vv 0]],
   [mk .entity [vv 1] (.var 0)]⟩

/-- All inferences, in document order (Inference 5 ... Inference 21). -/
def inferences (K : ProvConsts C) : List (Inference C) :=
  [inf5, inf6, inf7, inf8, inf9, inf10, inf11, inf12 K, inf13, inf14] ++ inf15 ++
  [inf16, inf17, inf18, inf19, inf20, inf21]

/-! ### §6.1 Uniqueness Constraints -/

/-- Constraint 22 (key-object): "The identifier field id is a KEY for the entity(id,attrs)
statement.  ... for the activity(id,t1,t2,attrs) statement.  ... for the agent(id,attrs)
statement." -/
def key22 : List Key := [⟨22, .entity, 0⟩, ⟨22, .activity, 0⟩, ⟨22, .agent, 0⟩]

/-- Constraint 23 (key-properties): "The identifier field id is a KEY for" each of
wasGeneratedBy, used, wasInformedBy, wasStartedBy, wasEndedBy, wasInvalidatedBy,
wasDerivedFrom, wasAttributedTo, wasAssociatedWith, actedOnBehalfOf, wasInfluencedBy. -/
def key23 : List Key :=
  [ ⟨23, .wasGeneratedBy, 0⟩, ⟨23, .used, 0⟩, ⟨23, .wasInformedBy, 0⟩, ⟨23, .wasStartedBy, 0⟩,
    ⟨23, .wasEndedBy, 0⟩, ⟨23, .wasInvalidatedBy, 0⟩, ⟨23, .wasDerivedFrom, 0⟩,
    ⟨23, .wasAttributedTo, 0⟩, ⟨23, .wasAssociatedWith, 0⟩, ⟨23, .actedOnBehalfOf, 0⟩,
    ⟨23, .wasInfluencedBy, 0⟩ ]

def keys : List Key := key22 ++ key23

/-- Constraint 24 (unique-generation): "IF wasGeneratedBy(gen1; e,a,_t1,_attrs1) and
wasGeneratedBy(gen2; e,a,_t2,_attrs2), THEN gen1 = gen2." -/
def uc24 : Uniqueness C :=
  ⟨24, "unique-generation",
   [mk .wasGeneratedBy [vv 0, vv 1, vv 2, vv 3], mk .wasGeneratedBy [vv 4, vv 1, vv 2, vv 5]],
   [(vv 0, vv 4)]⟩

/-- Constraint 25 (unique-invalidation): "IF wasInvalidatedBy(inv1; e,a,_t1,_attrs1) and
wasInvalidatedBy(inv2; e,a,_t2,_attrs2), THEN inv1 = inv2." -/
def uc25 : Uniqueness C :=
  ⟨25, "unique-invalidation",
   [mk .wasInvalidatedBy [vv 0, vv 1, vv 2, vv 3], mk .wasInvalidatedBy [vv 4, vv 1, vv 2, vv 5]],
   [(vv 0, vv 4)]⟩

/-- Constraint 26 (unique-wasStartedBy): "IF wasStartedBy(start1; a,_e1,a0,_t1,_attrs1) and
wasStartedBy(start2; a,_e2,a0,_t2,_attrs2), THEN start1 = start2." -/
def uc26 : Uniqueness C :=
  ⟨26, "unique-wasStartedBy",
   [mk .wasStartedBy [vv 0, vv 1, vv 2, vv 3, vv 4], mk .wasStartedBy [vv 5, vv 1, vv 6, vv 3, vv 7]],
   [(vv 0, vv 5)]⟩

/-- Constraint 27 (unique-wasEndedBy): "IF wasEndedBy(end1; a,_e1,a0,_t1,_attrs1) and
wasEndedBy(end2; a,_e2,a0,_t2,_attrs2), THEN end1 = end2." -/
def uc27 : Uniqueness C :=
  ⟨27, "unique-wasEndedBy",
   [mk .wasEndedBy [vv 0, vv 1, vv 2, vv 3, vv 4], mk .wasEndedBy [vv 5, vv 1, vv 6, vv 3, vv 7]],
   [(vv 0, vv 5)]⟩

/-- Constraint 28 (unique-startTime): "IF activity(a2,t1,_t2,_attrs) and wasStartedBy(_start;
a2,_e,_a1,t,_attrs), THEN t1=t." -/
def uc28 : Uniqueness C :=
  ⟨28, "unique-startTime",
   [mk .activity [vv 0, vv 1, vv 2], mk .wasStartedBy [vv 3, vv 0, vv 4, vv 5, vv 6]],
   [(vv 1, vv 6)]⟩

/-- Constraint 29 (unique-endTime): "IF activity(a2,_t1,t2,_attrs) and wasEndedBy(_end;
a2,_e,_a1,t,_attrs1), THEN t2 = t." -/
def uc29 : Uniqueness C :=
  ⟨29, "unique-endTime",
   [mk .activity [vv 0, vv 1, vv 2], mk .wasEndedBy [vv 3, vv 0, vv 4, vv 5, vv 6]],
   [(vv 2, vv 6)]⟩

def uniqueness : List (Uniqueness C) := [uc24, uc25, uc26, uc27, uc28, uc29]

/-! ### §6.2 Event Ordering Constraints -/

/-- Helpers for frequent hypothesis shapes (all arguments anonymous unless named). -/
@[reducible] def gen (id e a : Nat) (t : Nat) : Atom C := mk .wasGeneratedBy [vv id, vv e, vv a, vv t]
@[reducible] def use (id a e : Nat) (t : Nat) : Atom C := mk .used [vv id, vv a, vv e, vv t]
@[reducible] def inv (id e a : Nat) (t : Nat) : Atom C := mk .wasInvalidatedBy [vv id, vv e, vv a, vv t]
@[reducible] def sta (id a e a1 t : Nat) : Atom C := mk .wasStartedBy [vv id, vv a, vv e, vv a1, vv t]
@[reducible] def ena (id a e a1 t : Nat) : Atom C := mk .wasEndedBy [vv id, vv a, vv e, vv a1, vv t]

/-- Constraint 30 (start-precedes-end): "IF wasStartedBy(start; a,_e1,_a1,_t1,_attrs1) and
wasEndedBy(end; a,_e2,_a2,_t2,_attrs2) THEN start precedes end." -/
def oc30 : Ordering C :=
  ⟨30, "start-precedes-end", [sta 0 1 2 3 4, ena 5 1 6 7 8], vv 0, .precedes, vv 5⟩

/-- Constraint 31 (start-start-ordering): "IF wasStartedBy(start1; a,_e1,_a1,_t1,_attrs1) and
wasStartedBy(start2; a,_e2,_a2,_t2,_attrs2) THEN start1 precedes start2." -/
def oc31 : Ordering C :=
  ⟨31, "start-start-ordering", [sta 0 1 2 3 4, sta 5 1 6 7 8], vv 0, .precedes, vv 5⟩

/-- Constraint 32 (end-end-ordering): "IF wasEndedBy(end1; a,_e1,_a1,_t1,_attrs1) and
wasEndedBy(end2; a,_e2,_a2,_t2,_attrs2) THEN end1 precedes end2." -/
def oc32 : Ordering C :=
  ⟨32, "end-end-ordering", [ena 0 1 2 3 4, ena 5 1 6 7 8], vv 0, .precedes, vv 5⟩

/-- Constraint 33 (usage-within-activity): "IF wasStartedBy(start; a,_e1,_a1,_t1,_attrs1) and
used(use; a,_e2,_t2,_attrs2) THEN start precedes use."  "IF used(use; a,_e1,_t1,_attrs1) and
wasEndedBy(end; a,_e2,_a2,_t2,_attrs2) THEN use precedes end." -/
def oc33 : List (Ordering C) :=
  [ ⟨33, "usage-within-activity (1)", [sta 0 1 2 3 4, use 5 1 6 7], vv 0, .precedes, vv 5⟩,
    ⟨33, "usage-within-activity (2)", [use 0 1 2 3, ena 4 1 5 6 7], vv 0, .precedes, vv 4⟩ ]

/-- Constraint 34 (generation-within-activity): "IF wasStartedBy(start; a,_e1,_a1,_t1,_attrs1)
and wasGeneratedBy(gen; _e2,a,_t2,_attrs2) THEN start precedes gen."  "IF wasGeneratedBy(gen;
_e,a,_t,_attrs) and wasEndedBy(end; a,_e1,_a1,_t1,_attrs1) THEN gen precedes end." -/
def oc34 : List (Ordering C) :=
  [ ⟨34, "generation-within-activity (1)", [sta 0 1 2 3 4, gen 5 6 1 7], vv 0, .precedes, vv 5⟩,
    ⟨34, "generation-within-activity (2)", [gen 0 1 2 3, ena 4 2 5 6 7], vv 0, .precedes, vv 4⟩ ]

/-- Constraint 35 (wasInformedBy-ordering): "IF wasInformedBy(_id; a2,a1,_attrs) and
wasStartedBy(start; a1,_e1,_a1',_t1,_attrs1) and wasEndedBy(end; a2,_e2,_a2',_t2,_attrs2) THEN
start precedes end." -/
def oc35 : Ordering C :=
  ⟨35, "wasInformedBy-ordering",
   [mk .wasInformedBy [vv 0, vv 1, vv 2], sta 3 2 4 5 6, ena 7 1 8 9 10], vv 3, .precedes, vv 7⟩

/-- Constraint 36 (generation-precedes-invalidation): "IF wasGeneratedBy(gen; e,_a1,_t1,_attrs1)
and wasInvalidatedBy(inv; e,_a2,_t2,_attrs2) THEN gen precedes inv." -/
def oc36 : Ordering C :=
  ⟨36, "generation-precedes-invalidation", [gen 0 1 2 3, inv 4 1 5 6], vv 0, .precedes, vv 4⟩

/-- Constraint 37 (generation-precedes-usage): "IF wasGeneratedBy(gen; e,_a1,_t1,_attrs1) and
used(use; _a2,e,_t2,_attrs2) THEN gen precedes use." -/
def oc37 : Ordering C :=
  ⟨37, "generation-precedes-usage", [gen 0 1 2 3, use 4 5 1 6], vv 0, .precedes, vv 4⟩

/-- Constraint 38 (usage-precedes-invalidation): "IF used(use; _a1,e,_t1,_attrs1) and
wasInvalidatedBy(inv; e,_a2,_t2,_attrs2) THEN use precedes inv." -/
def oc38 : Ordering C :=
  ⟨38, "usage-precedes-invalidation", [use 0 1 2 3, inv 4 2 5 6], vv 0, .precedes, vv 4⟩

/-- Constraint 39 (generation-generation-ordering): "IF wasGeneratedBy(gen1; e,_a1,_t1,_attrs1)
and wasGeneratedBy(gen2; e,_a2,_t2,_attrs2) THEN gen1 precedes gen2." -/
def oc39 : Ordering C :=
  ⟨39, "generation-generation-ordering", [gen 0 1 2 3, gen 4 1 5 6], vv 0, .precedes, vv 4⟩

/-- Constraint 40 (invalidation-invalidation-ordering): "IF wasInvalidatedBy(inv1;
e,_a1,_t1,_attrs1) and wasInvalidatedBy(inv2; e,_a2,_t2,_attrs2) THEN inv1 precedes inv2." -/
def oc40 : Ordering C :=
  ⟨40, "invalidation-invalidation-ordering", [inv 0 1 2 3, inv 4 1 5 6], vv 0, .precedes, vv 4⟩

/-- Constraint 41 (derivation-usage-generation-ordering): "In this constraint, _a, gen2, use1
MUST NOT be placeholders.  IF wasDerivedFrom(_d; _e2,_e1,_a,gen2,use1,_attrs) THEN use1 precedes
gen2." -/
def oc41 : Ordering C :=
  ⟨41, "derivation-usage-generation-ordering",
   [mk .wasDerivedFrom [vv 0, vv 1, vv 2, nn 3, nn 4, nn 5]], vv 5, .precedes, vv 4⟩

/-- Constraint 42 (derivation-generation-generation-ordering): "In this constraint, any of _a,
_g, _u MAY be placeholders.  IF wasDerivedFrom(_d; e2,e1,_a,_g,_u,attrs) and wasGeneratedBy(gen1;
e1,_a1,_t1,_attrs1) and wasGeneratedBy(gen2; e2,_a2,_t2,_attrs2) THEN gen1 strictly precedes
gen2." -/
def oc42 : Ordering C :=
  ⟨42, "derivation-generation-generation-ordering",
   [mk .wasDerivedFrom [vv 0, vv 1, vv 2, vv 3, vv 4, vv 5], gen 6 2 7 8, gen 9 1 10 11],
   vv 6, .strictlyPrecedes, vv 9⟩

/-- Constraint 43 (wasStartedBy-ordering): "IF wasGeneratedBy(gen; e,_a1,_t1,_attrs1) and
wasStartedBy(start; _a,e,_a2,_t2,_attrs2) THEN gen precedes start."  "IF wasStartedBy(start;
_a,e,_a1,_t1,_attrs1) and wasInvalidatedBy(inv; e,_a2,_t2,_attrs2) THEN start precedes inv." -/
def oc43 : List (Ordering C) :=
  [ ⟨43, "wasStartedBy-ordering (1)", [gen 0 1 2 3, sta 4 5 1 6 7], vv 0, .precedes, vv 4⟩,
    ⟨43, "wasStartedBy-ordering (2)", [sta 0 1 2 3 4, inv 5 2 6 7], vv 0, .precedes, vv 5⟩ ]

/-- Constraint 44 (wasEndedBy-ordering): "IF wasGeneratedBy(gen; e,_a1,_t1,_attrs1) and
wasEndedBy(end; _a,e,_a2,_t2,_attrs2) THEN gen precedes end."  "IF wasEndedBy(end;
_a,e,_a1,_t1,_attrs1) and wasInvalidatedBy(inv; e,_a2,_t2,_attrs2) THEN end precedes inv." -/
def oc44 : List (Ordering C) :=
  [ ⟨44, "wasEndedBy-ordering (1)", [gen 0 1 2 3, ena 4 5 1 6 7], vv 0, .precedes, vv 4⟩,
    ⟨44, "wasEndedBy-ordering (2)", [ena 0 1 2 3 4, inv 5 2 6 7], vv 0, .precedes, vv 5⟩ ]

/-- Constraint 45 (specialization-generation-ordering): "IF specializationOf(e2,e1) and
wasGeneratedBy(gen1; e1,_a1,_t1,_attrs1) and wasGeneratedBy(gen2; e2,_a2,_t2,_attrs2) THEN gen1
precedes gen2." -/
def oc45 : Ordering C :=
  ⟨45, "specialization-generation-ordering",
   [mk .specializationOf [vv 0, vv 1], gen 2 1 3 4, gen 5 0 6 7], vv 2, .precedes, vv 5⟩

/-- Constraint 46 (specialization-invalidation-ordering): "IF specializationOf(e1,e2) and
wasInvalidatedBy(inv1; e1,_a1,_t1,_attrs1) and wasInvalidatedBy(inv2; e2,_a2,_t2,_attrs2) THEN
inv1 precedes inv2." -/
def oc46 : Ordering C :=
  ⟨46, "specialization-invalidation-ordering",
   [mk .specializationOf [vv 0, vv 1], inv 2 0 3 4, inv 5 1 6 7], vv 2, .precedes, vv 5⟩

/-- Constraint 47 (wasAssociatedWith-ordering), four clauses ("_pl MAY be a placeholder"):
(1) association(a,ag) and wasStartedBy(start1; a,...) and wasInvalidatedBy(inv2; ag,...) THEN
start1 precedes inv2; (2) association(a,ag), wasGeneratedBy(gen1; ag,...), wasEndedBy(end2;
a,...) THEN gen1 precedes end2; (3) association(a,ag), wasStartedBy(start1; a,...),
wasEndedBy(end2; ag,...) THEN start1 precedes end2; (4) association(a,ag), wasStartedBy(start1;
ag,...), wasEndedBy(end2; a,...) THEN start1 precedes end2. -/
def oc47 : List (Ordering C) :=
  let assoc : Atom C := mk .wasAssociatedWith [vv 0, vv 1, vv 2, vv 3]
  [ ⟨47, "wasAssociatedWith-ordering (1)", [assoc, sta 4 1 5 6 7, inv 8 2 9 10], vv 4, .precedes, vv 8⟩,
    ⟨47, "wasAssociatedWith-ordering (2)", [assoc, gen 4 2 5 6, ena 7 1 8 9 10], vv 4, .precedes, vv 7⟩,
    ⟨47, "wasAssociatedWith-ordering (3)", [assoc, sta 4 1 5 6 7, ena 8 2 9 10 11], vv 4, .precedes, vv 8⟩,
    ⟨47, "wasAssociatedWith-ordering (4)", [assoc, sta 4 2 5 6 7, ena 8 1 9 10 11], vv 4, .precedes, vv 8⟩ ]

/-- Constraint 48 (wasAttributedTo-ordering): "IF wasAttributedTo(_at; e,ag,_attrs) and
wasGeneratedBy(gen1; ag,_a1,_t1,_attrs1) and wasGeneratedBy(gen2; e,_a2,_t2,_attrs2) THEN gen1
precedes gen2."  "IF wasAttributedTo(_at; e,ag,_attrs) and wasStartedBy(start1;
ag,_e1,_a1,_t1,_attrs1) and wasGeneratedBy(gen2; e,_a2,_t2,_attrs2) THEN start1 precedes gen2." -/
def oc48 : List (Ordering C) :=
  let att : Atom C := mk .wasAttributedTo [vv 0, vv 1, vv 2]
  [ ⟨48, "wasAttributedTo-ordering (1)", [att, gen 3 2 4 5, gen 6 1 7 8], vv 3, .precedes, vv 6⟩,
    ⟨48, "wasAttributedTo-ordering (2)", [att, sta 3 2 4 5 6, gen 7 1 8 9], vv 3, .precedes, vv 7⟩ ]

/-- Constraint 49 (actedOnBehalfOf-ordering): "IF actedOnBehalfOf(_del; ag2,ag1,_a,_attrs) and
wasGeneratedBy(gen1; ag1,_a1,_t1,_attrs1) and wasInvalidatedBy(inv2; ag2,_a2,_t2,_attrs2) THEN
gen1 precedes inv2."  "IF actedOnBehalfOf(_del; ag2,ag1,_a,_attrs) and wasStartedBy(start1;
ag1,_e1,_a1,_t1,_attrs1) and wasEndedBy(end2; ag2,_e2,_a2,_t2,_attrs2) THEN start1 precedes
end2." -/
def oc49 : List (Ordering C) :=
  let del : Atom C := mk .actedOnBehalfOf [vv 0, vv 1, vv 2, vv 3]
  [ ⟨49, "actedOnBehalfOf-ordering (1)", [del, gen 4 2 5 6, inv 7 1 8 9], vv 4, .precedes, vv 7⟩,
    ⟨49, "actedOnBehalfOf-ordering (2)", [del, sta 4 2 5 6 7, ena 8 1 9 10 11], vv 4, .precedes, vv 8⟩ ]

/-- All ordering constraints 30-49 in document order. -/
def orderings : List (Ordering C) :=
  [oc30, oc31, oc32] ++ oc33 ++ oc34 ++ [oc35, oc36, oc37, oc38, oc39, oc40, oc41, oc42] ++
  oc43 ++ oc44 ++ [oc45, oc46] ++ oc47 ++ oc48 ++ oc49

/-! ### §6.3 Type Constraints -/

/-- Constraint 50 (typing), every clause in document order. -/
def typing50 (K : ProvConsts C) : List (Typing C) :=
  [ ⟨50, [mk .entity [vv 0]], [(vv 0, .entity)]⟩,
    ⟨50, [mk .agent [vv 0]], [(vv 0, .agent)]⟩,
    ⟨50, [mk .activity [vv 0, vv 1, vv 2]], [(vv 0, .activity)]⟩,
    ⟨50, [mk .used [vv 0, vv 1, vv 2, vv 3]], [(vv 1, .activity), (vv 2, .entity)]⟩,
    ⟨50, [mk .wasGeneratedBy [vv 0, vv 1, vv 2, vv 3]], [(vv 1, .entity), (vv 2, .activity)]⟩,
    ⟨50, [mk .wasInformedBy [vv 0, vv 1, vv 2]], [(vv 1, .activity), (vv 2, .activity)]⟩,
    ⟨50, [mk .wasStartedBy [vv 0, vv 1, vv 2, vv 3, vv 4]],
      [(vv 1, .activity), (vv 2, .entity), (vv 3, .activity)]⟩,
    ⟨50, [mk .wasEndedBy [vv 0, vv 1, vv 2, vv 3, vv 4]],
      [(vv 1, .activity), (vv 2, .entity), (vv 3, .activity)]⟩,
    ⟨50, [mk .wasInvalidatedBy [vv 0, vv 1, vv 2, vv 3]], [(vv 1, .entity), (vv 2, .activity)]⟩,
    -- "In this constraint, a, g2, and u1 MUST NOT be placeholders."
    ⟨50, [mk .wasDerivedFrom [vv 0, vv 1, vv 2, nn 3, nn 4, nn 5]],
      [(vv 1, .entity), (vv 2, .entity), (vv 3, .activity)]⟩,
    ⟨50, [mk .wasDerivedFrom [vv 0, vv 1, vv 2, .ph, .ph, .ph]], [(vv 1, .entity), (vv 2, .entity)]⟩,
    ⟨50, [mk .wasAttributedTo [vv 0, vv 1, vv 2]], [(vv 1, .entity), (vv 2, .agent)]⟩,
    -- "In this constraint, pl MUST NOT be a placeholder."
    ⟨50, [mk .wasAssociatedWith [vv 0, vv 1, vv 2, nn 3]],
      [(vv 1, .activity), (vv 2, .agent), (vv 3, .entity)]⟩,
    ⟨50, [mk .wasAssociatedWith [vv 0, vv 1, vv 2, .ph]], [(vv 1, .activity), (vv 2, .agent)]⟩,
    ⟨50, [mk .actedOnBehalfOf [vv 0, vv 1, vv 2, vv 3]],
      [(vv 1, .agent), (vv 2, .agent), (vv 3, .activity)]⟩,
    ⟨50, [mk .alternateOf [vv 0, vv 1]], [(vv 0, .entity), (vv 1, .entity)]⟩,
    ⟨50, [mk .specializationOf [vv 0, vv 1]], [(vv 0, .entity), (vv 1, .entity)]⟩,
    ⟨50, [mk .hadMember [vv 0, vv 1]], [(vv 0, .collection), (vv 0, .entity), (vv 1, .entity)]⟩,
    ⟨50, [mk .entity [vv 0] (.has K.provType K.emptyCollection)],
      [(vv 0, .entity), (vv 0, .collection), (vv 0, .emptyCollection)]⟩ ]

/-! ### §6.4 Impossibility constraints -/

/-- Constraint 51 (impossible-unspecified-derivation-generation-use): "In the following rules,
g and u MUST NOT be -.  IF wasDerivedFrom(_id;_e2,_e1,-,g,-,attrs) THEN INVALID.  IF
wasDerivedFrom(_id;_e2,_e1,-,-,u,attrs) THEN INVALID.  IF wasDerivedFrom(_id;_e2,_e1,-,g,u,attrs)
THEN INVALID." -/
def ic51 : List (Impossibility C) :=
  [ ⟨51, "impossible-unspecified-derivation-generation-use (1)",
      [mk .wasDerivedFrom [vv 0, vv 1, vv 2, .ph, nn 3, .ph]], []⟩,
    ⟨51, "impossible-unspecified-derivation-generation-use (2)",
      [mk .wasDerivedFrom [vv 0, vv 1, vv 2, .ph, .ph, nn 4]], []⟩,
    ⟨51, "impossible-unspecified-derivation-generation-use (3)",
      [mk .wasDerivedFrom [vv 0, vv 1, vv 2, .ph, nn 3, nn 4]], []⟩ ]

/-- Constraint 52 (impossible-specialization-reflexive): "IF specializationOf(e,e) THEN
INVALID." -/
def ic52 : Impossibility C :=
  ⟨52, "impossible-specialization-reflexive", [mk .specializationOf [vv 0, vv 0]], []⟩

/-- An atom `r(id; fresh variables...)` with the identifier variable `id` and the other
arguments fresh variables from `k`. -/
def anyWithId (r : Rel) (id k : Nat) : Atom C :=
  mk r (vv id :: (List.range (r.arity - 1)).map (fun i => vv (k + i)))

/-- The relation set of Constraint 53: used, wasGeneratedBy, wasInvalidatedBy, wasStartedBy,
wasEndedBy, wasInformedBy, wasAttributedTo, wasAssociatedWith, actedOnBehalfOf (note:
wasInfluencedBy and wasDerivedFrom are not in this set). -/
def rels53 : List Rel :=
  [.used, .wasGeneratedBy, .wasInvalidatedBy, .wasStartedBy, .wasEndedBy, .wasInformedBy,
   .wasAttributedTo, .wasAssociatedWith, .actedOnBehalfOf]

/-- Constraint 53 (impossible-property-overlap): "For each r and s in {...} such that r and s
are different relation names, the following constraint holds: IF r(id; a1,...,am) and s(id;
b1,...,bn) THEN INVALID." -/
def ic53 : List (Impossibility C) :=
  rels53.flatMap (fun r => (rels53.filter (· != r)).map (fun s =>
    ⟨53, "impossible-property-overlap", [anyWithId r 0 1, anyWithId s 0 10], []⟩))

/-- The relation set of Constraint 54 (Definition 1's set). -/
def rels54 : List Rel :=
  [.used, .wasGeneratedBy, .wasInvalidatedBy, .wasInfluencedBy, .wasStartedBy, .wasEndedBy,
   .wasInformedBy, .wasDerivedFrom, .wasAttributedTo, .wasAssociatedWith, .actedOnBehalfOf]

/-- Constraint 54 (impossible-object-property-overlap): "For each p in {entity, activity or
agent} and for each r in {...}, the following impossibility constraint holds: IF
p(id,a1,...,am) and r(id; b1,...,bn) THEN INVALID." -/
def ic54 : List (Impossibility C) :=
  [Rel.entity, .activity, .agent].flatMap (fun p => rels54.map (fun r =>
    ⟨54, "impossible-object-property-overlap", [anyWithId p 0 1, anyWithId r 0 10], []⟩))

/-- Constraint 55 (entity-activity-disjoint): "IF 'entity' ∈ typeOf(id) AND 'activity' ∈
typeOf(id) THEN INVALID." -/
def ic55 : Impossibility C :=
  ⟨55, "entity-activity-disjoint", [], [(vv 0, .entity), (vv 0, .activity)]⟩

/-- Constraint 56 (membership-empty-collection): "IF hadMember(c,e) and 'prov:EmptyCollection'
∈ typeOf(c) THEN INVALID." -/
def ic56 : Impossibility C :=
  ⟨56, "membership-empty-collection", [mk .hadMember [vv 0, vv 1]], [(vv 0, .emptyCollection)]⟩

/-- Impossibility constraints checked in step 5 of the validity algorithm (51-54). -/
def impossibilities : List (Impossibility C) := ic51 ++ [ic52] ++ ic53 ++ ic54

/-- The disjointness constraints checked after typing (§6.3 "check that none of the
impossibility constraints Constraint 55 and Constraint 56 are violated"). -/
def typeImpossibilities : List (Impossibility C) := [ic55, ic56]

end Rules

/-- A concrete instance of the PROV constants over `Nat`, for checks by `decide`. -/
def natK : ProvConsts Nat := ⟨0, 1, 2⟩

/-- Counts of the transcribed items: 16 inferences other than 15, plus the 10 clauses of
Inference 15 (26 rule objects); 14 key clauses; 6 uniqueness constraints; 29 ordering clauses;
19 typing clauses; 3 + 1 + 72 + 33 impossibility instances (51-54) and 2 typing-based ones. -/
theorem rule_counts :
    (inferences natK).length = 26 ∧ keys.length = 14 ∧ (uniqueness (C := Nat)).length = 6 ∧
    (orderings (C := Nat)).length = 29 ∧ (typing50 natK).length = 19 ∧
    (impossibilities (C := Nat)).length = 109 ∧ (typeImpossibilities (C := Nat)).length = 2 := by
  decide

/-! ## §2.3 Table 1 (informative): summary of typing constraints, checked against Constraint 50 -/

/-- Table 1 rows "In relation ... identifier has type(s)": relation, argument position (in the
expanded argument list), types. -/
def table1 : List (Rel × Nat × List PType) :=
  [ (.entity, 0, [.entity]), (.activity, 0, [.activity]), (.agent, 0, [.agent]),
    (.used, 2, [.entity]), (.used, 1, [.activity]),
    (.wasGeneratedBy, 1, [.entity]), (.wasGeneratedBy, 2, [.activity]),
    (.wasInformedBy, 1, [.activity]), (.wasInformedBy, 2, [.activity]),
    (.wasStartedBy, 1, [.activity]), (.wasStartedBy, 2, [.entity]), (.wasStartedBy, 3, [.activity]),
    (.wasEndedBy, 1, [.activity]), (.wasEndedBy, 2, [.entity]), (.wasEndedBy, 3, [.activity]),
    (.wasInvalidatedBy, 1, [.entity]), (.wasInvalidatedBy, 2, [.activity]),
    (.wasDerivedFrom, 1, [.entity]), (.wasDerivedFrom, 2, [.entity]), (.wasDerivedFrom, 3, [.activity]),
    (.wasAttributedTo, 1, [.entity]), (.wasAttributedTo, 2, [.agent]),
    (.wasAssociatedWith, 1, [.activity]), (.wasAssociatedWith, 2, [.agent]),
    (.wasAssociatedWith, 3, [.entity]),
    (.actedOnBehalfOf, 1, [.agent]), (.actedOnBehalfOf, 2, [.agent]), (.actedOnBehalfOf, 3, [.activity]),
    (.alternateOf, 0, [.entity]), (.alternateOf, 1, [.entity]),
    (.specializationOf, 0, [.entity]), (.specializationOf, 1, [.entity]),
    (.hadMember, 0, [.entity, .collection]), (.hadMember, 1, [.entity]) ]

/-- Types that some clause of Constraint 50 for relation `r` assigns to argument position `i`
(the clause's pattern for that position must be a variable). -/
def typing50At {C} (K : ProvConsts C) (r : Rel) (i : Nat) : List PType :=
  (typing50 K).flatMap (fun t => match t.hyps with
    | [a] => if a.rel = r then
        match a.args[i]? with
        | some (.v x) | some (.nv x) =>
          t.concl.filterMap (fun p => match p.1 with
            | .v y | .nv y => if x = y then some p.2 else none
            | _ => none)
        | _ => []
      else []
    | _ => [])

/-- Table 1 agrees with Constraint 50: every type listed in Table 1 is assigned by some clause
of Constraint 50 at that position (the Table 1 row for EmptyCollection is checked in the
examples). -/
theorem table1_agrees_typing50 :
    table1.all (fun (r, i, ts) => ts.all (fun t => (typing50At natK r i).contains t)) = true := by
  decide

/-! ## Appendix A (informative): the stage table -/

/-- Appendix A stage table: stage number and the inferences in it. -/
def stages : List (Nat × List Nat) :=
  [(1, [19, 20, 21]), (2, [7, 8, 13, 14]), (3, [9, 10]), (4, [11, 12]), (5, [16, 17, 18]),
   (6, [5, 6]), (7, [15])]

/-- Every inference 5-21 appears in exactly one stage. -/
theorem stages_partition :
    (stages.flatMap (·.2)).length = 17 ∧
    (List.range' 5 17).all (fun n => (stages.flatMap (·.2)).count n == 1) = true := by decide

end Owl2Verify.SemWeb.Full.Prov.Constraints
