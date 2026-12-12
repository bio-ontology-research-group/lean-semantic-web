/-!
  Owl2Verify.SemWeb.Full.ProvN.Sem

  Semantics of the PROV Data Model (PROV-SEM), W3C Working Group Note 30 April 2013
  (https://www.w3.org/TR/2013/NOTE-prov-sem-20130430/): §2 formulas, §3 structures (Components
  1-15, including the 36 axioms of Component 15), §4 satisfaction (Semantics 16-38).
  The inferences and constraints of §5 and the claims of §6 are in `ProvN/SemRules.lean`.

  Modelling notes (see the coverage file):
  * A structure has one carrier `D` holding things, objects (entities, activities, agents,
    influences, events) and values (attribute values, times); the sets of the document are
    predicates on `D`, "P(Values)"-valued functions are relations, partial functions such as
    `started : Starts → ...` are total functions whose values matter only on their domain.
  * The null symbol "−" denotes ⊥: terms denote `Option D` (`none` = ⊥).
  * Where the document's argument orders disagree with each other (Components 9/10 versus
    Axioms 6, 7, 9, 16, 17, 28-33), the components fix the order of each function and each
    axiom is read by the roles its variable names give (activity, agent, entity), choosing the
    reading under which the inferences that the document derives from it hold.  Every such
    choice is listed under Observations in the coverage file.
-/

namespace Owl2Verify.SemWeb.Full.ProvN.Sem

/-! ## §3 Structures -/

/-- A structure W (§3, Components 1-14), over a set `Attr` of attribute labels.  All sets are
predicates on the carrier `D`. -/
structure Structure (Attr : Type) where
  /-- the carrier -/
  D : Type
  /-- §2.2 "a set Values of possible values of attributes" -/
  Values : D → Prop
  /-- §2.3 "an ordered set (Times,≤) of time instants, where Times⊆Values" -/
  Times : D → Prop
  /-- the order ≤ on Times -/
  timeLe : D → D → Prop
  /-- Component 1: "a set Things of things" -/
  Things : D → Prop
  /-- Component 1: "a set Events of events" (the same set as in Component 9) -/
  Events : D → Prop
  /-- Component 1: "events : Things → P(Events)"; Component 2: "events : Objects → P(Events)";
  `events x evt` means evt ∈ events(x) -/
  events : D → D → Prop
  /-- Component 1: "value : Things × Attributes × Events → P(Values)"; `thingValue T a evt v`
  means v ∈ value(T,a,evt) -/
  thingValue : D → Attr → D → D → Prop
  /-- Component 2: "a set Objects" -/
  Objects : D → Prop
  /-- Component 2: "value : Objects × Attributes → P(Values)" -/
  value : D → Attr → D → Prop
  /-- Component 3: "a set Entities ⊆ Objects" -/
  Entities : D → Prop
  /-- Component 3: "thingOf : Entities → Things" -/
  thingOf : D → D
  /-- Component 4: "A set Plans ⊆ Entities" -/
  Plans : D → Prop
  /-- Component 5: "A set Collections ⊆ Entities" -/
  Collections : D → Prop
  /-- Component 5: "members : Collections → P(Entities)" -/
  members : D → D → Prop
  /-- Component 6: "A set Activities ⊆ Objects" -/
  Activities : D → Prop
  /-- Component 6: "startTime : Activities → Times" -/
  startTime : D → D
  /-- Component 6: "endTime : Activities → Times" -/
  endTime : D → D
  /-- Component 7: "A set Agents ⊆ Objects" -/
  Agents : D → Prop
  /-- Component 8: "A set Influences" -/
  Influences : D → Prop
  /-- Component 8: "influenced : Influences → Objects × Objects" -/
  influenced : D → D × D
  /-- Component 9: the partition of Events -/
  Starts : D → Prop
  Ends : D → Prop
  Generations : D → Prop
  Usages : D → Prop
  Invalidations : D → Prop
  /-- Component 9: "time : Events → Times" -/
  time : D → D
  /-- Component 9: "A quasi-ordering on events ⪯" -/
  prec : D → D → Prop
  /-- Component 9: "started : Starts → Activities × Entities × Activities" -/
  started : D → D × D × D
  /-- Component 9: "ended : Ends → Activities × Entities × Activities" -/
  ended : D → D × D × D
  /-- Component 9: "used : Usages → Activities × Entities" -/
  used : D → D × D
  /-- Component 9: "generated : Generations → Entities × Activities" -/
  generated : D → D × D
  /-- Component 9: "invalidated : Invalidations → Entities × Activities" -/
  invalidated : D → D × D
  /-- Component 10: "Associations ⊆ Influences" -/
  Associations : D → Prop
  /-- Component 10: "associatedWith : Associations → Agents × Activities × Plans⊥" -/
  associatedWith : D → D × D × Option D
  /-- Component 11 -/
  Attributions : D → Prop
  /-- Component 11: "attributedTo : Attributions → Entities × Agents" -/
  attributedTo : D → D × D
  /-- Component 12 -/
  Communications : D → Prop
  /-- Component 12: "communicated : Communications → Activities × Activities" -/
  communicated : D → D × D
  /-- Component 13 -/
  Delegations : D → Prop
  /-- Component 13: "actedFor : Delegations → Agents × Agents × Activities" -/
  actedFor : D → D × D × D
  /-- Component 14 -/
  Derivations : D → Prop
  /-- Component 14: "derivationPath : Derivations → DerivationPaths" -/
  derivationPath : D → List D

variable {Attr : Type}

/-- ≺: "We write e≺e′ when e⪯e′ and e′⪯̸e hold." -/
def Structure.sprec (W : Structure Attr) (x y : W.D) : Prop := W.prec x y ∧ ¬ W.prec y x

/-- Component 14: "DerivationPaths = Entities⋅(Generations⋅Activities⋅Usages⋅Entities)+ with the
constraints that ... for each substring ent⋅g⋅act we have generated(g)=(ent,act), and for each
substring act⋅u⋅ent we have used(u)=(act,ent)". -/
def Structure.IsDerivationPath (W : Structure Attr) : List W.D → Prop
  | e2 :: g :: a :: u :: e1 :: rest =>
      W.Entities e2 ∧ W.Generations g ∧ W.Activities a ∧ W.Usages u ∧
      W.generated g = (e2, a) ∧ W.used u = (a, e1) ∧
      ((rest = [] ∧ W.Entities e1) ∨ W.IsDerivationPath (e1 :: rest))
  | _ => False

/-- `path = e2⋅w⋅e1`: the path starts with e2 and ends with e1. -/
def pathEnds {α : Type} (path : List α) (e2 e1 : α) : Prop :=
  path.head? = some e2 ∧ path.getLast? = some e1

/-- `e2⋅g⋅a⋅u⋅e1` is a substring of the path. -/
def IsStep {α : Type} (path : List α) (e2 g a u e1 : α) : Prop :=
  ∃ pre post, path = pre ++ [e2, g, a, u, e1] ++ post

/-- The parameters naming the reserved attribute `prov:type` and the values `prov:Revision`
and `prov:emptyCollection` used by Axioms 5 and 36. -/
structure Reserved (Attr : Type) (D : Type) where
  provType : Attr
  provRevision : D
  provEmptyCollection : D

/-- Components 1-14: the "properties of the components" (subset, disjointness, codomain and
side conditions), as stated in §3.1-§3.2. -/
structure ComponentProps (W : Structure Attr) : Prop where
  /-- §2.3: Times ⊆ Values, ≤ is a linear order -/
  times_values : ∀ t, W.Times t → W.Values t
  le_refl : ∀ t, W.Times t → W.timeLe t t
  le_trans : ∀ t u v, W.timeLe t u → W.timeLe u v → W.timeLe t v
  le_antisymm : ∀ t u, W.timeLe t u → W.timeLe u t → t = u
  le_total : ∀ t u, W.Times t → W.Times u → W.timeLe t u ∨ W.timeLe u t
  /-- Component 1: "value(T,a,evt)≠∅ implies evt∈events(T)"; values are Values -/
  thing_value_events : ∀ T a evt v, W.Things T → W.thingValue T a evt v → W.events T evt
  thing_values : ∀ T a evt v, W.thingValue T a evt v → W.Values v
  thing_events : ∀ T evt, W.Things T → W.events T evt → W.Events evt
  /-- Component 2: "events : Objects → P(Events)", "value : Objects × Attributes → P(Values)";
  "the sets of Objects and Things are disjoint" -/
  object_events : ∀ o evt, W.Objects o → W.events o evt → W.Events evt
  object_values : ∀ o a v, W.Objects o → W.value o a v → W.Values v
  objects_things_disjoint : ∀ x, W.Objects x → W.Things x → False
  /-- Component 3: Entities ⊆ Objects, disjoint from Activities; thingOf with
  "events(e)⊆events(thingOf(e)) and for each evt∈events(e) and for each attribute a we have
  value(e,a)⊆value(thingOf(e),a,evt)" -/
  entities_objects : ∀ e, W.Entities e → W.Objects e
  thingOf_thing : ∀ e, W.Entities e → W.Things (W.thingOf e)
  thingOf_events : ∀ e evt, W.Entities e → W.events e evt → W.events (W.thingOf e) evt
  thingOf_values : ∀ e a evt v, W.Entities e → W.events e evt → W.value e a v →
    W.thingValue (W.thingOf e) a evt v
  /-- Components 4, 5 -/
  plans_entities : ∀ p, W.Plans p → W.Entities p
  collections_entities : ∀ c, W.Collections c → W.Entities c
  members_entities : ∀ c e, W.Collections c → W.members c e → W.Entities e
  /-- Component 6 -/
  activities_objects : ∀ a, W.Activities a → W.Objects a
  startTime_time : ∀ a, W.Activities a → W.Times (W.startTime a)
  endTime_time : ∀ a, W.Activities a → W.Times (W.endTime a)
  entities_activities_disjoint : ∀ x, W.Entities x → W.Activities x → False
  /-- Component 7 -/
  agents_objects : ∀ a, W.Agents a → W.Objects a
  /-- Component 8: "Influences=Events∪Associations∪Communications∪Delegations∪Derivations
  ⊆Objects" (Attributions added, as the prose lists them; see Observations), pairwise
  disjoint, disjoint from entities, agents and activities; influenced maps to objects -/
  influences_union : ∀ x, W.Influences x ↔
    (W.Events x ∨ W.Associations x ∨ W.Attributions x ∨ W.Communications x ∨
     W.Delegations x ∨ W.Derivations x)
  influences_objects : ∀ x, W.Influences x → W.Objects x
  kinds_disjoint : ∀ x,
    ((W.Events x ∧ W.Associations x) ∨ (W.Events x ∧ W.Attributions x) ∨
     (W.Events x ∧ W.Communications x) ∨ (W.Events x ∧ W.Delegations x) ∨
     (W.Events x ∧ W.Derivations x) ∨ (W.Associations x ∧ W.Attributions x) ∨
     (W.Associations x ∧ W.Communications x) ∨ (W.Associations x ∧ W.Delegations x) ∨
     (W.Associations x ∧ W.Derivations x) ∨ (W.Attributions x ∧ W.Communications x) ∨
     (W.Attributions x ∧ W.Delegations x) ∨ (W.Attributions x ∧ W.Derivations x) ∨
     (W.Communications x ∧ W.Delegations x) ∨ (W.Communications x ∧ W.Derivations x) ∨
     (W.Delegations x ∧ W.Derivations x)) → False
  influences_disjoint : ∀ x, W.Influences x →
    (W.Entities x ∨ W.Activities x ∨ W.Agents x) → False
  influenced_objects : ∀ x, W.Influences x →
    W.Objects (W.influenced x).1 ∧ W.Objects (W.influenced x).2
  /-- Component 9: Events partitioned into Starts, Ends, Generations, Usages, Invalidations;
  time into Times; ⪯ a quasi-ordering (reflexive, transitive) on events -/
  events_partition : ∀ x, W.Events x ↔
    (W.Starts x ∨ W.Ends x ∨ W.Generations x ∨ W.Usages x ∨ W.Invalidations x)
  event_kinds_disjoint : ∀ x,
    ((W.Starts x ∧ W.Ends x) ∨ (W.Starts x ∧ W.Generations x) ∨ (W.Starts x ∧ W.Usages x) ∨
     (W.Starts x ∧ W.Invalidations x) ∨ (W.Ends x ∧ W.Generations x) ∨
     (W.Ends x ∧ W.Usages x) ∨ (W.Ends x ∧ W.Invalidations x) ∨
     (W.Generations x ∧ W.Usages x) ∨ (W.Generations x ∧ W.Invalidations x) ∨
     (W.Usages x ∧ W.Invalidations x)) → False
  time_times : ∀ evt, W.Events evt → W.Times (W.time evt)
  prec_events : ∀ x y, W.prec x y → W.Events x ∧ W.Events y
  prec_refl : ∀ x, W.Events x → W.prec x x
  prec_trans : ∀ x y z, W.prec x y → W.prec y z → W.prec x z
  /-- "started(start)=(a,e,a′) implies start∈events(a)∩events(e)∩events(a′)" (and the
  codomain Activities × Entities × Activities) -/
  started_codomain : ∀ s, W.Starts s → W.Activities (W.started s).1 ∧
    W.Entities (W.started s).2.1 ∧ W.Activities (W.started s).2.2
  started_events : ∀ s, W.Starts s → W.events (W.started s).1 s ∧
    W.events (W.started s).2.1 s ∧ W.events (W.started s).2.2 s
  ended_codomain : ∀ s, W.Ends s → W.Activities (W.ended s).1 ∧
    W.Entities (W.ended s).2.1 ∧ W.Activities (W.ended s).2.2
  ended_events : ∀ s, W.Ends s → W.events (W.ended s).1 s ∧
    W.events (W.ended s).2.1 s ∧ W.events (W.ended s).2.2 s
  used_codomain : ∀ u, W.Usages u → W.Activities (W.used u).1 ∧ W.Entities (W.used u).2
  used_events : ∀ u, W.Usages u → W.events (W.used u).1 u ∧ W.events (W.used u).2 u
  generated_codomain : ∀ g, W.Generations g →
    W.Entities (W.generated g).1 ∧ W.Activities (W.generated g).2
  generated_events : ∀ g, W.Generations g →
    W.events (W.generated g).1 g ∧ W.events (W.generated g).2 g
  invalidated_codomain : ∀ i, W.Invalidations i →
    W.Entities (W.invalidated i).1 ∧ W.Activities (W.invalidated i).2
  invalidated_events : ∀ i, W.Invalidations i →
    W.events (W.invalidated i).1 i ∧ W.events (W.invalidated i).2 i
  /-- Components 10-13: subsets of Influences, codomains -/
  associations_influences : ∀ x, W.Associations x → W.Influences x
  associatedWith_codomain : ∀ x, W.Associations x → W.Agents (W.associatedWith x).1 ∧
    W.Activities (W.associatedWith x).2.1 ∧ (∀ p, (W.associatedWith x).2.2 = some p → W.Plans p)
  attributions_influences : ∀ x, W.Attributions x → W.Influences x
  attributedTo_codomain : ∀ x, W.Attributions x →
    W.Entities (W.attributedTo x).1 ∧ W.Agents (W.attributedTo x).2
  communications_influences : ∀ x, W.Communications x → W.Influences x
  communicated_codomain : ∀ x, W.Communications x →
    W.Activities (W.communicated x).1 ∧ W.Activities (W.communicated x).2
  delegations_influences : ∀ x, W.Delegations x → W.Influences x
  actedFor_codomain : ∀ x, W.Delegations x → W.Agents (W.actedFor x).1 ∧
    W.Agents (W.actedFor x).2.1 ∧ W.Activities (W.actedFor x).2.2
  /-- Component 14: "A derivation has exactly one associated derivation path" -/
  derivations_influences : ∀ x, W.Derivations x → W.Influences x
  derivationPath_ok : ∀ d, W.Derivations d → W.IsDerivationPath (W.derivationPath d)

/-- Component 15, the 36 axioms ("These properties are called axioms"), numbered in the order
of the document.  Argument orders follow Components 9-13; see the module note. -/
structure Axioms (W : Structure Attr) (R : Reserved Attr W.D) : Prop where
  /-- 1. "If generated(g)=(e,a1) and used(u)=(a2,e) then there exists c∈Communications such
  that communicated(c)=(a2,a1)." -/
  ax1 : ∀ g u e a1 a2, W.Generations g → W.Usages u → W.generated g = (e, a1) →
    W.used u = (a2, e) → ∃ c, W.Communications c ∧ W.communicated c = (a2, a1)
  /-- 2. "If e∈Entities then there exist gen,inv,a,a′ such that generated(gen)=(e,a) and
  invalidated(inv)=(e,a′)." -/
  ax2 : ∀ e, W.Entities e → ∃ gen inv a a', W.Generations gen ∧ W.Invalidations inv ∧
    W.generated gen = (e, a) ∧ W.invalidated inv = (e, a')
  /-- 3. "If started(start)=(a2,e,a1) then there exists gen such that generated(gen)=(e,a1)." -/
  ax3 : ∀ s a2 e a1, W.Starts s → W.started s = (a2, e, a1) →
    ∃ gen, W.Generations gen ∧ W.generated gen = (e, a1)
  /-- 4. "If ended(end)=(a2,e,a1) then there exists gen such that generated(gen)=(e,a1)." -/
  ax4 : ∀ s a2 e a1, W.Ends s → W.ended s = (a2, e, a1) →
    ∃ gen, W.Generations gen ∧ W.generated gen = (e, a1)
  /-- 5. "If d∈Derivations and prov:Revision∈value(d,prov:type) and ...
  derivationPath(deriv)=e2⋅w⋅e1 ... then thingOf(e1)=thingOf(e2)." -/
  ax5 : ∀ d e2 e1, W.Derivations d → W.value d R.provType R.provRevision →
    pathEnds (W.derivationPath d) e2 e1 → W.thingOf e1 = W.thingOf e2
  /-- 6. "If attributedTo(att)=(e,ag) then there exist gen, assoc and a such that
  generated(gen)=(e,a) and associatedWith(assoc)=(a,ag)" (role reading: agent ag, activity a,
  any plan) -/
  ax6 : ∀ att e ag, W.Attributions att → W.attributedTo att = (e, ag) →
    ∃ gen assoc a pl, W.Generations gen ∧ W.Associations assoc ∧ W.generated gen = (e, a) ∧
      W.associatedWith assoc = (ag, a, pl)
  /-- 7. "If actedFor(deleg)=(ag2,ag1,act) then there exist assoc1,assoc2,pl1,pl2 such that
  associatedWith(assoc1)=(ag1,act,pl1) and associatedWith(assoc2)=(ag2,act,pl2)." -/
  ax7 : ∀ deleg ag2 ag1 act, W.Delegations deleg → W.actedFor deleg = (ag2, ag1, act) →
    ∃ assoc1 assoc2 pl1 pl2, W.Associations assoc1 ∧ W.Associations assoc2 ∧
      W.associatedWith assoc1 = (ag1, act, pl1) ∧ W.associatedWith assoc2 = (ag2, act, pl2)
  /-- 8. "If generated(id)=(e,a) then influenced(id)=(e,a)." -/
  ax8 : ∀ id, W.Generations id → W.influenced id = W.generated id
  /-- 9. "If used(id)=(e,a) then influenced(id)=(e,a)": influenced(id) = used(id) =
  (activity, entity) -/
  ax9 : ∀ id, W.Usages id → W.influenced id = W.used id
  /-- 10. "If communicated(id)=(a2,a1) then influenced(id)=(a2,a1)." -/
  ax10 : ∀ id, W.Communications id → W.influenced id = W.communicated id
  /-- 11. "If started(id)=(a2,e,a1) then influenced(id)=(a2,e)." -/
  ax11 : ∀ id, W.Starts id → W.influenced id = ((W.started id).1, (W.started id).2.1)
  /-- 12. "If ended(id)=(a2,e,a1) then influenced(id)=(a2,e)." -/
  ax12 : ∀ id, W.Ends id → W.influenced id = ((W.ended id).1, (W.ended id).2.1)
  /-- 13. "If invalidated(id)=(e,a) then influenced(id)=(e,a)." -/
  ax13 : ∀ id, W.Invalidations id → W.influenced id = W.invalidated id
  /-- 14. "If derivationPath(id)=e2⋅w⋅e1 then influenced(id)=(e2,e1)." -/
  ax14 : ∀ id e2 e1, W.Derivations id → pathEnds (W.derivationPath id) e2 e1 →
    W.influenced id = (e2, e1)
  /-- 15. "If attributedTo(id)=(e,ag) then influenced(id)=(e,ag)." -/
  ax15 : ∀ id, W.Attributions id → W.influenced id = W.attributedTo id
  /-- 16. "If associatedWith(id)=(a,ag,pl) then influenced(id)=(a,ag)": role reading,
  (activity, agent) -/
  ax16 : ∀ id, W.Associations id →
    W.influenced id = ((W.associatedWith id).2.1, (W.associatedWith id).1)
  /-- 17. "If actedFor(id)=(ag2,ag1) then influenced(id)=(ag2,ag1)." -/
  ax17 : ∀ id, W.Delegations id → W.influenced id = ((W.actedFor id).1, (W.actedFor id).2.1)
  /-- 18. "If generated(gen)=(e,a)=generated(gen′) then gen=gen′." -/
  ax18 : ∀ g g', W.Generations g → W.Generations g' → W.generated g = W.generated g' → g = g'
  /-- 19. "If invalidated(inv)=(e,a)=invalidated(inv′) then inv=inv′." -/
  ax19 : ∀ i i', W.Invalidations i → W.Invalidations i' → W.invalidated i = W.invalidated i' →
    i = i'
  /-- 20. "If started(st)=(a,e1,a′) and started(st′)=(a,e2,a′) then st=st′." -/
  ax20 : ∀ s s', W.Starts s → W.Starts s' → (W.started s).1 = (W.started s').1 →
    (W.started s).2.2 = (W.started s').2.2 → s = s'
  /-- 21. "If ended(end)=(a,e1,a′) and ended(end′)=(a,e2,a′) then end=end′." -/
  ax21 : ∀ s s', W.Ends s → W.Ends s' → (W.ended s).1 = (W.ended s').1 →
    (W.ended s).2.2 = (W.ended s').2.2 → s = s'
  /-- 22. "If started(start)=(a,e,a′) then start⪯evt for all evt∈events(a)−Invalidations." -/
  ax22 : ∀ s evt, W.Starts s → W.events (W.started s).1 evt → ¬ W.Invalidations evt →
    W.prec s evt
  /-- 23. "If ended(end)=(a,e,a′) then evt⪯end for all evt∈events(a)−Invalidations." -/
  ax23 : ∀ s evt, W.Ends s → W.events (W.ended s).1 evt → ¬ W.Invalidations evt →
    W.prec evt s
  /-- 24. "If generated(gen)=(e,a) then gen⪯evt for all evt∈events(e)." -/
  ax24 : ∀ g evt, W.Generations g → W.events (W.generated g).1 evt → W.prec g evt
  /-- 25. "If invalidated(inv)=(e,a) then evt⪯inv for all evt∈events(e)." -/
  ax25 : ∀ i evt, W.Invalidations i → W.events (W.invalidated i).1 evt → W.prec evt i
  /-- 26. "if e2⋅g⋅a⋅u⋅e1 is a substring of w ... then u⪯g" -/
  ax26 : ∀ d e2 g a u e1, W.Derivations d → IsStep (W.derivationPath d) e2 g a u e1 → W.prec u g
  /-- 27. "with path derivationPath(deriv)=e2⋅w⋅e1, if generated(gen1)=(e1,a1) and
  generated(gen2)=(e2,a2) then gen1≺gen2" -/
  ax27 : ∀ d e2 e1 g1 g2, W.Derivations d → pathEnds (W.derivationPath d) e2 e1 →
    W.Generations g1 → W.Generations g2 → (W.generated g1).1 = e1 → (W.generated g2).1 = e2 →
    W.sprec g1 g2
  /-- 28. "If associatedWith(assoc)=(a,ag,pl) and started(start)=(a,e1,a1) and
  invalidated(inv)=(ag,a2) then start⪯inv." -/
  ax28 : ∀ assoc s i, W.Associations assoc → W.Starts s → W.Invalidations i →
    (W.started s).1 = (W.associatedWith assoc).2.1 →
    (W.invalidated i).1 = (W.associatedWith assoc).1 → W.prec s i
  /-- 29. "... and generated(gen)=(ag,a1) and ended(end)=(a,e2,a2) then gen⪯end." -/
  ax29 : ∀ assoc g s, W.Associations assoc → W.Generations g → W.Ends s →
    (W.generated g).1 = (W.associatedWith assoc).1 →
    (W.ended s).1 = (W.associatedWith assoc).2.1 → W.prec g s
  /-- 30. "... and started(start)=(a,e1,a1) and ended(end)=(ag,e2,a2) then start⪯end." -/
  ax30 : ∀ assoc s t, W.Associations assoc → W.Starts s → W.Ends t →
    (W.started s).1 = (W.associatedWith assoc).2.1 →
    (W.ended t).1 = (W.associatedWith assoc).1 → W.prec s t
  /-- 31. "... and started(start)=(ag,e1,a1) and ended(end)=(a,e2,a2) then start⪯end." -/
  ax31 : ∀ assoc s t, W.Associations assoc → W.Starts s → W.Ends t →
    (W.started s).1 = (W.associatedWith assoc).1 →
    (W.ended t).1 = (W.associatedWith assoc).2.1 → W.prec s t
  /-- 32. "If attributedTo(attrib)=(e,ag) and generated(gen1)=(ag1,a1) and
  generated(gen2)=(e,a2) then gen1⪯gen2" (ag1 read as ag) -/
  ax32 : ∀ att g1 g2, W.Attributions att → W.Generations g1 → W.Generations g2 →
    (W.generated g1).1 = (W.attributedTo att).2 → (W.generated g2).1 = (W.attributedTo att).1 →
    W.prec g1 g2
  /-- 33. "If attributedTo(attrib)=(e,ag) and started(start)=(ag1,e1,a1) and
  generated(gen)=(e,a2) then start⪯gen" (ag1 read as ag) -/
  ax33 : ∀ att s g, W.Attributions att → W.Starts s → W.Generations g →
    (W.started s).1 = (W.attributedTo att).2 → (W.generated g).1 = (W.attributedTo att).1 →
    W.prec s g
  /-- 34. "If actedFor(deleg)=(ag2,ag1,a) and generated(gen)=(ag1,a1) and
  invalidated(inv)=(ag2,a2) then gen⪯inv." -/
  ax34 : ∀ dl g i, W.Delegations dl → W.Generations g → W.Invalidations i →
    (W.generated g).1 = (W.actedFor dl).2.1 → (W.invalidated i).1 = (W.actedFor dl).1 →
    W.prec g i
  /-- 35. "If actedFor(deleg)=(ag2,ag1,a) and started(start)=(ag1,e1,a1) and
  ended(end)=(ag2,e2,a2) then start⪯end." -/
  ax35 : ∀ dl s t, W.Delegations dl → W.Starts s → W.Ends t →
    (W.started s).1 = (W.actedFor dl).2.1 → (W.ended t).1 = (W.actedFor dl).1 → W.prec s t
  /-- 36. "If e∈Entity and prov:emptyCollection∈value(e,prov:type) then e∈Collections and
  members(e)=∅." -/
  ax36 : ∀ e, W.Entities e → W.value e R.provType R.provEmptyCollection →
    W.Collections e ∧ ∀ m, ¬ W.members e m

/-- §3.4 "A PROV structure W is a collection of sets, functions, and relations containing all
of the above described components and satisfying all of the associated properties and
axioms." -/
structure IsPROVStructure (W : Structure Attr) (R : Reserved Attr W.D) : Prop where
  comps : ComponentProps W
  axioms : Axioms W R

/-! ## §2.4 Atomic formulas -/

/-- §2.4 ty ::= entity | activity | agent | Collection | EmptyCollection -/
inductive Ty where
  | entity | activity | agent | collection | emptyCollection
deriving DecidableEq, Repr

/-- §2.4 atomic formulas over terms of type `T` (identifiers, constants, or the null symbol;
see `Term`), with attribute lists `[attr1=v1,...]` of attribute labels and terms.  The
argument order of wasAssociatedWith follows Semantics 23 `(id,a,ag,pl,attrs)` (the grammar of
§2.4 writes `(id,ag,act,pl,attrs)`; see Observations). -/
inductive Atom (Attr T : Type) where
  | entity (id : T) (attrs : List (Attr × T))
  | activity (id st et : T) (attrs : List (Attr × T))
  | agent (id : T) (attrs : List (Attr × T))
  | wasGeneratedBy (id e a t : T) (attrs : List (Attr × T))
  | used (id a e t : T) (attrs : List (Attr × T))
  | wasInvalidatedBy (id e a t : T) (attrs : List (Attr × T))
  | wasStartedBy (id a2 e a1 t : T) (attrs : List (Attr × T))
  | wasEndedBy (id a2 e a1 t : T) (attrs : List (Attr × T))
  | wasAssociatedWith (id a ag pl : T) (attrs : List (Attr × T))
  | wasAttributedTo (id e ag : T) (attrs : List (Attr × T))
  | actedOnBehalfOf (id ag2 ag1 act : T) (attrs : List (Attr × T))
  | wasInformedBy (id a2 a1 : T) (attrs : List (Attr × T))
  | wasDerivedFrom (id e2 e1 a g u : T) (attrs : List (Attr × T))
  | wasInfluencedBy (id x y : T) (attrs : List (Attr × T))
  | alternateOf (e1 e2 : T)
  | specializationOf (e1 e2 : T)
  | hadMember (c e : T)
  | strictlyPrecedes (x y : T)
  | precedes (x y : T)
  | notNull (x : T)
  | typeOf (x : T) (ty : Ty)

/-- §2.4 "Each parameter is either an identifier, a constant (e.g. a time or other literal
value in an attribute list), or a null symbol "−"." -/
inductive Term (Ident Const : Type) where
  | var (x : Ident)
  | const (c : Const)
  | null

/-- §2.5 first-order formulas: ϕ ::= atomic_formula | True | False | x=y | ¬ϕ | ϕ1∧ϕ2 |
ϕ1∨ϕ2 | ϕ1⇒ϕ2 | ∀x.ϕ | ∃x.ϕ -/
inductive Formula (Attr Ident Const : Type) where
  | atom (a : Atom Attr (Term Ident Const))
  | tt
  | ff
  | eq (x y : Term Ident Const)
  | not (φ : Formula Attr Ident Const)
  | and (φ ψ : Formula Attr Ident Const)
  | or (φ ψ : Formula Attr Ident Const)
  | imp (φ ψ : Formula Attr Ident Const)
  | all (x : Ident) (φ : Formula Attr Ident Const)
  | ex (x : Ident) (φ : Formula Attr Ident Const)

/-! ## §4 Semantics of atomic formulas (on denotations) -/

/-- §4.2 "We say that an object obj matches attributes [attr1=val1,...] in structure W
provided: for each attribute attri, we have vali∈W.value(obj,attri)."  A null value matches
nothing. -/
def Structure.match_ (W : Structure Attr) (obj : W.D) (attrs : List (Attr × Option W.D)) : Prop :=
  ∀ p ∈ attrs, ∃ v, p.2 = some v ∧ W.value obj p.1 v

/-- `x` denotes an element satisfying `P` (and is not ⊥). -/
def denotes {D : Type} (x : Option D) (P : D → Prop) : Prop := ∃ d, x = some d ∧ P d

/-- Semantics 17-35 and 36-38, for an atom whose arguments are already denotations
(`none` = ⊥).  Each clause lists the [WF] conditions and the other conditions of the
document's definition, in its order. -/
def SatAtom (W : Structure Attr) : Atom Attr (Option W.D) → Prop
  -- Semantics 17 (entity-semantics)
  | .entity id attrs => ∃ ent, id = some ent ∧ W.Entities ent ∧ W.match_ ent attrs
  -- Semantics 18 (activity-semantics)
  | .activity id st et attrs => ∃ act t1 t2, id = some act ∧ st = some t1 ∧ et = some t2 ∧
      W.Activities act ∧ W.Times t1 ∧ W.startTime act = t1 ∧ W.endTime act = t2 ∧
      (∃ s, W.Starts s ∧ (W.started s).1 = act) ∧
      (∀ s, W.Starts s → (W.started s).1 = act → W.startTime act = W.time s) ∧
      (∃ s, W.Ends s ∧ (W.ended s).1 = act) ∧
      (∀ s, W.Ends s → (W.ended s).1 = act → W.endTime act = W.time s) ∧
      W.match_ act attrs
  -- Semantics 19 (agent-semantics)
  | .agent id attrs => ∃ ag, id = some ag ∧ W.Agents ag ∧ W.match_ ag attrs
  -- Semantics 20 (generation-semantics)
  | .wasGeneratedBy id e a t attrs => ∃ evt ent act tv, id = some evt ∧ e = some ent ∧
      a = some act ∧ t = some tv ∧ W.Generations evt ∧ W.Entities ent ∧ W.Activities act ∧
      W.Times tv ∧ W.time evt = tv ∧ W.generated evt = (ent, act) ∧ W.match_ evt attrs
  -- Semantics 21 (usage-semantics); "[WF] act=ρ(id)" read as ρ(a)
  | .used id a e t attrs => ∃ evt act ent tv, id = some evt ∧ a = some act ∧ e = some ent ∧
      t = some tv ∧ W.Usages evt ∧ W.Activities act ∧ W.Entities ent ∧ W.Times tv ∧
      W.time evt = tv ∧ W.used evt = (act, ent) ∧ W.match_ evt attrs
  -- Semantics 22 (invalidation-semantics)
  | .wasInvalidatedBy id e a t attrs => ∃ evt ent act tv, id = some evt ∧ e = some ent ∧
      a = some act ∧ t = some tv ∧ W.Invalidations evt ∧ W.Entities ent ∧ W.Activities act ∧
      W.Times tv ∧ W.time evt = tv ∧ W.invalidated evt = (ent, act) ∧ W.match_ evt attrs
  -- Semantics 25 (start-semantics)
  | .wasStartedBy id a2 e a1 t attrs => ∃ evt act2 ent act1 tv, id = some evt ∧
      a2 = some act2 ∧ e = some ent ∧ a1 = some act1 ∧ t = some tv ∧ W.Starts evt ∧
      W.Activities act2 ∧ W.Entities ent ∧ W.Activities act1 ∧ tv = W.time evt ∧
      W.started evt = (act2, ent, act1) ∧ W.match_ evt attrs
  -- Semantics 26 (end-semantics): "ρ(t)=endTime(act2)=time(evt)"
  | .wasEndedBy id a2 e a1 t attrs => ∃ evt act2 ent act1 tv, id = some evt ∧
      a2 = some act2 ∧ e = some ent ∧ a1 = some act1 ∧ t = some tv ∧ W.Ends evt ∧
      W.Activities act2 ∧ W.Entities ent ∧ W.Activities act1 ∧
      tv = W.endTime act2 ∧ W.endTime act2 = W.time evt ∧
      W.ended evt = (act2, ent, act1) ∧ W.match_ evt attrs
  -- Semantics 23 (association-plan-semantics) and 24 (assocation-semantics)
  | .wasAssociatedWith id a ag pl attrs => ∃ assoc act agent, id = some assoc ∧
      a = some act ∧ ag = some agent ∧ W.Associations assoc ∧ W.Activities act ∧
      W.Agents agent ∧ (∀ p, pl = some p → W.Plans p) ∧
      W.associatedWith assoc = (agent, act, pl) ∧ W.match_ assoc attrs
  -- Semantics 27 (attribution-semantics); "[WF] id denotes an association
  -- assoc=ρ(id)∈Associations" read as an attribution (see Observations)
  | .wasAttributedTo id e ag attrs => ∃ att ent agent, id = some att ∧ e = some ent ∧
      ag = some agent ∧ W.Attributions att ∧ W.Entities ent ∧ W.Agents agent ∧
      W.attributedTo att = (ent, agent) ∧ W.match_ att attrs
  -- Semantics 29 (delegation-semantics)
  | .actedOnBehalfOf id ag2 ag1 a attrs => ∃ deleg agent2 agent1 act, id = some deleg ∧
      ag2 = some agent2 ∧ ag1 = some agent1 ∧ a = some act ∧ W.Delegations deleg ∧
      W.Activities act ∧ W.Agents agent1 ∧ W.Agents agent2 ∧
      W.actedFor deleg = (agent2, agent1, act) ∧ W.match_ deleg attrs
  -- Semantics 28 (communication-semantics)
  | .wasInformedBy id a2 a1 attrs => ∃ comm act2 act1, id = some comm ∧ a2 = some act2 ∧
      a1 = some act1 ∧ W.Communications comm ∧ W.Activities act1 ∧ W.Activities act2 ∧
      (∃ gen use ent, W.Generations gen ∧ W.Usages use ∧ W.communicated comm = (act2, act1) ∧
        W.generated gen = (ent, act1) ∧ W.used use = (act2, ent)) ∧
      W.match_ comm attrs
  -- Semantics 30 (precise) and 31 (imprecise derivation); mixed null/non-null: false
  | .wasDerivedFrom id e2 e1 a g u attrs => ∃ deriv ent2 ent1, id = some deriv ∧
      e2 = some ent2 ∧ e1 = some ent1 ∧ W.Derivations deriv ∧ W.Entities ent1 ∧
      W.Entities ent2 ∧ W.match_ deriv attrs ∧
      ((∃ act gen use, a = some act ∧ g = some gen ∧ u = some use ∧ W.Activities act ∧
          W.Generations gen ∧ W.Usages use ∧ W.derivationPath deriv = [ent2, gen, act, use, ent1]) ∨
       (a = none ∧ g = none ∧ u = none ∧ pathEnds (W.derivationPath deriv) ent2 ent1))
  -- Semantics 32 (influence-semantics): "at least one of the following hold" read as "all of
  -- the following hold", and "match(W,deriv,attrs)" as match(W,inf,attrs)
  | .wasInfluencedBy id o2 o1 attrs => ∃ inf obj2 obj1, id = some inf ∧ o2 = some obj2 ∧
      o1 = some obj1 ∧ W.Influences inf ∧ W.Objects obj1 ∧ W.Objects obj2 ∧
      W.influenced inf = (obj2, obj1) ∧ W.match_ inf attrs
  -- Semantics 33 (specialization-semantics)
  | .specializationOf e1 e2 => ∃ ent1 ent2, e1 = some ent1 ∧ e2 = some ent2 ∧
      W.Entities ent1 ∧ W.Entities ent2 ∧ W.thingOf ent1 = W.thingOf ent2 ∧
      (∀ evt, W.events ent1 evt → W.events ent2 evt) ∧
      (∀ att v, W.value ent2 att v → W.value ent1 att v) ∧
      ((∃ evt, W.events ent2 evt ∧ ¬ W.events ent1 evt) ∨
       (∃ att v, W.value ent1 att v ∧ ¬ W.value ent2 att v))
  -- Semantics 34 (alternate-semantics); entities required, as the typing constraints say
  | .alternateOf e1 e2 => ∃ ent1 ent2, e1 = some ent1 ∧ e2 = some ent2 ∧
      W.Entities ent1 ∧ W.Entities ent2 ∧ W.thingOf ent1 = W.thingOf ent2
  -- Semantics 35 (membership-semantics)
  | .hadMember c e => ∃ coll ent, c = some coll ∧ e = some ent ∧ W.Collections coll ∧
      W.Entities ent ∧ W.members coll ent
  -- Semantics 36 (precedes-semantics)
  | .precedes x y => ∃ ex ey, x = some ex ∧ y = some ey ∧ W.Events ex ∧ W.Events ey ∧
      W.prec ex ey
  | .strictlyPrecedes x y => ∃ ex ey, x = some ex ∧ y = some ey ∧ W.Events ex ∧
      W.Events ey ∧ W.sprec ex ey
  -- Semantics 37 (notNull-semantics): "ρ(e)≠⊥"
  | .notNull x => x ≠ none
  -- Semantics 38 (typeOf-semantics)
  | .typeOf x .entity => denotes x W.Entities
  | .typeOf x .activity => denotes x W.Activities
  | .typeOf x .agent => denotes x W.Agents
  | .typeOf x .collection => denotes x W.Collections
  | .typeOf x .emptyCollection => ∃ c, x = some c ∧ W.Collections c ∧ ∀ m, ¬ W.members c m

/-! ## §3.5 Interpretations, §4.1 Semantics 16 -/

/-- §3.5 "An interpretation is a function ρ:Identifiers→Objects"; constants denote values
through `κ`, and "−" denotes ⊥ (§4.5.2 "ρ(−)=⊥"). -/
def Term.den {Ident Const D : Type} (ρ : Ident → D) (κ : Const → D) : Term Ident Const → Option D
  | .var x => some (ρ x)
  | .const c => some (κ c)
  | .null => none

/-- Map the arguments of an atom. -/
def Atom.map {A T U : Type} (f : T → U) : Atom A T → Atom A U
  | .entity i as => .entity (f i) (as.map (fun p => (p.1, f p.2)))
  | .activity i s e as => .activity (f i) (f s) (f e) (as.map (fun p => (p.1, f p.2)))
  | .agent i as => .agent (f i) (as.map (fun p => (p.1, f p.2)))
  | .wasGeneratedBy i e a t as => .wasGeneratedBy (f i) (f e) (f a) (f t) (as.map (fun p => (p.1, f p.2)))
  | .used i a e t as => .used (f i) (f a) (f e) (f t) (as.map (fun p => (p.1, f p.2)))
  | .wasInvalidatedBy i e a t as => .wasInvalidatedBy (f i) (f e) (f a) (f t) (as.map (fun p => (p.1, f p.2)))
  | .wasStartedBy i a2 e a1 t as => .wasStartedBy (f i) (f a2) (f e) (f a1) (f t) (as.map (fun p => (p.1, f p.2)))
  | .wasEndedBy i a2 e a1 t as => .wasEndedBy (f i) (f a2) (f e) (f a1) (f t) (as.map (fun p => (p.1, f p.2)))
  | .wasAssociatedWith i a ag pl as => .wasAssociatedWith (f i) (f a) (f ag) (f pl) (as.map (fun p => (p.1, f p.2)))
  | .wasAttributedTo i e ag as => .wasAttributedTo (f i) (f e) (f ag) (as.map (fun p => (p.1, f p.2)))
  | .actedOnBehalfOf i a2 a1 a as => .actedOnBehalfOf (f i) (f a2) (f a1) (f a) (as.map (fun p => (p.1, f p.2)))
  | .wasInformedBy i a2 a1 as => .wasInformedBy (f i) (f a2) (f a1) (as.map (fun p => (p.1, f p.2)))
  | .wasDerivedFrom i e2 e1 a g u as => .wasDerivedFrom (f i) (f e2) (f e1) (f a) (f g) (f u) (as.map (fun p => (p.1, f p.2)))
  | .wasInfluencedBy i x y as => .wasInfluencedBy (f i) (f x) (f y) (as.map (fun p => (p.1, f p.2)))
  | .alternateOf x y => .alternateOf (f x) (f y)
  | .specializationOf x y => .specializationOf (f x) (f y)
  | .hadMember x y => .hadMember (f x) (f y)
  | .strictlyPrecedes x y => .strictlyPrecedes (f x) (f y)
  | .precedes x y => .precedes (f x) (f y)
  | .notNull x => .notNull (f x)
  | .typeOf x t => .typeOf (f x) t

/-- ρ[x:=obj] -/
def update {Ident D : Type} [DecidableEq Ident] (ρ : Ident → D) (x : Ident) (d : D) : Ident → D :=
  fun y => if y = x then d else ρ y

/-- Semantics 16 (first-order-logic-semantics): W,ρ⊨ϕ.  "W,ρ⊨x=y holds if and only if
ρ(x)=ρ(y)"; quantifiers range over Objects: "W,ρ⊨∃x.ϕ holds if there exists some obj∈Objects
such that W,ρ[x:=obj]⊨ϕ". -/
def Sat {Ident Const : Type} [DecidableEq Ident] (W : Structure Attr) (κ : Const → W.D) :
    (Ident → W.D) → Formula Attr Ident Const → Prop
  | ρ, .atom a => SatAtom W (a.map (Term.den ρ κ))
  | _, .tt => True
  | _, .ff => False
  | ρ, .eq x y => x.den ρ κ = y.den ρ κ
  | ρ, .not φ => ¬ Sat W κ ρ φ
  | ρ, .and φ ψ => Sat W κ ρ φ ∧ Sat W κ ρ ψ
  | ρ, .or φ ψ => Sat W κ ρ φ ∨ Sat W κ ρ ψ
  | ρ, .imp φ ψ => Sat W κ ρ φ → Sat W κ ρ ψ
  | ρ, .all x φ => ∀ obj, W.Objects obj → Sat W κ (update ρ x obj) φ
  | ρ, .ex x φ => ∃ obj, W.Objects obj ∧ Sat W κ (update ρ x obj) φ

/-- §4.1 "A PROV instance I consists of a set of statements ... we can view an instance I as a
set of atomic formulas {ϕ1,…,ϕn}, or equivalently a single formula ∃x1,…,xk. ϕ1∧⋯∧ϕn".
W ⊨ I: some interpretation of the identifiers satisfies every atom. -/
def Models {Ident Const : Type} (W : Structure Attr) (κ : Const → W.D)
    (I : List (Atom Attr (Term Ident Const))) : Prop :=
  ∃ ρ : Ident → W.D, ∀ a ∈ I, SatAtom W (a.map (Term.den ρ κ))

/-- Satisfaction of an atomic formula is satisfaction of its denotation. -/
theorem sat_atom {Ident Const : Type} [DecidableEq Ident] (W : Structure Attr) (κ : Const → W.D)
    (ρ : Ident → W.D) (a : Atom Attr (Term Ident Const)) :
    Sat W κ ρ (.atom a) ↔ SatAtom W (a.map (Term.den ρ κ)) := Iff.rfl

end Owl2Verify.SemWeb.Full.ProvN.Sem
