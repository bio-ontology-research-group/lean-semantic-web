import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.Normalise

/-!
# ODRL Information Model 2.2: evaluation semantics over a parameterised world

The IM states the following evaluation semantics, here as definitions over a `World`, a
structure of parameters describing "the state of the world":

* IM 2.5.1 a Constraint is satisfied if "the comparison returns a match";
* IM 2.5.2 logical constraints `or`, `xone`, `and`, `andSequence`;
* IM 2.5.3 / VOC 3.14.2 "Constraints on Rules are used to determine if a rule is Active or not";
* IM 2.5.4 to 2.5.6 refinements of actions, asset collections and party collections;
* IM 2.6.1 when a Permission allows an action;
* IM 2.6.2 when a Prohibition disallows an action, is infringed, and its remedies;
* IM 2.6.3 / 2.6.4 / 2.6.6 when a Duty is fulfilled, with consequences;
* IM 2.6.5 duties of a permission, shared duties;
* IM 2.4 / 2.10 conflicts through `includedIn` and `implies` and the strategies perm,
  prohibit, invalid.

What the document delegates (how left operand values are obtained, datatype comparison,
dereferencing IRIs, class membership, whether a party can perform an action) is a field of
`World` or `Domain`, never an axiom.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-! ## The core operators -/

/-- VOC 3.16: the twelve relational operators of the Core Vocabulary. -/
inductive CoreOp where
  | eq | gt | gteq | lt | lteq | neq
  | isA | hasPart | isPartOf | isAllOf | isAnyOf | isNoneOf
  deriving DecidableEq, Repr

/-- The operator denoted by an IRI. -/
def CoreOp.ofIri : IRI → Option CoreOp
  | "odrl:eq" => some .eq | "odrl:gt" => some .gt | "odrl:gteq" => some .gteq
  | "odrl:lt" => some .lt | "odrl:lteq" => some .lteq | "odrl:neq" => some .neq
  | "odrl:isA" => some .isA | "odrl:hasPart" => some .hasPart
  | "odrl:isPartOf" => some .isPartOf | "odrl:isAllOf" => some .isAllOf
  | "odrl:isAnyOf" => some .isAnyOf | "odrl:isNoneOf" => some .isNoneOf
  | _ => none

/-- VOC 3.16.7 to 3.16.12: "A set-based operator ..." (isA, hasPart, isPartOf, isAllOf,
isAnyOf, isNoneOf). -/
def CoreOp.setBased : CoreOp → Bool
  | .isA | .hasPart | .isPartOf | .isAllOf | .isAnyOf | .isNoneOf => true
  | _ => false

/-! ## Parameters of the world -/

/-- Value theory (datatypes and their relations are specified outside ODRL, VOC 2.1 xsd). -/
structure Domain where
  /-- equality of values (VOC 3.16.1 "a given value equals the right operand") -/
  veq : Value → Value → Bool
  /-- strict order of values (VOC 3.16.2 to 3.16.5) -/
  lt : Value → Value → Bool
  /-- class membership for `isA` (VOC 3.16.7 "an instance of the right operand") -/
  instanceOf : Value → Value → Bool
  /-- containment for `hasPart` / `isPartOf` (VOC 3.16.8, 3.16.9) -/
  contains : Value → Value → Bool

/-- What a constraint is evaluated about: the rule itself (IM 2.5.3), a member of an asset or
party collection (IM 2.5.5, 2.5.6) or an exercised action (IM 2.5.4). -/
inductive Subject where
  | rule | asset (u : IRI) | party (u : IRI) | action (a : IRI)
  deriving DecidableEq, Repr

/-- An exercised action: IM 1.3 "An Action is an operation on an Asset". -/
structure Event where
  action : IRI
  actor : Option IRI := none
  target : Option IRI := none
  deriving DecidableEq, Repr

/-- The state of the world in which policies are evaluated. -/
structure World where
  vocab : Vocabulary
  domain : Domain
  /-- actions exercised so far -/
  events : List Event
  /-- IM 2.5.1 "MAY declare how the value for comparison has to be retrieved or generated":
  the values of a left operand for a subject (a set; a singleton for scalar operands). -/
  leftValue : Subject → AtomConstraint → Option (List Value)
  /-- IM 2.5.1 "rightOperandReference ... MUST be de-referenced first". -/
  deref : IRI → Option (List Value)
  /-- values of RightOperand instances (VOC 4.6.1 `policyUsage` is the datetime of use). -/
  rightInst : IRI → Option Value
  /-- IM 2.5.1 `status`: the interpretation of the status literal. -/
  statusValue : String → Value
  /-- direct `partOf` statements (child, collection), IM 2.2.2, 2.3.2 -/
  partOf : List (IRI × IRI)
  /-- IM 2.5.2 `andSequence`: the moment from which a constraint holds, by uid. -/
  holdsFrom : IRI → Option Nat
  /-- IM 2.5.2 "Additional operand sub-properties MAY be defined by ODRL Profiles". -/
  customOperand : IRI → List Bool → Bool
  /-- IM 2.5.1 profile-defined operators. -/
  customOperator : IRI → List Value → List Value → Bool
  /-- IM 2.6.3 Note: "ODRL implementations SHOULD provide mechanisms to allow the original
  duty/obligation to be satisfiable post triggering a consequence": duties whose constraints
  are relaxed after a consequence is triggered. -/
  relaxed : Rule → Bool

/-- A syntactic default value theory: equality is syntactic, no order, no classes. -/
def Domain.syntactic : Domain where
  veq := fun a b => a == b
  lt := fun _ _ => false
  instanceOf := fun _ _ => false
  contains := fun _ _ => false

/-- A natural number written in decimal digits (a kernel-reducible parser). -/
def natOfString? (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

/-- A value theory that orders plain natural-number literals. -/
def Domain.nat : Domain where
  veq := fun a b => a == b
  lt := fun a b => match a, b with
    | .lit x _, .lit y _ => match natOfString? x, natOfString? y with
        | some m, some n => decide (m < n)
        | _, _ => false
    | _, _ => false
  instanceOf := fun _ _ => false
  contains := fun _ _ => false

/-! ## Constraint satisfaction (IM 2.5) -/

/-- Interpretation of an operator over left values `L` and right values `R`.  Scalar operators
need singletons.  Set-based operators (modelling choice, the document gives one sentence each):
`isA`: every left value is an instance of some right value; `hasPart`: every right value is
contained in some left value; `isPartOf`: every left value is contained in some right value;
`isAllOf`: every right value is among the left values; `isAnyOf`: some left value is among the
right values; `isNoneOf`: no left value is among the right values. -/
def CoreOp.holds (D : Domain) : CoreOp → List Value → List Value → Bool
  | .eq, [l], [r] => D.veq l r
  | .neq, [l], [r] => !D.veq l r
  | .lt, [l], [r] => D.lt l r
  | .gt, [l], [r] => D.lt r l
  | .lteq, [l], [r] => D.lt l r || D.veq l r
  | .gteq, [l], [r] => D.lt r l || D.veq l r
  | .isA, L, R => !L.isEmpty && L.all (fun l => R.any (fun r => D.instanceOf l r))
  | .hasPart, L, R => !R.isEmpty && R.all (fun r => L.any (fun l => D.contains l r))
  | .isPartOf, L, R => !L.isEmpty && L.all (fun l => R.any (fun r => D.contains r l))
  | .isAllOf, L, R => !R.isEmpty && R.all (fun r => L.any (fun l => D.veq l r))
  | .isAnyOf, L, R => L.any (fun l => R.any (fun r => D.veq l r))
  | .isNoneOf, L, R => L.all (fun l => R.all (fun r => !D.veq l r))
  | _, _, _ => false

/-- Right operand values, with RightOperand instances replaced by their values and
`rightOperandReference` dereferenced (IM 2.5.1: "Only one of rightOperand or
rightOperandReference MUST appear"). -/
def World.rightValues (w : World) (a : AtomConstraint) : Option (List Value) :=
  match a.rightOperand, a.rightOperandReference with
  | some r, none =>
    some (r.values.map (fun v => match v with
      | .iri i => (w.rightInst i).getD v
      | _ => v))
  | none, some (.one i) => w.deref i
  | none, some (.many is) =>
    is.foldr (fun i acc => match w.deref i, acc with
      | some vs, some rest => some (vs ++ rest)
      | _, _ => none) (some [])
  | _, _ => none

/-- Left operand values; IM 2.5.1 `status`: "The status provides a value generated from the
leftOperand action that MUST be used in the comparison expression", so a present status
replaces the retrieved value. -/
def World.leftValues (w : World) (s : Subject) (a : AtomConstraint) : Option (List Value) :=
  match a.status with
  | some st => some [w.statusValue st]
  | none => w.leftValue s a

/-- IM 2.5.1: "If the comparison returns a match the Constraint is satisfied, otherwise it is
not satisfied." -/
def World.atomSat (w : World) (s : Subject) (a : AtomConstraint) : Bool :=
  match a.operator, w.leftValues s a, w.rightValues a with
  | some o, some L, some R =>
    match CoreOp.ofIri o with
    | some op => op.holds w.domain L R
    | none => w.customOperator o L R
  | _, _, _ => false

/-- Look up a constraint by uid. -/
def lookupConstraint (store : List Constraint) (u : IRI) : Option Constraint :=
  store.find? (fun c => c.uid == some u)

/-- Consecutive moments are non-decreasing. -/
def chainOk : List (Option Nat) → Bool
  | some a :: some b :: rest => decide (a ≤ b) && chainOk (some b :: rest)
  | [some _] => true
  | [] => true
  | _ => false

/-- IM 2.5.2: satisfaction of a constraint, with logical operands over the referenced
constraints: `or` "at least one ... MUST be satisfied"; `xone` "only one, and not more";
`and` "all"; `andSequence` "all of the Constraints - in sequence - MUST be satisfied"
(satisfied, and holding from non-decreasing moments `World.holdsFrom`).  Modelling note: `fuel`
bounds the nesting of logical constraints; running out of fuel (a cycle) counts as not
satisfied.  An unresolvable operand is not satisfied. -/
def World.sat (w : World) (store : List Constraint) (s : Subject) : Nat → Constraint → Bool
  | 0, _ => false
  | _ + 1, .atom a => w.atomSat s a
  | fuel + 1, .logical l =>
    let rs : List Bool := l.values.map (fun u => match lookupConstraint store u with
      | some c => World.sat w store s fuel c
      | none => false)
    match l.operand with
    | some "odrl:or" => rs.any id
    | some "odrl:xone" => (rs.filter id).length == 1
    | some "odrl:and" => rs.all id
    | some "odrl:andSequence" => rs.all id && chainOk (l.values.map w.holdsFrom)
    | some o => w.customOperand o rs
    | none => false

/-- Nesting bound used throughout (modelling note). -/
def World.fuelFor (store : List Constraint) : Nat := store.length + 2

/-- A constraint reference is satisfied. -/
def World.crefSat (w : World) (store : List Constraint) (s : Subject) : CRef → Bool
  | .inline c => w.sat store s (World.fuelFor store) c
  | .ref u => match lookupConstraint store u with
    | some c => w.sat store s (World.fuelFor store) c
    | none => false

/-- IM 2.5: "When multiple Constraints apply to the same Rule, Action, Party/Asset Collection,
then they are interpreted as conjunction and all MUST be satisfied." -/
def World.allSat (w : World) (store : List Constraint) (s : Subject) (cs : List CRef) : Bool :=
  cs.all (w.crefSat store s)

/-! ## Rules: active, applying, permitted, prohibited, infringed, fulfilled -/

/-- IM 2.5.3: a Rule is active when "all of the Constraints/Logical Constraints referenced by
the constraint property" are satisfied. -/
def World.active (w : World) (store : List Constraint) (r : Rule) : Bool :=
  w.allSat store .rule r.core.constraints

/-- Membership in a collection through `partOf`, transitively (IM 2.2.2, 2.3.2; modelling
note: the document does not say whether collections nest; fuel = number of statements + 1). -/
def World.memberOfStar (w : World) : Nat → IRI → IRI → Bool
  | 0, a, b => a == b
  | fuel + 1, a, b =>
    a == b || (w.partOf.filter (fun p => p.1 == a)).any (fun p => World.memberOfStar w fuel p.2 b)

/-- `a` is `b`, or a member of the collection `b`. -/
def World.isMember (w : World) (a b : IRI) : Bool := w.memberOfStar (w.partOf.length + 1) a b

/-- IM 2.5.5 / 2.5.6: an entity (asset or party) `x` matches the entity description `e` of a
rule: it is the identified entity, or a member of the collection (identified by `uid` or by
`source`) all of whose refinements are satisfied by `x`. -/
def World.entityMatches (w : World) (store : List Constraint) (asParty : Bool) (e : Entity)
    (x : IRI) : Bool :=
  let ref := match e.uid, e.source with
    | some u, _ => some u
    | none, some s => some s
    | none, none => none
  match ref with
  | none => false
  | some c =>
    w.isMember x c
    && w.allSat store (if asParty then .party x else .asset x) e.refinement

/-- IM 2.5.4: an exercised action satisfies an action expression when it is the named action or
included in it (IM 2.4 "a Permission or Prohibition of an encompassing Action is inherited by
all Actions with an includedIn relationship") and "all refinements [are] satisfied". -/
def World.actionMatches (w : World) (store : List Constraint) (a : ActionExpr) (ev : Event) : Bool :=
  w.vocab.inc ev.action a.name && w.allSat store (.action ev.action) a.refinement

/-- An event falls under a rule's action, target and assignee description (the rule applies to
the event, ignoring constraints and duties). -/
def World.applies (w : World) (store : List Constraint) (r : Rule) (ev : Event) : Bool :=
  let c := r.core
  c.actions.any (fun a => w.actionMatches store a ev)
  && (match ev.target with
      | some t => (c.relations.filter (·.1 == "odrl:target")).any (fun p => w.entityMatches store false p.2 t)
      | none => (c.relations.filter (·.1 == "odrl:target")).isEmpty)
  && (let assignees := c.functions.filter (·.1 == "odrl:assignee")
      assignees.isEmpty
      || (match ev.actor with
          | some x => assignees.any (fun p => w.entityMatches store true p.2 x)
          | none => false))

/-- An event discharges a duty: it is an exercise of the duty's action, with the duty's target
and assignee (when given). -/
def World.discharges (w : World) (store : List Constraint) (d : Rule) (ev : Event) : Bool :=
  w.applies store d ev

/-- IM 2.6.3 "its action, with all refinements satisfied, has been exercised". -/
def World.exercised (w : World) (store : List Constraint) (d : Rule) : Bool :=
  w.events.any (fun ev => w.discharges store d ev)

/-- IM 2.6.3 / 2.6.4 "fulfilled if all constraints are satisfied and if its action, with all
refinements satisfied, has been exercised". -/
def World.dutyDirect (w : World) (store : List Constraint) (d : Rule) : Bool :=
  w.active store d && w.exercised store d

/-- IM 2.6.3 "consequences are additional Duties that must also be fulfilled": the consequence
Duties of a duty (a consequence cannot have a consequence, IM 2.6.3 Note). -/
def Rule.consequences (d : Rule) : List Rule := d.linked "odrl:consequence"

/-- All consequence Duties are fulfilled. -/
def World.consequencesFulfilled (w : World) (store : List Constraint) (d : Rule) : Bool :=
  d.consequences.all (w.dutyDirect store)

/-- IM 2.6.3 / 2.6.6 duty fulfilment.  IM 2.6.3, first paragraph in full: "A Duty is
fulfilled if all constraints are satisfied and if its action, with all refinements satisfied,
has been exercised. If its action has not been exercised, then all consequences must also be
fulfilled to fulfil the Duty. That is, consequences are additional Duties that must also be
fulfilled."; later in 2.6.3: "the original obligation or duty, as well as the consequence
Duties MUST all be fulfilled"; IM 2.6.6: "all consequence Duties MUST also be fulfilled to set
the final state of the Permission/Obligation Duty to fulfilled".  The three passages say the
same thing: consequences never replace the original duty, they are added to it.  So the duty is
fulfilled directly, or a consequence has been triggered (the duty failed and has consequences),
the original action has still been exercised (with its constraints relaxed, IM 2.6.3 Note
"ODRL implementations SHOULD provide mechanisms to allow the original duty/obligation to be
satisfiable post triggering a consequence", by the parameter `World.relaxed`), and every
consequence is fulfilled.  (An earlier version also defined a "reading A" in which the
consequences could stand in for the unexercised action; the sentence "That is, consequences are
additional Duties that must also be fulfilled" excludes it, so it was removed.) -/
def World.dutyFulfilled (w : World) (store : List Constraint) (d : Rule) : Bool :=
  w.dutyDirect store d
  || (!d.consequences.isEmpty && w.relaxed d && w.exercised store d
      && w.consequencesFulfilled store d)

/-- IM 2.6.3 "The Duty class also has these additional requirements: The Party obligated to
perform the duty MUST have the ability to exercise the Duty Action. The Party obligated to
perform the duty MUST satisfy the Duty."  Whether a party has the ability to exercise an action
lies outside ODRL and is the parameter `canExercise`.  The obligated party `x` must be able to
exercise every action of the duty, and the duty must be fulfilled by `x` itself: some exercise
of the duty's action by `x` (actor `x`) discharges it, with the duty fulfilled. -/
def World.dutyPartyRequirements (w : World) (canExercise : IRI → IRI → Bool)
    (store : List Constraint) (d : Rule) (x : IRI) : Bool :=
  d.core.actions.all (fun a => canExercise x a.name)
  && w.events.any (fun ev => ev.actor == some x && w.discharges store d ev)
  && w.dutyFulfilled store d

/-- IM 2.6.5 "If a Permission has several Duties then all of the Duties MUST be agreed to be
fulfilled": all duties of a permission fulfilled.  Since fulfilment depends only on the duty
and the world, "If several Permissions refer to the same Duty (via its uid property), then the
Duty only has to be fulfilled once". -/
def World.dutiesFulfilled (w : World) (store : List Constraint) (r : Rule) : Bool :=
  (r.linked "odrl:duty").all (w.dutyFulfilled store)

/-- IM 2.6.1 "A Permission allows an action, with all refinements satisfied, to be exercised
on an Asset if all constraints are satisfied and if all duties are fulfilled." -/
def World.permits (w : World) (store : List Constraint) (r : Rule) (ev : Event) : Bool :=
  r.core.kind == .permission && w.applies store r ev && w.active store r
  && w.dutiesFulfilled store r

/-- IM 2.6.2 "A Prohibition disallows an action, with all refinements satisfied, to be
exercised on an Asset if all constraints are satisfied." -/
def World.prohibits (w : World) (store : List Constraint) (q : Rule) (ev : Event) : Bool :=
  q.core.kind == .prohibition && w.applies store q ev && w.active store q

/-- IM 2.6.2 "If the Prohibition has been infringed by the action being exercised": some
exercised action is disallowed by the prohibition. -/
def World.infringed (w : World) (store : List Constraint) (q : Rule) : Bool :=
  w.events.any (fun ev => w.prohibits store q ev)

/-- IM 2.6.7 remedies of a prohibition. -/
def Rule.remedies (q : Rule) : List Rule := q.linked "odrl:remedy"

/-- IM 2.6.2 / 2.6.7 "all of the remedies MUST be fulfilled": there is a remedy and each is
fulfilled (a remedy cannot have a consequence, IM 2.6.7). -/
def World.remediesFulfilled (w : World) (store : List Constraint) (q : Rule) : Bool :=
  !q.remedies.isEmpty && q.remedies.all (w.dutyDirect store)

/-- State of a prohibition. -/
inductive PState where
  | notInfringed | infringed
  deriving DecidableEq, Repr

/-- IM 2.6.2: "all of the remedies MUST be fulfilled to set the state of the Prohibition to not
infringed"; IM 2.6.7 "set it to the state not infringed".  Fulfilling remedies is the only
way the text gives to set an infringed prohibition back to not infringed, so a prohibition
without remedies stays infringed (Observation 11; the second-round review rates this a gap
the text closes, not a defect). -/
def World.pstate (w : World) (store : List Constraint) (q : Rule) : PState :=
  if w.infringed store q && !w.remediesFulfilled store q then .infringed else .notInfringed

/-- IM 1.3 "ODRL Evaluator ... determines whether the Rules of an ODRL Policy expression have
meet their intended action performance": a duty is met when fulfilled, a prohibition when not
infringed, a permission when it is active and its duties are fulfilled. -/
def World.ruleMet (w : World) (store : List Constraint) (r : Rule) : Bool :=
  match r.core.kind with
  | .duty => w.dutyFulfilled store r
  | .prohibition => w.pstate store r == .notInfringed
  | .permission => w.active store r && w.dutiesFulfilled store r

/-- IM 2.1.2 "An ODRL Policy of subclass Offer represents Rules that are being offered from
assigner Parties. An Offer ... does not grant any Rules."; VOC 3.2.2 Note "The Offer Policy MAY
contain a Party with Assignee function, but MUST not grant any privileges to that Party";
VOC 4.1.1 "An Assertion Policy does not grant such permissions/prohibitions but only asserts the
parties claims".  Offers and Assertions grant nothing; every other subclass is evaluated as
written.  (VOC 4.1.3 Request "proposes a Rule over an Asset from an assignee" does not say that
it grants nothing, so it is not excluded here.) -/
def PolicyType.grantsRules : PolicyType → Bool
  | .offer | .assertion => false
  | _ => true

/-- A policy permits an exercised action when it grants rules (`PolicyType.grantsRules`) and
one of its permissions permits it, with the policy's constraint store. -/
def World.policyPermits (w : World) (q : Policy) (ev : Event) : Bool :=
  q.ptype.grantsRules && q.permission.any (fun r => w.permits q.constraintStore r ev)

/-! ## Conflicts and strategies (IM 2.4, 2.10) -/

/-- IM 2.4 `implies`: one explicit step. -/
def World.impliesAction (w : World) (a b : IRI) : Bool := w.vocab.impliesDirect a b

/-- IM 2.4: the actions of a permission `a` and a prohibition `b` are related when one includes
the other ("play is permitted ... and use is prohibited ... there is conflict"; "use ... print
Prohibition ... there could be a conflict") or when the permitted action implies the
prohibited one ("share ... implies ... distribute ... share is permitted ... distribute is
prohibited ... this would cause a conflict"). -/
def World.actionsConflict (w : World) (a b : IRI) : Bool :=
  w.vocab.inc a b || w.vocab.inc b a || w.impliesAction a b

/-- Targets of an atomic rule. -/
def Rule.targets (r : Rule) : List Entity :=
  (r.core.relations.filter (·.1 == "odrl:target")).map (·.2)

/-- Two entity descriptions can denote a common entity: same identifier, or one is a member of
the other's collection (IM 2.2.2 "the Asset/AssetCollection membership relationships may
potentially detect conflicts in Rules"). -/
def World.entitiesOverlap (w : World) (e f : Entity) : Bool :=
  match e.uid.orElse (fun _ => e.source), f.uid.orElse (fun _ => f.source) with
  | some a, some b => w.isMember a b || w.isMember b a
  | _, _ => false

/-- IM 2.10 "any conflicting Permission Rule" with a Prohibition Rule: both apply to the same
target Asset, their actions are related, and their assignees (when both are given) overlap.
Modelling choice: constraints are not considered (a conflict is structural). -/
def World.rulesConflict (w : World) (p q : Rule) : Bool :=
  p.core.kind == .permission && q.core.kind == .prohibition
  && p.core.actions.any (fun a => q.core.actions.any (fun b => w.actionsConflict a.name b.name))
  && p.targets.any (fun t => q.targets.any (fun u => w.entitiesOverlap t u))
  && (let pa := p.core.functions.filter (·.1 == "odrl:assignee")
      let qa := q.core.functions.filter (·.1 == "odrl:assignee")
      pa.isEmpty || qa.isEmpty || pa.any (fun x => qa.any (fun y => w.entitiesOverlap x.2 y.2)))

/-- A policy has a conflict between a permission and a prohibition. -/
def World.hasConflict (w : World) (q : Policy) : Bool :=
  q.permission.any (fun p => q.prohibition.any (fun r => w.rulesConflict p r))

/-- Outcome of conflict resolution. -/
inductive Outcome where
  /-- the entire Policy is void -/
  | void
  /-- the rules that remain in force -/
  | effective (permission prohibition obligation : List Rule)
  /-- a profile-defined conflict strategy this model cannot interpret -/
  | unresolved (iri : IRI)
  deriving Inhabited

/-- IM 2.10 conflict strategy requirements 1 to 4 on an atomic policy.  "If the conflict
property is not explicitly set, the default of invalid will be used."  With no conflict
between rules all rules remain.  Strategy `perm` removes every prohibition conflicting with a
permission; `prohibit` removes every permission conflicting with a prohibition; `invalid` and
multiple distinct conflict values (requirement 4) void the policy. -/
def World.resolve (w : World) (q : Policy) : Outcome :=
  if !w.hasConflict q then .effective q.permission q.prohibition q.obligation
  else
    match q.conflict.eraseDups with
    | [] => .void
    | ["odrl:invalid"] => .void
    | ["odrl:perm"] =>
      .effective q.permission (q.prohibition.filter (fun r => !q.permission.any (fun p => w.rulesConflict p r))) q.obligation
    | ["odrl:prohibit"] =>
      .effective (q.permission.filter (fun p => !q.prohibition.any (fun r => w.rulesConflict p r))) q.prohibition q.obligation
    | [o] => .unresolved o
    | _ => .void

/-- IM 2.10: "Conflicts may arise when merging Policies"; merging two policies takes the union
of their rules and conflict values (as IM 2.9 does for inheritance). -/
def Policy.union (a b : Policy) : Policy :=
  { a with conflict := (a.conflict ++ b.conflict).eraseDups,
           permission := a.permission ++ b.permission,
           prohibition := a.prohibition ++ b.prohibition,
           obligation := a.obligation ++ b.obligation,
           profile := (a.profile ++ b.profile).eraseDups }

end Owl2Verify.SemWeb.Full.Odrl
