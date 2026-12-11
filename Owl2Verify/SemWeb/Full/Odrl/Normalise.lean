import Owl2Verify.SemWeb.Full.Odrl.Core

/-!
# ODRL Information Model 2.2: executable normalisation

* IM 2.7 Policy Rule Composition: "the ODRL validation requirements for Rules with multiple
  Assets, Parties, and Actions" (atomic rules);
* IM 2.7.1 Compact Policy: "the ODRL validation requirements for expanding short-cuts";
* IM 2.6.5 duty inherits the functions of the referring Permission;
* IM 2.9 Policy Inheritance: "the ODRL validation requirements for ODRL Policy Inheritance";
* IM 2.2.3 / 2.3.3 `hasPolicy`, `assignerOf`, `assigneeOf` inferences;
* IM 2.8 `dc:isReplacedBy`.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-! ## IM 2.7: atomic rules -/

/-- Distinct property names in order of first occurrence. -/
def groupNames {α : Type} (ps : List (IRI × α)) : List IRI := (ps.map (·.1)).eraseDups

/-- Values of a multi-valued property grouped by property name ("multiple Assets (with the same
relation)", "multiple Parties (with the same function)"). -/
def groups {α : Type} (ps : List (IRI × α)) : List (IRI × List α) :=
  (groupNames ps).map (fun n => (n, (ps.filter (fun p => p.1 == n)).map (·.2)))

/-- All ways to keep exactly one value of every property name. -/
def choices {α : Type} : List (IRI × List α) → List (List (IRI × α))
  | [] => [[]]
  | (n, vs) :: gs => vs.flatMap (fun v => (choices gs).map (fun rest => (n, v) :: rest))

/-- IM 2.7 items 1 and 2: one choice of value per name; the empty property list gives the one
empty choice (the rule is kept as it is). -/
def explodeProps {α : Type} (ps : List (IRI × α)) : List (List (IRI × α)) := choices (groups ps)

/-- IM 2.7 item 3: "one for each of these Actions"; no action keeps the rule (the missing
action is then reported by the validity check). -/
def explodeList {α : Type} : List α → List (List α)
  | [] => [[]]
  | xs => xs.map (fun x => [x])

/-- IM 2.7 items 1 to 3, in the order of the document: Assets, then Parties, then Actions. -/
def RuleCore.explode (c : RuleCore) : List RuleCore :=
  (explodeProps c.relations).flatMap fun rel =>
  (explodeProps c.functions).flatMap fun fn =>
  (explodeList c.actions).map fun act => { c with relations := rel, functions := fn, actions := act }

/-- IM 2.6.5 "If there are no function sub-properties declared in the Duty, then these
functional roles will be the same as those declared in the referring Permission".  Applied to
`odrl:duty` links only (the document says nothing about consequence or remedy). -/
def inheritFunctions (parent : RuleCore) (link : IRI) (r : Rule) : Rule :=
  match r with
  | .node c l =>
    if link == "odrl:duty" && c.functions.isEmpty then .node { c with functions := parent.functions } l
    else r

mutual
/-- IM 2.7 atomic equivalent of a rule: the rule and all rules it links to are split into
rules with one action and at most one value per relation and function sub-property. -/
def Rule.normalise : Rule → List Rule
  | .node c l => c.explode.map (fun c' => .node c' (Rule.normLinks c' l))
/-- Normalisation of the linked rules, applying the duty default of IM 2.6.5. -/
def Rule.normLinks (parent : RuleCore) : List (IRI × Rule) → List (IRI × Rule)
  | [] => []
  | (n, r) :: xs =>
    ((Rule.normalise r).map (fun r' => (n, inheritFunctions parent n r'))) ++ Rule.normLinks parent xs
end

/-! ## IM 2.7.1: compact policies -/

/-- IM 2.7.1 step 1 "Replicate these properties in the Rule" for one rule.  Identical
statements are merged (a graph is a set of statements). -/
def Policy.addShared (p : Policy) (r : Rule) : Rule :=
  match r with
  | .node c l =>
    .node { c with actions := (c.actions ++ p.actions).eraseDups,
                   relations := (c.relations ++ p.relations).eraseDups,
                   functions := (c.functions ++ p.functions).eraseDups } l

/-- IM 2.7.1: replicate the shared properties (action, relation sub-properties, function
sub-properties) in every Rule (permission, prohibition and obligation) and "2. Remove the
shared properties declared at the Policy-level". -/
def Policy.applyShared (p : Policy) : Policy :=
  { p with permission := p.permission.map p.addShared,
           prohibition := p.prohibition.map p.addShared,
           obligation := p.obligation.map p.addShared,
           actions := [], relations := [], functions := [] }

/-- IM 2.7 "The Policy SHOULD then be processed into its normative atomic equivalent". -/
def Policy.atomise (p : Policy) : Policy :=
  { p with permission := p.permission.flatMap Rule.normalise,
           prohibition := p.prohibition.flatMap Rule.normalise,
           obligation := p.obligation.flatMap Rule.normalise }

/-- IM 2.7.1: "Further, follow the ODRL validation requirements to create atomic Rules in the
Policy". -/
def Policy.expandCompact (p : Policy) : Policy := p.applyShared.atomise

/-! ## IM 2.9: inheritance -/

/-- Remove status information from a constraint (IM 2.9 "No constraint status information is
transferred from the parent Policy to the child Policy ... these values would be nulled"). -/
def Constraint.nullStatus : Constraint → Constraint
  | .atom a => .atom { a with status := none }
  | .logical l => .logical l

/-- Status removal inside a constraint reference. -/
def CRef.nullStatus : CRef → CRef
  | .inline c => .inline c.nullStatus
  | .ref u => .ref u

/-- Status removal inside an entity's refinements. -/
def Entity.nullStatus (e : Entity) : Entity := { e with refinement := e.refinement.map CRef.nullStatus }

/-- Status removal inside an action's refinements. -/
def ActionExpr.nullStatus (a : ActionExpr) : ActionExpr := { a with refinement := a.refinement.map CRef.nullStatus }

/-- Status removal for the non-recursive part of a rule. -/
def RuleCore.nullStatus (c : RuleCore) : RuleCore :=
  { c with actions := c.actions.map ActionExpr.nullStatus,
           relations := c.relations.map (fun p => (p.1, p.2.nullStatus)),
           functions := c.functions.map (fun p => (p.1, p.2.nullStatus)),
           constraints := c.constraints.map CRef.nullStatus }

mutual
/-- Status removal in a rule and its linked rules. -/
def Rule.nullStatus : Rule → Rule
  | .node c l => .node c.nullStatus (Rule.nullStatusL l)
/-- Status removal in linked rules. -/
def Rule.nullStatusL : List (IRI × Rule) → List (IRI × Rule)
  | [] => []
  | (n, r) :: xs => (n, Rule.nullStatus r) :: Rule.nullStatusL xs
end

/-- The (parent) policy with all constraint status values nulled. -/
def Policy.nullStatus (p : Policy) : Policy :=
  { p with permission := p.permission.map Rule.nullStatus,
           prohibition := p.prohibition.map Rule.nullStatus,
           obligation := p.obligation.map Rule.nullStatus,
           actions := p.actions.map ActionExpr.nullStatus,
           relations := p.relations.map (fun q => (q.1, q.2.nullStatus)),
           functions := p.functions.map (fun q => (q.1, q.2.nullStatus)),
           constraintStore := p.constraintStore.map Constraint.nullStatus }

/-- IM 2.9 validation requirement 1: the child "replicate[s] ... All policy-level Assets,
Parties, Actions from the parent Policy. All profile identifiers. Any conflict properties. All
Rules from the parent Policy."  The parent's declared constraints are copied too, since its
rules refer to them by uid.  Identical statements are merged. -/
def Policy.mergeParent (c par : Policy) : Policy :=
  { c with profile := (c.profile ++ par.profile).eraseDups,
           conflict := (c.conflict ++ par.conflict).eraseDups,
           permission := c.permission ++ par.permission,
           prohibition := c.prohibition ++ par.prohibition,
           obligation := c.obligation ++ par.obligation,
           actions := (c.actions ++ par.actions).eraseDups,
           relations := (c.relations ++ par.relations).eraseDups,
           functions := (c.functions ++ par.functions).eraseDups,
           constraintStore := (c.constraintStore ++ par.constraintStore).eraseDups }

/-- A policy store: policies are found by their uid. -/
def Policy.lookup (env : List Policy) (u : IRI) : Option Policy :=
  env.find? (fun q => q.uid == some u)

/-- IM 2.9 requirements 1 and 2 with "Inheritance can be to any depth": repeat for each
identified parent, parents first resolved themselves.  Parents that are not in the store are
skipped (the validity check reports them).  Modelling note: `fuel` bounds the depth; with
`fuel = env.length + 1` every acyclic chain is fully resolved. -/
def Policy.resolveInheritance (env : List Policy) : Nat → Policy → Policy
  | 0, p => p
  | fuel + 1, p =>
    p.inheritFrom.foldl
      (fun acc u => match Policy.lookup env u with
        | none => acc
        | some par => acc.mergeParent (Policy.resolveInheritance env fuel par).nullStatus)
      p

/-- IM 2.9 requirement 3 combined with IM 2.7 / 2.7.1: the fully expanded atomic policy. -/
def Policy.expand (env : List Policy) (p : Policy) : Policy :=
  (p.resolveInheritance env (env.length + 1)).expandCompact

/-- IM 2.9 "Inheritance MUST NOT be circular": the uids reachable by following `inheritFrom`.
Modelling note: `fuel = env.length + 1` rounds reach every policy of the store. -/
def Policy.ancestors (env : List Policy) : Nat → List IRI → List IRI
  | 0, acc => acc
  | fuel + 1, acc =>
    let next := acc.flatMap (fun u => match Policy.lookup env u with
      | none => []
      | some q => q.inheritFrom)
    Policy.ancestors env fuel ((acc ++ next).eraseDups)

/-- The policy inherits (directly or indirectly) from itself. -/
def Policy.circular (env : List Policy) (p : Policy) : Bool :=
  match p.uid with
  | none => false
  | some u =>
    let start := p.inheritFrom.flatMap (fun v => match Policy.lookup env v with
      | none => [v]
      | some q => v :: q.inheritFrom)
    (Policy.ancestors env (env.length + 1) start).contains u

/-! ## IM 2.2.3 and 2.3.3: metadata statements that add rule properties -/

/-- External metadata expressions: `hasPolicy` (asset, policy), `assignerOf` (party, policy),
`assigneeOf` (party, policy), all by uid. -/
structure External where
  hasPolicy : List (IRI × IRI) := []
  assignerOf : List (IRI × IRI) := []
  assigneeOf : List (IRI × IRI) := []

/-- IM 2.2.3: "the Asset being identified MUST be inferred to be the target Asset of all the
Rules of that Policy"; IM 2.3.3: the Party "MUST be inferred to undertake the assigner
(assignee) functional role of all the Rules of that Policy".  The inferred values are added
as shared properties; `expandCompact` then replicates them in every rule. -/
def Policy.applyExternal (x : External) (p : Policy) : Policy :=
  match p.uid with
  | none => p
  | some u =>
    { p with
      relations := p.relations ++ (x.hasPolicy.filter (fun a => a.2 == u)).map
        (fun a => ("odrl:target", Entity.ofUid a.1)),
      functions := p.functions
        ++ (x.assignerOf.filter (fun a => a.2 == u)).map (fun a => ("odrl:assigner", Entity.ofUid a.1))
        ++ (x.assigneeOf.filter (fun a => a.2 == u)).map (fun a => ("odrl:assignee", Entity.ofUid a.1)) }

/-! ## IM 2.8: replacement -/

/-- IM 2.8 requirement 1: "If a Policy has the dc:isReplacedBy property, then a processor MUST
consider the first Policy void and MUST retrieve and process the identified Policy." -/
def Policy.isVoidByReplacement (p : Policy) : Bool := p.metadata.isReplacedBy.isSome

/-- The policy that is processed instead: follow `dc:isReplacedBy` (fuel-bounded); `none` when
the identified policy cannot be retrieved. -/
def Policy.followReplacement (env : List Policy) : Nat → Policy → Option Policy
  | 0, p => some p
  | fuel + 1, p =>
    match p.metadata.isReplacedBy with
    | none => some p
    | some u =>
      match Policy.lookup env u with
      | none => none
      | some q => Policy.followReplacement env fuel q

end Owl2Verify.SemWeb.Full.Odrl
