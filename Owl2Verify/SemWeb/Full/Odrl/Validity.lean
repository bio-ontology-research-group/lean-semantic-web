import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.Normalise

/-!
# ODRL Information Model 2.2: validity requirements as decidable checks

Every MUST (and SHOULD) of IM sections 2.1 to 2.10 and 3.2, plus the MUST statements of the
VOC notes on Policy subclasses (VOC 3.2, 4.1) and on left operand datatypes (VOC 4.5), is a
constructor of `Req`; `Policy.violations` returns the list of violated requirements together
with a context string.  A policy is valid when no requirement with strength `must` is violated.

Checks are made on the fully expanded policy (`Policy.expand`: inheritance, shared-property
replication, atomic rules), as the IM recommends ("It is RECOMMENDED that compact ODRL
Policies be expanded to atomic Policies when being processed for conformance").
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- RFC 2119 strength of a requirement. -/
inductive Strength where
  | must | should
  deriving DecidableEq, Repr

/-- The requirements of the Information Model (and the vocabulary notes) as an enumeration. -/
inductive Req where
  | policyUid | policyHasRule | iriValue | conflictAtMostOne | conflictTermKnown
  | termNotInVocabulary | profileUnrecognised | parentUnavailable | inheritanceCircular
  | offerAssigner | agreementAssigner | agreementAssignee
  | typeNeedsPermOrProh | typeNeedsTarget | assertionNeedsParty | privacyNeedsAssigner
  | privacyNeedsAssignee | privacyNeedsDuty | requestNeedsAssignee | ticketNoAssignee
  | ruleSlot | ruleAction | ruleRelationOnce | ruleFunctionOnce | ruleTarget
  | dutyLinkSource | remedyLinkSource | consequenceLinkSource | linkTargetKind
  | consequenceOnConsequence | consequenceNotReferenced | remedyHasConsequence
  | entityUid | refinementUid | refinementSource | refinementNotCollection
  | sourceNotCollection | partOfNotCollection
  | constraintLeftOperand | constraintOperator | constraintRightMissing | constraintRightBoth
  | listNeedsSetOperator | rightOperandType | operatorAdvice
  | constraintUnresolved | logicalOperandMissing | logicalUnique | logicalMember
  | logicalCyclic | logicalFewOperands
  deriving DecidableEq, Repr

/-- Section, strength and (abridged, verbatim) wording of each requirement. -/
def Req.info : Req → String × Strength × String
  | .policyUid => ("IM 2.1", .must, "A Policy MUST have one uid property value (of type IRI [rfc3987]) to identify the Policy.")
  | .policyHasRule => ("IM 2.1", .must, "A Policy MUST have at least one permission, prohibition, or obligation property values of type Rule.")
  | .iriValue => ("IM 2.1-2.6", .must, "(of type IRI [rfc3987])")
  | .conflictAtMostOne => ("IM 2.1", .must, "A Policy MAY have none or one conflict property values (of type ConflictTerm)")
  | .conflictTermKnown => ("IM 2.10", .should, "The conflict property SHOULD take one of the following Conflict Strategy Preference values")
  | .termNotInVocabulary => ("IM 2.1", .must, "An ODRL Policy must either: Only use terms defined in the ODRL Core Vocabulary, or Use an ODRL Profile that declares the supported vocabulary")
  | .profileUnrecognised => ("IM 3.2", .must, "If the ODRL Processing system does not recognise the ODRL Profile identifier(s) then it MUST stop processing the policy.")
  | .parentUnavailable => ("IM 2.9", .must, "The child Policy MUST access the parent Policy")
  | .inheritanceCircular => ("IM 2.9", .must, "Inheritance MUST NOT be circular.")
  | .offerAssigner => ("IM 2.1.2", .must, "An ODRL Policy of subclass Offer: MUST have one assigner property value (of type Party)")
  | .agreementAssigner => ("IM 2.1.3", .must, "An ODRL Policy of subclass Agreement: MUST have one assigner property value (of type Party)")
  | .agreementAssignee => ("IM 2.1.3", .must, "An ODRL Policy of subclass Agreement: MUST have one assignee property value (of type Party)")
  | .typeNeedsPermOrProh => ("VOC 3.2/4.1", .must, "MUST contain at least one Permission or Prohibition rule")
  | .typeNeedsTarget => ("VOC 3.2.3/4.1", .must, "A Set Policy MUST contain a target Asset, and at least one Rule.")
  | .assertionNeedsParty => ("VOC 4.1.1", .must, "An Assertion Policy MUST contain a target Asset, a Party with any functional role")
  | .privacyNeedsAssigner => ("VOC 4.1.2", .must, "A Privacy Policy MUST contain ... a Party with Assigner")
  | .privacyNeedsAssignee => ("VOC 4.1.2", .must, "A Privacy Policy MUST contain ... a Party with Assignee function")
  | .privacyNeedsDuty => ("VOC 4.1.2", .must, "at least one of a Permission or Prohibition rule that MUST include a Duty")
  | .requestNeedsAssignee => ("VOC 4.1.3", .must, "A Request Policy MUST contain a target Asset, a Party with Assignee function")
  | .ticketNoAssignee => ("VOC 4.1.4", .must, "The Ticket MAY contain the Party with Assigner function and MUST NOT contain an Assignee.")
  | .ruleSlot => ("IM 2.1/2.6", .must, "permission, prohibition, obligation property values of type Rule (Permission, Prohibition, Duty respectively)")
  | .ruleAction => ("IM 2.6", .must, "A Rule MUST have one action property value of type Action.")
  | .ruleRelationOnce => ("IM 2.6", .must, "A Rule MAY have none or one relation sub-property values of type Asset.")
  | .ruleFunctionOnce => ("IM 2.6.1", .must, "A Permission MAY have none or one assigner and/or assignee property values (of type Party)")
  | .ruleTarget => ("IM 2.6.1/2.6.2", .must, "A Permission MUST have one target property value of type Asset.")
  | .dutyLinkSource => ("IM 2.6.1", .must, "A Permission MAY have none, one, or more duty property values of type Duty.")
  | .remedyLinkSource => ("IM 2.6.2", .must, "A Prohibition MAY have none, one, or more remedy property values of type Duty.")
  | .consequenceLinkSource => ("IM 2.6.3", .must, "A Duty MAY have none, one or many consequence property values of type Duty")
  | .linkTargetKind => ("IM 2.6.1-2.6.3", .must, "duty / remedy / consequence property values of type Duty")
  | .consequenceOnConsequence => ("IM 2.6.3", .must, "the consequence property MUST NOT be used on a Duty that is already a consequence for a Permission duty or Policy obligation.")
  | .consequenceNotReferenced => ("IM 2.6.3", .must, "only Duties referenced by duty or obligation properties may use consequence properties")
  | .remedyHasConsequence => ("IM 2.6.7", .must, "A remedy MUST NOT refer to a Duty that includes a consequence Duty.")
  | .entityUid => ("IM 2.2/2.3", .should, "An Asset (Party) SHOULD have one uid property value (of type IRI [rfc3987])")
  | .refinementUid => ("IM 2.5.5/2.5.6", .must, "when using the refinement property, the uid property MUST NOT be used to identify the AssetCollection (PartyCollection)")
  | .refinementSource => ("IM 2.5.5/2.5.6", .must, "Instead, the source property MUST be used to reference the AssetCollection (PartyCollection).")
  | .refinementNotCollection => ("VOC 3.14.3", .must, "refinement Domain: Action, AssetCollection, PartyCollection")
  | .sourceNotCollection => ("VOC 3.8.2", .must, "source Domain: AssetCollection, PartyCollection")
  | .partOfNotCollection => ("IM 2.2/2.3", .must, "partOf property values (of type AssetCollection) (PartyCollection)")
  | .constraintLeftOperand => ("IM 2.5.1", .must, "A Constraint MUST have one leftOperand property value of type LeftOperand.")
  | .constraintOperator => ("IM 2.5.1", .must, "A Constraint MUST have one operator property value of type Operator.")
  | .constraintRightMissing => ("IM 2.5.1", .must, "A Constraint MUST have either: one rightOperand ... one rightOperandReference")
  | .constraintRightBoth => ("IM 2.5.1", .must, "Only one of rightOperand or rightOperandReference MUST appear in the Constraint.")
  | .listNeedsSetOperator => ("IM 2.5.1", .must, "for set-based operators; list of literals, or list of IRIs, or list of RightOperands")
  | .rightOperandType => ("VOC 4.5", .must, "Right operand value MUST be an xsd:date or xsd:dateTime / xsd:duration / xsd:decimal / IRI")
  | .operatorAdvice => ("VOC 4.5", .should, "Only the eq, gt, gteq operators SHOULD be used.")
  | .constraintUnresolved => ("IM 2.5.2", .must, "compare two or more operands which are existing Constraints")
  | .logicalOperandMissing => ("IM 2.5.2", .must, "A Logical Constraint MUST have one operand sub-property")
  | .logicalUnique => ("IM 2.5.2", .must, "All of the operand values MUST be unique Constraint instances.")
  | .logicalMember => ("IM 2.5.2 / VOC 3.17", .must, "the list of operand values MUST be Constraint instances")
  | .logicalCyclic => ("IM 2.5.2", .must, "compare ... operands which are existing Constraints (a constraint cannot be its own operand)")
  | .logicalFewOperands => ("IM 2.5.2", .should, "expressions which compare two or more operands")

/-- Section of the requirement. -/
def Req.section (r : Req) : String := r.info.1
/-- Strength of the requirement. -/
def Req.strength (r : Req) : Strength := r.info.2.1

/-- IM 1.2 and VOC 2 Conformance: "As well as sections marked as non-normative, all authoring
guidelines, diagrams, examples, and notes in this specification are non-normative. Everything
else in this specification is normative."  The requirements taken from the Notes of VOC 3.2.1
to 3.2.3 (Agreement, Offer, Set), from VOC 4.1 (Policy subclasses of the Common Vocabulary,
"This section is non-normative") and from VOC 4.5 (left operands of the Common Vocabulary) are
not normative; all others come from normative IM text or normative VOC term tables. -/
def Req.normative : Req → Bool
  | .typeNeedsPermOrProh | .typeNeedsTarget | .assertionNeedsParty | .privacyNeedsAssigner
  | .privacyNeedsAssignee | .privacyNeedsDuty | .requestNeedsAssignee | .ticketNoAssignee
  | .rightOperandType | .operatorAdvice => false
  | _ => true

/-- A violated requirement with a context locating it. -/
structure Violation where
  req : Req
  ctx : String
  deriving DecidableEq, Repr

/-! ## Parameters the document delegates -/

/-- IM 2.1 IRI syntax [rfc3987], datatype lexical spaces [xmlschema11-2] (VOC 4.5), and the
set of recognised ODRL Profiles (IM 3.2) are delegated parameters, not implemented here.
`isIri` default is a crude stand-in (non-empty, contains a colon, no space) so that the compact
IRIs of the examples count as IRIs. -/
structure Config where
  isIri : String → Bool := fun s => !s.toList.isEmpty && s.toList.any (· == ':') && !s.toList.any (· == ' ')
  /-- lexical form accepted by an XSD datatype (VOC 4.5 "xsd:date or xsd:dateTime ..."). -/
  lexicalOk : IRI → String → Bool := fun _ _ => true
  /-- VOC 4.5.17 "Right operand value MUST be an xsd:decimal from 0 to 100". -/
  percentOk : String → Bool := fun _ => true
  /-- IM 3.2: the vocabularies declared by the profiles the processor recognises. -/
  profiles : IRI → Option Vocabulary := fun _ => none

/-- IM 3.4 "http://www.w3.org/ns/odrl/2/core" identifies the ODRL Core Profile. -/
def coreProfileIri : IRI := "http://www.w3.org/ns/odrl/2/core"

/-- Vocabulary in force for a policy: core plus the vocabularies of its (recognised)
profiles. -/
def Config.vocabFor (cfg : Config) (p : Policy) : Vocabulary :=
  p.profile.foldl (fun acc i => match cfg.profiles i with
    | some v => acc.union v
    | none => acc) coreVocabulary

/-! ## Terms used by a policy -/

/-- A vocabulary term used in a policy, with the class it must be an instance of. -/
inductive Term where
  | action (i : IRI) | leftOperand (i : IRI) | operator (i : IRI) | logicalOperand (i : IRI)
  | relation (i : IRI) | function (i : IRI) | failure (i : IRI) | policyType (i : IRI)
  | conflictTerm (i : IRI)
  deriving DecidableEq, Repr

/-- The IRI inside a term. -/
def Term.iri : Term → IRI
  | .action i | .leftOperand i | .operator i | .logicalOperand i | .relation i
  | .function i | .failure i | .policyType i | .conflictTerm i => i

/-- A term is defined by the vocabulary. -/
def Term.known (v : Vocabulary) : Term → Bool
  | .action i => v.actions.any (fun a => a.1 == i)
  | .leftOperand i => v.leftOperands.contains i
  | .operator i => v.operators.contains i
  | .logicalOperand i => v.logicalOperands.contains i
  | .relation i => v.relations.contains i
  | .function i => v.functions.contains i
  | .failure i => v.failures.contains i
  | .policyType i => v.policyTypes.contains i
  | .conflictTerm i => v.conflictTerms.contains i

/-- Terms in a constraint. -/
def Constraint.terms : Constraint → List Term
  | .atom a => a.leftOperand.toList.map Term.leftOperand ++ a.operator.toList.map Term.operator
  | .logical l => l.operand.toList.map Term.logicalOperand

/-- Terms in a constraint reference (inline only). -/
def CRef.terms : CRef → List Term
  | .inline c => c.terms
  | .ref _ => []

/-- Terms in an action expression. -/
def ActionExpr.terms (a : ActionExpr) : List Term :=
  Term.action a.name :: a.refinement.flatMap CRef.terms

/-- Terms in an entity's refinements. -/
def Entity.terms (e : Entity) : List Term := e.refinement.flatMap CRef.terms

/-- Terms in the non-recursive part of a rule. -/
def RuleCore.terms (c : RuleCore) : List Term :=
  c.actions.flatMap ActionExpr.terms
  ++ c.relations.flatMap (fun p => Term.relation p.1 :: p.2.terms)
  ++ c.functions.flatMap (fun p => Term.function p.1 :: p.2.terms)
  ++ c.constraints.flatMap CRef.terms

/-- Terms in a rule and its linked rules (`odrl:duty` is a core class property, not a
vocabulary instance; other link names are sub-properties of `odrl:failure`). -/
def Rule.terms (r : Rule) : List Term :=
  r.descendants.flatMap (fun d => d.core.terms
    ++ (d.links.filter (fun l => l.1 != "odrl:duty")).map (fun l => Term.failure l.1))

/-- Terms in a policy. -/
def Policy.terms (p : Policy) : List Term :=
  (match p.ptype.canonical with | .set => [] | t => [Term.policyType t.iri])
  ++ p.conflict.map Term.conflictTerm
  ++ p.rules.flatMap Rule.terms
  ++ p.actions.flatMap ActionExpr.terms
  ++ p.relations.flatMap (fun q => Term.relation q.1 :: q.2.terms)
  ++ p.functions.flatMap (fun q => Term.function q.1 :: q.2.terms)
  ++ p.constraintStore.flatMap Constraint.terms

/-! ## Constraint checks -/

/-- Resolve a constraint reference against the policy's constraint store. -/
def resolveRef (store : List Constraint) : CRef → Option Constraint
  | .inline c => some c
  | .ref u => store.find? (fun c => c.uid == some u)

/-- The uids a logical constraint refers to, if the constraint has that uid. -/
def logicalChildren (store : List Constraint) (u : IRI) : List IRI :=
  match store.find? (fun c => c.uid == some u) with
  | some (.logical l) => l.values
  | _ => []

/-- Uids reachable from `acc` through logical constraints (fuel-bounded; modelling note:
`store.length + 1` rounds reach everything). -/
def logicalReach (store : List Constraint) : Nat → List IRI → List IRI
  | 0, acc => acc
  | fuel + 1, acc =>
    logicalReach store fuel ((acc ++ acc.flatMap (logicalChildren store)).eraseDups)

/-- The logical constraint with uid `u` is among its own (indirect) operands. -/
def logicalCyclic (store : List Constraint) (u : IRI) : Bool :=
  (logicalReach store (store.length + 1) (logicalChildren store u)).contains u

/-- VOC 4.5: left operands whose right operand must be a literal of the given datatypes. -/
def rightOperandTypes : List (IRI × List IRI) :=
  [("odrl:dateTime", ["xsd:date", "xsd:dateTime"]),
   ("odrl:delayPeriod", ["xsd:duration"]), ("odrl:elapsedTime", ["xsd:duration"]),
   ("odrl:meteredTime", ["xsd:duration"]), ("odrl:timeInterval", ["xsd:duration"]),
   ("odrl:payAmount", ["xsd:decimal"]), ("odrl:percentage", ["xsd:decimal"])]

/-- VOC 4.5.26: "An IRI MUST be used to represent this value." -/
def iriOnlyLeftOperands : List IRI := ["odrl:spatial"]

/-- VOC 4.5.7, 4.5.9, 4.5.15, 4.5.29: operators that SHOULD be used with a left operand. -/
def operatorAdviceTable : List (IRI × List IRI) :=
  [("odrl:delayPeriod", ["odrl:eq", "odrl:gt", "odrl:gteq"]),
   ("odrl:elapsedTime", ["odrl:eq", "odrl:lt", "odrl:lteq"]),
   ("odrl:meteredTime", ["odrl:eq", "odrl:lt", "odrl:lteq"]),
   ("odrl:timeInterval", ["odrl:eq"])]

/-- Check of a Constraint (IM 2.5.1 / 2.5.2 and VOC notes). -/
def Constraint.violations (cfg : Config) (voc : Vocabulary) (store : List Constraint)
    (ctx : String) : Constraint → List Violation
  | .atom a =>
    let setOp := match a.operator with
      | some o => voc.setBased.contains o
      | none => true
    let roVals := match a.rightOperand with | some r => r.values | none => []
    let typed : List Violation :=
      match a.leftOperand, a.rightOperand with
      | some l, some _ =>
        (match rightOperandTypes.lookup l with
          | none => []
          | some dts => roVals.filterMap (fun v => match v with
              | .iri _ => some ⟨.rightOperandType, ctx⟩
              | .lit lex dt =>
                  match dt.orElse (fun _ => a.dataType) with
                  | some d => if dts.contains d && cfg.lexicalOk d lex
                                && (l != "odrl:percentage" || cfg.percentOk lex) then none
                              else some ⟨.rightOperandType, ctx⟩
                  | none => some ⟨.rightOperandType, ctx⟩))
        ++ (if iriOnlyLeftOperands.contains l then
              roVals.filterMap (fun v => match v with
                | .lit _ _ => some ⟨.rightOperandType, ctx⟩
                | .iri _ => none) else [])
      | _, _ => []
    (match a.leftOperand with | none => [⟨.constraintLeftOperand, ctx⟩] | some _ => [])
    ++ (match a.operator with | none => [⟨.constraintOperator, ctx⟩] | some _ => [])
    ++ (match a.rightOperand, a.rightOperandReference with
        | none, none => [⟨.constraintRightMissing, ctx⟩]
        | some _, some _ => [⟨.constraintRightBoth, ctx⟩]
        | _, _ => [])
    ++ (if !setOp && ((a.rightOperand.map RightVal.isList).getD false
          || (match a.rightOperandReference with | some (.many _) => true | _ => false))
        then [⟨.listNeedsSetOperator, ctx⟩] else [])
    ++ typed
    ++ (match a.leftOperand, a.operator with
        | some l, some o =>
          match operatorAdviceTable.lookup l with
          | some ok => if ok.contains o then [] else [⟨.operatorAdvice, ctx⟩]
          | none => []
        | _, _ => [])
    ++ (a.unit.filter (fun u => !cfg.isIri u)).toList.map (fun _ => ⟨.iriValue, ctx ++ "/unit"⟩)
    ++ (a.uid.filter (fun u => !cfg.isIri u)).toList.map (fun _ => ⟨.iriValue, ctx ++ "/uid"⟩)
  | .logical l =>
    (match l.operand with | none => [⟨.logicalOperandMissing, ctx⟩] | some _ => [])
    ++ (if l.values.eraseDups.length != l.values.length then [⟨.logicalUnique, ctx⟩] else [])
    ++ (l.values.filter (fun u => (store.find? (fun c => c.uid == some u)).isNone)).map
        (fun u => ⟨.logicalMember, ctx ++ "/" ++ u⟩)
    ++ (match l.uid with
        | some u => if logicalCyclic store u then [⟨.logicalCyclic, ctx⟩] else []
        | none => [])
    ++ (if l.values.length < 2 then [⟨.logicalFewOperands, ctx⟩] else [])

/-- Check of a constraint reference. -/
def CRef.violations (cfg : Config) (voc : Vocabulary) (store : List Constraint) (ctx : String)
    (c : CRef) : List Violation :=
  match resolveRef store c with
  | none => [⟨.constraintUnresolved, ctx⟩]
  | some k => k.violations cfg voc store ctx

/-- Check of a list of constraint references. -/
def crefsViolations (cfg : Config) (voc : Vocabulary) (store : List Constraint) (ctx : String)
    (cs : List CRef) : List Violation :=
  (cs.zipIdx.flatMap (fun p => p.1.violations cfg voc store (ctx ++ "[" ++ toString p.2 ++ "]")))

/-! ## Entity checks -/

/-- Declared entities with their uid and whether they are collections. -/
def entityDecls (es : List Entity) : List (IRI × Bool) :=
  es.filterMap (fun e => e.uid.map (fun u => (u, e.collection)))

/-- Checks for an Asset or Party (IM 2.2, 2.3, 2.5.5, 2.5.6). -/
def Entity.violations (cfg : Config) (voc : Vocabulary) (store : List Constraint)
    (decls : List (IRI × Bool)) (ctx : String) (e : Entity) : List Violation :=
  (if e.uid.isNone && e.source.isNone then [⟨.entityUid, ctx⟩] else [])
  ++ (e.uid.filter (fun u => !cfg.isIri u)).toList.map (fun _ => ⟨.iriValue, ctx ++ "/uid"⟩)
  ++ (e.source.filter (fun u => !cfg.isIri u)).toList.map (fun _ => ⟨.iriValue, ctx ++ "/source"⟩)
  ++ (if !e.refinement.isEmpty && !e.collection then [⟨.refinementNotCollection, ctx⟩] else [])
  ++ (if !e.refinement.isEmpty && e.uid.isSome then [⟨.refinementUid, ctx⟩] else [])
  ++ (if !e.refinement.isEmpty && e.source.isNone then [⟨.refinementSource, ctx⟩] else [])
  ++ (if e.source.isSome && !e.collection then [⟨.sourceNotCollection, ctx⟩] else [])
  ++ (e.partOf.filter (fun u => decls.lookup u == some false)).map
      (fun u => ⟨.partOfNotCollection, ctx ++ "/" ++ u⟩)
  ++ crefsViolations cfg voc store (ctx ++ "/refinement") e.refinement

/-! ## Rule checks -/

/-- A property list has two values for the same property name. -/
def hasDupName {α : Type} (ps : List (IRI × α)) : Bool :=
  ps.any (fun p => (ps.filter (fun q => q.1 == p.1)).length > 1)

/-- The rule kind a link property requires of its source rule (IM 2.6.1, 2.6.2, 2.6.3). -/
def linkSource : IRI → Option RuleKind
  | "odrl:duty" => some .permission
  | "odrl:remedy" => some .prohibition
  | "odrl:consequence" => some .duty
  | _ => none

/-- Requirement violated when a link is used on the wrong kind of rule. -/
def linkSourceReq : IRI → Req
  | "odrl:duty" => .dutyLinkSource
  | "odrl:remedy" => .remedyLinkSource
  | _ => .consequenceLinkSource

mutual
/-- Checks of a rule reached through `via` (`none` for a top-level rule).  Cardinalities are
those of the atomic policy (IM 2.6 and subsections). -/
def Rule.violations (cfg : Config) (voc : Vocabulary) (store : List Constraint)
    (aDecls pDecls : List (IRI × Bool)) (ctx : String) (via : Option IRI) : Rule → List Violation
  | .node c l =>
    (if c.actions.length != 1 then [⟨.ruleAction, ctx⟩] else [])
    ++ (if hasDupName c.relations then [⟨.ruleRelationOnce, ctx⟩] else [])
    ++ (if hasDupName c.functions then [⟨.ruleFunctionOnce, ctx⟩] else [])
    ++ (if (c.kind == .permission || c.kind == .prohibition)
          && !(c.relations.any (fun p => p.1 == "odrl:target"))
        then [⟨.ruleTarget, ctx⟩] else [])
    ++ (c.uid.filter (fun u => !cfg.isIri u)).toList.map (fun _ => ⟨.iriValue, ctx ++ "/uid"⟩)
    ++ crefsViolations cfg voc store (ctx ++ "/constraint") c.constraints
    ++ c.actions.flatMap (fun a => crefsViolations cfg voc store (ctx ++ "/action/refinement") a.refinement)
    ++ c.relations.flatMap (fun p => p.2.violations cfg voc store aDecls (ctx ++ "/" ++ p.1))
    ++ c.functions.flatMap (fun p => p.2.violations cfg voc store pDecls (ctx ++ "/" ++ p.1))
    ++ ((if l.any (fun q => q.1 == "odrl:consequence") then
          (match via with
            | some "odrl:consequence" => [⟨.consequenceOnConsequence, ctx⟩]
            | some "odrl:remedy" => [⟨.remedyHasConsequence, ctx⟩]
            | some "odrl:duty" => []
            | some _ => [⟨.consequenceNotReferenced, ctx⟩]
            | none => [])
        else []))
    ++ Rule.linkViolations cfg voc store aDecls pDecls ctx c.kind l
/-- Checks of the rules linked to a rule of kind `k`. -/
def Rule.linkViolations (cfg : Config) (voc : Vocabulary) (store : List Constraint)
    (aDecls pDecls : List (IRI × Bool)) (ctx : String) (k : RuleKind) :
    List (IRI × Rule) → List Violation
  | [] => []
  | (n, r) :: xs =>
    (match linkSource n with
      | some k' => if k' == k then [] else [⟨linkSourceReq n, ctx ++ "/" ++ n⟩]
      | none => [])
    ++ (if r.core.kind != .duty && linkSource n != none then [⟨.linkTargetKind, ctx ++ "/" ++ n⟩] else [])
    ++ Rule.violations cfg voc store aDecls pDecls (ctx ++ "/" ++ n) (some n) r
    ++ Rule.linkViolations cfg voc store aDecls pDecls ctx k xs
end

/-- Top-level rules with their slot context and the kind the slot demands. -/
def Policy.slots (p : Policy) : List (String × RuleKind × Rule) :=
  (p.permission.zipIdx.map (fun x => ("permission[" ++ toString x.2 ++ "]", RuleKind.permission, x.1)))
  ++ (p.prohibition.zipIdx.map (fun x => ("prohibition[" ++ toString x.2 ++ "]", RuleKind.prohibition, x.1)))
  ++ (p.obligation.zipIdx.map (fun x => ("obligation[" ++ toString x.2 ++ "]", RuleKind.duty, x.1)))

/-- All assets declared in a policy's rules, and all parties. -/
def Policy.entities (p : Policy) (assets : Bool) : List Entity :=
  (p.rules.flatMap Rule.descendants).flatMap (fun d =>
    (if assets then d.core.relations else d.core.functions).map (·.2))

/-! ## Policy checks -/

/-- Requirements on the policy as authored (not the expanded one). -/
def Policy.rawViolations (cfg : Config) (env : List Policy) (p : Policy) : List Violation :=
  (if p.uid.isNone then [⟨.policyUid, "policy"⟩] else [])
  ++ (p.uid.filter (fun u => !cfg.isIri u)).toList.map (fun _ => ⟨.iriValue, "policy/uid"⟩)
  ++ (if p.rules.isEmpty then [⟨.policyHasRule, "policy"⟩] else [])
  ++ ((p.profile ++ p.inheritFrom).filter (fun u => !cfg.isIri u)).map (fun u => ⟨.iriValue, "policy/" ++ u⟩)
  ++ (if p.conflict.length > 1 then [⟨.conflictAtMostOne, "policy"⟩] else [])
  ++ (p.profile.filter (fun u => u != coreProfileIri && (cfg.profiles u).isNone)).map
      (fun u => ⟨.profileUnrecognised, "policy/" ++ u⟩)
  ++ (p.inheritFrom.filter (fun u => (Policy.lookup env u).isNone)).map
      (fun u => ⟨.parentUnavailable, "policy/" ++ u⟩)
  ++ (if p.circular env then [⟨.inheritanceCircular, "policy"⟩] else [])

/-- Requirements of the Policy subclasses on the expanded policy `q` (IM 2.1.2, 2.1.3;
VOC 3.2.1 to 3.2.3, 4.1.1 to 4.1.4). -/
def Policy.typeViolations (q : Policy) : List Violation :=
  let hasRole (r : Rule) (f : IRI) : Bool := r.core.functions.any (fun x => x.1 == f)
  let perProh := q.permission ++ q.prohibition
  let target := q.rules.any (fun r => r.core.relations.any (fun x => x.1 == "odrl:target"))
  let ex := q.slots
  let each (f : IRI) (req : Req) : List Violation :=
    ex.filterMap (fun s => if hasRole s.2.2 f then none else some ⟨req, s.1⟩)
  let anyRole (f : IRI) : Bool := q.rules.any (fun r => hasRole r f)
  match q.ptype.canonical with
  | .offer => each "odrl:assigner" .offerAssigner
      ++ (if perProh.isEmpty then [⟨.typeNeedsPermOrProh, "policy"⟩] else [])
  | .agreement => each "odrl:assigner" .agreementAssigner ++ each "odrl:assignee" .agreementAssignee
      ++ (if perProh.isEmpty then [⟨.typeNeedsPermOrProh, "policy"⟩] else [])
  | .assertion => (if perProh.isEmpty then [⟨.typeNeedsPermOrProh, "policy"⟩] else [])
      ++ (if target then [] else [⟨.typeNeedsTarget, "policy"⟩])
      ++ (if q.rules.any (fun r => !r.core.functions.isEmpty) then [] else [⟨.assertionNeedsParty, "policy"⟩])
  | .privacy => (if perProh.isEmpty then [⟨.typeNeedsPermOrProh, "policy"⟩] else [])
      ++ (if target then [] else [⟨.typeNeedsTarget, "policy"⟩])
      ++ (if anyRole "odrl:assigner" then [] else [⟨.privacyNeedsAssigner, "policy"⟩])
      ++ (if anyRole "odrl:assignee" then [] else [⟨.privacyNeedsAssignee, "policy"⟩])
      ++ (if perProh.any (fun r => !(r.linked "odrl:duty").isEmpty) then [] else [⟨.privacyNeedsDuty, "policy"⟩])
  | .request => (if perProh.isEmpty then [⟨.typeNeedsPermOrProh, "policy"⟩] else [])
      ++ (if target then [] else [⟨.typeNeedsTarget, "policy"⟩])
      ++ (if anyRole "odrl:assignee" then [] else [⟨.requestNeedsAssignee, "policy"⟩])
  | .ticket => (if perProh.isEmpty then [⟨.typeNeedsPermOrProh, "policy"⟩] else [])
      ++ (if target then [] else [⟨.typeNeedsTarget, "policy"⟩])
      ++ (ex.filterMap (fun s => if hasRole s.2.2 "odrl:assignee" then some ⟨.ticketNoAssignee, s.1⟩ else none))
  | .other _ => []
  | _ => (if target then [] else [⟨.typeNeedsTarget, "policy"⟩])

/-- All violated requirements of a policy `p` with respect to the policy store `env`. -/
def Policy.violations (cfg : Config) (env : List Policy) (p : Policy) : List Violation :=
  let q := p.expand env
  let voc := cfg.vocabFor q
  let aDecls := entityDecls (q.entities true)
  let pDecls := entityDecls (q.entities false)
  p.rawViolations cfg env
  ++ (q.terms.filter (fun t => !t.known voc)).map (fun t => ⟨.termNotInVocabulary, t.iri⟩)
  ++ (q.conflict.filter (fun c => !voc.conflictTerms.contains c)).map (fun c => ⟨.conflictTermKnown, c⟩)
  ++ q.typeViolations
  ++ q.slots.flatMap (fun s =>
      (if s.2.1 != s.2.2.core.kind then [⟨.ruleSlot, s.1⟩] else [])
      ++ s.2.2.violations cfg voc q.constraintStore aDecls pDecls s.1 none)
  ++ crefsViolations cfg voc q.constraintStore "store" (q.constraintStore.map CRef.inline)

/-- A policy is valid iff it violates no MUST requirement. -/
def Policy.validB (cfg : Config) (env : List Policy) (p : Policy) : Bool :=
  (p.violations cfg env).all (fun v => v.req.strength != .must)

/-- Validity as a proposition (decidable by `validB`). -/
def Policy.Valid (cfg : Config) (env : List Policy) (p : Policy) : Prop :=
  p.validB cfg env = true

instance (cfg : Config) (env : List Policy) (p : Policy) : Decidable (p.Valid cfg env) :=
  inferInstanceAs (Decidable (p.validB cfg env = true))

/-- The list of violated MUST requirements (as `Req`). -/
def Policy.mustViolations (cfg : Config) (env : List Policy) (p : Policy) : List Req :=
  ((p.violations cfg env).map (·.req)).filter (fun r => r.strength == .must)

/-- Conformance to the normative text only (IM 1.2, VOC 2): no normative MUST requirement is
violated; requirements from notes and non-normative sections are ignored. -/
def Policy.normativeValidB (cfg : Config) (env : List Policy) (p : Policy) : Bool :=
  (p.violations cfg env).all (fun v => v.req.strength != .must || !v.req.normative)

/-- IM 2.7 / 2.7.1 "atomic": no shared properties and every rule (and linked rule) has exactly
one action and at most one value per relation and function sub-property. -/
def Policy.isAtomic (p : Policy) : Bool :=
  p.actions.isEmpty && p.relations.isEmpty && p.functions.isEmpty
  && (p.rules.flatMap Rule.descendants).all (fun r =>
      r.core.actions.length == 1 && !hasDupName r.core.relations && !hasDupName r.core.functions)

end Owl2Verify.SemWeb.Full.Odrl
