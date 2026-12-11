/-!
# ODRL Information Model 2.2 and Vocabulary 2.2: abstract syntax and vocabulary data

Translation of W3C Recommendations (15 February 2018)
* ODRL Information Model 2.2 <https://www.w3.org/TR/odrl-model/> ("IM" below), and
* ODRL Vocabulary and Expression 2.2 <https://www.w3.org/TR/odrl-vocab/> ("VOC" below).

This file holds the abstract syntax of IM section 2 (Policy, Asset, Party, Action, Constraint,
LogicalConstraint, Rule and its subclasses) and the vocabulary data of VOC sections 3 and 4
(core and common vocabulary).  Cardinalities are deliberately NOT enforced by the types
(properties that may repeat in compact policies are lists; "MUST have one" properties are
`Option`), so that every cardinality requirement of the IM is a decidable check in
`Validity.lean` instead of an invariant of the type.  Single-valued properties are `Option`, so
an upper bound of one is enforced by the type (noted in the coverage file as "simplified").

The module is self-contained: it imports nothing from the repository.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- IM 2.1 "uid property value (of type IRI [rfc3987])": identifiers are strings; compact IRIs
such as `odrl:play` are used exactly as in the specification's examples.  IRI syntax (RFC 3987)
is delegated to the parameter `Config.isIri` of `Validity.lean`. -/
abbrev IRI := String

/-! ## Values of constraints -/

/-- IM 2.5.1 "rightOperand ... literal, or IRI [rfc3987], or RightOperand": a literal with an
optional datatype, or an IRI (a RightOperand instance is an IRI). -/
inductive Value where
  | lit (lex : String) (dt : Option IRI := none)
  | iri (i : IRI)
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.5.1 "one rightOperand property value of type: ... or for set-based operators; list of
literals, or list of IRIs, or list of RightOperands". -/
inductive RightVal where
  | one (v : Value)
  | many (vs : List Value)
  deriving DecidableEq, Repr, Inhabited

/-- The values of a right operand. -/
def RightVal.values : RightVal → List Value
  | .one v => [v]
  | .many vs => vs

/-- The right operand is a list. -/
def RightVal.isList : RightVal → Bool
  | .one _ => false
  | .many _ => true

/-- IM 2.5.1 "one rightOperandReference property value of type: IRI; or for set-based
operators; list of IRIs". -/
inductive RefVal where
  | one (i : IRI)
  | many (is : List IRI)
  deriving DecidableEq, Repr, Inhabited

/-! ## Constraints (IM 2.5) -/

/-- IM 2.5.1 "Constraint Class": "A Constraint MAY have none or one uid ... MUST have one
leftOperand ... MUST have one operator ... MUST have either one rightOperand ... or one
rightOperandReference ... MAY have none or one dataType ... unit ... status". -/
structure AtomConstraint where
  uid : Option IRI := none
  leftOperand : Option IRI := none
  operator : Option IRI := none
  rightOperand : Option RightVal := none
  rightOperandReference : Option RefVal := none
  dataType : Option IRI := none
  unit : Option IRI := none
  status : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.5.2 "Logical Constraint Class": "MAY have none or one uid ... MUST have one operand
sub-property indicating the logical relationship of the compared existing constraints; its
value is a list of the existing Constraint instances".  `operand` is the sub-property used
(`odrl:or`, `odrl:xone`, `odrl:and`, `odrl:andSequence`, or a profile term); `values` are the
identifiers (uids) of the referenced Constraint instances, in list order. -/
structure LogicalConstraint where
  uid : Option IRI := none
  operand : Option IRI := none
  values : List IRI := []
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.5 "Constraints can be represented as a Constraint class or Logical Constraint class". -/
inductive Constraint where
  | atom (c : AtomConstraint)
  | logical (l : LogicalConstraint)
  deriving DecidableEq, Repr, Inhabited

/-- A constraint used by a `constraint` or `refinement` property: written inline, or referred
to by its uid (IM Example 15: `{ "@id": "http://example.com/p:88/C1" }`). -/
inductive CRef where
  | inline (c : Constraint)
  | ref (uid : IRI)
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.5.1 / 2.5.2: the identifier of a constraint, if it has one. -/
def Constraint.uid : Constraint → Option IRI
  | .atom a => a.uid
  | .logical l => l.uid

/-! ## Assets and Parties (IM 2.2, 2.3) -/

/-- IM 2.2 Asset class and IM 2.3 Party class share their shape: "An Asset SHOULD have one uid
... MAY have none, one, or many partOf property values (of type AssetCollection)"; the
subclasses AssetCollection / PartyCollection: "MAY have one source property value ... MAY have
none, one, or many refinement property values of type Constraint".  `collection` records that
the entity is (also) typed `AssetCollection` / `PartyCollection`.  Whether an `Entity` is an
Asset or a Party is given by the property it is attached to (`relations` / `functions`). -/
structure Entity where
  uid : Option IRI := none
  collection : Bool := false
  partOf : List IRI := []
  source : Option IRI := none
  refinement : List CRef := []
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.2 "Asset". -/
abbrev Asset := Entity
/-- IM 2.3 "Party". -/
abbrev Party := Entity

/-- An entity written only by its identifier, as in `"assigner": "http://example.com/org:43"`. -/
def Entity.ofUid (u : IRI) : Entity := { uid := some u }

/-! ## Actions (IM 2.4) -/

/-- IM 2.4 "Action": an action named by an IRI with "none, one or more refinement property
values (of type Constraint)".  The `includedIn` / `implies` properties belong to the action
*vocabulary* (`Vocabulary.actions`), not to a use of the action in a rule.  This is the
JSON-LD form `{ "rdf:value": { "@id": "odrl:print" }, "refinement": [...] }` (IM Example 14). -/
structure ActionExpr where
  name : IRI
  refinement : List CRef := []
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.4 an action written without refinement, e.g. `"action": "play"`. -/
def ActionExpr.of (n : IRI) : ActionExpr := { name := n }

/-! ## Rules (IM 2.6) -/

/-- IM 2.6 "The Rule class is the parent of the Permission, Prohibition, and Duty classes. A
Rule class MUST be disjoint with all other Rule subclasses": a rule has exactly one kind. -/
inductive RuleKind where
  | permission | prohibition | duty
  deriving DecidableEq, Repr, Inhabited

/-- The non-recursive part of a Rule (IM 2.6 "The Rule class has the following properties"):
action, relation sub-properties (`relations`, e.g. `odrl:target`), function sub-properties
(`functions`, e.g. `odrl:assigner`), constraint, uid.  In compact form (IM 2.7) action,
relation and function values may repeat, hence lists. -/
structure RuleCore where
  kind : RuleKind
  uid : Option IRI := none
  actions : List ActionExpr := []
  relations : List (IRI × Asset) := []
  functions : List (IRI × Party) := []
  constraints : List CRef := []
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.6 "A Rule MAY have none, one or many failure sub-property values of type Rule", plus
the sub-properties `duty` (IM 2.6.5, Permission to Duty), `consequence` (IM 2.6.3/2.6.6) and
`remedy` (IM 2.6.2/2.6.7), which link a rule to further rules.  `links` pairs the linking
property (`odrl:duty`, `odrl:consequence`, `odrl:remedy`, or a profile sub-property of
`odrl:failure`) with the linked rule. -/
inductive Rule where
  | node (core : RuleCore) (links : List (IRI × Rule))
  deriving Inhabited

/-- Core of a rule. -/
def Rule.core : Rule → RuleCore
  | .node c _ => c

/-- The links of a rule. -/
def Rule.links : Rule → List (IRI × Rule)
  | .node _ l => l

mutual
/-- Structural equality of rules (no `DecidableEq` can be derived for the nested inductive). -/
def Rule.beq : Rule → Rule → Bool
  | .node c l, .node c' l' => c == c' && Rule.beqL l l'
/-- Equality of link lists. -/
def Rule.beqL : List (IRI × Rule) → List (IRI × Rule) → Bool
  | [], [] => true
  | (n, r) :: xs, (n', r') :: ys => n == n' && Rule.beq r r' && Rule.beqL xs ys
  | _, _ => false
end

instance : BEq Rule := ⟨Rule.beq⟩

mutual
/-- The rule and all rules reachable through links (pre-order). -/
def Rule.descendants : Rule → List Rule
  | r@(.node _ l) => r :: Rule.descendantsL l
/-- Descendants of a link list. -/
def Rule.descendantsL : List (IRI × Rule) → List Rule
  | [] => []
  | (_, r) :: xs => Rule.descendants r ++ Rule.descendantsL xs
end

/-- Direct children reached through a link property of the given name. -/
def Rule.linked (r : Rule) (prop : IRI) : List Rule :=
  (r.links.filter (fun p => p.1 == prop)).map (·.2)

/-- Convenience constructor for a leaf rule. -/
def Rule.leaf (c : RuleCore) : Rule := .node c []

/-! ## Policies (IM 2.1, 2.8) -/

/-- IM 2.1 Policy subclasses.  "The Set Policy subclass is also the default subclass of Policy
(if none is specified)" and "the above example could have also used Policy type instead of Set
type (as they are equivalent)": `policy` is the untyped Policy.  `other` is a profile-defined
subclass (IM 2.1 "Additional Policy subclasses MAY be documented ... in ODRL Profiles"). -/
inductive PolicyType where
  | policy | set | offer | agreement
  | assertion | privacy | request | ticket
  | other (iri : IRI)
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.1.1: `Policy` and `Set` are equivalent. -/
def PolicyType.canonical : PolicyType → PolicyType
  | .policy => .set
  | t => t

/-- The class IRI of a Policy subclass. -/
def PolicyType.iri : PolicyType → IRI
  | .policy => "odrl:Policy" | .set => "odrl:Set" | .offer => "odrl:Offer"
  | .agreement => "odrl:Agreement" | .assertion => "odrl:Assertion"
  | .privacy => "odrl:Privacy" | .request => "odrl:Request" | .ticket => "odrl:Ticket"
  | .other i => i

/-- IM 2.8 Policy Metadata (Dublin Core terms): "none, one, or many dc:creator ... none or one
dc:issued ... none or one dc:replaces ... none or one dc:isReplacedBy". -/
structure Metadata where
  creator : List String := []
  description : List String := []
  issued : Option String := none
  modified : Option String := none
  coverage : List IRI := []
  replaces : Option IRI := none
  isReplacedBy : Option IRI := none
  deriving DecidableEq, Repr, Inhabited

/-- IM 2.1 "Policy class" with IM 2.7.1 shared (compact) properties.  Properties of the Policy
class: `uid`, `permission`/`prohibition`/`obligation`, `profile`, `inheritFrom`, `conflict`.
Shared properties of a compact policy (IM 2.7.1): `actions`, `relations`, `functions`.
`constraintStore` holds the Constraint instances declared at policy level and referred to by
uid from logical constraints or from rules (IM Example 15; VOC 5.3 "Constraint objects can be
expressed at the Policy level"); they are not constraints of all rules. -/
structure Policy where
  ptype : PolicyType := .policy
  uid : Option IRI := none
  profile : List IRI := []
  inheritFrom : List IRI := []
  conflict : List IRI := []
  permission : List Rule := []
  prohibition : List Rule := []
  obligation : List Rule := []
  actions : List ActionExpr := []
  relations : List (IRI × Asset) := []
  functions : List (IRI × Party) := []
  constraintStore : List Constraint := []
  metadata : Metadata := {}
  deriving BEq, Inhabited

/-- All top-level rules of a policy: permissions, prohibitions, obligations. -/
def Policy.rules (p : Policy) : List Rule := p.permission ++ p.prohibition ++ p.obligation

/-! ## Vocabulary data (VOC sections 3 and 4) -/

/-- The vocabulary in force for a policy: core vocabulary plus the terms of the profiles it
uses (IM 2.1 "Only use terms defined in the ODRL Core Vocabulary, or use an ODRL Profile that
declares the supported vocabulary"; IM 3.3 Profile Mechanism).  Each field lists the terms that
are *instances* of the class named in the comment. -/
structure Vocabulary where
  /-- instances of `odrl:Action` with their `includedIn` values (VOC 3.11.3) -/
  actions : List (IRI × List IRI) := []
  /-- `odrl:implies` assertions (VOC 3.11.4), as (action, implied action) -/
  implies : List (IRI × IRI) := []
  /-- instances of `odrl:LeftOperand` (VOC 3.14.9) -/
  leftOperands : List IRI := []
  /-- instances of `odrl:RightOperand` (VOC 3.14.6) -/
  rightOperands : List IRI := []
  /-- instances of `odrl:Operator` (VOC 3.14.4) -/
  operators : List IRI := []
  /-- the set-based operators (VOC 3.16.7 to 3.16.12) -/
  setBased : List IRI := []
  /-- sub-properties of `odrl:operand` (VOC 3.15.2) -/
  logicalOperands : List IRI := []
  /-- sub-properties of `odrl:relation` (VOC 3.3.2) -/
  relations : List IRI := []
  /-- sub-properties of `odrl:function` (VOC 3.3.3) -/
  functions : List IRI := []
  /-- instances of `odrl:ConflictTerm` (VOC 3.18.1) -/
  conflictTerms : List IRI := []
  /-- subclasses of `odrl:Policy` (VOC 3.1.1) -/
  policyTypes : List IRI := []
  /-- sub-properties of `odrl:failure` (VOC 3.3.4) -/
  failures : List IRI := []
  deriving Repr, Inhabited

/-- Union of two vocabularies. -/
def Vocabulary.union (a b : Vocabulary) : Vocabulary where
  actions := a.actions ++ b.actions
  implies := a.implies ++ b.implies
  leftOperands := a.leftOperands ++ b.leftOperands
  rightOperands := a.rightOperands ++ b.rightOperands
  operators := a.operators ++ b.operators
  setBased := a.setBased ++ b.setBased
  logicalOperands := a.logicalOperands ++ b.logicalOperands
  relations := a.relations ++ b.relations
  functions := a.functions ++ b.functions
  conflictTerms := a.conflictTerms ++ b.conflictTerms
  policyTypes := a.policyTypes ++ b.policyTypes
  failures := a.failures ++ b.failures

/-- VOC 3.12 and 3.14.4, 3.15, 3.18: the ODRL Core Vocabulary terms that populate the classes
of a Policy's vocabulary.  The two top-level actions are `use` (3.12.1) and `transfer`
(3.12.2); the twelve operators of 3.16; the four logical operands of 3.17; the three conflict
terms of 3.18; the relation `target` (3.5.1); the functions `assignee`, `assigner` (3.7); the
Policy subclasses Agreement, Offer, Set (3.2); the failure sub-properties `consequence`,
`remedy` (3.13).  Policy, Permission, Prohibition, Duty are the classes of the model itself. -/
def coreVocabulary : Vocabulary where
  actions := [("odrl:use", []), ("odrl:transfer", [])]
  operators := ["odrl:eq", "odrl:gt", "odrl:gteq", "odrl:lt", "odrl:lteq", "odrl:neq",
    "odrl:isA", "odrl:hasPart", "odrl:isPartOf", "odrl:isAllOf", "odrl:isAnyOf", "odrl:isNoneOf"]
  setBased := ["odrl:isA", "odrl:hasPart", "odrl:isPartOf", "odrl:isAllOf", "odrl:isAnyOf",
    "odrl:isNoneOf"]
  logicalOperands := ["odrl:or", "odrl:xone", "odrl:and", "odrl:andSequence"]
  relations := ["odrl:target"]
  functions := ["odrl:assignee", "odrl:assigner"]
  conflictTerms := ["odrl:perm", "odrl:prohibit", "odrl:invalid"]
  policyTypes := ["odrl:Set", "odrl:Offer", "odrl:Agreement"]
  failures := ["odrl:consequence", "odrl:remedy"]

/-- VOC 4.4: the 49 Common Vocabulary actions with their `includedIn` value ("Included In").
The Creative Commons terms are transcribed with the spelling used in VOC 4.4.8,
`cc:CommericalUse` (see the coverage file, Observations). -/
def commonActions : List (IRI × List IRI) :=
  [("odrl:acceptTracking", ["odrl:use"]), ("odrl:aggregate", ["odrl:use"]),
   ("odrl:annotate", ["odrl:use"]), ("odrl:anonymize", ["odrl:use"]),
   ("odrl:archive", ["odrl:use"]), ("odrl:attribute", ["odrl:use"]),
   ("cc:Attribution", ["odrl:use"]), ("cc:CommericalUse", ["odrl:use"]),
   ("odrl:compensate", ["odrl:use"]), ("odrl:concurrentUse", ["odrl:use"]),
   ("odrl:delete", ["odrl:use"]), ("odrl:derive", ["odrl:use"]),
   ("cc:DerivativeWorks", ["odrl:use"]), ("odrl:digitize", ["odrl:use"]),
   ("odrl:display", ["odrl:play"]), ("odrl:distribute", ["odrl:use"]),
   ("cc:Distribution", ["odrl:use"]), ("odrl:ensureExclusivity", ["odrl:use"]),
   ("odrl:execute", ["odrl:use"]), ("odrl:extract", ["odrl:reproduce"]),
   ("odrl:give", ["odrl:transfer"]), ("odrl:grantUse", ["odrl:use"]),
   ("odrl:include", ["odrl:use"]), ("odrl:index", ["odrl:use"]),
   ("odrl:inform", ["odrl:use"]), ("odrl:install", ["odrl:use"]),
   ("odrl:modify", ["odrl:use"]), ("odrl:move", ["odrl:use"]),
   ("odrl:nextPolicy", ["odrl:use"]), ("cc:Notice", ["odrl:use"]),
   ("odrl:obtainConsent", ["odrl:use"]), ("odrl:play", ["odrl:use"]),
   ("odrl:present", ["odrl:use"]), ("odrl:print", ["odrl:use"]),
   ("odrl:read", ["odrl:use"]), ("odrl:reproduce", ["odrl:use"]),
   ("cc:Reproduction", ["odrl:use"]), ("odrl:reviewPolicy", ["odrl:use"]),
   ("odrl:sell", ["odrl:transfer"]), ("cc:ShareAlike", ["odrl:use"]),
   ("cc:Sharing", ["odrl:use"]), ("cc:SourceCode", ["odrl:use"]),
   ("odrl:stream", ["odrl:use"]), ("odrl:synchronize", ["odrl:use"]),
   ("odrl:textToSpeech", ["odrl:use"]), ("odrl:transform", ["odrl:use"]),
   ("odrl:translate", ["odrl:use"]), ("odrl:uninstall", ["odrl:use"]),
   ("odrl:watermark", ["odrl:use"])]

/-- VOC 4.5: the 32 Common Vocabulary left operands (section titles 4.5.1 to 4.5.32, with their
identifiers). -/
def commonLeftOperands : List IRI :=
  ["odrl:absolutePosition", "odrl:absoluteSpatialPosition", "odrl:absoluteTemporalPosition",
   "odrl:absoluteSize", "odrl:count", "odrl:dateTime", "odrl:delayPeriod",
   "odrl:deliveryChannel", "odrl:elapsedTime", "odrl:event", "odrl:fileFormat",
   "odrl:industry", "odrl:language", "odrl:media", "odrl:meteredTime", "odrl:payAmount",
   "odrl:percentage", "odrl:product", "odrl:purpose", "odrl:recipient",
   "odrl:relativePosition", "odrl:relativeSpatialPosition", "odrl:relativeTemporalPosition",
   "odrl:relativeSize", "odrl:resolution", "odrl:spatial", "odrl:spatialCoordinates",
   "odrl:systemDevice", "odrl:timeInterval", "odrl:unitOfCount", "odrl:version",
   "odrl:virtualLocation"]

/-- VOC 4.2.1 and 4.3: the Common Vocabulary asset relation `output` and the twelve party
functions (4.3.1 to 4.3.12). -/
def commonFunctions : List IRI :=
  ["odrl:attributedParty", "odrl:attributingParty", "odrl:compensatedParty",
   "odrl:compensatingParty", "odrl:consentingParty", "odrl:consentedParty",
   "odrl:contractingParty", "odrl:contractedParty", "odrl:informedParty",
   "odrl:informingParty", "odrl:trackingParty", "odrl:trackedParty"]

/-- VOC 4.1: Common Vocabulary Policy subclasses Assertion, Privacy Policy, Request, Ticket;
4.2 `output`; 4.4 actions; 4.5 left operands; 4.6.1 right operand `policyUsage`. -/
def commonVocabulary : Vocabulary where
  actions := commonActions
  leftOperands := commonLeftOperands
  rightOperands := ["odrl:policyUsage"]
  relations := ["odrl:output"]
  functions := commonFunctions
  policyTypes := ["odrl:Assertion", "odrl:Privacy", "odrl:Request", "odrl:Ticket"]

/-- Core and common vocabulary together (what the examples assume through their `profile`). -/
def fullVocabulary : Vocabulary := coreVocabulary.union commonVocabulary

/-! ## Action hierarchy (IM 2.4: includedIn is transitive; implies) -/

/-- Parents of an action under `includedIn`. -/
def Vocabulary.parents (v : Vocabulary) (a : IRI) : List IRI :=
  (v.actions.filter (fun p => p.1 == a)).foldr (fun p acc => p.2 ++ acc) []

/-- IM 2.4 "The includedIn property is transitive": `a` is `includedIn`-below `b` (or equal)
within `fuel` steps.  Modelling note: fuel (number of actions) makes the search total; a
cyclic hierarchy is rejected by `Vocabulary.actionsWellFormed`. -/
def Vocabulary.includedInStar (v : Vocabulary) : Nat → IRI → IRI → Bool
  | 0, a, b => a == b
  | fuel + 1, a, b =>
      a == b || (v.parents a).any (fun p => Vocabulary.includedInStar v fuel p b)

/-- `a` is included in `b` reflexively and transitively. -/
def Vocabulary.inc (v : Vocabulary) (a b : IRI) : Bool :=
  v.includedInStar (v.actions.length + 1) a b

/-- IM 2.4 "implies": the action `a` implies `b` (one explicit step). -/
def Vocabulary.impliesDirect (v : Vocabulary) (a b : IRI) : Bool :=
  v.implies.any (fun p => p.1 == a && p.2 == b)

end Owl2Verify.SemWeb.Full.Odrl
