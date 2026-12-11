import Owl2Verify.SemWeb.Full.Odrl.Core
import Owl2Verify.SemWeb.Full.Odrl.Normalise
import Owl2Verify.SemWeb.Full.Odrl.Validity
import Owl2Verify.SemWeb.Full.Odrl.OntologyData
import Owl2Verify.SemWeb.Full.Odrl.Vocab

/-!
# ODRL Information Model 2.2, section 3: ODRL Profiles

IM 3.1 purpose, 3.2 conformance, 3.3 mechanism (the table of profile definitions) and 3.4 core
profile.  A profile is data (`ProfileDef`: the terms it adds, by the class of the term); the
mechanism table gives the shape of each addition, and `ProfileDef.wellFormed` states the
conditions on them that the table and the surrounding text make.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- IM 3.3 "ODRL Profile Mechanism": direct extensions to the ODRL Core Vocabulary classes,
properties and instances.  One field per row of the table. -/
structure ProfileDef where
  /-- the IRI identifying the profile (IM 3.2 `profile` property value) -/
  iri : IRI
  /-- "Additional Policy Subclasses: Create a subclass of the ODRL Policy class and define it as
  disjoint with all other Policy subclasses (except Set)." -/
  policySubclasses : List IRI := []
  /-- "Additional Asset Relationships: Create a sub-property of the abstract relation property." -/
  relations : List IRI := []
  /-- "Additional Party Functional roles: Create a sub-property of the abstract function property." -/
  functions : List IRI := []
  /-- "Additional Actions for Rules: Create an instance of an Action and define its includedIn
  parent Action. ... define the two actions with the implies property." -/
  actions : List (IRI × List IRI) := []
  implies : List (IRI × IRI) := []
  /-- "Additional Constraint left operands: Create an instance of the LeftOperand class." -/
  leftOperands : List IRI := []
  /-- "Additional Constraint right operands: Create an instance of the RightOperand class." -/
  rightOperands : List IRI := []
  /-- "Additional Constraint relational operators: Create an instance of the Operator class." -/
  operators : List IRI := []
  /-- "Additional Logical Constraint operands: Create a sub-property of the abstract operand
  property." -/
  logicalOperands : List IRI := []
  /-- "Additional Policy Conflict strategies: Create an instance of the ConflictTerm class." -/
  conflictTerms : List IRI := []
  /-- "Additional Rule class: Create a subclass of the Rule class and define it as disjoint
  with all other Rule subclasses." (recorded; the model has only the three rule kinds) -/
  ruleSubclasses : List IRI := []
  deriving Repr

/-- The vocabulary a profile declares. -/
def ProfileDef.vocabulary (p : ProfileDef) : Vocabulary where
  actions := p.actions
  implies := p.implies
  leftOperands := p.leftOperands
  rightOperands := p.rightOperands
  operators := p.operators
  logicalOperands := p.logicalOperands
  relations := p.relations
  functions := p.functions
  conflictTerms := p.conflictTerms
  policyTypes := p.policySubclasses

/-- All terms a profile adds. -/
def ProfileDef.terms (p : ProfileDef) : List IRI :=
  p.policySubclasses ++ p.relations ++ p.functions ++ p.actions.map (·.1) ++ p.leftOperands
  ++ p.rightOperands ++ p.operators ++ p.logicalOperands ++ p.conflictTerms ++ p.ruleSubclasses

/-- IM 3.3 conditions, over a base vocabulary `base` (core, or core plus common): every new
action has an `includedIn` parent that is an existing or new action and the extended hierarchy
is well formed (IM 2.4); every `implies` relates known actions; and, since profiles are
"addition only" (Changes), no new term is already a term of the base vocabulary and no term is
added twice. -/
def ProfileDef.wellFormed (base : Vocabulary) (p : ProfileDef) : Bool :=
  let v := base.union p.vocabulary
  v.actionsWellFormed
  && p.actions.all (fun a => !a.2.isEmpty)
  && p.implies.all (fun i => v.actions.any (·.1 == i.1) && v.actions.any (·.1 == i.2))
  && p.terms.eraseDups.length == p.terms.length
  && p.terms.all (fun t => !(base.actions.any (·.1 == t)) && !(base.leftOperands.contains t)
      && !(base.rightOperands.contains t) && !(base.operators.contains t)
      && !(base.logicalOperands.contains t) && !(base.relations.contains t)
      && !(base.functions.contains t) && !(base.conflictTerms.contains t)
      && !(base.policyTypes.contains t))

/-- IM 3.3 last two paragraphs: "All new classes (rdfs:Class, owl:Class), properties
(rdf:Property, owl:ObjectProperty), and instances (owl:NamedIndividual) must also be defined as
a skos:Concept."  Checked over a profile's ontology entries. -/
def profileEntriesOk (es : List OEntry) : Bool :=
  es.all (fun e =>
    !(e.types.any (fun t => ["rdfs:Class", "owl:Class", "rdf:Property", "owl:ObjectProperty",
        "owl:NamedIndividual"].contains t))
    || e.types.contains "skos:Concept")

/-- IM 3.2: "If an ODRL Policy conforms to an ODRL Profile, then the profile property MUST be
specified"; "If the ODRL Processing system does not recognise the ODRL Profile identifier(s)
then it MUST stop processing the policy": the policy can be processed iff all of its profile
identifiers are recognised (the core profile of IM 3.4 always is). -/
def Policy.processable (cfg : Config) (p : Policy) : Bool :=
  p.profile.all (fun u => u == coreProfileIri || (cfg.profiles u).isSome)

/-- IM 3.4 "the following identifier MAY be used for the Core Profile". -/
theorem coreProfileIri_eq : coreProfileIri = "http://www.w3.org/ns/odrl/2/core" := rfl

/-- IM 3.3 example row "Additional Actions": `ex:myAction odrl:includedIn odrl:use ;
odrl:implies odrl:distribute`. -/
def exampleProfile : ProfileDef where
  iri := "http://example.com/odrl:profile:01"
  policySubclasses := ["ex:myPolicyType"]
  relations := ["ex:myRelation"]
  functions := ["ex:myFunctionRole"]
  actions := [("ex:myAction", ["odrl:use"])]
  implies := [("ex:myAction", "odrl:distribute")]
  leftOperands := ["ex:myLeftOperand"]
  rightOperands := ["ex:myRightOperand"]
  operators := ["ex:myOperator"]
  logicalOperands := ["ex:myLogicalOp"]
  conflictTerms := ["ex:myStrategy"]
  ruleSubclasses := ["ex:myRule"]

/-- The table's example profile is well formed over the full vocabulary. -/
theorem exampleProfile_wellFormed : exampleProfile.wellFormed fullVocabulary = true := by decide +kernel

/-- A profile redefining a core term is rejected. -/
theorem redefining_profile_rejected :
    ({ iri := "x:p", leftOperands := ["odrl:count"] } : ProfileDef).wellFormed fullVocabulary = false := by
  decide +kernel

/-- A new action without `includedIn` is rejected (IM 2.4, IM 3.3). -/
theorem orphan_action_rejected :
    ({ iri := "x:p", actions := [("ex:a", [])] } : ProfileDef).wellFormed fullVocabulary = false := by
  decide +kernel

/-- An action included in an unknown action is rejected. -/
theorem dangling_action_rejected :
    ({ iri := "x:p", actions := [("ex:a", ["ex:nowhere"])] } : ProfileDef).wellFormed fullVocabulary = false := by
  decide +kernel

/-- The mechanism table's example entries satisfy the skos:Concept condition; one without it
does not. -/
theorem profileEntries_example :
    profileEntriesOk [{ name := "ex:myAction", types := ["odrl:Action", "owl:NamedIndividual", "skos:Concept"] }] = true
    ∧ profileEntriesOk [{ name := "ex:myAction", types := ["owl:NamedIndividual"] }] = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl
