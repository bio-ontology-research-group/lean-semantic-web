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

/-- The six Policy subclasses other than Set (IM 3.3 example `owl:disjointWith :Agreement :Offer,
:Privacy, :Request, :Ticket, :Assertion`). -/
def policySubclassesExceptSet : List IRI :=
  ["odrl:Agreement", "odrl:Offer", "odrl:Privacy", "odrl:Request", "odrl:Ticket", "odrl:Assertion"]

/-- The three Rule subclasses (IM 3.3 example `owl:disjointWith odrl:Prohibition, odrl:Duty,
odrl:Permission`). -/
def ruleSubclassesCore : List IRI := ["odrl:Prohibition", "odrl:Duty", "odrl:Permission"]

/-- IM 3.3, the mechanism table row by row, as the ontology statements a profile publishes:

* "Additional Policy Subclasses: Create a subclass of the ODRL Policy class and define it as
  disjoint with all other Policy subclasses (except Set)."
  (`ex:myPolicyType rdfs:subClassOf odrl:Policy . owl:disjointWith :Agreement :Offer, ...`);
* "Additional Asset Relationships: Create a sub-property of the abstract relation property.";
* "Additional Party Functional roles: Create a sub-property of the abstract function property.";
* "Additional Actions for Rules: Create an instance of an Action and define its includedIn
  parent Action." (`ex:myAction a odrl:Action . ex:myAction odrl:includedIn odrl:use .`; the
  `implies` statements are the field `implies`, checked by `ProfileDef.wellFormed`);
* "Additional Constraint left operands / right operands / relational operators: Create an
  instance of the LeftOperand / RightOperand / Operator class.";
* "Additional Logical Constraint operands: Create a sub-property of the abstract operand
  property.";
* "Additional Policy Conflict strategies: Create an instance of the ConflictTerm class.";
* "Additional Rule class: Create a subclass of the Rule class and define it as disjoint with all
  other Rule subclasses." (`owl:disjointWith odrl:Prohibition, odrl:Duty, odrl:Permission`).

with the paragraph after the table: classes are `rdfs:Class, owl:Class`, properties
`rdf:Property, owl:ObjectProperty`, instances `owl:NamedIndividual`, and all are `skos:Concept`.
Disjointness with the other new subclasses of the same profile is added too ("all other"). -/
def ProfileDef.entries (p : ProfileDef) : List OEntry :=
  let cls : List String := ["rdfs:Class", "owl:Class", "skos:Concept"]
  let prop : List String := ["rdf:Property", "owl:ObjectProperty", "skos:Concept"]
  let inst : IRI → List String := fun c => [c, "owl:NamedIndividual", "skos:Concept"]
  let mkClass : IRI → IRI → List IRI → OEntry := fun n sup dis =>
    { name := n, types := cls, subClassOf := [[sup]], disjointWith := dis }
  let mkProp : IRI → IRI → OEntry := fun n sup =>
    { name := n, types := prop, subPropertyOf := [sup] }
  let mkInst : IRI → IRI → List IRI → OEntry := fun n c inc =>
    { name := n, types := inst c, includedIn := inc }
  p.policySubclasses.map (fun c => mkClass c "odrl:Policy"
      (policySubclassesExceptSet ++ p.policySubclasses.filter (fun d => d != c)))
  ++ p.relations.map (fun r => mkProp r "odrl:relation")
  ++ p.functions.map (fun r => mkProp r "odrl:function")
  ++ p.actions.map (fun a => mkInst a.1 "odrl:Action" a.2)
  ++ p.leftOperands.map (fun x => mkInst x "odrl:LeftOperand" [])
  ++ p.rightOperands.map (fun x => mkInst x "odrl:RightOperand" [])
  ++ p.operators.map (fun x => mkInst x "odrl:Operator" [])
  ++ p.logicalOperands.map (fun r => mkProp r "odrl:operand")
  ++ p.conflictTerms.map (fun x => mkInst x "odrl:ConflictTerm" [])
  ++ p.ruleSubclasses.map (fun c => mkClass c "odrl:Rule"
      (ruleSubclassesCore ++ p.ruleSubclasses.filter (fun d => d != c)))

/-- A published profile ontology `es` realises the mechanism table for `p`: for every entry the
table prescribes there is an entry of the same name stating at least the prescribed types,
super-classes, super-properties, disjoint classes and `includedIn` parents (disjointness may be
stated on either side, `owl:disjointWith` being symmetric), and every class, property and
individual is a `skos:Concept` (`profileEntriesOk`). -/
def profileOntologyOk (p : ProfileDef) (es : List OEntry) : Bool :=
  profileEntriesOk es
  && p.entries.all (fun req => es.any (fun e => e.name == req.name
      && req.types.all e.types.contains
      && req.subClassOf.all e.subClassOf.contains
      && req.subPropertyOf.all e.subPropertyOf.contains
      && req.includedIn.all e.includedIn.contains
      && req.disjointWith.all (fun d => e.disjointWith.contains d
          || es.any (fun f => f.name == d && f.disjointWith.contains req.name))))

/-- IM 3.3 "Human-readable documentation is also recommended for each new term using rdfs:label
for the name" (a recommendation; `skos:definition` and `skos:note` are not in the ontology
data). -/
def profileEntriesLabelled (es : List OEntry) : Bool := es.all (fun e => e.label != "")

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

/-- IM 3.3: the table's example profile, published as the table prescribes, realises the table;
the example's policy subclass is declared disjoint with the six Policy subclasses other than Set
(and not with Set), its rule class with the three Rule subclasses. -/
theorem exampleProfile_entries_ok :
    profileOntologyOk exampleProfile exampleProfile.entries = true
    ∧ ((exampleProfile.entries.find? (·.name == "ex:myPolicyType")).map (·.disjointWith))
        = some ["odrl:Agreement", "odrl:Offer", "odrl:Privacy", "odrl:Request", "odrl:Ticket", "odrl:Assertion"]
    ∧ ((exampleProfile.entries.find? (·.name == "ex:myRule")).map (·.disjointWith))
        = some ["odrl:Prohibition", "odrl:Duty", "odrl:Permission"]
    ∧ exampleProfile.entries.length = 10 := by
  decide +kernel

/-- IM 3.3: a profile ontology that omits the disjointness of its new Policy subclass, or that
does not make its new rule class a subclass of `odrl:Rule`, does not realise the table. -/
theorem profile_ontology_missing_statements_rejected :
    profileOntologyOk exampleProfile (exampleProfile.entries.map (fun e =>
      if e.name == "ex:myPolicyType" then { e with disjointWith := [] } else e)) = false
    ∧ profileOntologyOk exampleProfile (exampleProfile.entries.map (fun e =>
      if e.name == "ex:myRule" then { e with subClassOf := [] } else e)) = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl
