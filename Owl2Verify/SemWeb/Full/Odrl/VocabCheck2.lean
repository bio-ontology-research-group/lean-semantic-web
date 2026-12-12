import Owl2Verify.SemWeb.Full.Odrl.Vocab

/-!
# ODRL vocabulary: comparison results (Core.lean against document and ontology)

Theorems about the vocabulary document, the published ontology and the vocabulary data of
`Core.lean`; the definitions are in `Vocab.lean`.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-- The actions of the vocabulary data are exactly the document's term entries of class Action
(sections 3.12 and 4.4). -/
theorem actions_names_match_doc :
    sameSet (fullVocabulary.actions.map (·.1)) (docInstancesOf "odrl:Action") = true := by decide +kernel

/-- Their `includedIn` values are the document's. -/
theorem actions_includedIn_match_doc :
    fullVocabulary.actions.all (fun a =>
      (docTerms.find? (fun d => d.name == a.1)).any (fun d => d.includedIn == a.2)) = true := by
  decide +kernel

/-- Their `includedIn` values are the ontology's, except for the misspelt Creative Commons term. -/
theorem actions_includedIn_vs_ontology :
    (fullVocabulary.actions.filter (fun a => match ontEntry? a.1 with
      | some o => !(sameSet o.includedIn a.2)
      | none => true)).map (·.1) = ["cc:CommericalUse"] := by decide +kernel

/-- The left operands are those of 4.5, which are the ontology's non-deprecated left operands. -/
theorem leftOperands_match :
    sameSet fullVocabulary.leftOperands (docInstancesOf "odrl:LeftOperand") = true
    ∧ sameSet fullVocabulary.leftOperands
        (ontWhere (fun e => e.types.contains "odrl:LeftOperand" && !e.deprecated)) = true := by
  decide +kernel

/-- 3.14.9 lists two more left operand instances than 4.5 defines: the deprecated `device` and
`system` (see "Equivalent Match" of 4.5.28). -/
theorem leftOperand_instances_extra :
    (docListOf "odrl:LeftOperand" (·.instances)).filter (fun n => !fullVocabulary.leftOperands.contains n)
      = ["odrl:device", "odrl:system"] := by decide +kernel

/-- The operators, logical operands, conflict terms, right operands, relations, functions,
failures and policy subclasses of the vocabulary data are those of the document. -/
theorem class_instances_match_doc :
    sameSet fullVocabulary.operators (docListOf "odrl:Operator" (·.instances)) = true
    ∧ sameSet fullVocabulary.logicalOperands (docListOf "odrl:operand" (·.subProperties)) = true
    ∧ sameSet fullVocabulary.conflictTerms (docListOf "odrl:ConflictTerm" (·.instances)) = true
    ∧ sameSet fullVocabulary.rightOperands (docListOf "odrl:RightOperand" (·.instances)) = true
    ∧ sameSet fullVocabulary.relations (docListOf "odrl:relation" (·.subProperties)) = true
    ∧ sameSet fullVocabulary.functions (docListOf "odrl:function" (·.subProperties)) = true
    ∧ sameSet fullVocabulary.failures (docListOf "odrl:failure" (·.subProperties)) = true
    ∧ sameSet fullVocabulary.policyTypes (docListOf "odrl:Policy" (·.subClasses)) = true := by
  decide +kernel

/-- The core vocabulary has exactly the terms of the non-"common" sections (VOC 3). -/
theorem core_matches_doc_sections :
    sameSet (coreVocabulary.actions.map (·.1))
      ((docTerms.filter (fun d => d.cls == "odrl:Action" && !d.commonSection)).map (·.name)) = true
    ∧ sameSet coreVocabulary.operators
      ((docTerms.filter (fun d => d.cls == "odrl:Operator")).map (·.name)) = true
    ∧ sameSet coreVocabulary.conflictTerms
      ((docTerms.filter (fun d => d.cls == "odrl:ConflictTerm")).map (·.name)) = true := by
  decide +kernel

/-- The document's internal consistency of "Included In" and "Included By": whenever a term
`t` is `includedIn` exactly `p` and `p` lists an "Included By", then `t` is listed there
(`display` is listed under `play`, `extract` under `reproduce`, `give`/`sell` under `transfer`)
and conversely. -/
theorem includedBy_consistent :
    docTerms.all (fun p => p.includedBy.isEmpty ||
      (docTerms.all (fun t => (t.includedIn != [p.name]) || (fixCc p.includedBy).contains t.name))
      && (fixCc p.includedBy).all (fun n =>
          (docTerms.find? (fun t => t.name == n)).any (fun t => t.includedIn == [p.name])
          || n == "cc:CommericalUse")) = true := by
  decide +kernel

/-- Ontology: `includedIn` is declared transitive (IM 2.4), with domain and range Action. -/
theorem includedIn_transitive_in_ontology :
    (ontEntry? "odrl:includedIn").any (fun e =>
      e.types.contains "owl:TransitiveProperty" && e.domain == [["odrl:Action"]]
      && e.range == [["odrl:Action"]]) = true := by decide +kernel

/-- Ontology: the deprecated actions have no `includedIn` although IM 2.4 says "An Action
(except for use and transfer) MUST have one includedIn property value": 21 actions. -/
theorem ontology_actions_without_parent :
    ((ontologyEntries.filter (fun e => e.types.contains "odrl:Action" && e.includedIn.isEmpty
        && e.name != "odrl:use" && e.name != "odrl:transfer")).all (·.deprecated)) = true
    ∧ (ontologyEntries.filter (fun e => e.types.contains "odrl:Action" && e.includedIn.isEmpty
        && e.name != "odrl:use" && e.name != "odrl:transfer")).length = 21 := by decide +kernel

/-- Ontology and document: the six Policy subclasses other than `Set` are pairwise disjoint
(IM 2.1 "A Policy class MUST be disjoint will all Policy subclasses (except for Set)"), counting
`owl:disjointWith` as symmetric (Assertion does not list Agreement, Agreement lists Assertion);
but `Set` itself is declared disjoint with all six (in the ontology and in VOC 3.2.3), against
the "(except for Set)" of the IM and the change log entry "Removed Set from disjoint Policy
classes (Issue#280)": the removal is done in the other six entries only. -/
theorem policy_subclasses_disjoint :
    (["odrl:Agreement", "odrl:Offer", "odrl:Assertion", "odrl:Privacy", "odrl:Request",
      "odrl:Ticket"].all (fun a =>
      ["odrl:Agreement", "odrl:Offer", "odrl:Assertion", "odrl:Privacy", "odrl:Request",
        "odrl:Ticket"].all (fun b => a == b
        || (ontEntry? a).any (fun e => e.disjointWith.contains b)
        || (ontEntry? b).any (fun e => e.disjointWith.contains a)))) = true
    ∧ (["odrl:Agreement", "odrl:Offer", "odrl:Assertion", "odrl:Privacy", "odrl:Request",
      "odrl:Ticket"].all (fun a => (ontEntry? "odrl:Set").any (fun e => e.disjointWith.contains a)
        && !(ontEntry? a).any (fun e => e.disjointWith.contains "odrl:Set"))) = true
    ∧ (docTerms.find? (fun d => d.name == "odrl:Set")).any (fun d => d.disjoint.length == 6) = true := by
  decide +kernel

/-- `owl:disjointWith` in the ontology data, read symmetrically (OWL 2: `DisjointClasses` is
symmetric): one of the two classes lists the other. -/
def ontDisjoint (a b : String) : Bool :=
  (ontEntry? a).any (fun e => e.disjointWith.contains b)
  || (ontEntry? b).any (fun e => e.disjointWith.contains a)

/-- A set of class types for one individual clashes when two of its types are declared disjoint
in the ontology (the individual is then inconsistent under the OWL semantics of
`owl:disjointWith`). -/
def typesClash (ts : List String) : Bool :=
  ts.any (fun a => ts.any (fun b => a != b && ontDisjoint a b))

/-- The defect itself (Observation 14, review NAP-41, CONFIRMED-NORMATIVE).  IM 2.1 (normative):
"A Policy class MUST be disjoint will all Policy subclasses (except for Set)", so a policy may be
typed Set together with another subclass.  The published ontology still declares `Set`
disjoint with each of the other six subclasses, so a policy typed Agreement and Set (and so
for each of the six) is inconsistent, while the same policy typed Agreement and Policy is not.
The VOC 3.2.3 Set entry repeats the six disjoint classes. -/
theorem set_disjointness_excludes_typed_set :
    ["odrl:Agreement", "odrl:Offer", "odrl:Assertion", "odrl:Privacy", "odrl:Request",
      "odrl:Ticket"].all (fun a => ontDisjoint "odrl:Set" a && typesClash [a, "odrl:Set"]
        && !typesClash [a, "odrl:Policy"]) = true
    ∧ (docTerms.find? (fun d => d.name == "odrl:Set")).any (fun d => sameSet d.disjoint
        ["odrl:Agreement", "odrl:Assertion", "odrl:Offer", "odrl:Privacy", "odrl:Request",
         "odrl:Ticket"]) = true := by
  decide +kernel

/-- Ontology: the Rule subclasses Permission, Prohibition, Duty are pairwise disjoint (IM 2.6
"A Rule class MUST be disjoint with all other Rule subclasses"). -/
theorem rule_subclasses_disjoint :
    (ontEntry? "odrl:Permission").any (fun e => sameSet e.disjointWith ["odrl:Prohibition", "odrl:Duty"])
    && (ontEntry? "odrl:Prohibition").any (fun e => sameSet e.disjointWith ["odrl:Permission", "odrl:Duty"])
    && (ontEntry? "odrl:Duty").any (fun e => sameSet e.disjointWith ["odrl:Permission", "odrl:Prohibition"])
    = true := by decide +kernel


end Owl2Verify.SemWeb.Full.Odrl
