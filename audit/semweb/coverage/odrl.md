# ODRL Information Model 2.2 and ODRL Vocabulary and Expression 2.2: Lean translation coverage

## Documents

| Document | Version / date | URL | Saved file |
|---|---|---|---|
| ODRL Information Model 2.2 (IM) | W3C Recommendation, 15 February 2018 | https://www.w3.org/TR/odrl-model/ | `<scratch>/full/odrl/src/odrl-model.html` (and `.txt`) |
| ODRL Vocabulary and Expression 2.2 (VOC) | W3C Recommendation, 15 February 2018 | https://www.w3.org/TR/odrl-vocab/ | `<scratch>/full/odrl/src/odrl-vocab.html` (and `.txt`) |
| Published ontology | Turtle, namespace `http://www.w3.org/ns/odrl/2/` | http://www.w3.org/ns/odrl/2/ | `<scratch>/full/odrl/src/odrl.ttl` |
| Published JSON-LD context | JSON-LD, same namespace | http://www.w3.org/ns/odrl.jsonld | `<scratch>/full/odrl/src/odrl.jsonld` |

No errata file was found (the guessed errata URL returned 404), so the translation follows the Recommendations as published.

## Summary

- Items in the inventory: 101 (rows of the coverage table).
- Status counts: full 75, simplified 16, parameter 7, omitted 3.
- Lean: 3,792 lines (3,761 in 13 part files plus 31 in the top-level `Owl2Verify/SemWeb/Full/Odrl.lean`), 73 theorems and no `example` declarations, 35 of 35 numbered Information Model examples encoded (Examples 6, 7, 10 and 11 are metadata snippets, encoded as entities or external statements; Example 15 includes its two Constraint documents).
- Nothing is imported from other modules; RDF graphs (ontology) and JSON values (context) are defined locally.
- Three most important limits:
  1. The evaluator is parameterised: value theory (order, equality, class membership), left operand values, events and de-referencing come from a `World` structure, so the semantics are definitions over a world and not a decision procedure for real data. IRI syntax, XSD lexical forms and the profiles a processor recognises are parameters of `Config`.
  2. Cardinality "MUST have one" properties are stored as `Option` (at most one by construction), and serialisation level facts (JSON-LD `@list`, the XML encoding of VOC 5.3, RDF/JSON-LD syntax) are not modelled. The ontology and context are compared as data tables, not as full RDF graphs.
  3. Several definitions are the author's reading of vague text: the set-based operators, `status`, duty fulfilment with consequences (two readings, A and B, are both defined and shown to differ), and an infringed prohibition with no remedy.

## Coverage table

Status: full = translated as stated; simplified = translated with a stated reduction; parameter = delegated to a parameter of `Config` or `World`; omitted = not translated.

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| IM 1.1-1.3 | Introductory definitions (Policy, Rule, Asset, Party, Action) | `Policy`, `Rule`, `Entity`, `ActionExpr` (Core) | full | informative text, the classes are modelled as data |
| IM 1.4 | Terminology (MUST, MAY, SHOULD) | `Strength`, `Req.info` | full | each requirement carries section, strength and a verbatim quote |
| IM 2.1 | Policy class: uid, permission, prohibition, obligation, profile, inheritFrom, conflict | `Policy` (Core) | simplified | single-valued properties are `Option`/at most one list element checked by `conflictAtMostOne`; `uid` is `Option` and checked |
| IM 2.1 | A Policy MUST have one uid | `Req.policyUid` | full | |
| IM 2.1 | A Policy MUST have at least one permission, prohibition or obligation | `Req.policyHasRule` | full | |
| IM 2.1 | A Policy MAY have none or one conflict | `Req.conflictAtMostOne` | full | see Observation 8 |
| IM 2.1 | uid, profile, inheritFrom values are IRIs | `Req.iriValue`, `Config.isIri` | parameter | IRI syntax [rfc3987] is a parameter, default is a crude check |
| IM 2.1 | Only use terms of the Core Vocabulary or of a declared Profile | `Req.termNotInVocabulary`, `Policy.terms`, `Config.vocabFor` | full | actions, operators, operands and conflict terms are checked against the vocabulary in force |
| IM 2.1.1 | Set / Policy equivalence | `PolicyType.canonical` | full | |
| IM 2.1.1 | Example 1 | `Examples.ex1` | full | |
| IM 2.1.2 | Offer: MUST have one assigner | `Req.offerAssigner` | full | applied per top-level rule after expansion (Observation 12) |
| IM 2.1.2 | Offer: MUST NOT have assignee-only rules; Example 2 | `Examples.ex2` | full | |
| IM 2.1.3 | Agreement: MUST have one assigner and one assignee | `Req.agreementAssigner`, `Req.agreementAssignee` | full | applied per top-level rule after expansion |
| IM 2.1.3 | Example 3 | `Examples.ex3` | full | |
| IM 2.2 | Asset class: uid, partOf, relation | `Entity`, `RuleCore.relations` | full | |
| IM 2.2 | An Asset SHOULD have one uid | `Req.entityUid` | full | SHOULD |
| IM 2.2 | partOf values are AssetCollections | `Req.partOfNotCollection` | full | |
| IM 2.2.1 | AssetCollection: source, refinement | `Entity.collection`, `Entity.source`, `Entity.refinement` | full | |
| IM 2.2.1 | Examples 4, 5 | `Examples.ex4`, `Examples.ex5` | full | Example 5 uses a profile relation `ex:summary` declared in the example profile |
| IM 2.2.2 | partOf metadata, Example 6 | `Examples.ex6Asset`, `Examples.ex6_membership` | full | membership proved by evaluation |
| IM 2.2.3 | hasPolicy, Example 7 | `External.hasPolicy`, `Policy.applyExternal`, `Examples.ex7_second_target` | full | |
| IM 2.3 | Party class | `Entity`, `RuleCore.functions` | full | |
| IM 2.3.1 | PartyCollection, Examples 8, 9 | `Examples.ex8`, `Examples.ex9` | full | the vCard properties of Example 9 are outside the model |
| IM 2.3.2 | partOf for parties, Example 10 | `Examples.ex10Party`, `Examples.ex10_membership` | full | |
| IM 2.3.3 | assigneeOf / assignerOf, Example 11 | `External`, `Policy.applyExternal`, `Examples.ex11_assignee` | full | |
| IM 2.4 | Action class: rdf:value, refinement | `ActionExpr` | full | |
| IM 2.4 | includedIn hierarchy; every Action except use and transfer MUST have one | `Vocabulary.actions`, `Vocabulary.actionsWellFormed`, `fullVocabulary_actionsWellFormed` | full | the 21 deprecated ontology actions without includedIn violate it (Observation 3) |
| IM 2.4 | includedIn semantics: permission/prohibition of an encompassing action is inherited | `Vocabulary.inc`, `World.actionMatches`, `Examples.includedIn_inherits_permission`, `Examples.prohibition_inherited` | full | |
| IM 2.4 | implies | `Vocabulary.implies`, `World.impliesAction`, `World.actionsConflict`, `Examples.implies_conflict` | simplified | used for conflicts only; the text gives no further semantics |
| IM 2.4 | Example 12 | `Examples.ex12` | full | |
| IM 2.5 | Constraint and Logical Constraint classes | `AtomConstraint`, `LogicalConstraint`, `Constraint`, `CRef` | full | logical constraints refer to constraints by uid in a store |
| IM 2.5.1 | Constraint: leftOperand, operator, rightOperand or rightOperandReference, dataType, unit, status, uid | `AtomConstraint` | simplified | "one" cardinalities by `Option`; `status` kept as a string, values as `Value` without datatype semantics |
| IM 2.5.1 | MUST have one leftOperand / operator | `Req.constraintLeftOperand`, `Req.constraintOperator` | full | |
| IM 2.5.1 | MUST have either rightOperand or rightOperandReference; only one | `Req.constraintRightMissing`, `Req.constraintRightBoth` | full | VOC 5.3 says "and/or" (Observation 9) |
| IM 2.5.1 | Lists only for set-based operators | `Req.listNeedsSetOperator`, `CoreOp.setBased` | full | |
| IM 2.5.1 | The 12 operators eq, neq, gt, gteq, lt, lteq, hasPart, isPartOf, isA, isAllOf, isAnyOf, isNoneOf | `CoreOp`, `CoreOp.holds`, `CoreOp.ofIri` | simplified | the scalar operators are definite; the six set-based operators are the author's reading (Observation 12) |
| IM 2.5.1 | Evaluating a constraint; rightOperandReference de-referenced first | `World.atomSat`, `World.rightValues`, `World.deref` | parameter | retrieval of values is a `World` parameter |
| IM 2.5.1 | status | `World.leftValues`, `World.statusValue` | parameter | the document gives no value semantics |
| IM 2.5.1 | dataType, unit, xsd lexical forms | `Config.lexicalOk`, `Req.rightOperandType` | parameter | lexical spaces [xmlschema11-2] delegated |
| IM 2.5.2 | Logical Constraint: operand sub-properties or, xone, and, andSequence | `LogicalConstraint`, `World.sat` | full | |
| IM 2.5.2 | operand values MUST be unique existing Constraints; at least two | `Req.logicalOperandMissing`, `Req.logicalUnique`, `Req.logicalMember`, `Req.logicalCyclic`, `Req.logicalFewOperands`, `Req.constraintUnresolved` | full | |
| IM 2.5.2 | andSequence order | `World.holdsFrom`, `chainOk` | simplified | order modelled as non-decreasing moments |
| IM 2.5.2 | Profile-defined logical operands | `World.customOperand` | parameter | |
| IM 2.5.3 | Example 13 and its evaluation | `Examples.ex13`, `Examples.ex13_active_before_deadline` | full | |
| IM 2.5.4 | Refinements of actions; Examples 14, 15 | `Examples.ex14`, `Examples.ex15`, `Examples.ex14_refinement`, `Examples.ex15_xone` | full | |
| IM 2.5.5 | Asset refinement (source, no uid); Example 16 | `Req.refinementUid`, `Req.refinementSource`, `Examples.ex16`, `Examples.ex16_collection_refinement` | full | |
| IM 2.5.6 | Party refinement; Example 17 | `Examples.ex17`, `Examples.ex17_party_refinement` | full | |
| IM 2.6 | Rule class: action, relation, function, constraint, failure | `RuleCore`, `Rule` | simplified | "MUST have one" fields are lists in compact form; atomic checks use `Req.ruleAction`, `Req.ruleRelationOnce`, `Req.ruleFunctionOnce` |
| IM 2.6 | Rule MUST be disjoint with other Rule subclasses | `RuleKind` | full | an inductive type has exactly one kind |
| IM 2.6 | none or one relation / function sub-property | `Req.ruleRelationOnce`, `Req.ruleFunctionOnce` | simplified | read as at most one value per sub-property name |
| IM 2.6.1 | Permission: target MUST, duty, assigner, assignee | `Req.ruleTarget`, `Req.dutyLinkSource` | full | |
| IM 2.6.1 | Example 18 | `Examples.ex18` | full | |
| IM 2.6.2 | Prohibition: remedy, conflict states; Example 19 | `Examples.ex19`, `Examples.ex19_no_conflict` | full | |
| IM 2.6.2 | An infringed Prohibition with no remedy | `World.pstate` | simplified | text silent; chosen to stay infringed (Observation 11) |
| IM 2.6.3 | Duty: consequence, MUST NOT on a consequence | `Req.consequenceLinkSource`, `Req.consequenceOnConsequence`, `Req.consequenceNotReferenced` | full | |
| IM 2.6.3 | Duty fulfilment: constraints satisfied and action exercised; consequences | `World.dutyDirect`, `World.dutyFulfilled`, `World.dutyFulfilledA` | simplified | two readings of an inconsistent text (Observation 10) |
| IM 2.6.4 | Obligation; Examples 20, 21 | `Examples.ex20`, `Examples.ex21`, `Examples.ex20_21_vs_vocabulary_note` | full | both violate the VOC Agreement note |
| IM 2.6.5 | Duty on a Permission; Example 22 | `Examples.ex22`, `Examples.ex22_duty`, `Examples.ex22_duty_inherits_assigner` | full | duty functions default to the referring permission |
| IM 2.6.6 | Consequence; Example 23 | `Examples.ex23`, `Examples.ex23_readings` | full | |
| IM 2.6.7 | Remedy MUST NOT have a consequence; Example 24 | `Req.remedyHasConsequence`, `Examples.ex24`, `Examples.ex24_remedy` | full | |
| IM 2.7 | Rule composition: explode actions, targets, parties; atomic policies; Examples 25 to 27 | `Rule.normalise`, `Policy.atomise`, `Policy.isAtomic`, `Examples.ex26_expands_to_ex27` | full | executable, expansion order is assets, then parties, then actions |
| IM 2.7.1 | Compact policy: shared action, relation, function; Examples 28, 29 | `Policy.applyShared`, `Policy.expandCompact`, `Examples.ex28_expands_to_ex29` | simplified | whether policy-level properties reach obligation Duties is not stated; copied to all top-level rules (Observation 12) |
| IM 2.8 | Policy metadata (dc terms); Example 30 | `Metadata`, `Examples.ex30` | full | Example 30's empty permission violates the model (Observation 7) |
| IM 2.8 | dc:replaces / dc:isReplacedBy | `Policy.isVoidByReplacement`, `Policy.followReplacement` | full | |
| IM 2.9 | Inheritance: merge of parent rules, profiles, conflict; status nulled; Examples 31 to 33 | `Policy.mergeParent`, `Policy.resolveInheritance`, `Policy.nullStatus`, `Examples.ex32_expands_to_ex33` | full | up to the order of values |
| IM 2.9 | Parent MUST be accessible; MUST NOT be circular | `Req.parentUnavailable`, `Req.inheritanceCircular`, `Policy.circular` | full | |
| IM 2.10 | Conflict strategies perm / prohibit / invalid, default invalid | `World.resolve`, `Outcome` | full | |
| IM 2.10 | Conflict between permission and prohibition: same target, related actions | `World.rulesConflict`, `World.hasConflict` | simplified | structural, ignores constraints; "overlap" of assignees is modelled by `entitiesOverlap` |
| IM 2.10 | Merging policies; Examples 34, 35 | `Policy.union`, `Examples.ex34`, `Examples.ex35`, `Examples.ex34_35_perm`, `Examples.ex34_35_void_when_prohibit` | full | |
| IM 3.1 | Profile identification | `Policy.profile`, `Config.profiles` | parameter | |
| IM 3.2 | Unrecognised profile: stop processing | `Req.profileUnrecognised`, `Policy.processable` | full | |
| IM 3.3 | Profile mechanism table (9 rows) | `ProfileDef`, `ProfileDef.wellFormed` | simplified | the row for a new Rule subclass is recorded only |
| IM 3.4 | Core profile `http://www.w3.org/ns/odrl/2/core` | `coreProfileIri`, `coreProfileIri_eq` | full | |
| IM 1.2 | Conformance: notes, examples and diagrams non-normative; RFC 2119 key words | `Strength`, `Req.info`, `Policy.validB`, `Policy.Valid`, `Policy.processable` | full | `validB` checks the listed MUST requirements; requirements taken from VOC notes (non-normative by VOC 2) are kept and marked in the Note column |
| IM 4 | Privacy considerations | none | omitted | non-normative section |
| IM App. | Examples 1 to 35 | `Examples.ex1` to `Examples.ex35`, `Examples.examples_1_to_17_valid`, `Examples.examples_18_to_35_valid` | full | 35 of 35 encoded (namespace `Examples`); validity and expansion checked |
| VOC 2 | Conformance (prose: normative parts, RFC 2119 key words) | none | omitted | prose; the same rule as IM 1.2 |
| VOC 2.1 | Namespace prefix table | `vocNamespaces`, `namespace_table_vs_context` | full | differs from the context in `dcterms` and in `https` for `cc` (Observation 16) |
| VOC 3 | Core vocabulary: Policy, Set, Offer, Agreement | `PolicyType`, `Vocabulary.policyTypes`, `compareTerm`, `class_instances_match_doc` | full | compared with the ontology |
| VOC 3 | Core vocabulary: Rule classes, Asset, Party, relations target, assignee, assigner | `coreVocabulary`, `compareTerm` | full | |
| VOC 3.2.1-3.2.3 | Notes on Agreement, Offer, Set (at least one Permission or Prohibition; Set needs a target) | `Req.typeNeedsPermOrProh`, `Req.typeNeedsTarget`, `Policy.typeViolations` | full | these are Notes, non-normative by VOC 2, but translated as checks; the Agreement note conflicts with IM Examples 20 and 21 (Observation 6) |
| VOC 3 | 12 operators (6 set-based) | `CoreOp`, `coreVocabulary` | full | |
| VOC 3 | 4 logical operands | `Vocabulary.logicalOperands` | full | |
| VOC 3 | 3 conflict terms | `Vocabulary.conflictTerms` | full | |
| VOC 3 | consequence, remedy | `Vocabulary.relations`, links of `Rule` | full | |
| VOC 3 | Action instances in the Core section | `commonActions` | simplified | the document lists them as Core, the ontology as Common (Observation 2); data placed in the Common vocabulary |
| VOC 3 | Left operand instances in the Core section | `commonLeftOperands` | simplified | same |
| VOC 4 | Common vocabulary: 49 actions with includedIn | `commonActions`, `actions_names_match_doc`, `actions_includedIn_match_doc` | full | |
| VOC 4 | 32 left operands | `commonLeftOperands`, `leftOperands_match` | full | |
| VOC 4 | policyUsage, output | `commonVocabulary` | full | |
| VOC 4 | 12 party functions | `commonFunctions` | full | |
| VOC 4.1.1-4.1.4 | Assertion, Privacy, Request, Ticket (Notes) | `Req.assertionNeedsParty`, `Req.privacyNeedsAssigner`, `Req.privacyNeedsAssignee`, `Req.privacyNeedsDuty`, `Req.requestNeedsAssignee`, `Req.ticketNoAssignee` | full | |
| VOC 3.2, 4.1 | "Disjoint classes" of the Policy subclasses (IM 2.1 "except for Set") | `policy_subclasses_disjoint` | full | checked on the ontology data; the ontology and VOC 3.2.3 still declare Set disjoint (Observation 14) |
| VOC 4.5 | Right operand value types (date, duration, decimal, IRI) | `Req.rightOperandType` | parameter | lexical forms delegated |
| VOC 4.5 | Operator advice ("SHOULD be used") | `Req.operatorAdvice` | full | SHOULD |
| VOC 4.4.8 | cc:CommercialUse spelling | `docVsOntology_only_cc_spelling` | full | document has CommericalUse (Observation 1) |
| VOC 5.1-5.2 | JSON-LD context, serialisation | `Json`, `TermDef`, `odrlPrefixes`, `odrlContext`, `expandTerm` | simplified | context data checked against the ontology; JSON-LD processing algorithms not modelled |
| VOC 5.3 | XML encoding (non-normative) | none | omitted | |
| VOC A | Deprecated terms (41) | `docDeprecated`, `deprecated_agree` | full | list agrees with the ontology |
| VOC | Published ontology compared term by term | `ontologyEntries`, `docTerms`, `compareTerm`, `docVsOntology` | simplified | term entries extracted by script into tables (234 ontology entries), not an RDF graph; the 25 SKOS collection entries are not tabulated |
| JSON-LD | Context mapping (163 term definitions) | `odrlContext`, `context_targets_not_in_ontology` | full | two broken targets found |

## Validation

- Every part and the top-level file compile with zero errors and zero warnings (December 2026, see the completion pass below); no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`.
- Executable normalisation: Examples 26 to 27 (rule composition) and 28 to 29 (compact policy) hold by `decide +kernel`; Example 32 with its parent 31 expands to Example 33 up to the order of values; expansion is idempotent on these; hasPolicy and assigneeOf metadata (Examples 7 and 11) are applied; circular inheritance and status nulling are tested.
- Validity: Examples 1 to 5, 8, 9, 12 to 19, 22 to 29, 31, 34 and 35 have no violated MUST; Example 32 is valid only with its parent available; Example 33 is valid only after dropping its `inheritFrom` (otherwise the parent obligation is merged a second time, `Examples.ex33_reinherited`). Examples 20 and 21 violate only the VOC 3.2.1 Agreement note; Example 30 violates the rule-level action and target MUSTs and the VOC 3.2.3 Set note (`Examples.ex30_invalid`).
- Semantics checked on small worlds: Examples 6, 10, 13 to 17, 22, 23 (readings A and B differ), 24, 19, and the conflict resolution of Examples 34 and 35 (perm gives the use permission winning, prohibit gives a different outcome, differing conflict values give a void policy, no conflict value gives a void policy).
- Data comparison: the vocabulary document (173 term entries) against the ontology (234 entries): the only difference is the `cc:CommericalUse` spelling, found three times; the deprecated lists (41) agree; the hand-written vocabulary (51 actions: `use`, `transfer` and 49 common actions; 32 left operands; 12 party functions) agrees with both on actions, includedIn and left operands.
- JSON-LD context (163 terms) against the ontology: two targets not defined in the ontology (`dataType` to `odrl:datatype`, `industry` to `odrl:industry:`), and these two are the only terms whose name differs from the local name of their target (`context_name_mismatches`); no duplicate targets; six ontology terms with no context entry. The VOC 2.1 namespace table differs from the context's prefixes in two entries (`namespace_table_vs_context`).
- Axioms: `#print axioms` on all 73 theorems (scratch file outside the repository): 70 depend on `propext`, `Classical.choice` and `Quot.sound`, 3 on no axiom; a sweep over every theorem constant of the namespace (321, including generated equation lemmas) found no other axiom.

## Stated claims not proved

- No theorem says the normalisation preserves the meaning of a policy (only checks on the 35 examples).
- No theorem proves termination or confluence of inheritance beyond the fuel bound `env.length + 1`; circularity is a decidable check.
- The comparison with the ontology and the context is over data tables extracted by script, not over RDF graphs; no theorem relates the tables to the Turtle files except by construction of the data.
- The two readings of duty fulfilment (IM 2.6.3 paragraph 1 versus 2.6.6) are both defined; only an example shows that they differ, no theorem relates them in general.
- No completeness statement: `validB` is a check of the listed MUSTs, not a proof that nothing else in the documents is required.

## Observations

Each entry gives a verbatim quote from the saved text (`odrl-model.txt` = IM, `odrl-vocab.txt` = VOC, `odrl.ttl`, `odrl.jsonld`), the choice made, and whether the earlier audit already has it. No earlier audit file for ODRL exists in the repository, so every entry is new. Note that both documents say "all authoring guidelines, diagrams, examples, and notes in this specification are non-normative" (IM 1.2, VOC 2); the rating below takes that into account.

1. VOC 4.4.8 Commercial Use: "Identifier:  http://creativecommons.org/ns#CommericalUse"; the same misspelling is in the "Instances:" line of VOC 3.11.1 Action and the "Included By:" line of VOC 3.12.1 Use. The ontology has `cc:CommercialUse` ("skos:member cc:CommercialUse", "cc:CommercialUse" entry), and so does VOC Appendix A ("Commercialize ... http://creativecommons.org/ns#CommercialUse"). Choice: kept as data, compared (`docVsOntology_only_cc_spelling`, `docNotInOnt_eq`). Rating: possible specification defect (wrong identifier in a normative term table).
2. The "Instances:" lines of VOC 3.11.1 Action and 3.14.9 Left Operand, in the Core Vocabulary section, list every action and left operand, including those defined only in the Common Vocabulary (VOC 4.4, 4.5). Choice: action and left operand data placed in the Common vocabulary (`commonActions`, `commonLeftOperands`), checked by `core_matches_doc_sections`. Rating: presentation issue, not a defect.
3. IM 2.4: "An Action (except for use and transfer) MUST have one includedIn property value (of type Action)". In the ontology, 21 actions other than use and transfer have no `includedIn`; all of them are deprecated (`ontology_actions_without_parent`). The ontology entry `:aggregate` states ":includedIn odrl:use ;" twice (harmless in RDF). Choice: the check is applied to the non-deprecated vocabulary (`fullVocabulary_actionsWellFormed`). Rating: minor; the deprecated terms could be read as outside the requirement.
4. VOC 3.14.9 Left Operand: "Instances: ... device, ... system, systemDevice, ..." lists `device` and `system`, which VOC 4.5 does not define and Appendix A lists as deprecated ("Device ... http://www.w3.org/ns/odrl/2/systemDevice"). Choice: recorded (`leftOperand_instances_extra`). Rating: minor inconsistency.
5. The JSON-LD context maps `"dataType": {"@type": "xsd:anyType", "@id": "odrl:datatype"}` and `"industry": "odrl:industry:"`, while the ontology defines `:dataType` and `:industry`. A JSON-LD processor therefore produces the IRIs `http://www.w3.org/ns/odrl/2/datatype` and `http://www.w3.org/ns/odrl/2/industry:`, which the vocabulary does not define. Choice: recorded as data (`context_targets_not_in_ontology`, `context_name_mismatches`). VOC 5.2 says implementations "should include a @context property value using at least the URL http://www.w3.org/ns/odrl.jsonld". Rating: possible specification defect (the published context, which the Recommendation points to, maps two terms to undefined IRIs).
6. IM Examples 20 and 21 are `"@type": "Agreement"` policies with only an `obligation`, while VOC 3.2.1 says "Note: An Agreement Policy MUST contain at least one Permission or Prohibition rule, a Party with Assigner function, and a Party with Assignee function (in the same Permission or Prohibition)." Choice: the note is translated as a check; both examples violate exactly that check and nothing else (`Examples.ex20_21_vs_vocabulary_note`). Rating: inconsistency between two non-normative parts (an example and a note); it shows that the note, read as a rule, excludes the obligation-only Agreements that IM 2.6.4 presents.
7. IM Example 30 has `"permission": [ { } ]`, which lacks what IM 2.6 ("A Rule MUST have one action") and IM 2.6.1 ("A Permission MUST have one target property value") require, and lacks the target that the VOC 3.2.3 note asks of a Set ("A Set Policy MUST contain a target Asset"). Choice: the example is kept as written and reported invalid (`Examples.ex30_invalid`). Rating: an elided example; not a defect of the normative text.
8. IM 2.1 "A Policy MAY have none or one conflict property values", while IM 2.10 discusses several conflict values after merging or inheritance. Choice: one value for an authored policy; merged policies may have several and are void if they differ. Rating: not a defect (the two statements apply to different stages).
9. IM 2.5.1 "Only one of rightOperand or rightOperandReference MUST appear in the Constraint" versus VOC 5.3 (non-normative XML section): "rightOperand and/or rightOperandReference (REQUIRED)". Choice: IM reading. Rating: minor; the second text is non-normative.
10. IM 2.6.3, first paragraph: "A Duty is fulfilled if all constraints are satisfied and if its action, with all refinements satisfied, has been exercised. If its action has not been exercised, then all consequences must also be fulfilled to fulfil the Duty." Later in 2.6.3: "If either of these fails to be fulfilled, then this will result in the consequence Duties also becoming new requirements, meaning that the original obligation or duty, as well as the consequence Duties MUST all be fulfilled." IM 2.6.6: "all consequence Duties MUST also be fulfilled to set the final state of the Permission/Obligation Duty to fulfilled." The first paragraph lets the consequences stand in for the unexercised action (reading A); the later text requires the original duty as well (reading B). Choice: both defined (`World.dutyFulfilledA`, `World.dutyFulfilled`); on Example 23, a world where only the consequence was carried out makes the duty fulfilled under A and not under B (`Examples.ex23_readings`). Rating: possible specification defect (internal contradiction in a normative section).
11. IM 2.6.2 does not say what state an infringed Prohibition with no remedy ends in. Choice: it stays infringed (`World.pstate`). Rating: gap, not a contradiction.
12. Vague text, each resolved by a stated choice: the set-based operators isAllOf, hasPart and isPartOf; the meaning of `status`; whether policy-level action and target reach obligation Duties (copied to all top-level rules); Offer/Agreement roles "in the same Permission or Prohibition" (applied per top-level rule after expansion); IM 2.6 "none or one relation sub-property" (read as at most one per sub-property name); the Asset uid SHOULD. Rating: ambiguities, not defects.
13. `odrl:core` (the core profile individual, IM 3.4 "http://www.w3.org/ns/odrl/2/core") is in the ontology but has no term entry in VOC 3. Choice: recorded (`ontNotInDoc_eq`, with the ontology header `odrl:`). Rating: not a defect.
14. IM 2.1: "A Policy class MUST be disjoint will all Policy subclasses (except for Set)", and the VOC change log: "Removed Set from disjoint Policy classes (Issue#280)". Yet VOC 3.2.3 Set still reads "Disjoint classes: Agreement, Assertion, Offer, Privacy, Request, Ticket", and the ontology has `:Set ... owl:disjointWith :Agreement, :Offer, :Privacy, :Request, :Ticket, :Assertion`; the other six subclasses do not list Set (VOC 3.2.1 "Disjoint classes: Assertion, Offer, Privacy, Request, Ticket"). Since `owl:disjointWith` is symmetric, the ontology makes every Agreement (etc.) not a Set, so a policy of a specific subclass can never also be typed Set, against the "except for Set" and the change log. Choice: reported with `policy_subclasses_disjoint`. Rating: possible specification defect (normative table and ontology contradict normative IM text and the documented change).
15. Example 33 as printed still carries `"inheritFrom": "http://example.com/policy:default"`; if it is used as input to inheritance again, the translation would merge the parent's obligation a second time. Choice: validity is checked on the form without `inheritFrom` (`Examples.examples_18_to_35_valid`); with it, the parent obligation appears twice and the copy lacks an assignee (`Examples.ex33_reinherited`). Rating: an artefact of reading the printed result as input; not a defect (IM 2.9 does not say whether `inheritFrom` is kept after expansion).
16. VOC 2.1 namespace table: "cc      https://creativecommons.org/ns#" and "dcterms http://purl.org/dc/terms/". The JSON-LD context (`"cc": "http://creativecommons.org/ns#"`, `"dct": ...`), the ontology ("@prefix cc: <http://creativecommons.org/ns#>") and the document's own identifiers (VOC 4.4.7 "Identifier:  http://creativecommons.org/ns#Attribution") use `http` and the prefix `dct`. Expanding `cc:Attribution` with the 2.1 table gives an IRI that is not the defined term. Choice: recorded (`namespace_table_vs_context`). Rating: possible specification defect (minor: wrong namespace IRI in the normative prefix table).

## Completion pass (December 2026)

A second pass finished the translation left by the first agent and checked the coverage file against the Lean code.

- `JsonLd.lean` did not compile: `context_name_mismatches` failed because `decide +kernel` could not reduce `String.splitOn`. `odrlLocal` is now defined by pattern matching on `String.toList` (the local part after `odrl:`), and the claim is proved unchanged. Added `vocNamespaces` and `namespace_table_vs_context` (VOC 2.1, Observation 16) and, in `Examples2.lean`, `Examples.ex33_reinherited` (Observation 15).
- All 13 parts were recompiled to object files one at a time in dependency order (Core, Normalise, Validity, Semantics, OntologyData, DocTerms, Vocab, VocabCheck1, VocabCheck2, Profile, JsonLd, Examples, Examples2), then the top-level `Odrl.lean`; each gave no output (zero errors, zero warnings). Command, per part `P`: `LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake env lean -j 1 --tstack=65536 -o .lake/build/lib/lean/Owl2Verify/SemWeb/Full/Odrl/P.olean -i .lake/build/lib/lean/Owl2Verify/SemWeb/Full/Odrl/P.ilean Owl2Verify/SemWeb/Full/Odrl/P.lean`.
- Every Lean name cited in the coverage table and in the Observations (212 names) was checked with `#check` against the compiled module. The table used file names as if they were namespaces (`Core.`, `Vocab.`, `VocabCheck1.`, `VocabCheck2.`, `JsonLd.`, `OntologyData.`, `DocTerms.`, `Profile.`, `Examples2.`); these were replaced by the real names. Three names did not exist and were corrected (`Rule.relations` and `Rule.functions` are fields of `RuleCore`; `coreProfileIri_eq` is not in a `Profile` namespace); cells that named whole files were replaced by declarations.
- Statuses re-read against the code: the IM row "4 Conformance" was wrong (IM 4 is the non-normative Privacy Considerations; conformance is IM 1.2) and was split into two rows; the ontology comparison was downgraded from full to simplified (tables extracted by script, SKOS collections not tabulated); rows translated from VOC Notes now say that the documents declare notes non-normative; a VOC 2.1 row was added.
- Each observation was re-checked against the saved specification text and now carries verbatim quotes. Corrections: Observation 14 cites the VOC change log ("Removed Set from disjoint Policy classes (Issue#280)"), not the IM one; Observation 6 is rated lower because both the VOC 3.2.1 note and the IM examples are non-normative under IM 1.2 / VOC 2.
- Forbidden constructs: `grep -n -E '\bsorry\b|^\s*axiom\b|native_decide|\bpartial\b|\bopaque\b|\bunsafe\b|implemented_by|@\[extern'` over `Odrl.lean` and `Odrl/*.lean` finds nothing.
- Axioms: `#print axioms` on all 73 theorems from a scratch file outside the repository: 70 use exactly `propext`, `Classical.choice`, `Quot.sound`; 3 (`Examples.ex30_not_void`, `context_size`, `coreProfileIri_eq`) use none. A sweep over all 321 theorem constants of the namespace found no other axiom.
- Counts checked by evaluation: 173 term entries in the vocabulary data, 234 ontology entries, 41 deprecated terms on both sides, 163 context terms, 51 actions (49 common), 32 left operands, 12 party functions.
