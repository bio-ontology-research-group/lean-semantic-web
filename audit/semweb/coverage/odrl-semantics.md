# ODRL Formal Semantics: Lean translation coverage

## Documents

| Document | Version / date | URL | Saved file |
|---|---|---|---|
| ODRL Formal Semantics | W3C ODRL Community Group draft (ReSpec `specStatus: "CG-DRAFT"`), not a W3C Recommendation; last change to `formal-semantics/index.html` in w3c/odrl is commit a8080595 of 2 December 2026 ("added the sentence on unknown values"); fetched 12 December 2026 | https://w3c.github.io/odrl/formal-semantics/ | `<scratch>/full/odrl-semantics/src/formal-semantics.html` (and `formal-semantics.rendered.txt`, the text without HTML comments) |
| ReSpec configuration | same commit | https://w3c.github.io/odrl/formal-semantics/config.js | `<scratch>/full/odrl-semantics/src/config.js` |
| Example test suite (policies, evaluation requests, states, compliance reports) | same commit | https://github.com/w3c/odrl/tree/master/formal-semantics/examples | `<scratch>/full/odrl-semantics/src/repo/examples/` |
| Draft ontology, SHACL shape and JSON-LD contexts (illustrative, "only illustrative" per the document) | same commit | https://github.com/w3c/odrl/tree/master/formal-semantics/ontology | `<scratch>/full/odrl-semantics/src/repo/ontology/` |

`<scratch>` is `<scratch>`. There is no errata page (Community Group draft). The translation follows the rendered document: text inside HTML comments (the section "General semantics of Rules", the life-cycle bullets of "Evaluation of Conditions (Duties)", the second A2 table, the appendix "Scenarios", the remark "Constraints directly defined at policy level are not directly considered") is not rendered and is not translated. Text marked "ODL VERSION TO BE DELETED ... END TO BE DELETED" is rendered and is translated, marked as such. The ODRL Information Model is translated in module `Odrl`, which is not imported; the small policy model needed here is defined locally (no definitions copied).

## Summary

- Items in the inventory: 70 rows.
- Status counts: full 52, simplified 11, parameter 4, omitted 0, informative 3.
- Lean: 1,613 lines in 5 files (`Owl2Verify/SemWeb/Full/OdrlSemantics.lean` and 4 parts under `Owl2Verify/SemWeb/Full/OdrlSemantics/`: Model 436, Semantics 424, Properties 211, Examples 522); 42 theorems (25 general, 17 on examples), no `example` declarations.
- All six worked examples of the document (A1, B1, C1, C2, A2, E42) and all eleven test-suite cases (A11, A12, A21, A22, B11, B12, C11, C12, C21, C22, C23) are checked by `decide +kernel`.
- Three most important limits:
  1. Whether an action belongs to the class regulated by a rule, collection membership, the satisfaction of constraints and refinements, and the instant of the evaluated action are parameters (`Oracle`); the document delegates them to the Information Model and to "real-world information". A concrete oracle (dates as numbers, decimals scaled by 100, operator semantics on numbers and strings) is used only for the examples.
  2. The policy-level result is "pending to be written" in the document; `policyResult` (conflict strategy for permit plus prohibit, Behaviour for neither) is this translation's reading. Violation of prohibitions and obligations exists only in text marked "TO BE DELETED"; it is translated, with "can no longer be performed" as a parameter.
  3. Obligation semantics is not given in the live text; activation and fulfilment are taken from the deleted text and from example E42 (simplified). Consequences and remedies are stored but have no semantics, as in the document.

## Coverage table

Status: full = translated as stated; simplified = translated with a stated reduction or the translation's reading; parameter = delegated to a field of `Oracle` or an argument; omitted = not translated. Lean names are in namespace `Owl2Verify.SemWeb.Full.OdrlSemantics`; the file is given in brackets (M = Model, S = Semantics, P = Properties, E = Examples).

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Abstract, Introduction | The evaluator computes over "a set of policies, a request and a certain state of the world" | `evaluate` [S] | full | one policy per call, as in "ODRL Evaluator" |
| Introduction | Objective: which rules are active; whether an action is permitted; which Prohibitions and Obligations are violated or fulfilled | `permissionActive`, `prohibitionActive`, `obligationActive`, `permittedBy`, `prohibitionDeonticLegacy`, `obligationDeontic` [S] | full | Active rules, permitted actions, and the deontic states of Prohibitions and Obligations; violation exists only in the text marked "TO BE DELETED", translated as `prohibitionDeonticLegacy` and `obligationDeonticLegacy` (Observation 10). |
| Introduction | Access-control and monitoring scenarios | `requestActionReport`, `performedActionReport`, `permittedBy`, `evaluate` [S] | full | Request scenario: only the answer (permitted or denied); monitoring scenario: performed actions in the state of the world give fulfilled or violated states. |
| Introduction | "This document does not contradict these documents, and its interpretation is subordinate to theirs" | - | informative | States how the document relates to the Information Model; no requirement on a translated object. |
| Document Conventions | Namespace prefix table (13 rows) | `prefixes`, `expand` [M] | full | `odrl-fs` is "to be defined" (Observation 13) |
| Terminology | Condition | `DutyRole.condition`, `DutyRole.ofProperty` [M] | full | |
| Terminology | Consequence | `DutyRole.consequence` [M] | full | |
| Terminology | Constraint | `ConstraintRole.constraint`, `ConstraintRole.ofProperty` [M] | full | |
| Terminology | Obligation | `DutyRole.obligation` [M] | full | |
| Terminology | Refinement (of Action, AssetCollection, PartyCollection) | `ConstraintRole.refinement`, `ActionSpec.refinement`, `EntitySpec.refinement` [M] | full | |
| Terminology | Remedy | `DutyRole.remedy`, `Prohibition.remedy` [M] | full | |
| (policy model) | Rules, actions, targets, assignees, constraints as read by the evaluator | `Constraint`, `Operator`, `Value`, `ActionSpec`, `EntitySpec`, `DutyBody`, `Duty`, `Permission`, `Prohibition`, `Policy` [M] | simplified | local model of what the document refers to; logical constraints and the rest of the Information Model are not modelled |
| ODRL Evaluator | Inputs: a Policy, a State of the World, an Evaluation Request, optional Behaviour | `evaluate` [S] | full | |
| ODRL Evaluator | Output: an Evaluation Report | `evaluate`, `PolicyReport` [S, M] | full | |
| ODRL Evaluator | "other ontologies and expressions can be used, but ... the results of the evaluation must be the same" | `AltEvaluator`, `AltEvaluator.sameResults`, `AltEvaluator.self_sameResults`, `AltEvaluator.agree` [P] | full | An evaluator over another representation conforms when its decoded output equals `evaluate`; conforming evaluators agree. |
| State of the World | SotW: "knowledge representing real-world information" | `SotW`, `SotW.performed`, `SotW.facts` [M] | simplified | performed actions, payments and plain facts only |
| State of the World | context | `ContextItem` [M] | simplified | |
| State of the World | Payment | `Payment`, `Payment.toAction` [M] | simplified | fields from the test suite's payments-ontology data |
| Evaluation Request | evaluatedAction, evaluatedParty, evaluatedTarget | `EvaluationRequest` [M] | full | party and target optional (Observation 12) |
| Evaluation Request | requestParameter; RequestParameter with describesFeature and value | `RequestParameter`, `EvaluationRequest.param` [M] | full | |
| Behaviour | Optional input for actions "neither permitted nor prohibited by the Policy input" | `Behaviour`, `Behaviour.ofOption`, `behaviour_irrelevant_when_decided` [M, P] | full | |
| Behaviour | open: "anything that is not prohibited is permitted" | `policyResult`, `open_not_prohibited_permitted` [S, P] | full | |
| Behaviour | closed: "anything that is not permitted is prohibited"; "the default value is closed" | `Behaviour.default`, `policyResult`, `closed_not_permitted_prohibited`, `behaviour_default` [M, S, P] | full | |
| Behaviour | "the behaviour input can have three values" | `Behaviour` | simplified | only two values are listed (Observation 1) |
| Evaluation Report | Action a complies with a Permission (is permitted by it) in state S | `permittedBy`, `permissionControl` [S] | full | |
| Evaluation Report | Action a complies with a Prohibition (is not prohibited by it) | `prohibitedBy`, `prohibitionControl` [S] | full | |
| Evaluation Report | Action a fulfils an Obligation (fulfilling action) | `obligationFulfilledBy`, `fulfillingAction` [S] | full | Defined by `obligationFulfilledBy` as in the obligation rows. |
| Evaluation Report | "Pending to be written": policy result and conflict (perm, prohibit, invalid (default)) | `ConflictStrategy`, `Policy.conflict`, `PolicyResult`, `policyResult` [M, S] | simplified | the translation's reading (Observation 2) |
| Evaluation Report | PolicyReport: created, policy, evaluationRequest, sotw, behaviour, result, ruleReport | `PolicyReport` [M], `evaluate` [S], `report_per_rule` [P] | full | result as in the row above |
| Evaluation Report | RuleReport: rule, constraintReport, activationState (inactive or active), actionReport | `RuleReport`, `ActivationState` [M] | full | |
| Evaluation Report | ConstraintReport: constraint, action, satisfactionState (satisfied or not-satisfied) | `ConstraintReport`, `SatisfactionState`, `mkConstraintReport`, `constraintReports` [M, S] | full | `action` is optional (no a2 to evaluate on) |
| Evaluation Report | PermissionReport: conditionReport per condition; controlState permitted / not-permitted | `RuleReportKind.permission`, `PermissionControl`, `permissionReport`, `permission_report_conditions` [M, S, P] | full | |
| Evaluation Report | ProhibitionReport: conditionReport "for every condition (duty) of the Permission"; controlState prohibited / not-prohibited | `RuleReportKind.prohibition`, `ProhibitionControl`, `prohibitionReport` [M, S] | simplified | the condition list is empty (Observation 3) |
| Evaluation Report | ConditionReport: fulfillingAction, deonticState (fulfilled or not-set) | `ConditionReport`, `DeonticState`, `conditionReport` [M, S] | full | |
| Evaluation Report | ActionReport: ruleAction, evaluatedAction, typeReport, targetReport, partyReport ("true or false"), refinementReport | `ActionReport`, `requestActionReport`, `performedActionReport`, `uncheckedActionReport` [M, S] | simplified | `Option Bool` to carry the tables' "-" (Observation 4) |
| (report) | Report for obligations (a RuleReport for every rule) | `RuleReportKind.obligation`, `obligationReport` [M, S] | simplified | the document defines no ObligationReport |
| Semantics of Policies | Agreement, Offer, Set and four non-normative subclasses; direct odrl:Policy instances are Sets | `PolicyType`, `PolicyType.understood` [M] | full | |
| Semantics of Policies | "A odrl:Set policy must be considered" | `considered`, `set_agreement_policy_considered` [S, P] | full | |
| Semantics of Policies | "An odrl:Offer policy must not be considered" | `considered`, `offer_not_considered`, `offer_evaluation` [S, P] | full | |
| Semantics of Policies | "An odrl:Agreement policy must be considered ... as any other odrl:Set policy" | `considered` [S] | full | tracing an Agreement to its Offer has no formal content |
| Semantics of Policies | Assertion, Privacy, Request, Ticket | `Oracle.considerNonNormative` [S] | parameter | the document says nothing about them |
| Semantics of Policies | "all values required to calculate the conditions are known" | `Oracle` [S] | parameter | total Boolean functions for class membership, collections, constraint and refinement satisfaction, request time |
| Semantics of Permissions | permitted-by (1): "The Permission is active on action a in state S" | `permittedBy`, `permittedBy_active` [S, P] | full | |
| Semantics of Permissions | permitted-by (2): "Action a belongs to the permitted class of actions" | `matchesRule`, `Oracle.belongsTo` [S] | parameter | the action hierarchy (`odrl:includedIn`) belongs to the Information Model |
| Semantics of Permissions | permitted-by (3): target equal, or contained in the target collection | `entityMatch`, `Oracle.inCollection` [S] | full | membership itself is a parameter |
| Semantics of Permissions | permitted-by (4): when the assignee is specified, party equal or contained | `assigneeMatch` [S] | full | unspecified assignee: "the permission is granted to any agent" (A1) |
| Semantics of Permissions | permitted-by (5): all refinements of action, target and assignee satisfied by "the action a, its target and its party" | `refinementsOk`, `entityRefinementsOk` [S] | full | satisfaction is a parameter |
| Semantics of Permissions | Permission active iff all Constraints satisfied by a and all Conditions "fulfilled or inactive"; otherwise inactive | `permissionActive`, `permission_unconstrained_active`, `inactive_conditions_do_not_block`, `active_unfulfilled_condition_blocks` [S, P] | full | |
| Semantics of Condition (Duty) | Condition active iff it has no Constraints or every Constraint is satisfied by a; otherwise inactive | `conditionActive`, `condition_no_constraints_active` [S, P] | full | |
| Semantics of Condition (Duty) | fulfilled-by (1): "The Condition (duty) is active" | `conditionFulfilledBy`, `conditionFulfilledBy_active` [S, P] | full | |
| Semantics of Condition (Duty) | fulfilled-by (2): an action a2 in S of the regulated class | `conditionCandidate`, `conditionFulfilled`, `conditionFulfilled_iff` [S, P] | full | |
| Semantics of Condition (Duty) | fulfilled-by (3): "a2, is performed before the evaluated action a" | `performedBefore`, `Oracle.requestTime`, `conditionFulfilledBy_before` [S, P] | full | instant of a is a parameter (Observation 14) |
| Semantics of Condition (Duty) | fulfilled-by (4): assets of a2 "exactly those specified in the target of the Condition and its refinements" | `exactlyMatches` [S] | simplified | reading for collections (Observation 8) |
| Semantics of Condition (Duty) | fulfilled-by (5): parties of a2 exactly the assignee and its refinements | `exactlyMatches` [S] | simplified | as above |
| Semantics of Condition (Duty) | fulfilled-by (6): all action refinements satisfied by a2 | `conditionFulfilledBy`, `Oracle.refinementSatBy` [S] | full | |
| Semantics of Condition (Duty) | "An active Condition that is not fulfilled is not-set" | `conditionDeontic`, `fulfillingAction` [S] | full | inactive case not stated (Observation 7) |
| Semantics of Condition (Duty) | "A Condition (Duty) may include a odrl:consequence" | `Duty.consequence` [M] | informative | A permission (MAY) with no semantics given; the field `Duty.consequence` stores it. |
| Evaluation of Constraints | Example A1 (constrained permission), cases A1-1, A1-2 | `policyA1`, `a1_table`, `a1_suite`, `a1_behaviour` [E] | full | |
| Evaluation of Refinements | Example B1 (refined action), cases B1-1, B1-2 | `policyB1`, `b1_table`, `b1_always_active` [E] | full | |
| Evaluation of Conditions (Duties) | Example C1 (conditioned permission), cases C1-1, C1-2, and its explanation | `policyC1`, `c1_table`, `c1_payment_after_play`, `c1_other_payer` [E] | full | a2 "true, true, true" cell differs (Observation 5) |
| Evaluation of Conditions (Duties) | Example C2 (condition with constraints), cases C2-1, C2-2, C2-3 | `policyC2`, `c2_days`, `c2_table`, `c2_suite` [E] | full | two table cells differ (Observations 5, 6) |
| Semantics of Prohibitions | prohibited-by: active; class; target; assignee when specified; refinements "satisfied by the action a" | `prohibitedBy`, `matchesRule`, `prohibitedBy_active` [S, P] | full | refinements read as for permissions (Observation 9) |
| Semantics of Prohibitions | Prohibition active iff all Constraints satisfied by a | `prohibitionActive`, `prohibition_unconstrained_active` [S, P] | full | |
| Semantics of Prohibitions | "A Prohibition may include a odrl:remedy" | `Prohibition.remedy` [M] | informative | A permission (MAY) with no semantics given; the field `Prohibition.remedy` stores it. |
| Semantics of Prohibitions (TO BE DELETED) | active iff Constraints satisfied; violation when the regulated action is performed; not-set / violated | `prohibitionRegulates`, `prohibitionDeonticLegacy`, `prohibition_legacy_only_active` [S, P] | full | translated although marked for deletion |
| Evaluation of a prohibition with constraints | Example A2, cases A2-1, A2-2 | `policyA2`, `a2_table`, `a2_policy`, `a2_legacy` [E] | full | |
| Sematics of Obligations | "An obligation, in order to be evaluated, MUST have one assignee property value of type Party" | `obligationEvaluable`, `obligation_needs_assignee` [S, P] | full | |
| Sematics of Obligations (TO BE DELETED) | active iff constraints satisfied; fulfilled / violated ("can no longer be performed") / not-set | `obligationActive`, `obligationDeonticLegacy` [S] | parameter | "can no longer be performed" is the argument `stillPerformable` |
| Sematics of Obligations | Obligation evaluation (E42: "always active. If the obliged action is performed then the obligation is fulfilled"); "may include an odrl:consequence" | `obligationFulfilledBy`, `obligationDeontic`, `obligation_unconstrained_active`, `Duty.consequence` [S, P, M] | full | Live text: must have one assignee (`obligationEvaluable`); Example E42 (always active, fulfilled by the obliged action); text "TO BE DELETED" as `obligationDeonticLegacy`; "may include a consequence" is stored in `Duty.consequence` (Observation 11). |
| Evaluation of an obligation without constraints | Example E42, cases E42-1, E42-2 | `policy42`, `e42_table`, `e42_legacy` [E] | full | |

References and acknowledgements carry no formal content and have no rows.

## Validation

- Document tables, checked cell by cell for the activation, satisfaction, deontic and control states and the "class, target, assignee" triples: A1-1, A1-2 (`a1_table`), B1-1, B1-2 (`b1_table`), C1-1, C1-2 (`c1_table`), C2-1, C2-2, C2-3 (`c2_table`), A2-1, A2-2 (`a2_table`), E42-1, E42-2 (`e42_table`). Three cells disagree and are not asserted as the table states; the checks assert this model's value and the coverage file records the cell (Observations 5, 6).
- Document statements: "2025-07-29 (it is Tuesday)", "2025-08-03 (it is Sunday)" (`c2_days`); "the Permission is always active because it has neither Constraints nor Conditions" (`b1_always_active`, general form `permission_unconstrained_active`); "condition:1 does not have Constraints, so it is never inactive" (`condition_no_constraints_active`); the C2 explanation on inactive and unfulfilled Conditions (`inactive_conditions_do_not_block`, `active_unfulfilled_condition_blocks`); payment must come before the play (`c1_payment_after_play`); another party may pay (`c1_other_payer`); an Offer is not considered (`offer_a1`, `offer_evaluation`).
- Test suite: inputs of all eleven cases are encoded (requests with the suite's times and resolutions 1000 and 1300, state C12/C23 payment). The full A11 compliance report's rule report is compared as a whole (`a1_suite`, with `report:not-checked` as `none`); C21/C22/C23 activation and result through `evaluate` (`c2_suite`); the other cases' states through `a1_table`, `b1_table`, `c1_table`, `a2_table`. These agree with the suite's compliance reports except in the same cells as Observations 5 and 6: the suite's C12 and C23 reports give target and party `true` for a2 (here `none`), and its C22 report gives the refinement as `report:not-checked` (here not-satisfied).
- Text "TO BE DELETED": `a2_legacy` (violated / not-set / inactive), `e42_legacy`.
- Behaviour: `a1_behaviour`, `a2_policy` and the general `closed_not_permitted_prohibited`, `open_not_prohibited_permitted`, `behaviour_irrelevant_when_decided`.
- Axioms: every theorem listed above depends only on `propext`, `Classical.choice`, `Quot.sound` (`c2_days` on none), checked with `#print axioms` in a scratch file.
- There is no earlier fragment module or audit report for this document, so no earlier finding is restated.

## Stated claims not proved

- "This document does not contradict these documents [the ODRL Information Model and Vocabulary], and its interpretation is subordinate to theirs": not checked against module `Odrl`.
- "in order to ensure interoperability between different systems, the results of the evaluation must be the same" (across representations of the State of the World, request and report): not formalised.
- "The crucial point is that given these values, all ODRL Evaluators should agree" appears only inside an HTML comment and is not a rendered claim; the translation is deterministic for a fixed `Oracle`, which is the formal counterpart.

## Observations

1. "In this case, the behaviour input can have three values:" followed by only "open" and "closed" (section Behaviour). Choice: two values, closed by default. The test-suite README instead lists "default, close, or open". Possible defect in normative text.
2. "result: pending to be written" and "Pending to be written: the result of evaluating an ODRL policy which may contain one or more rules ... and a property “conflict” (with possible values perm, prohibit, invalid (default))" (Evaluation Report). The Behaviour section relies on "neither permitted nor prohibited by the Policy input", which is therefore undefined. Choice: `policyResult` as described in the Summary. Narrow (the document marks the gap itself).
3. ProhibitionReport: "conditionReport: a ConditionReport for every condition (duty) of the Permission" (Evaluation Report). A Prohibition has no Conditions (it has remedies); the line repeats the PermissionReport text. Choice: empty list. Possible defect in normative text.
4. ActionReport: "typeReport ... targetReport ... partyReport: the result of the evaluation of the party, it can be true or false" (Evaluation Report), while the document's tables write "-" (for example "true, true, -" in A1) and the test suite writes `"report:partyReport": "report:not-checked"`. Choice: `Option Bool`, `none` for "-". Narrow (examples, test suite).
5. Tables C1-2 and C2-3: "Satisfaction of class, target, assignee by action a2" is "true, true, true", but condition:1 specifies neither target nor assignee, and the text makes those clauses conditional ("If a target object of the Condition is specified ..."). Choice: report "true, -, -"; the deontic and control results agree with the table. Narrow (example).
6. Table C2-2 gives the refinement cell as "-" for an active Condition with no payment in the state, while table C1-1 gives "not-satisfied" in the same situation. Choice: not-satisfied (C1-1). Narrow (example).
7. "An active Condition that is not fulfilled is not-set" (Semantics of Condition (Duty)) gives no deontic state for an inactive Condition; table C2-1 shows not-set. Choice: not-set. Narrow (ambiguity).
8. "If a target object of the Condition is specified, the assets involved in action a2 are exactly those specified in the target of the Condition and its refinements" (Semantics of Condition (Duty)), whereas permissions and prohibitions use "equal to ... or it is contained in the collection". For a collection target, "exactly those specified" can mean all members or only members. Choice: single asset: exactly that asset; collection: a non-empty set of members satisfying the refinements. Narrow (ambiguity).
9. Prohibitions: "All the refinements ... related to the regulated action, to the regulated target, and to the regulated assignee are satisfied by the action a" versus permissions: "... satisfied by the action a, its target and its party" (Semantics of Prohibitions / Permissions). Choice: the same check for both. Narrow (ambiguity).
10. The Introduction says the evaluator determines "which Prohibitions and Obligations have been violated or fulfilled", but the live text defines no violation; only paragraphs marked "ODL VERSION TO BE DELETED" do ("violated when the regulated action with all refinements satisfied has been performed"; for obligations "violated when the regulated action ... can no longer be performed"). Choice: translate the deleted text as separate definitions, with "can no longer be performed" as a parameter. Possible defect in normative text.
11. "An obligation, in order to be evaluated, MUST have one assignee property value of type Party" is the only live rule for obligations; activation and fulfilment come from the example E42 ("The Obligation is always active. If the obliged action is performed then the obligation is fulfilled") and the deleted text. Choice: active iff constraints satisfied; fulfilled by a performed action of the class, by exactly the assignee, with target and refinements. Narrow (ambiguity).
12. "An Evaluation Request MAY represent a formal description of an action to be evaluated and it contains the following properties: evaluatedAction ... evaluatedParty ... evaluatedTarget" (Evaluation Request), while the test-suite requests B11 and B12 have no evaluatedParty and the draft SHACL shape has `sh:minCount 0` for party and target. Choice: party and target optional. Narrow (test suite, schema).
13. Prefix table: "odrl-fs | to be defined"; the draft ontology uses `https://w3id.org/odrl-fs#`, while the test suite uses `https://w3id.org/force/sotw#` and the temporary report namespace `http://example.com/report/temp/`. Choice: `odrl-fs` left empty. Narrow (ontology file, test suite).
14. "Such an action, a2, is performed before the evaluated action a" (Semantics of Condition (Duty)): the Evaluation Request has no property for the instant of a; the test suite supplies it as a request parameter describing `sotw:CurrentXSDDateTime`. Choice: `Oracle.requestTime`. Narrow (ambiguity).
15. Examples A1 and A2 compare the right operand `{ "@value": "2018-01-01", "@type": "xsd:date" }` with the date-time of the evaluated action ("2017-12-19T15:00:00"); in XML Schema, date and dateTime values are of different primitive types and not ordered against each other. Choice: a date is the instant at the start of the day. Narrow (example).
16. Test-suite requests B11 and B12 give the resolution as `"value" : { "@id" : "1000", "@type" : "xsd:integer" }`, which JSON-LD does not read as a typed literal (`@id` with `@type`). Choice: the number 1000 (and 1300). Narrow (test suite).
17. Example C1: "its beneficiary is the assigner of the permission party:sony", but the beneficiary (`odrl:compensatedParty`) is not among the fulfilment conditions of a Condition. Choice: the payee is recorded as a feature and not checked. Narrow (example).
