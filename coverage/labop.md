# LabOP 1.0.0-alpha: Lean translation coverage

## Document

- **Laboratory Open Protocol language (LabOP) Version 1.0.0-alpha**, LaTeX source, repository
  Bioprotocols/labop-specification, commit 8bde3ce (16 January 2023), cloned 2026-12-19. The
  document built by `labop.tex`: §1 Purpose, §2 Conventions, §3 SBOL Imports, §4 Imported UML
  Classes, §5 LabOP Data Model, §6 Serialization. Section numbers are those the LaTeX source
  produces (`secnumdepth` 5). The repository also holds a PDF snapshot of an older version
  ("PAML", 11 October 2021) and two source files that `labop.tex` does not include; these were
  not translated.
- The diagrams are PDF files generated from Graphviz sources in the same repository; the sources
  were read (inheritance arrows, association arrows with cardinalities).

How to obtain the sources, and the scripts that extract the class tables: `labop/README.md`.

## Summary

- 243 normative items: 225 full, 8 simplified, 5 parameter, 5 omitted. A further 9 rows are
  informative.
- Lean: 2,219 lines in 9 files (`LeanSemanticWeb/Specs/LabOp.lean` and
  `LeanSemanticWeb/Specs/LabOp/{Basic,Model,Tables,Imports,Uml,Execution,Examples,DefectProofs}.lean`);
  39 theorems and 25 examples, all kernel-checked. No `sorry`, `axiom`, `native_decide`,
  `partial`, `opaque`, `unsafe`. The axiom check over the namespace reports 0 forbidden axioms.
- `Tables.lean` is generated from the LaTeX source (63 class descriptions, 79 property
  statements); `Examples.table_sizes`, `class_ids_unique`, `parents_described` and
  `specializations_match_parents` check it against the text.
- No other module is imported.

## Inventory

| Section | Items | Status | Lean |
|---|---|---|---|
| 1 Purpose | requirements on the language, scope | informative | - |
| 2.1 | the RFC 2119 key words and their levels | full | `Level`, `keywordLevel`, `levelOf` |
| 2.2 | classes dictate the type and form of data | full | `objOk`, `docOk` |
| 2.2 | five cardinalities (1, 0..1, 0..*, 1..*, n..*) | full (5) | `Card.required`, `.optional`, `.zeroOrMore`, `.oneOrMore`, `.atLeast`, `Card.admits` |
| 2.2 | shared and composite aggregation | full | `Aggregation` |
| 2.2 | a composite value MUST NOT exist independently of its owner | parameter (which properties are composite) | `childrenPresent` |
| 2.2 | each composite value is the value of one such property (REQUIRED); no duplication (SHOULD NOT) | parameter; simplified (one check for both) | `childrenUnique` |
| 2.2 | inheritance of properties; abstract classes | full; simplified (the classes the text calls abstract, as the diagram sources mark none) | `allProps`, `isA`, `abstractInText` |
| 2.3 | naming of classes and properties, `name`/`hasName` | informative (4); checked as LABOP-15, 16 | - |
| 3.1 | association values refer to objects of the class at the tip | full | `valueFits`, `propOk` |
| 3.1 | URIs globally unique | simplified (within a document) | `Doc.urisUnique` |
| 3.1 | compliant URIs RECOMMENDED | full | `compliantTopLevelUri` |
| 3.1 | TopLevel URL pattern; no TopLevel URL a prefix of another; child URL pattern, recursive | full (3; rule 2 in two readings) | `topLevelUrl`, `prefixConflictLiteral`, `prefixConflictPath`, `prefixFree`, `childUrl`, `nestedChildUrl`, `childUrlsOk` |
| 3.1.1 | compliant pattern; namespace as domain/root; child pattern; counter | full (4) | `compliantTopLevelUri`, `namespaceOf`, `compliantChildUri`, `nextCounter` |
| 3.2 | LabOP, UML and other namespaces; MUST NOT use the LabOP namespace for anything else | full (4) | `labopNS`, `umlNS`, `sbolNS`, `provNS`, `omNS`, `ClassId.uri`, `labopNamespaceUseOk` |
| 3.3 | five primitive types; literal; URI | full (3) | `Prim`, `Prim.datatype`, `Value`, `Value.isLiteral` |
| 3.4 | most specific type; LabOP properties on LabOP objects; disjointness; no two disjoint types; redundant types NOT RECOMMENDED; same rules for the other namespaces | full (6; disjointness in two readings) | `hasMostSpecificType`, `labopPropsOnLabopObjects`, `disjointLiteral`, `disjointIntended`, `typesOk`, `redundantTypes` |
| 3.5 | closure assumption; children in the same document | full; parameter | `Doc.holds`, `childrenPresent` |
| 3.5 | four rules of fragmentation and composition | full (3); parameter (rule 1) | `subDocument`, `SubsetClosed`, `compose`, `mayMerge`, `differentVersions` |
| 3.6.1 | six properties of Identified | full (6) | `sbolIdentified` |
| 3.6.1 | displayId REQUIRED for URLs; its characters | full; simplified (ASCII letters and digits, URL = http or https) | `displayIdOk`, `validDisplayId`, `isUrl` |
| 3.6.1 | tools SHOULD display displayId or URI when the name is missing | omitted (user interface) | - |
| 3.6.2 | TopLevel never nested; the list of TopLevel classes; hasNamespace REQUIRED and a prefix of the URL; hasAttachment | full (5) | `isTopLevelClass`, `topLevelClassesStated`, `sbolTopLevel`, `namespaceOk` |
| 3.6.3 | eight properties of Component | full (8) | `sbolComponent` |
| 3.6.3 | role terms consistent with the type | omitted (needs the external ontologies) | - |
| 3.7.1 | four properties of prov:Activity; start time requires end time | full (5) | `provActivity`, `activityTimesOk`, `startNeedsEnd` |
| 3.7.2 | two properties of Association | full (2) | `provAssociation` |
| 3.7.3 | agents "should be annotated with additional information" | omitted (not specific) | `provAgent` |
| 3.8.1 | three properties of om:Measure | full (3) | `omMeasure` |
| 3.8.1 | type RECOMMENDED from SBO | omitted (external ontology) | - |
| 3.9 | ontology term URIs SHOULD come from identifiers.org | omitted (external registry) | - |
| 4 | 49 class descriptions: parent and specializations | full (49) | `umlClasses`, one definition per class in `Tables.lean` |
| 4 | 55 property statements | full (55) | the same definitions; `propOk` |
| 4.7.1 | edge counts of FinalNode, ForkNode, JoinNode, MergeNode, DecisionNode; decisionInputFlow is an incoming edge | full (6) | `finalNodeOk`, `forkNodeOk`, `joinNodeOk`, `mergeNodeOk`, `decisionNodeOk`, `decisionInputFlowOk`, `controlNodesOk` |
| 4.6 | ordered values | simplified (the section has no text; index and value read off) | `orderedValues` |
| 4 | behaviour of tokens | informative here (each description refers to UML 2.5.1) | - |
| 5 | 14 class descriptions: parent and specializations | full (14) | `labopClasses` |
| 5 | 24 property statements | full (24) | the same definitions |
| 5.3 | exactly one type value names a Behavior | parameter (which URIs are Behaviors) | `behaviorTypeOk` |
| 5.3 | times SHOULD be recorded; agent SHOULD be recorded; values only added | full (3) | `timesCardOk`, `agentRecorded`, `grows`, `inProgress`, `recordOk` |
| 5.3 | every non-optional parameter has a value; unlisted parameters have none | parameter (which parameters are non-optional); full | `requiredParametersOk`, `valuesOf` |
| 5.3 | materials consolidated (SHOULD, SHOULD NOT) | full (2) | `consolidated`, `consolidate` |
| 5.3 | meaning of completedNormally | informative | `completedCardOk` |
| 5.3.1, 5.7, 5.7.1 | what the records mean | informative (2); the coherence they suggest is `traceCoherent`, `flowsConsumedOnce` | `NodeExecRecord`, `FlowLink`, `protocolAgreesWithType` |
| 5.6 | value MUST be set on an ObjectFlow, MUST NOT on a ControlFlow | full (2) | `flowProseOk`, `flowTableOk`, `flowNamesEdge` |
| 5.8.1 | full and empty wells | simplified (contents position by position; the property is one string) | `Contents`, `contentsOk` |
| 5.8.2 | mask dimensions MUST equal the source's; dimensions not reduced | simplified (explicit dimensions and flattened Boolean array; the format is undecided) | `Samples`, `Samples.dims`, `Samples.wellFormed`, `Samples.included` |
| 5.8.2 | composition of masks; commutative and idempotent | full (2), proved | `mask_composition`, `mask_commutative`, `mask_idempotent` |
| 5.9 | data dimensions MUST equal the samples' | simplified (explicit dimensions) | `sampleDataOk` |
| 6 | libraries SHOULD support four formats; tools at least one | full (2) | `Format`, `libraryFormatsOk`, `toolFormatsOk` |

## Limits

- Lexical validity of URIs and of the XML Schema datatypes is not modelled.
- A reference to an object outside the document is accepted without a type check, as §3.5
  allows documents that do not contain the TopLevel objects they refer to.
- The parents of Component, prov:Activity, Association, Agent and om:Measure are taken from
  SBOL 3, because §3 does not state them (LABOP-34).
- The token semantics of activities is UML's and is not translated; only the structural
  statements of §4.7.1 are.
- §5.3, §5.6 and §5.7 are stated on records (`ExecRecord`, `FlowRecord`, `NodeExecRecord`), not
  derived from documents by a function.

## Observations

The observations made during translation are the defects LABOP-1 to LABOP-36 of
[`../defects/labop.md`](../defects/labop.md).
