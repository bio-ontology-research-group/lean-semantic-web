# PROV-N: The Provenance Notation (with PROV-SEM, PROV-Dictionary, PROV-Links): Lean translation coverage

## Documents

| Document | Status and date | URL | Saved copy |
|---|---|---|---|
| PROV-N: The Provenance Notation | W3C Recommendation, 30 April 2013 | https://www.w3.org/TR/2013/REC-prov-n-20130430/ (https://www.w3.org/TR/prov-n/) | `semweb-audit-scratch/full/prov-n/src/prov-n.html`, `prov-n.txt` |
| PROV-N grammar file (informative, "grouping all productions for convenience of programmers") | with the Recommendation | https://www.w3.org/TR/prov-n/grammar.txt | `src/grammar.txt` |
| Semantics of the PROV Data Model (PROV-SEM) | W3C Working Group Note, 30 April 2013 (a Note, not a Recommendation) | https://www.w3.org/TR/2013/NOTE-prov-sem-20130430/ | `src/prov-sem.html`, `prov-sem.txt` |
| PROV-Dictionary: Modeling Provenance for Dictionary Data Structures | W3C Working Group Note, 30 April 2013 | https://www.w3.org/TR/2013/NOTE-prov-dictionary-20130430/ | `src/prov-dictionary.html`, `.txt` |
| PROV-Links: Linking Across Provenance Bundles | W3C Working Group Note, 30 April 2013 | https://www.w3.org/TR/2013/NOTE-prov-links-20130430/ | `src/prov-links.html`, `.txt` |
| PROV errata | W3C errata page (read 2026-12-11) | https://www.w3.org/2011/prov/errata.html | `src/prov-errata.html`, `.txt` |
| SPARQL 1.0 Query Language (for the terminals PROV-N borrows: IRI_REF, LANGTAG, STRING_LITERAL2/LONG2, ECHAR, WS, PN_CHARS_*) | W3C Recommendation, 15 January 2008 | https://www.w3.org/TR/2008/REC-rdf-sparql-query-20080115/ | `semweb-audit-scratch/full/prov/complete/src/sparql-2008.txt` (copy made by an earlier audit) |

All saved copies are under `<scratch>/full/prov-n/src/` unless noted; downloaded 2026-12-11.
The errata page has one PROV-N erratum (n-1: the `xsd` namespace in Table 1 should be
`http://www.w3.org/2001/XMLSchema#`) and none for PROV-SEM, PROV-Dictionary or PROV-Links.

Definitions copied (not imported) from existing modules: the SPARQL character classes
`PN_CHARS_BASE`, `PN_CHARS_U`, `PN_CHARS` and the hex test, from
`Owl2Verify/SemWeb/Full/Prov/DmExtra.lean`; the shape of the PROV-DM statements (which positions
are optional) follows `Owl2Verify/SemWeb/Full/Prov/Dm.lean`.  No `Owl2Verify/SemWeb/Full/` module
is imported.

Lean files (namespace `Owl2Verify.SemWeb.Full.ProvN`):
`Owl2Verify/SemWeb/Full/ProvN.lean` and the parts `ProvN/Lexical.lean`, `Syntax.lean`, `Parser.lean`,
`Abstract.lean`, `Examples1.lean`, `Examples2.lean`, `Examples3.lean` (PROV-N), `Sem.lean`, `SemRules.lean`, `SemRules2.lean` (PROV-SEM),
`Dictionary.lean`, `DictionaryOnto.lean` (PROV-Dictionary sections 5 and 6, PROV-Links section 4), `Links.lean`.

## Summary

- Items: 167 rows (PROV-N 86, PROV-SEM 52, PROV-Dictionary 21, PROV-Links 8): full 154,
  simplified 3, parameter 7, omitted 1, informative 2.
- Lean: 13 files plus the top file, 5,876 lines (largest part 1,019 lines); 228 theorems, 0 `example`s;
  every check is a theorem.
- Three most important limits:
  1. PROV-SEM's soundness and weak-completeness theorems (Theorem 39, Lemma 40, Theorem 41) are
     stated with PROV-CONSTRAINTS validity as a parameter and not proved; the model construction
     of §6.2 is not translated.  Soundness is proved rule by rule for all 17 inferences (5-21)
     and for all 35 constraints (22-56), each in the form stated (Constraint 23's derivation clause
     and the derivation clauses of Constraint 50 are false as printed and are proved in the form
     that holds, Observations 22 and 29).
  2. Several definitions of PROV-SEM had to be read against their letter (argument orders,
     Semantics 21, 27, 32, the Component 8 union, Axioms 32-33); the reading chosen is recorded at
     each place and in Observations 13-22.
  3. PROV-N lexical matters the Recommendation leaves open are fixed by choice: white space between
     any two tokens, longest-match tokenisation, `\u` escapes decoded before parsing, DATETIME
     from the informative grammar file, `prov`/`xsd` predeclared; relative IRI resolution is not
     done (namespace IRIs are kept as written).  PROV-Dictionary rules are checked on ground
     instances with syntactic equality, not proved.

## Coverage table

### PROV-N (Recommendation)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.2 | Compliance: all sections normative except App. A, B, C.2; tables normative; examples informative; productions normative, grammar file informative | `informativeParts` | full | data |
| 1.4 | Notational conventions: prefixes `prov`, `xsd`, `ex`, ... (Table 1) | `provNamespace`, `xsdNamespace`, `xsdNamespaceAsPublished` | full | both the published and the erratum n-1 namespace for xsd |
| 2.1 | Functional-style syntax: predicate name, parenthesised arguments | `Parser.lean` (all expression parsers) | full | |
| 2.2 | EBNF notation; terminals in upper case; whitespace and comments between tokens | `ws`, `tok`, `kw`, `boundary` | full | The document never says where white space may occur; translated as between any two tokens (Observation 9). |
| 2.3 | [1] document | `document`, `parseDocument`, `recogniseDocument` | full | |
| 2.3 | [2] expression (18 alternatives, in the order printed) | `expression`, `Expression` | full | ordered choice; an unprefixed `entity(...)` etc. that fails the specific production may still parse as [49] (Observation 10) |
| 2.4 | Optional terms: marker `-`, optional identifier with `;`, optional attribute list, rules for omitting trailing optional terms | `IdOrMarker`, `TimeOrMarker`, `optionalIdentifier`, `identifierOrMarker`, `timeOrMarker` | full | |
| 2.4 | [10] optionalIdentifier | `optionalIdentifier` | full | |
| 2.4 | [11] identifierOrMarker | `identifierOrMarker` | full | |
| 2.5 | [4] optionalAttributeValuePairs | `optionalAttributeValuePairs` | full | |
| 2.5 | [5] attributeValuePairs | `attributeValuePairs` | full | |
| 2.5 | [6] attributeValuePair | `attributeValuePair`, `AttributeValuePair` | full | |
| 2.5 | [27]-[32] eIdentifier ... cIdentifier | `qname` | full | all are `identifier` |
| 2.5 | [33]-[37] e/a/ag/g/uIdentifierOrMarker | `identifierOrMarker` | full | |
| 2.6 | Comments `//` to end of line and `/* ... */` | `skipWS`, `skipWSMode`, `comment_checks`, `comments_as_whitespace` | full | |
| 3.1.1 | [3] entityExpression | `entityExpression` | full | |
| 3.1.2 | [7] activityExpression | `activityExpression` | full | |
| 3.1.2 | [8] timeOrMarker | `timeOrMarker` | full | |
| 3.1.3 | [9] generationExpression | `generationExpression` | full | |
| 3.1.4 | [12] usageExpression | `usageExpression` | full | |
| 3.1.5 | [13] communicationExpression | `communicationExpression` | full | |
| 3.1.6 | [14] startExpression | `startExpression` | full | |
| 3.1.7 | [15] endExpression | `endExpression` | full | |
| 3.1.8 | [16] invalidationExpression | `invalidationExpression` | full | |
| 3.2.1 | [17] derivationExpression | `derivationExpression` | full | |
| 3.2.2 | Revision MUST be a derivation with `prov:type='prov:Revision'` | `Stmt.isRevision` | full | |
| 3.2.3 | Quotation MUST be a derivation with `prov:type='prov:Quotation'` | `Stmt.isQuotation` | full | |
| 3.2.4 | Primary source MUST be a derivation with `prov:type='prov:Primary-Source'` | `Stmt.isPrimarySource` | parameter | spelling is a parameter; default `PrimarySource` as in Table/Example 22 (Observation 5) |
| 3.3.1 | [18] agentExpression | `agentExpression` | full | |
| 3.3.1 | Person, Organization, SoftwareAgent MUST be agents with `prov:type` | `Stmt.isAgentOfType` | full | |
| 3.3.2 | [19] attributionExpression | `attributionExpression` | full | |
| 3.3.3 | [20] associationExpression | `associationExpression` | full | |
| 3.3.3 | Plan MUST be an entity with `prov:type='prov:Plan'` | `Stmt.isEntityOfType` | full | |
| 3.3.4 | [21] delegationExpression | `delegationExpression` | full | |
| 3.3.5 | [22] influenceExpression | `influenceExpression` | full | |
| 3.4.1 | [23] bundle (bundle constructor; namespace declarations; no nesting) | `bundle`, `Bundle`, `bundles_not_nested` | full | |
| 3.4.2 | Bundle type: entity with `prov:type='prov:Bundle'` | `Stmt.isEntityOfType` | full | |
| 3.5.1 | [24] alternateExpression | `alternateExpression` | full | |
| 3.5.2 | [25] specializationExpression | `specializationExpression` | full | |
| 3.6.1 | Collection / EmptyCollection MUST be entities with `prov:type` | `Stmt.isEntityOfType` | full | |
| 3.6.2 | [26] membershipExpression | `membershipExpression` | full | |
| 3.7.1 | [38] identifier | `qname` | full | |
| 3.7.1 | [52] QUALIFIED_NAME | `readQName`, `isQualifiedName`, `qnames_accepted`, `qnames_rejected` | full | |
| 3.7.1 | [53] PN_LOCAL | `isPNLocal`, `isPNLocalUnits` | full | |
| 3.7.1 | [54] PN_CHARS_OTHERS | `othersChars`, `LUnit` | full | |
| 3.7.1 | [55] PN_CHARS_ESC | `escChars` | full | |
| 3.7.1 | [56] PERCENT | `LUnit.pct` | full | |
| 3.7.1 | [57] HEX | `isHex` | full | |
| 3.7.1 | PN_PREFIX, PN_CHARS_BASE, PN_CHARS_U, PN_CHARS (SPARQL [95]-[99]) | `isPNPrefix`, `pnCharsBase`, `pnCharsU`, `pnChars` | full | copied from Prov/DmExtra.lean |
| 3.7.1 | "a QUALIFIED_NAME's prefix MUST be a declared namespace"; the local part after unescaping is concatenated | `QName.toIRI`, `QName.resolves`, `unescapeLocal`, `unescape_example37` | full | |
| 3.7.1 | Maximal munch / longest QUALIFIED_NAME, `//` starts a comment | `nameSpan`, `longestQName` | full | Tokenisation is not stated normatively; translated as longest match (Observation 10). |
| 3.7.2 | [39] attribute | `attributeValuePair` | full | |
| 3.7.2 | Table 2: reserved attributes `prov:label`, `prov:location`, `prov:role`, `prov:type`, `prov:value` and the expressions they may occur in | `reservedAttributes`, `Stmt.table2Ok`, `table2_examples_1` to `_3`, `table2_attributes` | full | |
| 3.7.3 | [40] literal | `literal`, `Literal` | full | |
| 3.7.3 | [41] typedLiteral | `literal` | full | |
| 3.7.3 | [42] datatype | `literal` | full | |
| 3.7.3 | [43] convenienceNotation | `literal` | full | |
| 3.7.3 | [58] STRING_LITERAL (SPARQL STRING_LITERAL2, STRING_LITERAL_LONG2, ECHAR) | `stringLiteral`, `scanString2`, `scanStringLong2`, `echarValue`, `string_checks` | full | |
| 3.7.3 | [60] INT_LITERAL | `intLiteral`, `scanInt` | full | |
| 3.7.3 | [61] QUALIFIED_NAME_LITERAL | `qnameLiteral` | full | |
| 3.7.3 | [62] DIGIT | `isDigit` | full | |
| 3.7.3 | LANGTAG (SPARQL [76]) | `langTag`, `langTagAuto`, `langtag_checks` | full | |
| 3.7.3 | Sugar: STRING_LITERAL, INT_LITERAL, QUALIFIED_NAME_LITERAL are xsd:string, xsd:int, prov:QUALIFIED_NAME | `Literal.toValue` | full | normative xsd:int used (Observation 6) |
| 3.7.3 | Note: in a convenienceNotation a tokenizer should prefer INT_LITERAL over QUALIFIED_NAME | `literal`, `extensibilityArgument` | full | |
| 3.7.3.1 | Reserved type values (prov:Bundle ... prov:Revision) | `reservedTypeValues` | full | |
| 3.7.3.2 | [44] time; xsd:dateTime lexical form | `time`, `scanDateTime`, `isXsdDateTime`, `datetime_checks`, `xsd_datetime_checks` | full | DATETIME from the informative grammar file (Observation 7), and the "xsd:dateTime" requirement as the calendar and range checks of XML Schema 1.1 (month, day of month with leap years, hour 24:00:00, offsets up to 14:00). |
| 3.7.4 | [45] namespaceDeclarations | `namespaceDeclarations` | full | |
| 3.7.4 | [46] namespaceDeclaration | `namespaceDeclaration` | full | |
| 3.7.4 | [47] defaultNamespaceDeclaration | `defaultNamespaceDeclaration` | full | |
| 3.7.4 | [48] namespace (IRI_REF, SPARQL [70]) | `iriRef`, `scanIri`, `iriRefChar` | full | |
| 3.7.4 | [59] PREFX ::= PN_PREFIX (grammar file only) | `pnPrefix` | full | not in the normative text |
| 3.7.4 | Scoping: declarations at document level apply to the document; in a bundle to the bundle; a bundle declaration overrides | `documentEnv`, `bundleEnv`, `Env.lookup`, `example43` | full | |
| 3.7.4 | `prov` and `xsd` MUST NOT be redeclared; a prefix MUST NOT be declared twice in a set | `NamespaceDeclarations.wf`, `namespace_rules` | full | |
| 3.7.4 | IRI resolution of relative namespace IRIs | — | parameter | delegated (IRIs kept as written) |
| 3.7.5 | Summary of additional semantic rules (the MUST list) | `Document.wf`, `Bundle.wf`, `Expression.wf` | full | |
| 4 | Document: `document` namespaceDeclarations? expression* bundle* `endDocument` | `document`, `document_order` | full | |
| 4 | Mapping of a document to a PROV-DM description (statements, bundles) | `Document.toDM`, `Expression.toStmt`, `Stmt` | full | extensibility expressions map to no DM statement |
| 5 | [49] extensibilityExpression | `extensibilityExpression` | full | |
| 5 | [50] extensibilityArgument | `extensibilityArgument` | full | |
| 5 | [51] extensibilityTuple | `extensibilityArgument` (brace/paren tuple) | full | |
| 5 | Extensibility name MUST be prefixed (not in `prov`) | `Expression.extPrefixOk` | full | |
| 5 | Compliance for extensions: a parser MUST accept every compliant extension | `CompliantForExtensibility`, `extensibility_compliance_examples` | full | stated as a Prop over parsers |
| 6 | \u and \U escapes processed before parsing | `decodeUEscapes`, `uescape_check`, `uescape_example` | full | The stage of processing is not stated; translated as decoding before parsing (Observation 11). |
| 7 | Media type text/provenance-notation, charset UTF-8, file extension .provn, Macintosh type `TEXT` | `provnMediaType`, `charsetOk`, `media_type` | full | registration template as data |
| App. A, B, C.2 | Informative appendices | — | informative | informative |
| Ex. 1-46 | All examples of the document | `example1` ... `example46a`, `example46b`, `example46_prefix` | full | see Validation |

### PROV-SEM (Working Group Note)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2.1-2.3 | Identifiers, attributes and values, times (Times ⊆ Values, linear order) | `Structure.Values`, `Times`, `timeLe`, `ComponentProps.le_*` | full | |
| 2.4 | Atomic formulas (all PROV statements, precedes, strictlyPrecedes, notNull, typeOf) | `Atom`, `Ty`, `Term` | full | wasAssociatedWith argument order of Semantics 23 (Observation 17) |
| 2.5 | First-order formulas | `Formula` | full | |
| 3.1 | Components 1-8 (things, objects, entities, plans, collections, activities, agents, influences) | `Structure`, `ComponentProps` | full | Attributions added to the union of Component 8 (Observation 20) |
| 3.2 | Components 9-14 (events, associations, attributions, communications, delegations, derivations, derivation paths) | `Structure`, `ComponentProps`, `IsDerivationPath`, `pathEnds`, `IsStep` | full | |
| 3.3 | Component 15: Axioms 1-36 | `Axioms` (ax1 ... ax36) | full | role readings for 6, 9, 16, 17, 32, 33 (Observation 17, 21) |
| 3.4 | PROV structures | `IsPROVStructure` | full | |
| 3.5 | Interpretations ρ : Identifiers → Objects | `Term.den`, `update` | full | |
| 4.1 | Semantics 16 (first-order logic semantics), instances as formulas | `Sat`, `Models`, `sat_atom` | full | quantifiers over Objects as stated (Observation 23) |
| 4.2 | Attribute matching | `Structure.match_` | full | |
| 4.3 | Semantics 17-19 (entity, activity, agent) | `SatAtom` | full | |
| 4.4 | Semantics 20-22 (generation, usage, invalidation) | `SatAtom` | full | Semantics 21 `ρ(id)` read as `ρ(a)` (Observation 19) |
| 4.4 | Semantics 23-24 (association) | `SatAtom` | full | |
| 4.4 | Semantics 25-26 (start, end) | `SatAtom` | full | Semantics 26 as printed (Observation 24) |
| 4.4 | Semantics 27 (attribution) | `SatAtom` | simplified | "Associations" read as Attributions (Observation 19) |
| 4.4 | Semantics 28-29 (communication, delegation) | `SatAtom` | full | |
| 4.4 | Semantics 30-31 (derivation, precise and imprecise) | `SatAtom` | full | mixed null / non-null arguments false (Constraint 51) |
| 4.4 | Semantics 32 (influence) | `SatAtom` | simplified | "at least one" read as all; `deriv` read as `inf` (Observation 18) |
| 4.4 | Semantics 33-35 (specialization, alternate, membership) | `SatAtom` | full | |
| 4.5 | Semantics 36-38 (precedes, strictlyPrecedes, notNull, typeOf) | `SatAtom` | full | |
| 5.1 | Inference 5 | `Inference5`, `inference5_sound` | full | |
| 5.1 | Inference 6 | `Inference6`, `inference6_sound` | full | |
| 5.1 | Inference 7 | `Inference7`, `inference7_sound` | full | |
| 5.1 | Inference 8 | `Inference8`, `inference8_sound` | full | |
| 5.1 | Inference 9 | `Inference9`, `inference9_sound` | full | |
| 5.1 | Inference 10 | `Inference10`, `inference10_sound` | full | |
| 5.1 | Inference 11 | `Inference11`, `inference11_sound` | full | |
| 5.1 | Inference 12 | `Inference12`, `inference12_sound` | full | |
| 5.1 | Inference 13 | `Inference13`, `inference13_sound` | full | |
| 5.1 | Inference 14 | `Inference14`, `inference14_sound` | full | |
| 5.1 | Inference 15 (influence, 10 clauses) | `Inference15gen` ... `Inference15deleg` and their `_sound` theorems | full | |
| 5.1 | Inferences 16-21 (alternate, specialization) | `Inference16` ... `Inference21`, `_sound` | full | |
| 5.2.1 | Constraint 22 (key-object) | `Constraint22entity`, `Constraint22agent`, `Constraint22activity`, `_sound` | full | |
| 5.2.1 | Constraint 23 (key-properties) | `Constraint23gen`, `Constraint23use`, `Constraint23informed`, `Constraint23start`, `Constraint23end`, `Constraint23inv`, `Constraint23attr`, `Constraint23assoc`, `Constraint23deleg`, `Constraint23infl`, `Constraint23derivPrecise`, their `_sound` theorems, `constraint23derivImprecise_sound`, `derivation_precise_implies_imprecise` | full | All twelve clauses; the printed clauses have slips read as intended (Observation 30); the derivation clause is sound for two precise or two imprecise formulas and false for one of each (Observation 29). |
| 5.2.1 | Constraints 24-29 (uniqueness, start and end times) | `Constraint24` ... `Constraint29`, `_sound` | full | |
| 5.2.2 | Constraint 30 | `Constraint30`, `constraint30_sound` | full | |
| 5.2.2 | Constraints 31-35 | `Constraint31` ... `Constraint35` and their `_sound` theorems | full | From Axioms 22, 23, 24 and the semantics of wasInformedBy. |
| 5.2.2 | Constraints 36-41 | `Constraint36` ... `Constraint41`, `_sound` | full | |
| 5.2.2 | Constraints 42-45, 47-49 | `Constraint42` ... `Constraint45`, `Constraint47` ... `Constraint49` and their `_sound` theorems | full | From Axioms 24, 25, 27 and 28-35; Constraint 46 is a separate row. |
| 5.2.2 | Constraint 46 | `Constraint46`, `constraint46_sound` | full | |
| 5.2.3 | Constraint 50 (typing) | `constraint50_elements`, `constraint50_used` ... `constraint50_empty_collection`, `constraint50_membership`, `constraint50_derivation_as_printed_fails` | full | All 19 clauses; the derivation clauses are proved in the intended form (e1 an entity) and the printed form is refuted (Observation 22). |
| 5.2.4 | Constraint 51 | `constraint51` | full | |
| 5.2.4 | Constraint 52 | `constraint52` | full | |
| 5.2.4 | Constraint 53 (property overlap) | `Constraint53`, `constraint53_sound`, `Rel`, `relSat`, `rel_kinds_disjoint` | full | Every pair of different relation names among the nine; `constraint53_used_generated`, `constraint53_attributed_associated` are the earlier single-pair forms. |
| 5.2.4 | Constraint 54 (object/property overlap) | `Constraint54`, `constraint54_sound`, `ObjKind`, `objSat` | full | Each of entity, activity, agent against each of the ten relations. |
| 5.2.4 | Constraint 55 | `constraint55` | full | |
| 5.2.4 | Constraint 56 | `constraint56` | full | `hasMember` read as hadMember |
| 6.1 | Theorem 39 (soundness) | `SoundnessPart5` | parameter | stated, not proved; validity of PROV-CONSTRAINTS is a parameter |
| 6.2 | Lemma 40 (time grounding) | `TimeGrounding` | parameter | stated, not proved |
| 6.2 | Construction of the model M(I) | — | omitted | The construction of a canonical PROV structure from a valid instance (the proof of Theorem 41) is not translated; Theorem 41 is stated with validity as a parameter (`WeakCompleteness`). |
| 6.2 | Theorem 41 (weak completeness) | `WeakCompleteness` | parameter | stated, not proved |
| 6.2 | Weak completeness example (entity/agent attributes merge) | `weak_completeness_example` | full | |

### PROV-Dictionary (Working Group Note)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 3 | Dictionary, EmptyDictionary types and subtype relations | `subtypeOf` | full | |
| 3.1 | Dictionary membership relation | `Membership` | full | |
| 3.2 | Insertion relation, update semantics | `Insertion`, `insertPairs` | full | |
| 3.3 | Removal relation | `Removal`, `removeKeys` | full | |
| 4 | [1] dictionaryMembershipExpression | `dictionaryMembershipExpression` | full | |
| 4 | [2] derivationByInsertionFromExpression | `derivationByInsertionFromExpression` | full | literal and repaired readings (Observation 25) |
| 4 | [3] derivationByRemovalFromExpression | `derivationByRemovalFromExpression` | full | idem |
| 4 | [4] dIdentifier | `qname` | full | |
| 4 | [5] key | `key` | full | |
| 4 | [6] keyEntityPairs | `keyEntityPairs` | full | |
| 4 | [7] keyEntityPair | `keyEntityPair` | full | |
| 4 | [8] keySet | `keySet` | full | |
| 4.1 | Dictionary types MUST be expressed with prov:type | `hasType` | full | `lenient` flag for Example 5 |
| 5 | PROV-O representation | `DictionaryOnto.classes`, `DictionaryOnto.properties`, `overview_complete`, `example2_respects_domain_range` | full | The classes and properties of 5.2 and 5.3 as data (subclasses, super-properties, domains, ranges, qualification links, functional); Example 2 is checked against them; the examples 1 and 3 and class descriptions' Turtle examples state no further requirement. |
| 6 | PROV-XML representation | `DictionaryOnto.xsdTypes`, `DictionaryOnto.xsdGlobals`, `seqAccepts`, `example6_membership`, `examples7_8_insertion_removal` | parameter | The schema fragments of 6.1-6.5 as data (types, element sequences with cardinalities, global elements); XML Schema validation is delegated, a sequence-content-model check stands in for it on Examples 5-8. |
| 7.1 | Inferences D1-D8 (as checks on ground instances) | `D1` ... `D8` | simplified | Checked as closure of an instance under the rule (the consequence is already present), not as rule application that adds the consequence; D2 needs an existential key and D4 / D5 a key-set. |
| 7.2 | Constraints D9-D12 | `D9` ... `D12`, `constraints_detect_D9_D10`, `constraints_detect_D11_D12` | full | A constraint on a ground instance: PROV-N identifiers are constants, so equality of identifiers is syntactic equality, which is what unification of constants gives. |
| 7.2 | Constraint D13 (typing) | `D13types` | full | The typeOf facts the constraint states; the disjointness checks on typeOf facts are PROV-CONSTRAINTS'. |
| 7.2 | Completeness note (contents traced back to an EmptyDictionary) | `contents`, `contentsOf` | full | |
| Ex. 1-9 | Examples (Example 6 is PROV-O) | `example1` ... `example9` | full | Example 6 omitted (Turtle) |
| App. A | Worked example | `appendixA_lines` | informative | A worked example from a baseball scenario; the lines of it that are not PROV-N are checked (Observation 28, `appendixA_lines`). |

### PROV-Links (Working Group Note)

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | Mention relation (specificEntity, generalEntity, bundle) | `Mention` | full | |
| 2 | mentionExpression production; bIdentifier | `mentionExpression`, `lbundle` | full | |
| 2 | Mention is a prefixed PROV-N extension | `mentionIsExtension` | full | |
| 3 | prov:mentionOf (subproperty of specializationOf, domain/range Entity) and prov:asInBundle (domain Entity, range Bundle) | `ontology`, `Mention.toTriples` | full | as data |
| 4 | XML schema | `DictionaryOnto.xsdTypes` (`Mention`), `DictionaryOnto.xsdGlobals` (`mentionOf`), `example5_pair_and_mention` | parameter | The `Mention` type and the `mentionOf` element as data; XML Schema validation is delegated. |
| 5 | Constraint: mentionOf implies specializationOf | `mentionSpecialization`, `addSpecializations` | full | |
| 5 | Constraint: at most one mention per entity | `mentionUnique`, `mention_unique_detects` | full | |
| Ex. 1-2 | Examples | `example1_runs`, `example1_analysis`, `example2` | full | |

## Validation

All checks are `theorem`s proved by `decide +kernel` (parsing and computations on strings) or
by term/tactic proofs (PROV-SEM); none uses `native_decide`.  Expected values are taken from the
text of the documents (the statements, IRIs and contents they state, usually in the example
comments), never from running the code.

- PROV-N, every example of the document (1-46): each is parsed, and what the text says about it
  is checked: the statement kind and arguments (Examples 1-34, 39-41), the IRIs written in the
  comments of Examples 35, 36, 37, 43, 44, acceptance of the documents of Examples 29, 35, 36,
  42, 43, 45, the extension form of Example 46, the literal values of Example 38, and the Table 2 types of Examples 20-22, 29,
  30, 33, 40.  Five examples do not behave as their text says, and the theorems record what the
  grammar gives instead: Example 13 (last line), 25, 37 (as published), 38 (integers) and 44
  (Observations 1-4, 6).
- PROV-N rules: the 12 "syntactically correct but unacceptable" forms of §3.7.5 / Table 2
  (`table2_examples_1` to `_3`), empty versus present attribute lists, namespace rules (redeclaration,
  `prov`/`xsd`, bundle-level override, undeclared prefix), bundles not nested, expressions before
  bundles, comments as white space, `\u` escapes, the media type, and the number of normative
  productions (61, [1]-[62] without [59]).
- Terminals: accepted and rejected QUALIFIED_NAMEs (escapes, percent codes, dots, colons),
  unescaping, DATETIME, LANGTAG, string escapes and long strings, comments.
- PROV-SEM: the soundness of Inferences 5-21 (15 with ten clauses) and of Constraints 22 (three
  parts), 23 (generation), 24-30, 36-41, 46, 50 (four clauses), 51-56 (53, 54 in part) is proved
  for every PROV structure, following the sketch the document gives for each; the weak
  completeness example of §6.2 is proved; the derivation clause of Constraint 50 is shown to fail
  (Observation 19); the end-time consequence of Semantics 26 is proved (Observation 22).
- PROV-Dictionary: Examples 1-5, 7-9 (the dictionary contents stated in the text of Examples 3,
  4, 5 are computed), the inferences D1-D8 and constraints D9-D12 on Example 3 and on small
  violating instances, five lines of Appendix A.
- PROV-Links: Examples 1 and 2 (the mentions, the uniqueness constraint, and the specialization
  added by the first constraint).
- `#print axioms` on the main theorems (scratch file
  `semweb-audit-scratch/full/prov-n/lean/Axioms.lean`): every listed theorem depends on at most
  `propext`, `Classical.choice` and `Quot.sound` (the PROV-SEM proofs on `propext` only or on
  none).

## Stated claims not proved

- PROV-SEM Theorem 39 (soundness: if W ⊨ I then I is valid, parts 1-5), Lemma 40 (time
  grounding) and Theorem 41 (weak completeness: every valid instance has a model).  They are
  stated as Props (`SoundnessPart5`, `TimeGrounding`, `WeakCompleteness`) with PROV-CONSTRAINTS
  validity as a parameter, because validity (normalisation and the constraint checks) is defined
  in another Recommendation.  Proofs: not attempted.
- PROV-Dictionary §7.2 completeness note ("guarantee completeness of a dictionary, if it can be
  traced back to an EmptyDictionary"): the contents are computed (`contents`) and checked on
  Examples 3-5, not proved in general.

## Observations

Ratings: "possible defect in normative text"; "narrow" (an example, a schema or ontology file,
or an ambiguity); "none".  PROV-SEM, PROV-Dictionary and PROV-Links are Working Group Notes, so
nothing in them is normative in the W3C sense; for them "possible defect in normative text"
means a defect in the definitions the Note itself states.

### PROV-N

1. §3.1.3, Example 13, last line: "wasGeneratedBy(ex:g1; e, a, tr:WD-prov-dm-20111215)".  The
   third argument is in the time position ([9] `( "," timeOrMarker )`), and
   `tr:WD-prov-dm-20111215` is not a DATETIME, so the line is not a generationExpression; it
   parses only as an extensibilityExpression with the reserved unprefixed name, which §5 does
   not allow.  Choice: test that it is not a generation (`example13_last_not_generation`).
   Rating: narrow (example).
2. §3.3.3, Example 25: "wasAssociatedWith(ex:a1, ex:ag1)".  Production [20] has
   `( "," agIdentifierOrMarker "," eIdentifierOrMarker )?`, so an agent without the plan
   position (or marker) is not an associationExpression.  Choice: test that it is rejected as an
   association (`example25`).  Rating: narrow (example).
3. §3.7.4, Example 37: the document begins "prefix ex <http://example.org/>" followed by
   "default <http://example.org/default>", whereas [45] is "( defaultNamespaceDeclaration |
   namespaceDeclaration ) (namespaceDeclaration)*", which allows a default declaration only
   first.  Choice: the published text is rejected (`example37_rejected_by_45`); with the two
   lines swapped every IRI in the comments holds (`example37_swapped`).  Rating: narrow (example).
4. §3.7.4, Example 44: "entity(ex:001)  // IRI: http://example.org/1/e001": the written name
   gives http://example.org/1/001.  Also "bundle b" has no prefix while neither the document nor
   the bundle declares a default namespace, against "In the absence of prefix, the qualified name
   belongs to the default namespace".  Choice: computed IRI /1/001 and the document is not
   accepted (`example44`).  Rating: narrow (example).
5. §3.2.4: "a PrimarySource MUST be expressed as a derivationExpression with attribute
   prov:type='prov:Primary-Source'", while Example 22 writes "prov:type='prov:PrimarySource'",
   the following sentence says "value prov:PrimarySource", and the reserved type values of
   §3.7.3.1 list "prov:PrimarySource".  Choice: the spelling is a parameter of
   `Stmt.isPrimarySource`, default `PrimarySource`.  Rating: possible defect in normative text
   (the MUST sentence names a value that the normative list of reserved values does not have).
6. §3.7.3: "STRING_LITERAL, INT_LITERAL, and QUALIFIED_NAME_LITERAL are syntactic sugar for
   quoted strings with datatype xsd:string, xsd:int, and prov:QUALIFIED_NAME respectively",
   while Example 38 says "The two following expressions are integers" for `"1234" %% xsd:integer`
   and `1234`.  Choice: the normative xsd:int; `example38` records that the two values differ in
   datatype.  Rating: narrow (example).
7. §3.7.3.2 [44] `time ::= DATETIME`: DATETIME is defined only in the separate grammar file,
   which §1.2 calls informative ("as opposed to the separate file grouping all productions for
   convenience of programmers, which is informative"); the normative text says "Time instants
   are defined according to xsd:dateTime".  Likewise the grammar file has [59] PREFX, absent from
   the numbered normative productions, and IRI_REF, LANGTAG, PN_PREFIX, ... are taken from SPARQL.
   Choice: DATETIME and TIMEZONEOFFSET as in the grammar file; SPARQL 2008 terminals.  Rating:
   narrow (ambiguity).
8. Table 1: the xsd namespace is printed as http://www.w3.org/2000/10/XMLSchema#.  Already
   recorded as erratum n-1.  Choice: both constants; the corrected one is used.  Rating: narrow
   (already in the errata).
9. §2.2: the EBNF does not say where white space may occur; only "Comments are treated as white
   space" (§2.6).  Choice: white space and comments allowed between any two tokens.  Rating:
   narrow (ambiguity).
10. §2.3 and §5: an unprefixed `entity(...)` that fails [3] can still match [49]
    extensibilityExpression, and a token like `2011-11-16T16:00:00` or `1234` can be read as a
    QUALIFIED_NAME as well as a DATETIME or INT_LITERAL; only the INT_LITERAL case is settled in
    the text ("In the context of a convenienceNotation, a tokenizer should give preference to the
    production INT_LITERAL", §3.7.3).  Choice: ordered alternatives in the order of [2] and [50], longest match, the
    reserved predicate names rejected by `Expression.extPrefixOk`.  Rating: narrow (ambiguity).
11. §6: "Unicode code points may also be expressed using an \uXXXX (U+0 to U+FFFF) or
    \UXXXXXXXX syntax" without saying at which stage they are processed.  Choice: decoded before
    parsing, as in SPARQL.  Rating: narrow (ambiguity).
12. §3.7.1: "the prefix MUST refer to a namespace declared in a namespace declaration", and
    §3.7.4: "A namespace declaration namespaceDeclaration MUST NOT declare prefixes prov and xsd".
    Read literally, `prov:` and `xsd:` names could never be used.  Choice: prov and xsd are
    predeclared with the Table 1 IRIs.  Rating: narrow (ambiguity).

### PROV-SEM

13. §2.4: the grammar of atomic formulas writes "used(id,e,a,t,attrs)" and
    "wasAssociatedWith(id,ag,act,pl,attrs)", while Semantics 21 and 23 define
    "used(id,a,e,t,attrs)" and "wasAssociatedWith(id,a,ag,pl,attrs)".  Choice: the order of the
    Semantics definitions.  Rating: narrow (ambiguity).
14. Component 10 "associatedWith(assoc)=(agent,act,plan)" (also Semantics 23) against Axiom 6
    "associatedWith(assoc)=(a,ag)", Axiom 16 "If associatedWith(id)=(a,ag,pl) then
    influenced(id)=(a,ag)" and Axioms 28-31 "associatedWith(assoc)=(a,ag,pl)"; Axiom 9 "If
    used(id)=(e,a) then influenced(id)=(e,a)" against Component 9 "used : Usages → Activities ×
    Entities"; Axiom 17 "If actedFor(id)=(ag2,ag1)" with a pair for a triple.  Choice: read by
    role (agent, activity, plan) everywhere.  Rating: narrow (ambiguity).
15. Semantics 32: "W,ρ⊨wasInfluencedBy(id,o2,o1,attrs) holds if and only if at least one of the
    following hold:" followed by the well-formedness conditions, the link and "match(W,deriv,attrs)".
    Read literally, a well-formed id alone would make any influence formula true.  Choice: all
    conditions, `inf` for `deriv`.  Rating: possible defect in normative text (of the Note).
16. Semantics 27: "[WF] id denotes an association assoc=ρ(id)∈Associations" in the definition of
    wasAttributedTo; Semantics 21: "[WF] The identifier a denotes an activity act=ρ(id)".
    Choice: an attribution in Attributions; ρ(a).  With the literal reading of Semantics 27 the
    property overlap of Constraint 53 (attribution / association) would not hold.  Rating:
    possible defect in normative text (of the Note).
17. Component 8: "A set Influences=Events∪Associations∪Communications∪Delegations∪Derivations",
    while the preceding prose lists "Attributions between entities and agents" among the
    influences, and Axiom 15 gives attributions an `influenced` value.  Choice: Attributions added
    to the union.  Rating: possible defect in normative text (of the Note).
18. Axioms 32 and 33: "If attributedTo(attrib)=(e,ag) and generated(gen1)=(ag1,a1) ..." — `ag1`
    is not bound by the premise.  Choice: read as `ag`.  Rating: narrow (ambiguity).
19. Constraint 50 (typing), derivation clauses: "wasDerivedFrom(id,e2,e1,a,g2,u1,attrs) ⇒
    typeOf(e2,entity)∧typeOf(e1,activity)∧typeOf(a,activity)" and
    "wasDerivedFrom(id,e2,e1,−,−,−,attrs)⇒typeOf(e2,entity)∧typeOf(e1,activity)".  Semantics 30/31
    require e1 to denote an entity, and Component 3 makes entities and activities disjoint, so the
    clause as printed fails in every PROV structure satisfying a derivation; it is therefore not
    sound, contrary to §6.1.  Choice: proved (`constraint50_derivation_as_printed_fails`); intended
    reading typeOf(e1,entity).  Rating: possible defect in normative text (of the Note; PROV-
    CONSTRAINTS, which it restates, is not checked here).
20. Constraint 56: "∀c,e. hasMember(c,e)∧typeOf(c,EmptyCollection)⇒False": the relation is
    hadMember everywhere else.  Choice: hadMember.  Rating: narrow (typo).
21. Semantics 16: "W,ρ⊨∃x.ϕ holds if there exists some obj∈Objects such that W,ρ[x:=obj]⊨ϕ",
    while Inferences 5, 6, 7, 9, 10, 11 and 13 quantify existentially over time variables (e.g.
    Inference 5 "∃e,gen,t1,use,t2") and nothing in §3 makes times objects.
    Choice: `Sat` quantifies over Objects as printed; the §5 rules are stated on denotations with
    time positions ranging over all elements.  Rating: narrow (ambiguity).
22. Semantics 26: "The event happened at the end of act2, that is, ρ(t)=endTime(act2)=time(evt)",
    while Semantics 25 has no such clause for starts and §6.2 says "PROV-CONSTRAINTS does not
    require that the times of multiple start or end events match for an activity with no activity
    statement".  Under Semantics 26 two wasEndedBy formulas for one activity can only hold with
    equal times (`two_ends_same_time`), so an instance with two end times is valid but has no
    model, against Theorem 41.  Rating: possible defect in normative text (of the Note).

### PROV-Dictionary

23. §4 productions [2] and [3]: `"prov:derivedByInsertionFrom" "(" (optionalIdentifier ";")?
    dIdentifier ...`, where PROV-N [10] optionalIdentifier already ends with ";".  Read literally
    an identifier needs two semicolons, so the first lines of Examples 8 and 9
    ("prov:derivedByInsertionFrom(id; d1, d, ...)") do not match.  Choice: both readings
    (`IdReading.literal`, `.repaired`); the examples parse under the repaired one (`example8`,
    `example9`).  Rating: narrow (ambiguity in a production of a Note, the examples show the
    intent).
24. Example 5: "entity(d0, [prov:type="prov:EmptyDictionary"])" writes the type as a string,
    while §4.1 says the type "MUST be expressed as an entityExpression with attribute
    prov:type='prov:Dictionary', or prov:type='prov:EmptyDictionary'".  Choice: a `lenient` flag;
    the stated contents follow only with it (`example5`).  Rating: narrow (example).
25. Constraints D11 and D12: "THEN d0 = d1 and KV1 = KV2" and "THEN d0 = d1 and K1 = K2" where
    the premises bind KV0, KV1 and K0, K1.  Choice: read KV0 = KV1, K0 = K1.  Rating: narrow (typo).
26. Constraint D9: "Here, K1 is a set of key-entity pairs" but the rule uses "k ∈ K1" for a key
    and derivedByRemovalFrom takes a key set.  Choice: a set of keys.  Rating: narrow (typo).
27. Appendix A.2.1: "entity(ex:roster_2011, [prov:type="prov:Dictionary])" (unterminated
    string), "prov:wasDerivedByRemovalFrom(...)" (§4 defines prov:derivedByRemovalFrom), an
    attribute list without brackets, and a trailing comma before "}".  Choice: five lines checked
    (`appendixA_lines`).  Rating: narrow (example).

### PROV-Links

28. Example 1: "wasAssociatedWith(ex:a1, ex:Bob, [prov:role='ex:controller'])" omits the plan
    position, which PROV-N [20] requires once the agent is given (as in Observation 2).  Choice:
    the published bundles are rejected; with `-` for the plan they parse (`example1_runs`).
    Rating: narrow (example).

29. Constraint 23, derivation clause: "wasDerivedFrom(id,e2,e1,a,g2,u1,attrs1) ∧ wasDerivedFrom(id,e2′,e1′,a′,g2′,u1′,attrs2) ⇒ ... ∧ a=a′ ∧ g=g′ ∧ u=u′", justified by "functions are used for the underlying data".  Under Semantics 30 (precise) and 31 (imprecise) a precise formula implies the imprecise formula for the same derivation (`derivation_precise_implies_imprecise`), so a precise and an imprecise formula with one identifier can hold together, and then a denotes an activity while a′ is the null symbol, so `a=a′` fails.  Choice: the clause is translated as written for two precise formulas (`Constraint23derivPrecise`) and, for two imprecise ones, without the a, g, u equalities (`constraint23derivImprecise_sound`); the mixed case is the counterexample.  Rating: possible defect in normative text (of the Note).
30. Constraint 23 clauses carry slips: "wasGeneratedBy(id,e,a,t,attrs)" has `attrs` where the conclusion has `attrs1`; the usage conclusion reads "used(id,a,e′,t,attrs1∪attrs2)" (e′ for e); the influence clause has "wasInfluencedBy(id,o2′,o1′,attrs1)∧wasInfluencedBy(id,o2′,o1′,attrs2)⇒wasInfluencedBy(id,o2,o1,...)"; the derivation clause writes g2, u1 for g, u.  Choice: each read as the evident statement (the same identifier in both hypotheses, unprimed arguments of the first formula in the conclusion); the usage conclusion is kept with e′ (`Constraint23use`).  Rating: narrow (wording).
