# OBO Flat File Format 1.4 Syntax and Semantics: Lean translation coverage

## Documents

- OBO Flat File Format 1.4 Syntax and Semantics [WORKING DRAFT], Editor's Draft May 2012 ("This version" link dated 2011-11-29), editors Mungall, Ruttenberg, Horrocks, Osumi-Sutherland, https://owlcollab.github.io/oboformat/doc/obo-syntax.html, downloaded 11 December 2026, saved as `semweb-audit-scratch/full/obo-format/src/obo-syntax.html` (text renderings `obo-syntax.txt`, `obo-syntax.raw.txt`). This is a draft, never finalised; it calls itself normative (1.1.6).
- The OBO Flat File Format Guide, version 1.4 (Mungall, Ireland), marked DRAFT, undated, https://owlcollab.github.io/oboformat/doc/GO.format.obo-1_4.html, downloaded 11 December 2026, saved as `src/GO.format.obo-1_4.html` (`GO.format.txt`, `GO.format.raw.txt`). Secondary: "The formal specification is normative, this document is only a guide." Used for the meaning of escapes, tags and the serializer conventions, and for its examples.
- Delegated to parameters, not imported: IRI syntax (RFC 3987), file paths, ISO 8601 date-times (`Gram.LexParams`), Manchester syntax for §7 templates (`ManReader`, with a small reader `miniMan` for the checks), OWL entailment for §6.1.4 (`fullyAsserted`), the version IRI built from `data-version` (`TParams.versionIRI`), namespace and ontology-name fallbacks (`ProcParams`). No other `Owl2Verify/SemWeb/Full/` module is imported; the target OWL datatype is defined locally (`Owl.lean`).

## Summary

- Normative items: 104 (rows below).
- full: 81; simplified: 9; parameter: 6; omitted: 2; informative: 6 (informative rows are not counted as items).
- Lean: 15 files, 4,715 lines (`Owl2Verify/SemWeb/Full/OboFormat.lean` and `Owl2Verify/SemWeb/Full/OboFormat/*.lean`).
- 57 theorems and `example` checks (all closed by `decide +kernel` or short proofs); no `sorry`, `axiom`, `native_decide`, `partial`, `opaque`, `unsafe`, `implemented_by` or `extern`.
- Two readings throughout: `printed` (the text as written) and `repaired` (the minimal repairs listed in Observations); every example of both documents is checked under the reading(s) noted.
- Three most important limits:
  1. The deterministic parser is shown to agree with the grammar only on the examples; there is no proof that `parse` accepts exactly the language of `isOboDoc .repaired`. The exact recogniser is too ambiguous for the kernel on long header lines, so headers with lines of about 120 characters are checked line by line (`headerLinesOk`).
  2. OWL semantics is not modelled except for the §5.4 property-chain rows (relational proofs); the translation is checked by comparing printed functional-syntax text, and §5.11 OWL-to-OBO covers only the inverse of the basic rows plus the `owl-axioms` fallback.
  3. Manchester syntax (§7 templates), IRI/file-path/date-time lexing and entailment (§6.1.4) are parameters; §5.8.1 synonym semantics and §5.10 post-processing are given as functions with no OWL model behind them.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1, 1.1-1.2 | Introduction, previous translations, normative status | - | informative | Informative history; 1.1.6 "normative" recorded in Documents. |
| 2.1 | BNF notation: `::=`, `|`, `[ ]`, `{ }`, `-`, quotes | `Gram.R`, `eps`, `tok`, `lit`, `seq`, `alt`, `opt`, `star`, `plus`, `minus`, `accepts` | full | Recogniser on all parses (set of end positions); `minus` per start position. |
| 2.2.0 | Alpha-Char, Digit | `isAlphaChar`, `isDigit`, `Gram.AlphaChar`, `Gram.Digit` | full | |
| 2.2.1 | WhiteSpaceChar, ws, NewlineChar, nl, nl* | `isWhiteSpaceChar`, `isNewlineChar`, `Gram.ws`, `Gram.nl`, `Gram.nlStar` | full | U+000C included (Obs. 3). |
| 2.2.2 | UniCodeChar, OBOChar, NonWsChar, escapes | `Gram.UniCodeChar`, `Gram.OBOChar`, `Gram.NonWsChar`, `lexOC`, `OC` | full | `\\` and `\,` are not OBOChar (Obs. 12), `obochar_never_backslash`. |
| 2.2.2 | Meaning of escapes | `OC.decode`, `unescape` | simplified | Not defined by the spec; guide table used (Obs. 4). |
| 2.3 | EOL, HiddenComment, QualifierBlock, QualifierList, Qualifier | `Gram.EOL`, `Gram.HiddenComment`, `Gram.QualifierBlock`, `Gram.QualifierList`, `Gram.Qualifier` | full | Non-empty list (Obs. 10); `=` inside Rel-ID (Obs. 13). |
| 2.3 | Line termination, CR LF | `Gram.EOL`, `crlf_rejected` | full | CR LF rejected (Obs. 2). |
| 2.4 | TVP, BT, QuotedString, UnquotedString, DblQuote | `Gram.TVP`, `Gram.BT`, `Gram.QuotedString`, `Gram.UnquotedString`, `Gram.DblQuote` | full | DblQuote undefined, read as `"` (Obs. 5). |
| 2.5 | ID, URL-as-ID, Prefixed-ID, Canonical/NonCanonical, Unprefixed-ID | `Gram.ID` and productions, `classifyId` | full | Empty IDs allowed (Obs. 9); URL first (Obs. 11). |
| 2.5 | Class-ID, Rel-ID, Instance-ID, Person-ID, Subset-ID, SynonymType-ID | `Gram.ClassID`, `RelID`, `InstanceID`, `PersonID`, `SubsetID`, `SynonymTypeID` | full | |
| 2.6 | XrefList, Xref, XrefChar, escaping commas | `Gram.XrefList`, `Gram.Xref`, `xrefList`, `xref_comma_escape` | full | Required escape has no production (Obs. 12). |
| 3 | Undefined nonterminals: DD:MM:YYYY, hh:mm, IRI, filepath, ISO-8601-DateTime, OBONamespace, IDPrefix, XSD-Type, UnreservedToken, PropertyValueTagValue, Relation-ID | `Gram.LexParams`, `DDMMYYYY`, `HHMM`, `OBONamespace`, `IDPrefix`, `XSDType`, `UnreservedToken`, `PropertyValueTagValue` | parameter | IRI, filepath, date-time delegated; the rest given the reading in Obs. 5. |
| 3.1 | OBO-Doc ::= header-frame { entity-frame } | `Gram.oboDoc`, `isOboDoc`, `Doc` | full | |
| 3.1 | Abstract syntax: tag-value pairs, qualifiers, frames | `Clause`, `Frame`, `Doc`, `Value`, `Qualifier`, `Xref` | full | |
| 3.2 | header-frame, every header-clause alternative | `Gram.headerFrame`, `Gram.headerClause`, `parseHeaderClause` | full | Missing ws (Obs. 6); `import` precedence (Obs. 7); header comments (Obs. 36). |
| 3.3 | term-frame and every term-frame-clause alternative | `Gram.termFrame`, `Gram.termFrameClause`, `termTags` | full | Synonym `XrefList` without ws (Obs. 6). |
| 3.4 | typedef-frame and every typedef-frame-clause alternative | `Gram.typedefFrame`, `Gram.typedefFrameClause`, `typedefTags` | full | `is-obsolete` (Obs. 8); `relationship` without ws (Obs. 6); `[ nl ]` (Obs. 35). |
| 3.5 | instance-frame and every instance-frame-clause alternative | `Gram.instanceFrame`, `Gram.instanceFrameClause`, `instanceTags` | full | `property_value` without ws (Obs. 6). |
| 3.5 (second) | SynonymScope | `Gram.SynonymScope`, `scopes` | full | |
| 3 | Deterministic parser to abstract syntax | `parse`, `parseDoc`, `parseFrameClause`, `parseValue` | simplified | Choices in Obs. 13-15; agreement with the grammar checked on examples only. |
| 4.1 | Frame identifiers unique per kind | `kindConflicts`, `noKindConflict` | full | |
| 4.1.1 | Merging frames with the same id | `mergeFrames`, `combine`, `addClause` | full | Qualifier merge (Obs. 16). |
| 4.2 | Metadata Typedef never Rel-ID in intersection_of | `metadataTagOk` | full | |
| 4.3 | default-namespace and ontology name | `assignNamespaces`, `ensureOntology`, `ProcParams` | parameter | Fallbacks when absent are parameters. |
| 4.4.1 | Implicit header macros (idspace, treat-xrefs) | `implicitMacros`, `implicitIdspaces`, `withImplicit`, `overridesImplicit` | full | |
| 4.4.2 | treat-xrefs-as-equivalent | `macroRow`, `macroClauses` | full | |
| 4.4.2 | treat-xrefs-as-genus-differentia | `macroRow` | full | |
| 4.4.2 | treat-xrefs-as-reverse-genus-differentia | `macroRow` | full | Garbled frame/prefix (Obs. 34). |
| 4.4.2 | treat-xrefs-as-relationship | `macroRow` | full | |
| 4.4.2 | treat-xrefs-as-is_a | `macroRow` | full | |
| 4.4.2 | treat-xrefs-as-has-subclass | `macroRow`, `has_subclass_readings` | full | Obs. 34. |
| 4.4.2 | Bridge ontology placement | `bridgeDoc`, `bridgeToOwl` | full | Preconditions simultaneous (Obs. 17). |
| 4.4 (second) | Tag cardinality table, every row | `cardinalityTable`, `Card`, `Scope`, `cardinalityOk` | full | `format_version` spelling (Obs. 18). |
| 4.4 | Recommendations in cardinality table (use intersection etc.) | - | informative | Advice, no condition. |
| 4 | Genus-differentia definition | `genusDifferentia` | full | |
| 5.0 | Ontology from ontology tag | `translate`, `tOntID` | full | |
| 5.0.1 | Ontology document row, version IRI from data-version | `translate`, `TParams.versionIRI` | parameter | IRI construction not given. |
| 5.0.2 | T^OntID, abbreviated form test | `tOntID`, `isAbbreviatedOnt` | full | `go/gosubset_prok` (Obs. 30). |
| 5.0.3 | data-version, import, remark rows | `tHeaderAxioms`, `tHeaderAnns` | full | |
| 5.0.3 | subsetdef row | `tHeaderAxioms` | full | |
| 5.0.3 | synonymtypedef row | `tHeaderAxioms` | full | `SubAnnotationPropertyOf subsetdef` (Obs. 32). |
| 5.0.3 | generic `<Tag>` row | `tHeaderAnns` | full | Ontology-relative IRIs, T(ID) undefined (Obs. 26). |
| 5.0.4 | owl-axioms header, split axioms, predeclared prefixes | `owlAxiomsText`, `predeclaredPrefixes`, `spec_owl_axioms_layouts` | full | Axioms kept as text (`Axiom.raw`). |
| 5.0.4 | Writers: untranslatable axioms to owl-axioms | `owlToObo` | full | |
| 5.1 | Declarations: Class, ObjectProperty, AnnotationProperty, NamedIndividual | `tFrame` | full | Metadata typing clash (Obs. 37). |
| 5.2.1 | is_a, intersection_of, union_of, equivalent_to, disjoint_from rows | `tTermClause`, `tTermSets` | full | |
| 5.2.1 | relationship rows (metadata and not) | `tTermClause` | full | Argument order (Obs. 20). |
| 5.2.2 | gci_relation / gci_filler | `tSubject`, `spec_gci_example`, `spec_gci_with_typedefs` | full | Operand order (Obs. 29). |
| 5.3 | rel(): cardinality, all_only, all_some, some | `tRel`, `numQ`, `spec_class_expression_rows` | full | Stray X (Obs. 23); cardinality 0 (Obs. 31). |
| 5.4 | Typedef rows: domain, range, inverse_of, transitive_over, holds_over_chain, equivalent_to_chain, is_a, union_of, intersection_of, disjoint_from, characteristics | `tTypedefClause` | full | `union_intersection_of` name; `AnnotationAssertion(TODO)` translated without it. |
| 5.4 | is_asymmetric row | `tTypedefClause` | full | No grammar production. |
| 5.4 | Inferred axioms row 1 | `tInferred`, `inferred_row1_sound` | full | Proved sound. |
| 5.4 | Inferred axioms row 2 | `tInferred`, `inferred_row2_printed_unsound`, `inferred_row2_repaired_sound` | full | Printed row unsound (Obs. 24). |
| 5.5 | instance_of, relationship, property_value rows | `tInstanceClause`, `tDatatype` | full | XSD-type IRI (Obs. 19). |
| 5.6 | Common annotation rows (name, def, comment, synonym, xref, subset, alt_id, obsolete, replaced_by, consider, created_by, creation_date, namespace, generic) | `tCommonClause`, `tName`, `scopeProp` | full | `def` vs `definition` (Obs. 21); generic row choices (Obs. 25). |
| 5.7 | Qualifiers to annotations, untranslated qualifiers | `tQuals`, `tAnnXrefs`, `untranslatedQualifiers` | full | Xref1 twice (Obs. 22). |
| 5.8 | Annotation vocabulary table | `vocabularyTable`, `spec_table_rows` | full | |
| 5.8.1 | Synonym semantics (shared name/exact synonym implies equivalence) | `impliedEquivalences`, `synonymAxioms`, `synonym_semantics` | simplified | Outside OWL; name-vs-synonym reading (Obs. 40). |
| 5.9.1 | Prefixes, idspace expansion | `tPrefix`, `headerIdspaces`, `spec_identifier_rows` | full | |
| 5.9.2 | Identifier rows: canonical, non-canonical, unprefixed, URL | `tId`, `tIdBase`, `spec_ontology_iris` | full | |
| 5.9.3 | Relation identifiers, xref substitution tiers | `relFormal`, `relMapOf`, `shorthandAxioms`, `spec_relation_precedence` | full | |
| 5.10 | Post-processing: table rows, removal of "-" rows | `postProcess`, `ppAxiom`, `spec_post_processing` | simplified | Max-cardinality on transitive drops axiom (Obs. 27). |
| 5.11 | OWL to OBO: inverse of basic rows, name selection warning, comment joining, owl:Thing removal | `owlToObo`, `axiomToClause`, `owl_to_obo`, `obo_owl_obo_round_trip` | simplified | Only basic rows inverted; rest to owl-axioms. |
| 5.11 | Unsatisfiable classes not translatable | `owlToOboChecked`, `owlToOboChecked_unsat` | parameter | No result when a declared class is unsatisfiable; satisfiability (OWL 2 Direct Semantics) is the argument `satisfiable`. |
| 6 | Sublanguage notion | `Sublanguages.lean` | full | |
| 6.1.1 | DAG | `isDAG`, `dagEdges` | full | Equivalence claim (Obs. 38). |
| 6.1.2 | Dangling clauses | `danglingRefs`, `hasDangling`, `noDangling` | full | |
| 6.1.3 | Unidirectional | `unidirectional`, `inversePairs` | full | |
| 6.1.4 | Fully asserted | `fullyAsserted` | parameter | Entailment parameter. |
| 6.1.5 | Fully labeled | `fullyLabeled` | full | |
| 6.1.6 | Uniquely labeled (across ontologies) | `uniquelyLabeled` | full | Set of other ontologies a parameter. |
| 6.1.7 | Locally uniquely labeled | `locallyUniquelyLabeled` | full | |
| 6.1.8 | No equivalence axioms | `noEquivalenceAxioms` | full | |
| 6.1.9 | No obo-namespace crossing | `noNamespaceCrossing` | full | |
| 6.1.10 | Singly labeled edges | `singlyLabeledEdges` | full | |
| 6.1.11 | No disjointness axioms (OBO and OWL readings) | `noDisjointnessOBO`, `noDisjointnessOWL` | full | |
| 6.1.11 (second) | No qualifier lists | `noQualifierLists` | full | |
| 6.1.12 | No owl-axioms header | `noOwlAxiomsHeader` | full | |
| 6.1.13 | No imports | `noImports` | full | |
| 6.2 | OBO Basic | `oboBasic`, `oboBasicDecidable` | full | Includes 6.1.4 through the parameter. |
| 6.3 | Conversion: declare dangling frames | `declareDangling`, `sublanguage_dangling` | full | |
| 6.3 | Other conversions (e.g. removing axioms) | - | informative | The text only says translation to a sublanguage is "in general lossy"; it states no requirement beyond the dangling-clause conversion (previous row). |
| 7 | Macro idea, IAO properties | `iaoExpr`, `iaoAssert` | full | |
| 7.1 | expand_expression_to / expand_assertion_to templates, variables ?X ?Y | `templateOf`, `subst1`, `subst2` | full | |
| 7.2 | Expansion and replacement table | `expandCE`, `expandAxiom`, `expandMacros`, `macro_expansion` | simplified | Manchester reading is a parameter. |
| 7.3 | GCI enhancement table | `gciAxioms`, `macroSites` | simplified | AllValuesFrom row (Obs. 28). |
| 7.4 | Placement of generated axioms (recommended) | `macroRecommended` | simplified | Separate-ontology IRI left to id-policy. |
| 8.1.1 | White space conventions | `followsWhitespaceConventions`, `serialize` | full | |
| 8.1.2 | File comments for opaque IDs | `commentText`, `file_comments` | full | |
| 8.1.3 | Tag ordering (guide's order) | `headerOrder`, `termOrder`, `typedefOrder`, `instanceOrder`, `sortDoc` | full | Reorders owl-axioms (Obs. 39). |
| 8.1.4 | Escaping characters | `escUnquoted`, `quoted` | simplified | No escape for `,` exists (Obs. 12). |
| 8.2.1 | Class ID policy | `followsIdPolicy`, `identifier_recommendations` | parameter | Zero-padded numeric local identifier of at least 7 digits is checked; "ID-spaces must be registered and approved" is the OBO Foundry registry, the argument `registered`. |
| 8.2.2 | Relation IDs, BFO/RO xrefs, shorthand | `relationXrefRecommended`, `identifier_recommendations` | full | |
| 8.3 | Individuals discouraged | - | informative | Advice. |
| 8.4 | Imports unchanged both ways | `imports_unchanged` | full | |
| 8.4 | Imports closure merging with tools | - | omitted | Tool advice. |
| 8.4.1 | OBO-Edit catalog files | `parseCatalog`, `catalog_example` | full | |
| 9 | References | - | informative | Bibliography. |
| Guide | Escape table, tag meanings | `OC.decode`, Translate comments | full | |
| Guide | Examples (G2 phase, metadata, treat-xrefs, genus-differentia, header lines, instance john, frames) | `ExamplesGuide.lean` | full | |
| Guide | Serializer conventions (frame order, clause order, xref order) | `sortDoc`, `serialize`, `serializer_conventions` | full | |
| Guide | @en language tags on labels | - | omitted | Conflicts with spec (Obs. 33). |
| Guide | OBO 1.2 compatibility notes | - | informative | History of 1.2 versus 1.4; the 1.4 requirements are the rows of sections 3 and 4. |

## Validation

- Every file compiles in dependency order: Base, Grammar, Syntax, Parser, Structure, Owl, Translate, Sublanguages, Macros, Serializer, ExamplesSpec, ExamplesGuide, ExamplesMore, Synonyms, then `OboFormat.lean`.
- Specification examples (ExamplesSpec): the §5.0.4 header (each line a `header-clause` in both readings, parsed and translated), the two "Allowed" and the recommended owl-axioms layouts, the §5.2.2 GCI examples, ontology IRIs (§5.0.2), identifier rows (§5.9.2), relation precedence (§5.9.3), all class-expression rows, the §5.8 table, Typedef chains, post-processing, subsetdef/synonymtypedef, §4 structure, namespaces, genus-differentia.
- Guide examples (ExamplesGuide): G2 phase, metadata, treat-xrefs macros, genus-differentia, header lines, instance john, frame lines, plus edge cases (CR LF, blank lines and form feed, comments, empty IDs, escapes).
- ExamplesMore: §5.1 typing clash, every §6 characteristic, §7 expansion and GCIs, §5.11 and a round trip, §8.1.2 comments, serializer round trip `parse (serialize d) = some (sortDoc d)` on examples, §8.2, §8.4, §8.4.1.
- Expected values are taken from the documents' text; where a document gives no output (for example the full OWL of a guide example) the value was derived by hand from the tables, then compared.
- `#print axioms` (scratch file outside the repository) on 15 main theorems: only `propext`, `Classical.choice`, `Quot.sound` (several use fewer or none).

## Stated claims not proved

- `parse` agrees with `isOboDoc .repaired` (checked on examples only).
- Fuel in `star` and the parser is enough for every input (chosen as input length + 2; not proved).
- §5.11 "OWL to OBO is the inverse of OBO to OWL" for the basic rows (one round-trip example only).
- §6.1.1 "an EquivalenceAxiom between two named classes is not a DAG" (shown not to follow from the definition, Obs. 38).
- §5.10 post-processing preserves the meaning in OWL DL (no OWL semantics modelled).
- Serializer output parses back to the sorted document (examples only).

## Observations

1. "OBO Flat File Format 1.4 Syntax and Semantics [WORKING DRAFT] Editor's Draft: May 2012" (front matter). Treated as the specification as given. none.
2. "EOL ::= {WhiteSpaceChar} [ QualifierBlock ] {WhiteSpaceChar} [ HiddenComment ] {WhiteSpaceChar} NewLineChar" (2.3). One NewlineChar ends a line, so CR LF files cannot be Term frames (`'[Term]' nl id-Tag`); kept as printed, `crlf_rejected`. possible defect in normative text.
3. "NewlineChar ::= \r | \n | U+000A | U+000C | U+000D" (2.2.1). Form feed counted as a line break, as printed. narrow (ambiguity).
4. "OBOChar ::= '\:' | '\"' | '\!' | '\' Alpha-Char" (2.2.2). The meaning of escapes is not given; guide table used (`\n` new line, `\t` tab, `\W` space). narrow (ambiguity).
5. "date-Tag DD:MM:YYYY ws hh:mm" and "import-Tag IRI | filepath" (3.2). DD:MM:YYYY, hh:mm, IRI, filepath, OBONamespace, IDPrefix, XSD-Type, ISO-8601-DateTime, UnreservedToken, PropertyValueTagValue, Relation-ID and DblQuote are never defined; IRI/filepath/date-time are parameters, the rest given the obvious reading. narrow (ambiguity).
6. "treat-xrefs-as-relationship-Tag IDPrefix Rel-ID" (3.2); also `relationship-Tag Rel-ID Rel-ID` (3.4), `property_value-Tag Relation-ID ID` (3.5), synonym `[ ws SynonymType-ID ] XrefList` (3.3). No white space between two values, so the guide's own lines are rejected as printed; repaired reading adds `ws`. possible defect in normative text.
7. "import-Tag IRI | filepath" (3.2). Read as printed, `filepath` alone is a header clause, so with `UnreservedToken` a header can absorb any text (`printed_header_absorbs`); repaired reading is `import-Tag ( IRI | filepath )`. possible defect in normative text.
8. "is-obsolete-BT" (3.4, 3.5). Tag spelled with a hyphen, unlike `is_obsolete` in 3.3 and the tables; repaired reading uses `is_obsolete`. possible defect in normative text.
9. "Unprefixed-ID ::= { ( NonWsChar - ':' ) }" (2.5). Zero characters allowed, so `id:` with an empty ID and `EXACT []` with an empty type ID are accepted; kept. narrow (ambiguity).
10. "QualifierList ::= Qualifier {',' ws Qualifier }" (2.3). Non-empty, while `{}` appears nowhere; kept non-empty. none.
11. "URL-as-ID ::= ( 'http:' | 'https:' ) { NonWsChar }" (2.5). Also matches NonCanonical-Prefixed-ID; URL chosen first for translation. narrow (ambiguity).
12. "Note that commas and square brackets in the xref need to be escaped" (2.6) and 8.1.4. `\,` and `\\` are not OBOChar (`'\'` excluded, only `\` + Alpha-Char, `:`, `"`, `!`), so the required escape cannot be written. possible defect in normative text.
13. "Qualifier ::= Rel-ID '=' QuotedString" (2.3). Rel-ID may contain `=`, `"` and `,`, so `{a="1",b="2"}` is also one qualifier; parser takes the shortest Rel-ID. narrow (ambiguity).
14. "UnquotedString ::= { OBOChar - ... }" (2.4). Where an unquoted value ends before a trailing EOL is ambiguous; parser ends it at the first position where the rest is an EOL. narrow (ambiguity).
15. "HiddenComment ::= '!' ..." (2.3). In header TVPs `!` is an OBOChar too; parser keeps the whole rest of a header line as the value. narrow (ambiguity).
16. "frames with the same id are merged" (4.1.1). Equal clauses with different qualifiers: qualifiers merged. narrow (ambiguity).
17. Header macro table (4.4.2). Conditions on the rows can depend on each other's output; all evaluated on the input document at once. narrow (ambiguity).
18. "format_version Header zero or one" (4.4 table) vs `format-version` (3.2). Printed spelling never matches; repaired uses `format-version`. narrow (table).
19. "XSD-Type" values translated by 5.9.2 (5.5) give `obo/xsd_#string`-style IRIs for `xsd:string`; repaired reading expands predeclared prefixes. possible defect in normative text.
20. "AnnotationAssertion(T(Qualifiers) T(Class-ID) T(Rel-ID) T(Target-Class-ID) )" (5.2.1). Property and subject swapped relative to OWL; translated with Rel-ID as property. possible defect in normative text.
21. "def(String Xrefs Qualifiers) AnnotationAssertion(... T(def) ...)" (5.6) while the 5.8 table maps `definition`. Repaired reading maps `def` to the IAO definition property. possible defect in normative text.
22. "Annotation( T(xref) T(Xref1)) .. Annotation( T(xref) T(Xref1))" (5.7). Second should be XrefN; read as XrefN. narrow (table).
23. 5.3 all_only/all_some rows contain a stray `X`; ignored. narrow (table).
24. Inferred axioms row 2 (5.4): printed chain order is unsound; `inferred_row2_printed_unsound` gives a counter-model, the reversed chain is proved sound. possible defect in normative text.
25. "<Tag>(String Qualifiers)" generic rows (5.6). Value typing (string vs IRI) and scope of the row chosen per tag. narrow (ambiguity).
26. "<Tag>(String Qualifiers) AnnotationAssertion(T(Qualifiers) T(<Tag>) T(ID) T(String))" (5.0.3). There is no ID in a header; ontology IRI used and tags made ontology-relative. possible defect in normative text.
27. "ObjectMaxCardinality ... -" (5.10). "-" read as "remove the axiom". narrow (ambiguity).
28. 7.3 table, AllValuesFrom row produces SomeValuesFrom; repaired reading keeps AllValuesFrom. narrow (table).
29. The 5.2.2 GCI example's operand order differs from the rule; rule followed. narrow (example).
30. "only alphanumeric characters, plus '_', '-' and '.'" (5.0.2). `go/gosubset_prok` is therefore not abbreviated and becomes an IRI as is. none.
31. Cardinality 0 qualifiers caught by the first row in 5.3. none.
32. "synonymtypedef(ID String [Scope]) AnnotationProperty(T(ID)) SubAnnotationPropertyOf( T(ID) T(subsetdef) )" (5.0.3). Should be synonymtypedef; repaired reading uses it. possible defect in normative text.
33. Guide examples give labels with `@en`; spec gives plain strings. Spec followed. narrow (example).
34. "treat-xrefs-as-has-subclass(Prefix) xref(Prefix:B) ∈ Frame[A] is_a(Prefix:A) ∈ Frame[B]" (4.4.2), same for reverse-genus-differentia. Frame and prefix placement garbled; repaired reading adds `is_a(A)` to frame `Prefix:B`. possible defect in normative text.
35. "typedef-frame ::= [ nl ] '[Typedef]'" vs Term frames with `nl*` (3.3-3.5). Two blank lines before a Typedef are rejected; kept. narrow (ambiguity).
36. Header comments `! ...` become part of a header value (3.2 with TVP). Kept. narrow (ambiguity).
37. "Typedef(Rel-ID) is_metadata_tag(true) ∈ TypedefFrames[Rel-ID] AnnotationProperty(T(Rel-ID)) T^P(Clause-1)..." (5.1). The T^P rows give object-property axioms on an annotation property (OWL 2 DL typing clash), `metadata_typedef_typing`. possible defect in normative text.
38. "any ontology that contains an EquivalenceAxiom between two named classes is not a DAG" (6.1.1). Does not follow from the edge definition; `dag_equivalence_claim`. narrow (ambiguity).
39. Guide serializer ordering sorts `remark` and `owl-axioms` clauses alphabetically, which breaks axioms split over clauses (5.0.4); `serializer_reorders_owl_axioms`. narrow (guide).
40. "If an ontology contains two classes which share either primary label (name) or exact synonym, then these classes are equivalent" (5.8.1). A name equal to another class's exact synonym counted as shared. narrow (ambiguity).
