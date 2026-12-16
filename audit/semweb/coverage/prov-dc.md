# Dublin Core to PROV Mapping (PROV-DC): Lean translation coverage

## Documents

| Document | Status and date | URL | Saved copy |
|---|---|---|---|
| Dublin Core to PROV Mapping | W3C Working Group Note, 30 April 2013 (NOTE-prov-dc-20130430). A Note, not a Recommendation; all its references are "Informative references", and its status section still carries the boilerplate "This is a draft document". | https://www.w3.org/TR/prov-dc/ (= http://www.w3.org/TR/2013/NOTE-prov-dc-20130430/) | `src/prov-dc.html`; text with HTML comments removed `src/prov-dc-nocomments.txt` (used for translation); text including comments `src/prov-dc.txt` |
| [PROV-DC-DIRECT-MAPPINGS] Dublin Core to PROV mapping file | 30 April 2013 (owl:versionInfo "2013-04-30") | https://www.w3.org/ns/prov-dc-directmappings.ttl | `src/prov-dc-ttl.ttl` |
| [PROV-DC-REFINEMENTS] PROV-O refinements for Dublin Core file | 30 April 2013 | https://www.w3.org/ns/prov-dc-refinements.ttl | `src/prov-dc-refinements.ttl` |
| PROV errata page | read 2026-12-12; "Errata for PROV-DC ... None reported." | https://www.w3.org/2011/prov/errata.html | `src/errata.html` |
| PROV namespace files (only to classify which `prov:` terms exist: PROV-O, PROV-AQ, prov-o-inverses, prov-dc parts) | served 2026-12-12 | https://www.w3.org/ns/prov-o.ttl, https://www.w3.org/ns/prov-aq.ttl, https://www.w3.org/ns/prov.ttl | `src/prov-o.ttl`, `src/prov-aq.ttl`, `src/prov.ttl` |

All saved copies are under `semweb-audit-scratch/full/prov-dc/src/` (outside the repository),
downloaded 2026-12-12. Text inside HTML comments of the Note (for example a commented-out row
`dct:isVersionOf owl:equivalentProperty prov:wasRevisionOf`, and a commented-out Table 9 row for
`dct:date`) is not part of the published Note and was not translated.

No `Owl2Verify/SemWeb/Full/` module is imported and nothing was copied. An earlier, shorter
translation of this Note exists as a secondary document of another module
(`Owl2Verify/SemWeb/Full/OwlRlRif/ProvDc.lean`, coverage `owl-rl-rif.md`, Observations 22-29);
it was read for its observations only. There is no earlier fragment module for PROV-DC under
`Owl2Verify/SemWeb/*.lean`.

Lean files (namespace `Owl2Verify.SemWeb.Full.ProvDc`): `Owl2Verify/SemWeb/Full/ProvDc.lean` and
the parts `ProvDc/Vocab.lean`, `ProvDc/Direct.lean`, `ProvDc/Complex.lean`, `ProvDc/Checks.lean`
(compiled in this order).

## Summary

100 items in the inventory: 86 full, 4 simplified, 3 parameter, 0 omitted, 7 informative.
1,392 lines of Lean in 5 files (largest part 466 lines). 64 theorems, 0 examples (all checks are
stated as theorems).

The three most important limits, in plain words:

1. SPARQL is not translated: the complex mappings run on a small interpreter that handles only
   what these queries use (matching a set of triple patterns, filling in the template with fresh
   blank nodes per match). The printed queries are not valid SPARQL in several places; they were
   transcribed as the triples they obviously mean.
2. The meaning of the direct mappings is the "if" reading of sub-property, sub-class and
   equivalence (what OWL 2 RL rules compute), over interpretations that are just sets of triples;
   there are no datatypes, no axiomatic triples, and none of the PROV-CONSTRAINTS rules the Note
   mentions.
3. Prose-only parts (rationale columns, the cleanup advice, Section 3.6) are either left out or
   modelled by a reading of the sentence (the inverse mapping, the ordering-based conflation,
   `dct:isReplacedBy`), and those readings are marked simplified.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | DC Terms: 55 properties of the /terms/ namespace ("currently consists of 55 properties") | `DctProp`, `DctProp.all`, `DctProp.all_length` | full | list from [DCTERMS] 2012 as cited; matches Tables 2 + provenance |
| 1 | DC Terms classes (22) | `DctClass`, `DctClass.all_length` | full | equals Table 3 |
| 1 | `prov:` terms used | `ProvTerm`, `ProvTerm.source` | full | `source` is data from the PROV namespace files, not from the Note |
| 1.1 | Table 1 namespaces (5 rows) | `table1`, `Iri.namespace`, `table1_prefixes_distinct` | full | `rdf:` and `xsd:` are used but not listed |
| 2.1 | Table 2, Descriptive metadata (What) row | `table2` | full | 29 terms |
| 2.1 | Table 2, Provenance Who row | `table2` | full | |
| 2.1 | Table 2, Provenance When row | `table2` | full | |
| 2.1 | Table 2, Provenance How row | `table2` | full | |
| 2.1 | "one very special term: provenance ... not included in any of the aforementioned categories" | `specialTerm`, `table2Cat`, `table2_partition` | full | |
| 2.1 | "a total of 25 out of 55 terms" (descriptive) | `descriptive_count_vs_text` | full | Table 2 has 29 (Observation 1) |
| 2.1 | Agency terms: "All properties have dct:Agent as range" | `AgencyRangeClaim` | parameter | ranges belong to [DCTERMS]; claim stated against a range function |
| 2.1 | Table 3, Descriptive metadata row | `table3` | full | |
| 2.1 | Table 3, Provenance (Who) row | `table3`, `table3_partition` | full | |
| 2.2 | Example 1 (metadata record) | `example1`, `example1Graph` | full | dates are plain literals as printed |
| 2.2 | "dct:title, dct:subject and dct:format are descriptions of the resource" | `example1_descriptive` | full | |
| 2.2 | Approach 1 (Figure 1): specializations for used and resulting entity | `whoTemplate`, `qPublisher`, `figure1_publisher` | full | |
| 2.2 | Approach 2 (Figure 2) "invalid translation": generated and then used by the same activity | `figure2`, `usedAndGeneratedBySame`, `approach2_conflates_approach1_not` | simplified | the PROV ordering constraint ("PROV entities must exist before being used") is reduced to "used and generated by the same activity" |
| 3.1 | Meaning of rdfs:subPropertyOf, rdfs:subClassOf, owl:equivalentClass, owl:equivalentProperty | `Axiom.Sat`, `Model`, `Entails`, `Entails.mono_graph`, `Entails.mono_axioms` | simplified | "if" conditions over triple-set interpretations; not the full RDFS/OWL semantics |
| 3.1 | "by applying OWL 2 RL reasoning" | `Axiom.apply`, `applyInv`, `step`, `closure`, `directClosure`, `closure_sound`, `closure_extends` | simplified | rules prp-spo1, cax-sco, cax-eqc1/2, prp-eqp1/2, prp-inv1/2 only; fuel = rounds; soundness proved for all fuel |
| 3.1 | Table 4: dct:created subPropertyOf prov:generatedAtTime | `table4` | full | |
| 3.1 | Table 4: dct:creator subPropertyOf prov:wasAttributedTo | `table4` | full | |
| 3.1 | Table 4: dct:contributor subPropertyOf prov:wasAttributedTo | `table4` | full | |
| 3.1 | Table 4: dct:dateAccepted subPropertyOf prov:generatedAtTime | `table4` | full | |
| 3.1 | Table 4: dct:dateCopyrighted subPropertyOf prov:generatedAtTime | `table4` | full | misspelt in the mapping file (Observation 2) |
| 3.1 | Table 4: dct:dateSubmitted subPropertyOf prov:generatedAtTime | `table4` | full | |
| 3.1 | Table 4: dct:hasFormat subPropertyOf prov:alternateOf | `table4` | full | |
| 3.1 | Table 4: dct:isFormatOf subPropertyOf prov:alternateOf | `table4` | full | |
| 3.1 | Table 4: dct:isFormatOf subPropertyOf prov:wasDerivedFrom | `table4` | full | |
| 3.1 | Table 4: dct:issued subPropertyOf prov:generatedAtTime | `table4` | full | |
| 3.1 | Table 4: dct:modified subPropertyOf prov:generatedAtTime | `table4` | full | |
| 3.1 | Table 4: dct:publisher subPropertyOf prov:wasAttributedTo | `table4` | full | |
| 3.1 | Table 4: dct:references subPropertyOf prov:wasDerivedFrom | `table4` | full | missing from the mapping file (Observation 4) |
| 3.1 | Table 4: dct:rightsHolder subPropertyOf prov:wasAttributedTo | `table4` | full | |
| 3.1 | Table 4: dct:source subPropertyOf prov:wasDerivedFrom | `table4` | full | |
| 3.1 | Table 5: dct:Agent equivalentClass prov:Agent | `table5` | full | |
| 3.1 | Table 5: dct:BibliographicResource subClassOf prov:Entity | `table5` | full | |
| 3.1 | Table 5: dct:LicenseDocument subClassOf prov:Entity | `table5` | full | |
| 3.1 | Table 5: dct:LinguisticSystem subClassOf prov:Plan | `table5` | full | |
| 3.1 | Table 5: dct:Location equivalentClass prov:Location | `table5` | full | |
| 3.1 | Table 5: dct:MethodOfAccrual subClassOf prov:Plan | `table5` | full | |
| 3.1 | Table 5: dct:MethodOfInstruction subClassOf prov:Plan | `table5` | full | |
| 3.1 | Table 5: dct:RightsStatement subClassOf prov:Entity | `table5` | full | |
| 3.1 | Table 5: dct:PhysicalResource subClassOf prov:Entity | `table5` | full | |
| 3.1 | Table 5: dct:Policy subClassOf prov:Plan | `table5` | full | |
| 3.1 | Table 5: dct:ProvenanceStatement subClassOf prov:Bundle | `table5` | full | |
| 3.1 | Table 6: prov:hadPrimarySource subPropertyOf dct:source | `table6` | full | |
| 3.1 | Table 6: prov:wasRevisionOf subPropertyOf dct:isVersionOf | `table6` | full | |
| 3.1 | Table 7: prov:Location subClassOf dct:LocationPeriodOrJurisdiction | `table7`, `location_chain` | full | `owl:subClassOf` in the mapping file (Observation 3) |
| 3.1 | Table 8: dct:hasFormat subPropertyOf prov:hadDerivation | `table8` | full | |
| 3.1 | Table 8: dct:hasVersion subPropertyOf prov:hadRevision | `table8`, `hasVersion_gives_revision` | full | Observation 6 |
| 3.1 | Table 8: dct:isReferencedBy subPropertyOf prov:hadDerivation | `table8` | full | |
| 3.1 | Table 8: dct:provenance subPropertyOf prov:has_provenance | `table8` | full | |
| 3.1 | Table 8 title: targets "not included in the core" of PROV | `table8_targets_not_core` | full | checked against PROV file data |
| 3.1 | Table 8 "Inverse property of ..." (inverse PROV properties) | `provOInverses`, `InvSat` | parameter | inverse pairs are a parameter; the default is the `owl:inverseOf` pairs of prov-o-inverses |
| 3.1 | Direction of Tables 4-8 (DC to PROV, PROV to DC) | `tables_direction` | full | |
| 3.1 | Example 1: "prov:generatedAtTime at two different times" | `example1_two_generation_times`, `example1_two_generation_times_entailed` | full | |
| 3.1 | Rationale column of Tables 4-8 | — | informative | prose |
| 3.2 | prov:Publish subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Contribute subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Create subClassOf prov:Activity, prov:Contribute | `refinements` | full | two statements |
| 3.2 | prov:RightsAssignment subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Modify subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Accept subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Copyright subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Submit subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Replace subClassOf prov:Activity | `refinements` | full | |
| 3.2 | prov:Publisher subClassOf prov:Role | `refinements` | full | |
| 3.2 | prov:Contributor subClassOf prov:Role | `refinements` | full | |
| 3.2 | prov:Creator subClassOf prov:Role, prov:Contributor | `refinements` | full | two statements |
| 3.2 | prov:RightsHolder subClassOf prov:Role | `refinements` | full | |
| 3.3 | Complex mappings as SPARQL CONSTRUCT queries (template filled per solution, blank nodes per statement) | `Construct`, `evalBGP`, `instAll`, `Construct.run`, `runAll` | simplified | SPARQL delegated; basic graph patterns only, SPARQL 1.1 Query 16.2 template rules |
| 3.3 | "not all the direct mappings have a complex mapping associated" | `table4_without_complex` | full | |
| 3.3.1.1 | dct:creator query | `qCreator`, `example1_creator_size`, `example1_creator_kai` | full | |
| 3.3.1.2 | dct:contributor query | `qContributor` | full | |
| 3.3.1.3 | dct:publisher query | `qPublisher`, `figure1_publisher` | full | missing `;` (Observation 7) |
| 3.3.1.4 | dct:rightsHolder query | `qRightsHolder` | full | missing `;` (Observation 7) |
| 3.3.2 | "the mapping is only valid for those literals that have the datatype xsd:dateTime" | `dateTimeOk`, `Construct.runIf`, `dateTime_condition` | full | as an optional filter (Observation 12) |
| 3.3.2 | "the range for DC date properties is rdfs:Literal" | `DateRangeClaim` | parameter | ranges belong to [DCTERMS] |
| 3.3.2.1 | dct:date query | `qDate` | full | |
| 3.3.2.2 | dct:created query | `qCreated` | full | Observations 7, 8 |
| 3.3.2.3 | dct:issued query | `qIssued` | full | Observations 7, 8 |
| 3.3.2.4 | dct:modified query | `qModified` | full | Observations 7, 8 |
| 3.3.2.5 | dct:dateAccepted query | `qDateAccepted` | full | Observations 7, 8 |
| 3.3.2.6 | dct:dateCopyrighted query | `qDateCopyrighted` | full | Observation 8 |
| 3.3.2.7 | dct:dateSubmitted query | `qDateSubmitted` | full | Observations 7, 8 |
| 3.3.3.1 | dct:replaces query | `qReplaces`, `example1_replaces` | full | Observation 7 |
| 3.3.3.1 | "dct:isReplacedBy would produce a similar mapping, inverting the roles" | `qIsReplacedBy` | full | the sentence is translated as printed: the replaces mapping with the roles of document and document2 swapped, triggered by dct:isReplacedBy (Observation 5) |
| 3.4 | Renaming blank nodes to identifiers / conflating nodes | `renameNode` | informative | "Blank nodes could be renamed ... by the implementer": a permission; `renameNode` is kept as an illustration |
| 3.4 | Suggestion 1: pairs of properties referring to the same activity | `sameActivityPairs`, `same_activity_pairs_classes` | full | Observation 9 |
| 3.4 | Suggestion 1: the dct:creator + dct:created query (Figure 3) | `qCreatorCreated`, `cleanup1_example1`, `cleanup1_single_creator` | full | Observations 7, 10 |
| 3.4 | Suggestion 2: order activities, share the blank node between output and next input (Figure 4) | `conflateInOrder`, `figure4_ordering` | informative | "Another solution is to sort ... if known": a suggestion in a section that says providing conflation rules is not in scope; `conflateInOrder` and `figure4_ordering` are kept as an illustration |
| 3.5 | Table 9: 34 excluded properties with category | `table9`, `table9_length`, `table9_categories_agree`, `mapped_excluded_disjoint`, `properties_accounted` | full | rationale column omitted |
| 3.5 | Table 10: 10 excluded classes | `table10`, `classes_accounted` | full | rationale column omitted |
| 3.5 | Rule: a class that is the range of a descriptive property is left out | — | informative | describes why terms were left out of the mapping ("it has been left out"); the resulting lists (Tables 9 and 10) are translated in the full rows above |
| 3.6 | "If the refinements ... are used, then the inverse of the complex mapping patterns can be applied" | `Construct.inverse`, `inverse_creator_roundtrip`, `inverse_publisher_roundtrip` | informative | "the inverse of the complex mapping patterns can be applied": a statement of possibility ("can"), Section 3.6 says the mapping from PROV to DC is not part of the note; `Construct.inverse` is kept as an illustration |
| 3.6 | "if the refinements are not used then only a few DC statements can be inferred" | — | informative | prose claim, no rules |
| Mapping file | prov-dc-directmappings.ttl, 32 axioms as printed | `directMappingsTtl`, `tables_minus_file`, `file_minus_tables`, `location_chain_file`, `references_dateCopyrighted_file` | full | header metadata not transcribed |
| Mapping file | prov-dc-refinements.ttl, 15 axioms | `refinementsTtl`, `refinements_file_agrees` | full | header metadata not transcribed |
| Mapping files | Ontology headers (label, versionInfo, versionIRI, seeAlso, frbr links) | — | informative | ontology header metadata of the saved mapping files; not part of the note text |
| B | Changes since second public working draft (7 items) | `appendixB` | full | informative; checked as consistency |

Counts: 100 rows; full 86, simplified 4, parameter 3, omitted 0, informative 7.

## Validation

- Template sizes as printed (counted in the Note's queries): `template_sizes`.
- Example 1 through the direct mappings: two `prov:generatedAtTime` values (the Note's own
  statement in 3.1), computed (`example1_two_generation_times`) and as entailment via the
  soundness theorem (`example1_two_generation_times_entailed`); attribution to the four creators
  and the publisher (`example1_attribution`); fixed point after two rounds (`example1_fixpoint`).
- Example 1 through the complex mappings: creator mapping output size and content
  (`example1_creator_size`, `example1_creator_kai`), the Figure 1 description of the publisher
  mapping (`figure1_publisher`), replaces (`example1_replaces`), one activity per DC statement
  (`example1_one_activity_per_statement`, Section 1.2), new blank nodes on reapplying the queries
  (`reapplying_adds_blank_nodes`, Section 3.4).
- Agreement of complex and direct mappings: attribution agrees
  (`example1_complex_agrees_with_direct`); generation times do not (`example1_dates_disagree`).
- Section 2.2, Figures 1 and 2: `approach2_conflates_approach1_not`.
- Section 3.3.2 dateTime condition: `dateTime_condition`.
- Section 3.4 cleanup, Figures 3 and 4: `cleanup1_example1`, `cleanup1_single_creator`,
  `figure4_ordering`.
- Section 3.6 inverse mapping round trip: `inverse_creator_roundtrip`,
  `inverse_publisher_roundtrip`.
- Coherence of the tables: `table2_partition`, `table3_partition`, `table9_categories_agree`,
  `classes_accounted`, `properties_accounted`, `mapped_excluded_disjoint`, `complex_patterns`,
  `activity_classes`, `complex_classes_declared`, `appendixB`.
- Mapping files against the Note: `refinements_file_agrees`, `tables_minus_file`,
  `file_minus_tables`, `location_chain` vs `location_chain_file`,
  `references_dateCopyrighted_file`.
- Metatheory: `closure_sound` (every triple of the rule closure is entailed, for every number of
  rounds), `closure_extends`, `Entails.mono_graph`, `Entails.mono_axioms`, `mem_addNew`.
- No official test suite exists for this Note. Expected values come from the Note's text or from
  counting its printed queries and tables. A deliberately wrong expected value was checked to
  fail (scratch file).
- `#print axioms` (scratch file outside the repository) for `main_example1`,
  `main_file_vs_tables`, `closure_sound`, `example1_two_generation_times_entailed`,
  `tables_minus_file`, `file_minus_tables`, `properties_accounted`, `classes_accounted`,
  `table2_partition`, `approach2_conflates_approach1_not`, `inverse_creator_roundtrip`,
  `figure4_ordering`, `hasVersion_gives_revision`, `same_activity_pairs_classes`,
  `date_mappings_use_undefined_term`, `Entails.mono_graph`: only `propext`, `Classical.choice`,
  `Quot.sound` (some use none).

## Stated claims not proved

- Section 3.1: the direct-mapping approach "is supported by PROV but it does not comply with all
  the PROV constraints [PROV-CONSTRAINTS]" (PROV-CONSTRAINTS is not modelled here; only the two
  generation times are shown).
- Section 3.1: "PROV applications will be able to interoperate with these DC statements ... by
  applying OWL 2 RL reasoning": shown on Example 1 only, with a sound but not shown complete rule
  set.
- Section 2.2: "the first option provides a correct interpretation of the DC statements" (no
  notion of correct interpretation is modelled beyond `usedAndGeneratedBySame`).
- Section 3.6: without the refinements "only a few DC statements can be inferred".
- Section 2.1, Agency and date ranges (`AgencyRangeClaim`, `DateRangeClaim`): stated, not checked,
  since the DCMI ranges are outside this Note.

## Observations

1. "This category contains all the terms describing a resource without referring to its
   provenance (a total of 25 out of 55 terms)." (Section 2.1). Table 2 lists 29 descriptive terms;
   29 + 4 + 9 + 12 + `dct:provenance` = 55. Choice: Table 2 as printed (`descriptive_count_vs_text`).
   Rating: narrow (example count). Already in the earlier audit (owl-rl-rif Observation 26).
2. Mapping file: "dct:dateCopyRighted  rdfs:subPropertyOf  prov:generatedAtTime ." vs Table 4
   "dct:dateCopyrighted" (the DCMI term). The file's statement is about a term that does not exist,
   so `dct:dateCopyrighted` gets no generation time from the file (`file_minus_tables`,
   `references_dateCopyrighted_file`). Choice: Note's tables as the mapping; file transcribed as
   printed. Rating: narrow (ontology file). New.
3. Mapping file: "prov:Location  owl:subClassOf  dct:LocationPeriodOrJurisdiction ." vs Table 7
   "rdfs:subClassOf". There is no `owl:subClassOf` in OWL, so the statement has no effect and a
   `dct:Location` is no longer inferred to be a `dct:LocationPeriodOrJurisdiction`
   (`location_chain` vs `location_chain_file`). Choice: as Observation 2. Rating: narrow
   (ontology file). New.
4. Table 4 "dct:references rdfs:subPropertyOf prov:wasDerivedFrom" (and Appendix B "Added
   dct:references as a type of derivation") has no counterpart in the mapping file
   (`tables_minus_file`). Choice: as Observation 2. Rating: narrow (ontology file). New.
5. "The term dct:isReplacedBy would produce a similar mapping, inverting the roles of document and
   document2." (Section 3.3.3.1). No query is given, and `dct:isReplacedBy` is in no mapping table
   and not in Table 9; it is the only one of the 55 properties in that position
   (`properties_accounted`). Choice: a query derived from the sentence (`qIsReplacedBy`).
   Rating: narrow (ambiguity). Already in the earlier audit (Observation 27).
6. Table 8 "dct:hasVersion rdfs:subPropertyOf prov:hadRevision ... Inverse property of
   dct:isVersionOf." With `prov:hadRevision owl:inverseOf prov:wasRevisionOf` (prov-o-inverses),
   every `dct:hasVersion` statement yields a `prov:wasRevisionOf` statement, although Table 6
   argues that "West Side Story" is a version (adaptation) of "Romeo and Juliet", but not a
   revision (`hasVersion_gives_revision`; without inverses, `hasVersion_without_inverses`).
   Choice: inverses as a parameter. Rating: narrow (ontology-level inconsistency of the
   rationale). Already in the earlier audit (Observation 28).
7. Several printed queries are not valid SPARQL: "prov:wasDerivedFrom _:usedEntity" followed by
   another predicate without ";" (3.3.1.3, 3.3.1.4); "_:usedEntity a prov:Entity.
   prov:specializationOf ?document." (3.3.2.3-3.3.2.5, 3.3.2.7); "_:activity a prov:Activity,
   prov:Create;" followed by a new subject (3.3.2.2); "prov:specializationOf ?document2;" followed
   by a new subject (3.3.3.1); "_:activity a prov:Activity, prov:Create. prov:wasAssociatedWith
   ?agent prov:qualifiedAssociation" (3.4). Choice: the evident triples are transcribed. Rating:
   narrow (example query syntax). Already in the earlier audit (Observations 22, 23).
8. "prov:wasGeneratedAtTime ?date;" (Sections 3.3.2.2-3.3.2.7 and 3.4). No PROV file defines
   `prov:wasGeneratedAtTime`; Table 4 maps the same DC terms to `prov:generatedAtTime`. As a
   result the complex date mappings never produce a `prov:generatedAtTime` triple, and on
   Example 1 they disagree with the direct mappings (`date_mappings_use_undefined_term`,
   `example1_dates_disagree`). Choice: transcribed as printed. Rating: possible defect in
   normative text (the Note has no normative status, but these queries are its mapping
   definition). Already in the earlier audit (Observation 24).
9. "In DC certain properties refer to the same activity (e.g., creator and created, publisher and
   issued, modified and contributor, etc.)" (Section 3.4). The complex mappings type the activity
   of dct:modified as `prov:Modify` and that of dct:contributor as `prov:Contribute`, which the
   refinements do not relate, so conflating them would give one activity both types
   (`same_activity_pairs_classes`). Choice: pairs recorded as stated. Rating: narrow (example).
   New.
10. The Section 3.4 conflation query for dct:creator and dct:created makes one activity per
    (creator, date) solution; on Example 1, with four creators, it gives four Create activities
    (five without it), not one (`cleanup1_example1`). Choice: SPARQL template semantics as
    defined. Rating: narrow (example). New.
11. Table 8 rationale "dct:provenance is mapped as a subclass" (it is mapped as a sub-property),
    and Table 4 rationale "according to cdt:hasFormat" (for dct:). Choice: ignored (rationale not
    transcribed). Rating: narrow (typos). Already in the earlier audit (Observation 29).
12. "the mapping is only valid for those literals that have the datatype xsd:dateTime" (Section
    3.3.2), but the queries contain no FILTER and Example 1's dates are plain literals. Choice:
    both readings available (`Construct.run`, `Construct.runIf dateTimeOk`; `dateTime_condition`).
    Rating: narrow (ambiguity). Already in the earlier audit (Observation 25).
13. "In this category, we have three terms: dct:contributor, dct:creator and dct:publisher."
    (Section 3.3.1), but the category has four subsections, including dct:rightsHolder. Choice:
    four Who mappings. Rating: narrow. New.
