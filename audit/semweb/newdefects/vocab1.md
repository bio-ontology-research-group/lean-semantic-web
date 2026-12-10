# SKOS, PROV and OWL-Time: audit of translation observations

Date of runs: 2026-12-10. Inputs, drivers and raw outputs: `semweb_ext/newdefects/vocab1/` (`time/`, `prov/`, `java/Chk.java`, `run.sh`). Scratch and installs: `$DATA/semweb-audit-scratch/newdefects/vocab1/` (compiled driver, copies of the W3C-served `time.ttl`, `prov-o.ttl`, `gregorian.ttl`, a copy of the Cheney checker).

## Summary

42 observations (SKOS 7 = NVOC-1..7, PROV 17 = NVOC-8..24, OWL-Time 18 = NVOC-25..42).

| Verdict | Count |
|---|---|
| CONFIRMED-NORMATIVE | 3 (NVOC-27, 30, 38) |
| CONFIRMED-NARROW | 19 |
| KNOWN | 4 (NVOC-7, 24, 34, 36) |
| ALREADY AUDITED | 7 (NVOC-1, 3, 5, 8, 20, 39, 40) |
| REFUTED | 9 (NVOC-2, 14, 15, 18, 28, 29, 35, 41, 42) |

Impact, for the 14 items where a Part B run or a field search was done: WRONG-OR-DIVERGENT-REAL 2 (NVOC-34, 37); DIVERGENT-CONSTRUCTED 4 (NVOC-24, 25, 27, 38); UNIFORM-REPAIR 3 (NVOC-9/10 together, 36); FOLLOWS-TEXT 1 (NVOC-21); NO-EFFECT 1 (NVOC-22); NOT-TESTED 3 (NVOC-12, 26, 30, with a constructed disagreement for 30). The other items are typos or have no behaviour to test.

The results that matter:

1. **OWL-Time section 6 (the IANA link-relation texts), NVOC-30.** Three of the fifteen descriptions are weaker than the section 4.2 definitions they cite: `intervalIn` admits equal intervals, `intervalOverlappedBy` and `intervalOverlaps` each omit one clause. A 4-point enumeration shows 6, 5 and 5 of 36 interval pairs on which the two texts disagree. The same wording is in the live IANA registry (record updated 2022-10-07) and in the editors' draft, and no issue reports it. No software that consumes these link relations was found, so there is no observed effect.
2. **`MonthOfYear` cannot be open to other calendars, NVOC-38.** 4.1.10 makes `MonthOfYear` a subclass of the Gregorian-fixed `DateTimeDescription` and says membership is open. HermiT 1.4.6 and Openllet 2.6.5 both find a Hebrew-calendar month individual inconsistent. The document's own Example 5.2 (`ex:Sivan` as `monthOfYear`) makes `ex:Sivan` a Gregorian `DateTimeDescription`, which both reasoners derive. With a `time:generalMonth` value, Openllet reports inconsistent and HermiT says consistent (it ignores the `xsd:gMonth` restriction).
3. **The ontology files differ from the document in ways that real software already hits.** `greg:` is `.../gregorian#` in the document and `.../gregorian/` in the file: two published libraries split (SeMPyRO uses `#`, OWLSharp.Extensions uses `/`). `unitDecade`, `unitCentury`, `unitMillenium` are promised by 4.1.15 but absent from the served file, while public data and code use them. The 5.7 PROV alignment with a property chain over a datatype property is already reported (w3c/sdw-time #14); in my run neither reasoner derives `prov:endedAtTime` from it.

Nothing found changes a PROV-CONSTRAINTS verdict. The one checker available (Cheney's, 2013) already reads the unclear attribute-list rules the sensible way.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NVOC-1 | SKOS 5.4.1 S14 | printed S14 allows two untagged prefLabels | ALREADY AUDITED | 2011 erratum; vocabularies.md "checked and found sound" | not needed |
| NVOC-2 | SKOS 5.4 S12 | "RDF plain literals" is RDF 1.0 wording | REFUTED | earlier audit rejected it; RDF 1.1 Concepts keeps plain literal readable as xsd:string / langString | no Part B |
| NVOC-3 | SKOS 8.6.2 | refers to example 26 for A, B, C (Example 25) | ALREADY AUDITED | vocabularies.md "candidates rejected" | typo |
| NVOC-4 | SKOS App. A | hasTopConcept entry has "Label: label" (file: "has top concept") | CONFIRMED-NARROW | not in SKOS errata | typo |
| NVOC-5 | SKOS S27, S46 | not OWL 2 DL axioms | ALREADY AUDITED | VOC-3, wild/vocabularies.md | done earlier |
| NVOC-6 | SKOS 5.6.3 | calls SKOS-XL "Appendix A" (it is B) | CONFIRMED-NARROW | not in SKOS errata | typo |
| NVOC-7 | SKOS S48, S58 | integrity conditions placed among definitions | KNOWN | 2013 SKOS erratum | no Part B |
| NVOC-8 | PROV-CONSTRAINTS 7.1 | normal form unique up to isomorphism | ALREADY AUDITED | VOC-1 | done earlier |
| NVOC-9 | PROV-C. Def. 2, Inf. 7, 21 | `[]` in rule conclusions read literally | CONFIRMED-NARROW | no erratum ("None reported") | UNIFORM-REPAIR (one checker) |
| NVOC-10 | PROV-C. Inf. 16 | `entity(e)` = `entity(e,[])` matches only attribute-free entities | CONFIRMED-NARROW | none | UNIFORM-REPAIR (one checker) |
| NVOC-11 | PROV-C. Inf. 12, Table 1 | `[prov:type='prov:Revision']` read as "contains this pair" | CONFIRMED-NARROW | none | not tested (clear intent) |
| NVOC-12 | PROV-C. Constraint 28 (and 29) | same name `_attrs` in both statements | CONFIRMED-NARROW | none | NOT-TESTED (checker source reads the sensible way; the checker crashed on my input) |
| NVOC-13 | PROV-C. Def. 2, 3 | "wasInvalidated" typo; `e` for an activity | CONFIRMED-NARROW | none | typo (first one verified at line of Def. 2) |
| NVOC-14 | PROV-C. Constraint 51 | "g and u MUST NOT be -" | REFUTED | the three rules that follow fix the reading | none |
| NVOC-15 | PROV-C. Constraint 53 | omits wasDerivedFrom | REFUTED | text explains only wasInfluencedBy; checker follows the text; no sentence says derivation ids must be disjoint | none |
| NVOC-16 | PROV-C. 1.2, 6, 7.1, Constraint 47 | "three" vs "four" kinds of constraints (713 vs 2210), wrong section numbers (3174), equal vs isomorphic | CONFIRMED-NARROW | none | editorial (Constraint 47 intro not re-checked) |
| NVOC-17 | PROV-C. Def. 3 vs PROV-N | `used(a,e)` is no short form in Def. 3 (only `used(id;a,attrs)`) | CONFIRMED-NARROW | none | not tested; clear intent |
| NVOC-18 | PROV-DM 5.x | "at least one MUST be present" vs attribute list | REFUTED | the same sentence lists `attributes` among the four optional items | none |
| NVOC-19 | PROV-DM examples | wrong section reference in Example 17 (verified), missing `]` in Example 25 (not checked), erratum dm-1 | CONFIRMED-NARROW | dm-1 is recorded | editorial |
| NVOC-20 | PROV-O 1, App. A | five non-RL axioms, punning | ALREADY AUDITED | VOC-2 | done earlier |
| NVOC-21 | PROV-O Table 3 / file | no chain `qualifiedInfluence o influencer -> wasInfluencedBy` (13 other rows have one) | CONFIRMED-NARROW | none found | FOLLOWS-TEXT (the file) |
| NVOC-22 | PROV-O App. B | "only two" inverses; file and section 4 have three (`influenced`) | CONFIRMED-NARROW | none | NO-EFFECT |
| NVOC-23 | PROV-O | `Plan` has two categories; `hadMember` component "expanded" | CONFIRMED-NARROW | none | editorial |
| NVOC-24 | PROV-O file | errata o-4, o-5 not applied | KNOWN | https://www.w3.org/2011/prov/errata.html (o-4 report https://www.w3.org/mid/C0F083F7-3D6E-4744-9E81-29D9C035C140@inf.ed.ac.uk); unfixed in the 3 Sep 2025 file | DIVERGENT-CONSTRUCTED |
| NVOC-25 | OWL-Time 4.2.10 | range `DurationDescription`; A.2 and file: `GeneralDurationDescription` | CONFIRMED-NARROW | none | DIVERGENT-CONSTRUCTED |
| NVOC-26 | OWL-Time 4.2.25 | no "SubProperty of intervalIn" for During (3.1 says In = During, Starts, Finishes; file has it) | CONFIRMED-NARROW | none | NOT-TESTED (file has the axiom) |
| NVOC-27 | OWL-Time 4.1.15 | ten units promised, served file has seven | CONFIRMED-NORMATIVE | related: w3c/sdw-time #18 (closed; HTML only) | DIVERGENT-CONSTRUCTED, used in real data |
| NVOC-28 | OWL-Time 4.2.2 | `before` transitivity not stated | REFUTED | follows from the definition of `before` | none |
| NVOC-29 | OWL-Time 3.1, 4.2 | `hasBeginning`, `hasEnd` subproperties of `hasTime` only in file | REFUTED | 3.1 calls hasTime a fourth generic property of the same family; nothing contradicts the axioms | none |
| NVOC-30 | OWL-Time 6.9, 6.12, 6.13 | link-relation text weaker than 4.2.29, 4.2.32, 4.2.33 | CONFIRMED-NORMATIVE | not reported (sdw-time #4, #24, #29 concern the section, not the wording); same text in IANA registry | NOT-TESTED; constructed disagreement |
| NVOC-31 | OWL-Time 5.6 | `"...-5:00"^^xsd:dateTimeStamp` is not a valid lexical form | CONFIRMED-NARROW | not reported; still in editors' draft | typo (example) |
| NVOC-32 | OWL-Time 5.3 | GPS week 1834 for 2015-11-01 (correct: 1869, recomputed: 13083 days, 1869 weeks, 0 days) | CONFIRMED-NARROW | not reported; still in editors' draft | typo (example) |
| NVOC-33 | OWL-Time 5.4 | Lincoln formulations differ; `dc:date` has no time zone | CONFIRMED-NARROW | not reported; still in editors' draft | typo (example); epoch 1202752800 = 2008-02-11T18:00Z verified |
| NVOC-34 | OWL-Time 5.7 | chain over `time:inXSDDateTime` (datatype property) is not OWL 2 DL | KNOWN | w3c/sdw-time #14 (open); alignment file in editors' draft replaced the chain by an editorial note | WRONG-OR-DIVERGENT-REAL |
| NVOC-35 | OWL-Time 4.1.16 | "exactly 1" vs "expected" | REFUTED | a union of two restrictions plus "expected" is coherent | none |
| NVOC-36 | OWL-Time file, `time:Year` | `owl:cardinality 0` as xsd:integer | KNOWN | w3c/sdw-time #47 (closed); fixed in editors' draft, not in served file | UNIFORM-REPAIR |
| NVOC-37 | OWL-Time 2, 4.1.10 | `greg:` is `.../gregorian#`; file uses `.../gregorian/` | CONFIRMED-NARROW | not reported | WRONG-OR-DIVERGENT-REAL |
| NVOC-38 | OWL-Time 4.1.10 | `MonthOfYear` open to other calendars, but a Gregorian `DateTimeDescription` | CONFIRMED-NORMATIVE | not reported | DIVERGENT-CONSTRUCTED |
| NVOC-39 | OWL-Time file | `time:January` unsatisfiable | ALREADY AUDITED | VOC-5; Openllet reports it again in every run here | done earlier |
| NVOC-40 | OWL-Time 3.1 | Allen relations only prose | ALREADY AUDITED | "Not covered" in vocabularies.md | done earlier |
| NVOC-41 | OWL-Time 4.2 | Allen relations only for proper intervals | REFUTED | a gap by design (instants use before/after) | none |
| NVOC-42 | OWL-Time 4.1.2 | `DateTimeInterval` has no cardinality on `hasDateTimeDescription` | REFUTED | text says "defined using" and states nothing more | none |

## Details

### NVOC-30: link-relation descriptions (6.9, 6.12, 6.13) weaker than 4.2
- Source observation: owl-time.md, 6.
- Spec text: 4.2.29 "...the beginning of T1 is after the beginning of T2 or is coincident with the beginning of T2, and the end of T1 is before the end of T2 or is coincident with the end of T2, except that end of T1 may not be coincident with the end of T2 if the beginning of T1 is coincident with the beginning of T2." 6.9 intervalIn: "refers to a resource associated with a time interval that begins before or is coincident with the beginning of the time interval associated with the context resource, and ends after or is coincident with the end of the time interval associated with the context resource". 4.2.32 intervalOverlappedBy: "the beginning of T1 is after the beginning of T2, the beginning of T1 is before the end of T2, and the end of T1 is after the end of T2"; 6.12: "begins before the beginning of ... context, and ends after the beginning of ... context" (third clause missing). 4.2.33: "...the beginning of T1 is before the beginning of T2, the end of T1 is after the beginning of T2, and the end of T1 is before the end of T2"; 6.13: "begins before the end of ..., and ends after the end of ..." (first clause missing). URL: https://www.w3.org/TR/owl-time/ sections 4.2 and 6.
- Review: Section 6 is not marked non-normative (only 1, 3, 5 are). It cites each 4.2 entry as its "Reference", so the two should agree; they do not. 6.9 admits equal intervals although `intervalIn` is declared disjoint with `intervalEquals` (4.2.26, 4.2.29). I checked the direction (context is T1, target T2) with the neighbouring entries 6.5, 6.7, 6.14, 6.15, which agree with 4.2 on that reading; the other twelve descriptions match. Verdict CONFIRMED-NORMATIVE: two normative statements about the same term give different truth values on concrete interval pairs (equal intervals for `intervalIn`; a `during` pair such as (1,2) vs (0,3) for `intervalOverlappedBy`).
- Lean: `Iana.in_not_implied`, `iana_in_admits_equals`, `iana_overlaps_weaker`, `iana_overlappedBy_weaker` (cited by the translator, not re-run). The theorems compare the two definitions as rational-point predicates; they express the claim faithfully, apart from the direction convention which I checked by hand as above.
- Prior knowledge: IANA registry file (https://www.iana.org/assignments/link-relations/link-relations.xml, fetched 2026-12-10) has the same three descriptions, records dated 2018-11-29, updated 2022-10-07. Editors' draft chapter `iana.html` (https://github.com/w3c/sdw-time) still has them. Issues w3c/sdw-time #4 (add before/after/hasBeginning/hasEnd to the IANA section), #24 (publish a version with the IANA section) and #29 (create the section) do not mention the wording. Searched w3c/sdw-time issues (all 53) and w3c/sdw by keyword.
- Minimal input: `time/linkrel.py`, output `time/linkrel-out.txt`.
- Implementations: not applicable. No tool that interprets these relations was found. GitHub code search for `rel="intervalIn"` gives 0 hits; `php-fig/link-util` (src/Relations.php) lists the relation names as constants only; OWL-Time RDF files contain no axioms for the definitions, so reasoners cannot differ.
- Field evidence: none.
- Impact class: NOT-TESTED (no consumer); constructed disagreement 6, 5 and 5 of 36 interval pairs. Affects anyone who implements Link-header relations from the registry text rather than from section 4.2.

### NVOC-38: MonthOfYear is "open" but is a Gregorian DateTimeDescription
- Source observation: owl-time.md, 14.
- Spec text: 4.1.10 "Subclass of: time:DateTimeDescription ... time:month exactly 1 ..." and "Membership of the class :MonthOfYear is open, to allow for alternative annual calendars and different month names." The file: `DateTimeDescription` has `hasTRS value <...ISO-8601/0/Gregorian>` and `month only xsd:gMonth`. https://www.w3.org/TR/owl-time/#time:MonthOfYear
- Review: both statements are in normative sections. A month of another calendar (the stated purpose of `monthOfYear`, Example 5.2) must then have the Gregorian TRS and a Gregorian month value. The note cannot be satisfied by any individual that carries its own calendar. Example 5.2 stays consistent only because `ex:Sivan` has no further data. Verdict CONFIRMED-NORMATIVE (the "open to other calendars" claim contradicts the class definition; it is also not an OWL 2 DL-checkable issue, so no tool flags it).
- Lean: `MonthOfYear_no_generalMonth_value` says no `MonthOfYear` individual has a `generalMonth` value in any model; it rests on disjoint string and gMonth value spaces. Faithful for the value part; the TRS clash shown below needs no such assumption.
- Prior knowledge: none found (sdw-time issues #3 and #35 are about gMonth in OWL 2 in general; #35 was closed on 2018-10-23 with "no change, backward compatibility"). Same family as VOC-5.
- Minimal input: `time/month-ex52.ttl`, `time/month-sivan.ttl`, `time/month-sivan-month.ttl`; output `time/month-out.txt`; each is added to the served `time.ttl`.
- Implementations:

| Case | HermiT 1.4.6 | Openllet 2.6.5 |
|---|---|---|
| A: Example 5.2 as printed | consistent; entails `ex:Sivan` a `DateTimeDescription` and `hasTRS` Gregorian | same |
| B: `ex:Sivan` a `MonthOfYear` with `hasTRS` Hebrew (different from Gregorian) | inconsistent | inconsistent |
| C: `ex:Sivan2` a `MonthOfYear`, `month "--03"^^time:generalMonth` | consistent (ignores the gMonth restriction, not in the OWL 2 datatype map) | inconsistent |

- Field evidence: none for MonthOfYear specifically. w3c/sdw-time #50 (open) discusses a multi-calendar OWL-Time engine (https://github.com/w3c/sdw-time/issues/50); not read in detail.
- Impact class: DIVERGENT-CONSTRUCTED (A and B agree; C differs between reasoners). Affects users who describe non-Gregorian months as `MonthOfYear` members, as the note invites.

### NVOC-27: units missing from the served file
- Source observation: owl-time.md, 3.
- Spec text: 4.1.15 "Ten individual members of :TemporalUnit ... :unitDecade, :unitCentury and :unitMillenium" (and C.1 lists the three as additions). https://www.w3.org/TR/owl-time/#time:TemporalUnit
- Review: the normative text says the individuals are provided; the file at https://www.w3.org/2006/time (Last-Modified 17 Apr 2020, `Accept: text/turtle`) has seven. The editors' draft `rdf/time.ttl` also lacks them while its HTML chapter `individuals.html` lists them. Verdict CONFIRMED-NORMATIVE (a normative claim about the provided individuals is false for the published file); the effect is limited because `unitType` has range `TemporalUnit`.
- Lean: `units_doc_only` (doc-tagged); faithful.
- Prior knowledge: w3c/sdw-time #18 "Additional time units" (closed; maintainer comment "Also add into HTML spec"): the HTML was updated, the RDF was not.
- Minimal input: `time/ask-iris.py`, output `time/ask-iris-out.txt`.
- Implementations: rdflib 7.6.0 on the served file: `unitDecade`, `unitCentury`, `unitMillenium` (and the correctly spelled `unitMillennium`) have no `rdf:type` triple; the seven others do.
- Field evidence: public data and code use the document's IRIs: https://github.com/periodo/edtf-ontology (`cases/level-2/extended-year/significant-digits/owltime.ttl` uses `time:unitMillenium`), https://github.com/umrlastig/pegazus-ontology (`scripts/addresses/code/timeprocessing.py` uses `time:unitCentury`, `time:unitDecade`), https://github.com/mdesalvo/RDFSharp (`RDFVocabulary.cs` defines `UNIT_CENTURY`, `UNIT_DECADE`, `UNIT_MILLENIUM`). I did not check whether those users noticed anything wrong.
- Impact class: DIVERGENT-CONSTRUCTED (text and file disagree; the IRIs are used but have no definition).

### NVOC-25: range of hasDurationDescription
- Source observation: owl-time.md, 1.
- Spec text: 4.2.10 "Range: time:DurationDescription"; A.2 and the file: `GeneralDurationDescription`. `DurationDescription` fixes `hasTRS` to Gregorian and the numeric values to xsd:decimal.
- Review: CONFIRMED-NARROW (the summary table and file agree, 4.2.10 is the outlier; I did not decide whether Appendix A is normative). Under the printed range, a non-Gregorian duration cannot be attached with this property.
- Lean: `propRelationsDocOnly`, `propRelationsTtlOnly`; faithful.
- Prior knowledge: none found.
- Minimal input: `time/dur-data.ttl`, `time/dur-docrange.ttl`; output `time/dur-out.txt`. Data: a duration with `hasTRS` Hebrew (different from Gregorian), attached by `hasDurationDescription`.
- Implementations: HermiT 1.4.6 and Openllet 2.6.5 on the served file: consistent. After adding the printed range: both inconsistent.
- Field evidence: none.
- Impact class: DIVERGENT-CONSTRUCTED (every tool follows the file, so the printed range has no effect in practice).

### NVOC-37: namespace of the Gregorian months
- Source observation: owl-time.md, 13.
- Spec text: Section 2 table "greg  http://www.w3.org/ns/time/gregorian#"; 4.1.10 lists `greg:January, ...`. The served file https://www.w3.org/ns/time/gregorian (Last-Modified 3 Sep 2025) has `@prefix greg: <http://www.w3.org/ns/time/gregorian/>`.
- Review: the IRIs the text names do not exist in the file; the translator's reading is right. Editors' draft `individuals.html` also lists `.../gregorian#January`. CONFIRMED-NARROW (ontology file differs from its document; text-versus-file, with a clear fix either way).
- Lean: `greg_namespace_differs`; faithful.
- Prior knowledge: not reported in w3c/sdw-time (keyword searches for "Gregorian").
- Minimal input: `time/ask-iris.py`.
- Implementations: rdflib 7.6.0: `.../gregorian#January` has no type triple in the file; `.../gregorian/January` has.
- Field evidence: https://github.com/Health-RI/SeMPyRO (`sempyro/namespaces/GREG.py`, namespace `.../gregorian#`) follows the document; https://github.com/mdesalvo/OWLSharp.Extensions (`OWLSharp.Extensions.Test/TIME/TIMEHelperTest.cs`) uses `.../gregorian/January`. GitHub code search counts: 3 files for `ns/time/gregorian#January`, 1 for `ns/time/gregorian/January`. Data from the two will not join.
- Impact class: WRONG-OR-DIVERGENT-REAL. Affects anyone who builds `MonthOfYear` links from the document and merges with data built from the file.

### NVOC-34: chain over a datatype property in 5.7
- Source observation: owl-time.md, 10.
- Spec text: "prov:endedAtTime owl:propertyChainAxiom ( time:hasEnd time:inXSDDateTime )" (5.7, a non-normative section).
- Review: `time:inXSDDateTime` and `prov:endedAtTime` are datatype properties; OWL 2 allows chains of object properties only. KNOWN; the maintainer agrees (w3c/sdw-time #14: "the difficulty of working with DataTypes in property chain axioms"). The editors' draft `rdf/time-prov.ttl` replaced the chains by `prov:editorialNote` text; `alignments.html` of the draft no longer shows a chain. The published 5.7 text is unchanged.
- Lean: `prov_endedAtTime` uses a `dataPropertyChain` constructor; faithful as a model of the intended meaning, not of OWL 2.
- Prior knowledge: https://github.com/w3c/sdw-time/issues/14 (open).
- Minimal input: `time/chain57.ttl` (the 5.7 axioms and one activity with an end instant), `time/chain57-control.ttl` (same without the two chain axioms); output `time/chain-out.txt`.
- Implementations: OWL API 5.1.9 reads the chain with `inXSDDateTime` as an object property: DL violations go from 9 to 21 (`IllegalPunning`) and 5 `UseOfUndeclaredObjectProperty` appear. Openllet 2.6.5 logs "Ignoring literal value ... for object property time:inXSDDateTime". HermiT 1.4.6 and Openllet: neither entails `ex:act prov:endedAtTime "2020-01-01T00:00:00Z"^^xsd:dateTime`, with or without the chain.
- Field evidence: issue #14 above (user tried workarounds, two pull requests w3c/sdw #1428 and #1429 referenced there).
- Impact class: WRONG-OR-DIVERGENT-REAL. Affects users of the 5.7 alignment; the alignment as published does nothing in the tools tested.

### NVOC-21: no property chain for wasInfluencedBy
- Source observation: prov.md, 14.
- Spec text: PROV-O Table 3 first row: wasInfluencedBy / qualifiedInfluence / Influence / influencer. https://www.w3.org/TR/prov-o/#qualified-terms
- Review: the other 13 rows have a chain `qualifiedX o X-influencer -> wasX` in the file; this one has none. The text never says that a qualification entails the unqualified relation (Example 7 asserts both), so there is no false statement: CONFIRMED-NARROW (inconsistent ontology design; clear intent is only inferred from the other rows).
- Lean: not cited by the translator.
- Prior knowledge: searched w3c/prov issues, GitHub issue search for the chain, public-prov-comments (via the errata page): nothing found.
- Minimal input: `prov/qual.ttl`; output `prov/qual-out.txt`.
- Implementations (served `prov-o.ttl`): HermiT 1.4.6 and Openllet 2.6.5 agree: `qualifiedUsage` + `entity` entails `used` and `wasInfluencedBy`; `qualifiedInfluence` + `entity` does not entail `wasInfluencedBy`.
- Field evidence: none.
- Impact class: FOLLOWS-TEXT (the file). Affects PROV-O users who rely on generic `Influence` nodes for entailment.

### NVOC-24: errata o-4 and o-5 not applied to the file
- Source observation: prov.md, 17.
- Spec text: errata page: o-4 "prov:hadMember is incorrectly asserted to be a subproperty of prov:wasInfluencedBy", o-5 "generatedAtTime and invalidatedAtTime should not be defined". The errata have no normative status (page text). File: `:hadMember rdfs:subPropertyOf :wasInfluencedBy`.
- Review: KNOWN. The file served on 2026-12-10 is unchanged. `EmptyCollection` declared both Class and NamedIndividual is a punning of the same kind as VOC-2.
- Prior knowledge: https://www.w3.org/2011/prov/errata.html, o-4 report https://www.w3.org/mid/C0F083F7-3D6E-4744-9E81-29D9C035C140@inf.ed.ac.uk. Where I looked: errata page only.
- Minimal input: `prov/qual.ttl` (collection `ex:c` with member `ex:m`).
- Implementations: HermiT 1.4.6 and Openllet 2.6.5 both entail `ex:c prov:wasInfluencedBy ex:m`, the consequence the erratum calls wrong.
- Field evidence: none searched beyond the errata.
- Impact class: DIVERGENT-CONSTRUCTED. Affects data with collections that is checked or queried through `wasInfluencedBy`.

### NVOC-9, NVOC-10: attribute lists in PROV-CONSTRAINTS rules
- Source observation: prov.md, 2 and 3.
- Spec text: Definition 2 "entity(id) IF AND ONLY IF entity(id,[])"; Inference 7 "wasGeneratedBy(_gen; e,_a1,_t1,[])"; Inference 16 "IF entity(e) THEN alternateOf(e,e)"; Inference 21 "entity(e2, attrs)". Section 4 says existential variables "can stand for unknown identifiers or literal values only; we do not allow existential variables that stand for unknown attribute lists". https://www.w3.org/TR/prov-constraints/
- Review: for conclusions (NVOC-9) the text itself explains the `[]`; merging statements with the same key combines their attribute lists ("combines their attribute lists", merge definition), so a literal `[]` conclusion adds nothing when attributes exist: the translator's "junk statements" worry is answered by the key constraints, so only the reading of the hypothesis side is open. For Inference 16 (NVOC-10) the literal reading matches only entities with no attributes. A careful reader could take either; the intent (every entity is its own alternate) is clear. CONFIRMED-NARROW for both.
- Lean: normaliser choice stated by the translator; not re-run.
- Prior knowledge: PROV errata page: "None reported" for PROV-CONSTRAINTS.
- Minimal input: `prov/attrs.pl`, output `prov/attrs-out.txt`: instance `entity(e1,[attr1])`, `specializationOf(e2,e1)`.
- Implementations: Cheney's Prolog checker (commit 58e84d9, SWI-Prolog 10.0.0), Inference 16 clause matches `entity(E,_Attrs)`: derives `alternateOf(e1,e1)` and, by Inference 21, `entity(e2,[attr1])` with no extra `entity(...,[])` statement. prov-check (SPARQL) not run on this; it does not implement the inferences.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one implementation).

### NVOC-12: Constraint 28 reuses `_attrs`
- Source observation: prov.md, 5.
- Review: CONFIRMED-NARROW; printed rule `IF activity(a2,t1,_t2,_attrs) and wasStartedBy(_start; a2,_e,_a1,t,_attrs) THEN t1 = t`. With one shared variable the rule would only fire when both attribute lists are equal. In Constraints 26 and 27 the text uses `_attrs1`/`_attrs2`. The Cheney checker (`checker.pl`, Constraint 28) uses `_Attrs` and `_Attrs2`, i.e. separate variables (read from the source). My attempt to run a test on the checker failed with a `lists:subset/2` error in SWI-Prolog 10.0.0 (the checker's clause for activity start time leaves the attribute list unbound); not investigated, test removed.
- Impact class: NOT-TESTED.

### NVOC-22 (Appendix B inverses)
Appendix B says PROV-O "only defines two (prov:generated and prov:invalidated)". The file has `:influenced owl:inverseOf :wasInfluencedBy`, and the PROV-O term entry for `prov:influenced` says "has inverse prov:wasInfluencedBy". Also both Appendix A and B captions are "Table 5" (verified), and `influencer` has range `owl:Thing` in the file. Internal inconsistency in the text, CONFIRMED-NARROW. HermiT and Openllet entail `ex:e1 prov:influenced ex:a1` from `a1 used e1` (`prov/qual-out.txt`), as the file says; no effect.

### NVOC-26, NVOC-31, NVOC-32, NVOC-33 (OWL-Time)
- NVOC-26: 4.2.28 and 4.2.35 give "SubProperty of: time:intervalIn", 4.2.25 does not; 3.1 says `In` is the union of During, Starts, Finishes; the served file has `intervalDuring rdfs:subPropertyOf :intervalIn` (verified). The editors' draft file changed the super-property to `intervalWhollyContainedBy`. Not tested.
- NVOC-31: lexical form `-5:00` invalid for `xsd:dateTimeStamp` (two hour digits needed); still in the editors' draft example. Typo; not reported.
- NVOC-32: GPS week; I recomputed 2015-11-01 minus 1980-01-06 = 13083 days = 1869 weeks and 0 days. Typo in a non-normative example; still in the editors' draft; not reported.
- NVOC-33: `date -u -d @1202752800` gives 2008-02-11 18:00 UTC; `dc:date` value without zone for `xsd:dateTimeStamp`; `dc:` and `skos:` missing from the namespace table (grep of the table). Typos in an example.

### NVOC-36 (`owl:cardinality 0` as integer)
- Spec text: file, deprecated `time:Year`: `owl:cardinality 0 ;`. OWL 2 RDF mapping needs `xsd:nonNegativeInteger`.
- Review: KNOWN, w3c/sdw-time #47 (closed); the editors' draft file has no such line; the served file does.
- Minimal input: `time/card0.ttl`; output `time/card0-out.txt` (an instance of `time:Year` with `time:days 1`).
- Implementations: OWL API 5.1.9 parser with HermiT 1.4.6 and Openllet 2.6.5: both read it as "exactly 0" and report inconsistent. The OWL API DL profile checker lists no violation for it.
- Impact class: UNIFORM-REPAIR.

### Refuted
- NVOC-2: S12 "RDF plain literals". RDF 1.1 (https://www.w3.org/TR/rdf11-concepts/) removes plain literals but keeps them readable as simple literals and language-tagged strings; the earlier audit rejected the same candidate.
- NVOC-14: Constraint 51: the three rules below the sentence show in each case which of g, u is the placeholder; no second reading.
- NVOC-15: Constraint 53: the paragraph after it explains only the exclusion of `wasInfluencedBy`; no sentence requires derivation ids to be disjoint; Cheney's `relation/1` list follows the text.
- NVOC-18: DM sentence "While each of id, activity, time, and attributes is OPTIONAL, at least one of them MUST be present" names attributes as an item; a non-empty list counts.
- NVOC-28: the definition "the end of T1 is before the beginning of T2" is transitive, so the file's `owl:TransitiveProperty` follows from it.
- NVOC-29, NVOC-35, NVOC-41, NVOC-42: the file adds axioms or leaves gaps that no text contradicts (hasTime is described as one generic property of the family; "exactly 1 or exactly 1" with "expected" is coherent; Allen relations are defined for proper intervals, instants use before/after; DateTimeInterval is only said to be "defined using" the description).

### Typos and editorial (one line each; no Part B)
- NVOC-4 (hasTopConcept "Label: label"; file says "has top concept"): CONFIRMED-NARROW, not in SKOS errata.
- NVOC-6 (SKOS-XL as "Appendix A"): CONFIRMED-NARROW, not in SKOS errata.
- NVOC-11, 13, 16, 17, 19, 23: CONFIRMED-NARROW editorial items as in the table; verified: three vs four kinds of constraints, section 5.4 reference, "wasInvalidated", Example 17 section reference, Plan's two categories, hadMember's component "expanded".
- NVOC-1, 3, 5, 7, 8, 20, 39, 40: ALREADY AUDITED or KNOWN as named in the table.

## Tools and versions

| Tool | Version | Use |
|---|---|---|
| Java | OpenJDK 21.0.11 | all reasoners |
| OWL API | 5.1.9 | parser, profile checkers (jars in `$HOME/minimize/hermit_cp`) |
| HermiT | 1.4.6 | consistency, entailment |
| Openllet | 2.6.5 | consistency, entailment |
| rdflib | 7.6.0 (venv from the earlier audit) | IRI checks |
| SWI-Prolog | 10.0.0, with James Cheney's PROV-CONSTRAINTS checker, commit 58e84d9 | NVOC-9/10 |
| Files | W3C-served `time.ttl` (2006/time, Last-Modified 17 Apr 2020), `gregorian.ttl` (3 Sep 2025), `prov-o.ttl`, IANA `link-relations.xml`, all fetched 2026-12-10 | inputs |

Commands: `semweb_ext/newdefects/vocab1/run.sh <files> [--ask S|P|O ...]` (driver `java/Chk.java`; all input files are concatenated into one Turtle document before parsing), `python3 -I time/linkrel.py`, `python3 -I time/ask-iris.py <time.ttl> <gregorian.ttl>`, `swipl -q -s checker.pl -s prov/attrs.pl -g main -t halt`. GitHub issues read with `gh issue view` (w3c/sdw-time #2, 3, 4, 11, 14, 17, 18, 19, 24, 29, 32, 35, 47, 52).

## Not done

- Skosify, qSKOS and skos-play: not run, because no SKOS observation needed Part B (typos, already audited, or refuted). ELK was not used (it does not derive property assertions and does not read hasValue plus functional property combinations needed here). ProvToolbox and the online ProvValidator not run; prov-check not run for NVOC-9/10 (no inference engine).
- The Cheney checker crashed on an activity-with-start-time instance (NVOC-12), so Constraint 28 was read, not run.
- NVOC-21 and NVOC-24 were not searched on the public-prov-comments archive beyond the errata page; no check whether w3c/prov (issues enabled, 0 issues) has a closed copy.
- No consumer of the IANA link relations exists in what I found; NVOC-30 has only a constructed disagreement.
- Appendix A of OWL-Time was not classified as normative or not; NVOC-25 depends on it.
- Not verified: PROV-DM Example 25 missing `]`, Constraint 47 introduction wording, PROV-N `used(a,e)` against Definition 3 beyond reading the definitions.
