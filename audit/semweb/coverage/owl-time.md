# Time Ontology in OWL: Lean translation coverage

## Documents

* Time Ontology in OWL, W3C Candidate Recommendation Draft, 15 November 2022 (editors Simon Cox, Chris Little), `https://www.w3.org/TR/owl-time/`, saved as `$DATA/semweb-audit-scratch/full/owl-time/src/owl-time.html` (text extraction `owl-time.txt`).
* The ontology file `https://www.w3.org/2006/time` fetched as Turtle (`src/time.ttl`, header: modified 2017-04-06; it also contains Spanish labels and notes).
* The Gregorian months ontology `https://www.w3.org/ns/time/gregorian` (`src/gregorian.ttl`), referred to in 4.1.10 and 4.4.
* No errata page exists (`https://www.w3.org/2006/time-errata` returns 404).
* Lean: `Owl2Verify/SemWeb/Full/OwlTime.lean` and the parts `Owl2Verify/SemWeb/Full/OwlTime/{Syntax,Vocabulary,Semantics,Allen,AllenTheory,Composition,Calendar,Positions,Model,Examples,Checks,Appendix}.lean`. Earlier fragment: `Owl2Verify/SemWeb/Vocabularies.lean`, report `audit/semweb/vocabularies.md` (VOC-5).

## Summary

* Inventory: 135 items. Full: 114; simplified: 5; parameter: 9; omitted: 7 (all omitted items are informative sections or annotations without formal content).
* Lean: 3017 lines in 13 files, 152 theorems and 19 examples (the vocabulary data has 425 axioms, 354 stated in the document and 415 in the files).
* The three most important limits: (1) the ontology as a whole is not shown to have a model: the concrete model (rational instants and any time line) satisfies the 95 axioms about temporal entities and the Allen properties, not the calendar, duration and individual axioms; (2) temporal reference systems, time zones and non-Gregorian calendars (Hebrew, GPS) are parameters, and only the Gregorian calendar, Unix time and a geologic scale are implemented, the date-time datatypes other than `xsd:dateTimeStamp` are not; (3) the document states no composition table for the Allen relations, so only a sample of composition facts is proved, and the claim "the axioms do not entail the Allen definitions" is not proved.
* Possible new specification defects found while translating: Observations 6 (IANA descriptions of `intervalIn`, `intervalOverlaps`, `intervalOverlappedBy`), 14 (`MonthOfYear` open class conflicts with `month only xsd:gMonth`), 10 (5.7 property chain is not OWL 2 DL), 2 and 3 (document omits `During ⊑ In`; file lacks three listed units).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1 | Motivation and background | - | omitted | non-normative; no formal content |
| 2 | Namespace table (ex, geol, greg, owl, prov, rdf, rdfs, time, xsd) | `namespaceTable`, `greg_namespace_differs` | full | greg namespace in the document differs from the one in the file (Observation 13) |
| 2 | Manchester syntax for class restrictions; Turtle for examples | `ClassExpr` | full | the restriction forms of the document (`only`, `value`, `exactly`, `max`, `or`) are constructors of `ClassExpr` |
| 3.1 | Temporal entities: `TemporalEntity` with `Instant` and `Interval` as its only two subclasses | `Ent`, `temporalEntity_children`, `temporalEntity_cases` | full |  |
| 3.1 | Instant as zero-length interval (beginning = end); instants have no interior points | `Ent.beg`, `Ent.fin` | simplified | non-normative sentence; modelled as definition of `beg`/`fin` on instants |
| 3.1 | `ProperInterval`: beginning and end distinct; disjoint from `Instant` | `PInterval`, `Ent.not_instant_and_proper` | full |  |
| 3.1 | Thirteen elementary relations (Figure 2) | `Allen13`, `Iv.before` ... `Iv.equals`, `Allen13.holds` | full | figure itself not represented |
| 3.1 | Joint exhaustiveness and pairwise exclusiveness ("unambiguous expression of all possible relations") | `Iv.exhaustive`, `Iv.exclusive`, `Iv.exactly_one` | full |  |
| 3.1 | `In` = During, Starts, Finishes; `Disjoint` = Before, After | `Iv.in_iff`, `Iv.disjoint_iff`, `Iv.meets_not_disjoint` | full |  |
| 3.1 | `hasTemporalDuration`, `hasBeginning`, `hasEnd`, `hasTime` | `propSpecs`, `topoOp` | full |  |
| 3.2 | Temporal reference systems, clocks, calendars (calendar-clock, coordinate, ordinal) | `TRSKind`, `CoordTRS`, `OrdinalTRS`, `TREnv` | parameter | the document leaves TRS undefined; Gregorian and Unix instantiated, Hebrew and GPS are parameters or checked by hand |
| 3.2 | Gregorian calendar, 24-hour clock, ISO 8601 style, leap seconds ignored | `daysFromCivil`, `isLeap`, `monthLength`, `weekdayOf`, `isoWeekOf`, `GregDTD` | full | proleptic Gregorian; leap seconds ignored as stated |
| 3.3 | Four classes for temporal position; `hasTRS` indicates the system | `TemporalPosition`, `TemporalPosition.trs` | full |  |
| 3.3 | "a :GeneralDateTimeDescription ... has a duration corresponding to the value of its :unitType" | `GregDTD.extentSeconds`, `GregDTD.limits` | simplified | Gregorian descriptions only; days are 86400 s (no daylight-saving or leap seconds) |
| 3.3 | Built-in/XSD datatypes xsd:dateTime, dateTimeStamp, date, gYear, gYearMonth | `parseDateTimeStamp`, `XsdDT`, `toyDatatypes` | simplified | only the `xsd:dateTimeStamp` lexical form is implemented; other XSD value spaces are the `DatatypeMap` parameter |
| 3.4 | Duration descriptions; "these must all describe the same amount of time" | `DurDesc`, `Dur`, `durationsAgree`, `ex34_durations_agree` | full |  |
| 3.4 | Separate property sets for positions and durations (ranges differ) | `propSpecs` | full |  |
| 4.1.1 | Class time:DateTimeDescription | `classDecls`, `classAxioms` | full | calendar semantics in `GregDTD`; `consistentB` is the SHOULD of 4.1.6 |
| 4.1.2 | Class time:DateTimeInterval | `classDecls`, `classAxioms` | full | alignment of the limits with the calendar element: `GregDTD.toInterval`, `precisionB`; the Note on 24-hour intervals is not enforced |
| 4.1.3 | Class time:DayOfWeek | `classDecls`, `classAxioms` | full | open class: no `oneOf` (ttl comment); non-entailment of a closed list not proved |
| 4.1.4 | Class time:Duration | `classDecls`, `classAxioms` | full |  |
| 4.1.5 | Class time:DurationDescription | `classDecls`, `classAxioms` | full | month/year have no length in seconds (`DurDesc.toSeconds`) |
| 4.1.6 | Class time:GeneralDateTimeDescription | `classDecls`, `classAxioms` | full | SHOULD-consistency as `GregDTD.consistent`; week and dayOfYear computed for Gregorian only |
| 4.1.7 | Class time:GeneralDurationDescription | `classDecls`, `classAxioms` | full |  |
| 4.1.8 | Class time:Instant | `classDecls`, `classAxioms` | full |  |
| 4.1.9 | Class time:Interval | `classDecls`, `classAxioms` | full |  |
| 4.1.10 | Class time:MonthOfYear | `classDecls`, `classAxioms` | full | twelve individuals from the Gregorian ontology (`monthAssertions`); openness conflicts with the axioms for other calendars (`MonthOfYear_no_generalMonth_value`, Observation 14) |
| 4.1.11 | Class time:ProperInterval | `classDecls`, `classAxioms` | full | 15 properties listed in the text: `propSpecs` and `Iv.*` |
| 4.1.12 | Class time:TemporalDuration | `classDecls` | full |  |
| 4.1.13 | Class time:TemporalEntity | `classDecls`, `classAxioms` | full | union as `equivalentClasses` |
| 4.1.14 | Class time:TemporalPosition | `classDecls`, `classAxioms` | full |  |
| 4.1.15 | Class time:TemporalUnit | `classDecls`, `classAxioms` | full | ten individuals; the file has only seven (Observation 3) |
| 4.1.16 | Class time:TimePosition | `classDecls`, `classAxioms` | full | union of two `exactly 1` restrictions as written; text says one is expected |
| 4.1.17 | Class time:TimeZone | `classAxioms`, `GregDTD.tzMinutes` | parameter | stub class; zone offset is a parameter (`GregDTD.tzMinutes`) |
| 4.1.18 | Class time:TRS | `classAxioms`, `TREnv` | parameter | stub class; reference systems as parameters `TREnv` |
| 4.2.1 | Property time:after | `propSpecs`, `propRelations` | full | `Ent.after`, `Ent.after_iff_before` |
| 4.2.2 | Property time:before | `propSpecs`, `propRelations` | full | `Ent.before`, `Ent.before_trans`; ttl declares `before` transitive (not in the document body) |
| 4.2.3 | Property time:day | `propSpecs`, `propRelations` | full | range unspecified |
| 4.2.4 | Property time:dayOfWeek | `propSpecs`, `propRelations` | full | `weekdayOf` |
| 4.2.5 | Property time:dayOfYear | `propSpecs`, `propRelations` | full | `dayOfYearOf` |
| 4.2.6 | Property time:days | `propSpecs`, `propRelations` | full |  |
| 4.2.7 | Property time:hasBeginning | `propSpecs`, `propRelations` | full | `Ent.beg`; ttl adds `hasBeginning ⊑ hasTime` (Observation 5) |
| 4.2.8 | Property time:hasDateTimeDescription | `propSpecs`, `propRelations` | full |  |
| 4.2.9 | Property time:hasDuration | `propSpecs`, `propRelations` | full | domain only in A.2 |
| 4.2.10 | Property time:hasDurationDescription | `propSpecs`, `propRelations` | full | range `DurationDescription` in 4.2.10, `GeneralDurationDescription` in A.2 and ttl (Observation 1); both stored |
| 4.2.11 | Property time:hasEnd | `propSpecs`, `propRelations` | full | `Ent.fin`; ttl adds `hasEnd ⊑ hasTime` |
| 4.2.12 | Property time:hasTemporalDuration | `propSpecs`, `propRelations` | full |  |
| 4.2.13 | Property time:hasTime | `propSpecs`, `propRelations` | full | domain: none in 4.2.13 and ttl; A.2 row has a single cell |
| 4.2.14 | Property time:hasTRS | `propSpecs`, `propRelations` | full | functional (`hasTRS_functional`); domain a union |
| 4.2.15 | Property time:hasXSDDuration | `propSpecs`, `propRelations` | simplified | lexical form parsed by `parseISODuration` (subset) |
| 4.2.16 | Property time:hour | `propSpecs`, `propRelations` | full |  |
| 4.2.17 | Property time:hours | `propSpecs`, `propRelations` | full |  |
| 4.2.18 | Property time:inDateTime | `propSpecs`, `propRelations` | full |  |
| 4.2.19 | Property time:inside | `propSpecs`, `propRelations` | full | `Ent.inside`; "not intended to include beginnings and ends": `Ent.inside_not_beginning` |
| 4.2.20 | Property time:inTemporalPosition | `propSpecs`, `propRelations` | full |  |
| 4.2.21 | Property time:intervalAfter | `propSpecs`, `propRelations`, `Iv.after` | full |  |
| 4.2.22 | Property time:intervalBefore | `propSpecs`, `propRelations`, `Iv.before` | full |  |
| 4.2.23 | Property time:intervalContains | `propSpecs`, `propRelations`, `Iv.contains` | full |  |
| 4.2.24 | Property time:intervalDisjoint | `propSpecs`, `propRelations`, `Iv.disjoint` | full | `Iv.disjoint`; no sub-property axioms except from before/after |
| 4.2.25 | Property time:intervalDuring | `propSpecs`, `propRelations`, `Iv.during` | full | sub-property of `intervalIn` only in ttl (Observation 2) |
| 4.2.26 | Property time:intervalEquals | `propSpecs`, `propRelations`, `Iv.equals` | full |  |
| 4.2.27 | Property time:intervalFinishedBy | `propSpecs`, `propRelations`, `Iv.finishedBy` | full |  |
| 4.2.28 | Property time:intervalFinishes | `propSpecs`, `propRelations`, `Iv.finishes` | full |  |
| 4.2.29 | Property time:intervalIn | `propSpecs`, `propRelations`, `Iv.inside'` | full | definition with the exception clause: `Iv.inside'`, `Iv.in_iff` |
| 4.2.30 | Property time:intervalMeets | `propSpecs`, `propRelations`, `Iv.meets` | full |  |
| 4.2.31 | Property time:intervalMetBy | `propSpecs`, `propRelations`, `Iv.metBy` | full |  |
| 4.2.32 | Property time:intervalOverlappedBy | `propSpecs`, `propRelations`, `Iv.overlappedBy` | full |  |
| 4.2.33 | Property time:intervalOverlaps | `propSpecs`, `propRelations`, `Iv.overlaps` | full |  |
| 4.2.34 | Property time:intervalStartedBy | `propSpecs`, `propRelations`, `Iv.startedBy` | full |  |
| 4.2.35 | Property time:intervalStarts | `propSpecs`, `propRelations`, `Iv.starts` | full |  |
| 4.2.36 | Property time:inTimePosition | `propSpecs`, `propRelations` | full |  |
| 4.2.37 | Property time:inXSDDate | `propSpecs`, `propRelations` | parameter | datatype value space delegated (parameter) |
| 4.2.38 | Property time:inXSDDateTime | `propSpecs`, `propRelations` | full | deprecated (stored as `deprecated`) |
| 4.2.39 | Property time:inXSDDateTimeStamp | `propSpecs`, `propRelations` | full | lexical form parsed by `parseDateTimeStamp` |
| 4.2.40 | Property time:inXSDgYear | `propSpecs`, `propRelations` | parameter | datatype value space delegated (parameter) |
| 4.2.41 | Property time:inXSDgYearMonth | `propSpecs`, `propRelations` | parameter | datatype value space delegated (parameter) |
| 4.2.42 | Property time:minute | `propSpecs`, `propRelations` | full |  |
| 4.2.43 | Property time:minutes | `propSpecs`, `propRelations` | full |  |
| 4.2.44 | Property time:month | `propSpecs`, `propRelations` | full | range unspecified |
| 4.2.45 | Property time:monthOfYear | `propSpecs`, `propRelations` | full |  |
| 4.2.46 | Property time:months | `propSpecs`, `propRelations` | full |  |
| 4.2.47 | Property time:nominalPosition | `propSpecs`, `propRelations` | full | ranks via `OrdinalTRS.rank` |
| 4.2.48 | Property time:numericDuration | `propSpecs`, `propRelations` | full |  |
| 4.2.49 | Property time:numericPosition | `propSpecs`, `propRelations` | full | `TemporalPosition.timePos` |
| 4.2.50 | Property time:second | `propSpecs`, `propRelations` | full |  |
| 4.2.51 | Property time:seconds | `propSpecs`, `propRelations` | full |  |
| 4.2.52 | Property time:timeZone | `propSpecs`, `propRelations` | parameter | zone offset is a parameter |
| 4.2.53 | Property time:unitType | `propSpecs`, `propRelations` | full |  |
| 4.2.54 | Property time:week | `propSpecs`, `propRelations` | full | ISO week number computed by `isoWeekOf` |
| 4.2.55 | Property time:weeks | `propSpecs`, `propRelations` | full |  |
| 4.2.56 | Property time:xsdDateTime | `propSpecs`, `propRelations` | full | deprecated |
| 4.2.57 | Property time:year | `propSpecs`, `propRelations` | full | range unspecified; `GenDTD` carries lexical strings |
| 4.2.58 | Property time:years | `propSpecs`, `propRelations` | full |  |
| 4.3.1 | Datatype time:generalDay (pattern `---(0[1-9]|[1-9][0-9])` + zone) | `datatypeAxioms`, `generalDayRe`, `generalDay_extends_gDay` | full | pattern matcher is own derivative-based engine restricted to these patterns |
| 4.3.2 | Datatype time:generalMonth | `datatypeAxioms`, `generalMonthRe`, `generalMonth_extends_gMonth` | full |  |
| 4.3.3 | Datatype time:generalYear | `datatypeAxioms`, `generalYearRe`, `generalYear_forms` | full |  |
| 4.4 | Individuals of DayOfWeek (7) | `dayAssertions`, `Weekday` | full |  |
| 4.4 | Individuals of MonthOfYear (12, namespace greg:) | `monthAssertions`, `monthDescription`, `months_wellformed` | full |  |
| 4.4 | Individuals of TemporalUnit (10) | `unitAssertions`, `unitLengthAssertions`, `TUnit`, `unit_lengths` | full | unit lengths only for the seven classical units (ttl); decade, century, millenium have none |
| 5.1 | Example: DateTimeDescription vs dateTimeStamp | `meetingStart`, `ex51_*` | full | checked: weekday, day of year, ISO week, equal instant |
| 5.2 | Example: use of temporal reference systems (Gregorian, Hebrew, Unix) | `abbyBirthday`, `ex52_*`, `ex52_hebrew_if`, `unixTimeAxioms` | parameter | Hebrew calendar is a parameter (conditional theorem) |
| 5.3 | Example: temporal precision (geologic present, milliseconds, GPS) | `geolPresent`, `dbTimeStamp`, `gpsTimeAxioms`, `ex53_*` | parameter | GPS epoch and geologic scale are parameters; GPS week in the document is wrong (Observation 8) |
| 5.4 | Example: iCalendar duration, Lincoln birthday | `ex54_*` | full |  |
| 5.5 | Example: geologic timescale as ProperIntervals | `ex55_*`, `Iv.during_of_between` | simplified | illustrative values (only 4000 is in the text) |
| 5.6 | Example: scheduling use case | `ex56_*` | full | the literal `-5:00` is not valid (Observation 7) |
| 5.7 | PROV-O alignment (subclass, subproperty, property chains) | `provAlignment`, `prov_endedAtTime`, `examples_closed` | full | chain axioms mix object and datatype property (`dataPropertyChain`) |
| 6.1 | intervalAfter link relation type | `Iana.after` | full | `Iana.after_agrees` |
| 6.2 | intervalBefore link relation type | `Iana.before` | full | `Iana.before_agrees` |
| 6.3 | intervalContains link relation type | `Iana.contains` | full | `Iana.contains_agrees` |
| 6.4 | intervalDisjoint link relation type | `Iana.disjoint` | full | `Iana.disjoint_agrees` |
| 6.5 | intervalDuring link relation type | `Iana.during` | full | `Iana.during_agrees` |
| 6.6 | intervalEquals link relation type | `Iana.equals` | full | `Iana.equals_agrees` |
| 6.7 | intervalFinishedBy link relation type | `Iana.finishedBy` | full | `Iana.finishedBy_agrees` |
| 6.8 | intervalFinishes link relation type | `Iana.finishes` | full | `Iana.finishes_agrees` |
| 6.9 | intervalIn link relation type | `Iana.inside'` | full | description omits the exception of 4.2.29: admits equal intervals (`Iana.in_not_implied`, `iana_in_admits_equals`, Observation 6) |
| 6.10 | intervalMeets link relation type | `Iana.meets` | full | `Iana.meets_agrees` |
| 6.11 | intervalMetBy link relation type | `Iana.metBy` | full | `Iana.metBy_agrees` |
| 6.12 | intervalOverlappedBy link relation type | `Iana.overlappedBy` | full | description omits "end of T1 after end of T2" (`iana_overlappedBy_weaker`) |
| 6.13 | intervalOverlaps link relation type | `Iana.overlaps` | full | description omits "beginning of T1 before beginning of T2" (`iana_overlaps_weaker`) |
| 6.14 | intervalStartedBy link relation type | `Iana.startedBy` | full | `Iana.startedBy_agrees` |
| 6.15 | intervalStarts link relation type | `Iana.starts` | full | `Iana.starts_agrees` |
| 7 | Security and privacy | - | omitted | no formal content |
| A.1 | Classes (subclass relations) | `appendixA1`, `appendixA1_entailed` | full |  |
| A.2 | Properties sorted by domain | `appendixA2`, `a2_matches_section4`, `a2_covers_all_properties` | full | three exceptions listed in `a2_exceptions` |
| A.3 | Datatypes | `datatypeAxioms` | full |  |
| B | Implementation report | - | omitted | informative |
| C.1 | Changes 2021: clarified `after`/`before`, three units, IANA | `propSpecs`, `unitAssertions`, `Iana` | full |  |
| C.2 | Changes 2017: new classes/properties, deprecations (`Year`, `January`, `inXSDDateTime`, `xsdDateTime`) | `deprecatedClassAxioms`, `propRelations` | full | `Year`, `January` only in the file |
| D | Wide review | - | omitted | informative |
| E | Response to requirements | - | omitted | informative, no formal content |
| F, G | Acknowledgements, references | - | omitted | informative |
| file | Ontology file: axioms not in the document body (`before` transitive, `hasBeginning/hasEnd ⊑ hasTime`, `intervalDuring ⊑ intervalIn`, `DayOfWeek`/`TemporalEntity ⊑ owl:Thing`, unit lengths) | `propRelationsTtlOnly`, `classAxioms`, `unitLengthAssertions` | full | provenance `ttl` |
| file | Ontology file: deprecated `time:Year`, `time:January` | `deprecatedClassAxioms`, `January_unsatisfiable` | full | `January` unsatisfiable (earlier finding VOC-5, reproduced) |
| file | Ontology file annotations (labels in 13 languages, skos notes, header metadata) | - | omitted | annotation assertions have no model-theoretic content; only `owl:deprecated` is kept |
| file | Gregorian months ontology (`gregorian.ttl`) | `monthAssertions` | full |  |

## Validation

| Document example / test | Checked by |
|---|---|
| 4.3 datatypes: accepted and rejected lexical forms of `generalDay`, `generalMonth`, `generalYear`; they extend `gDay`, `gMonth`, `gYear` | `generalDay_extends_gDay`, `generalMonth_extends_gMonth`, `generalYear_forms`, and the `example`s in `Syntax` |
| 4.1.10 twelve months, each with `month` only and unit month | `months_wellformed`, `month_iris` |
| 5.1 meeting start: Wednesday, day 102, week 15, April; description and `dateTimeStamp` give one instant | `ex51_calendar_facts`, `ex51_consistent`, `ex51_inconsistent_detected` |
| 5.2 Abby's birthday: Gregorian, Unix (990577200) and `dateTimeStamp` agree; Hebrew by parameter | `ex52_calendar_facts`, `ex52_unix_value`, `ex52_consistent`, `ex52_hebrew_lexical_forms`, `ex52_hebrew_if` |
| 5.3 geologic present (three alternatives), millisecond time stamp, GPS time | `ex53_present_consistent`, `ex53_db_consistent`, `ex53_gps_week_wrong`, `ex53_gps_week_1869` |
| 5.4 iCalendar duration `P15DT5H0M20S`, Lincoln birthday (two formulations) | `ex54_duration`, `ex54_duration_desc_same_length`, `ex54_lincoln_te_consistent`, `ex54_lincoln_formulations_differ`, `ex54_dc_date_invalid` |
| 5.5 Archean meets Proterozoic, met by Hadean; Neogene during Cenozoic from `metBy`/`startedBy`/`finishedBy` | `ex55_archean_relations`, `ex55_neogene_during_cenozoic`, `Iv.during_of_between` |
| 5.6 scheduling: no overlap | `ex56_literal_invalid`, `ex56_corrected_literal`, `ex56_no_overlap` |
| 5.7 alignment axioms use only declared symbols; the chain axiom yields `prov:endedAtTime` | `examples_closed`, `prov_endedAtTime` |
| 3.4 "1 day 2 hours, 26 hours, 1560 minutes", "2 days, 48 hours"; months not comparable | `ex34_durations_agree`, `ex34_two_days`, `months_not_comparable`, `unit_lengths` |
| Section 6, fifteen descriptions against 4.2 | `Iana.*_agrees`, `Iana.in_not_implied`, `iana_overlaps_weaker`, `iana_overlappedBy_weaker` |
| Appendix A.1, A.2 against Section 4 | `appendixA1_entailed`, `a2_matches_section4`, `a2_covers_all_properties` |
| Consistency of the axioms with the Allen definitions over rational instants | `topo_models` (95 axioms), `rational_example`, `rational_inverse`, `rational_inside` |
| Vocabulary data complete and closed | `timeAxioms_closed`, `deprecated_declared`, `eighteen_classes`, `fiftyeight_properties`, `individuals_4_4`, `topologicalAxioms_complete` |
| Earlier finding VOC-5 against the full ontology | `January_unsatisfiable` (earlier fragment: `Vocabularies.time_January_unsatisfiable`); extension `MonthOfYear_no_generalMonth_value` |

No official test suite exists for OWL-Time (the implementation report is a list of users).

## Stated claims not proved

* 3.1 "These support unambiguous expression of all possible relations": proved (`Iv.exactly_one`).
* 4.1.3, 4.1.10, 4.1.15 "Membership of the class is open": the non-entailment of a closed list needs a model of the whole ontology; only the model of the temporal-topology part is built (`topo_models`). Not proved.
* The document states no composition table; Allen's 13 x 13 table is not transcribed. A sample is proved (before, meets, during, starts, finishes, contains, equals, In, mixed During/Starts/Finishes).
* That the ontology axioms do not entail the Allen definitions (they are prose in the document): not proved.
* OWL 2 DL conformance of the ontology ("OWL-Time is an OWL-2 DL ontology", Abstract): not checked here (the earlier audit reported undeclared datatypes in the file; the 5.7 chain axiom is not OWL 2 DL, Observation 10).
* Consistency of the whole ontology (a model of all 425 axioms): not built; only the topological part (95 axioms).
* Consistency of the rules for non-Gregorian calendars: parameters.

## Observations

Each entry: quote, choice made, and whether the earlier audit (`audit/semweb/vocabularies.md`, VOC-5) has it.

1. **Range of `hasDurationDescription`.** 4.2.10: "Range: time:DurationDescription"; Appendix A.2 and the file: `GeneralDurationDescription`. Choice: both are stored, tagged `doc` and `ttl` (`propRelationsDocOnly`, `propRelationsTtlOnly`). The ontology file's version makes the property usable for non-Gregorian descriptions; the document's body would not. New (editorial inconsistency).
2. **`intervalDuring` and `intervalIn`.** 3.1: "In (the union of During, Starts and Finishes)"; 4.2.28 and 4.2.35 give "SubProperty of: time:intervalIn" for Finishes and Starts, 4.2.25 (During) does not; the file has it. Choice: added as `ttl`-only axiom (`during_in_ttl_only`). Under the document's body alone `During ⊑ In` does not follow from the axioms. New.
3. **Units missing from the file.** 4.1.15: "Ten individual members of :TemporalUnit ... :unitDecade, :unitCentury and :unitMillenium"; C.1: "add temporal units :unitCentury, :unitDecade, :unitMillenium". The file served at `https://www.w3.org/2006/time` (modified 2017-04-06 in its header) has only the seven classical units. Choice: tagged `doc` (`units_doc_only`). New. (Spelling "Millenium" is as in the document.)
4. **`before` transitive.** 4.2.2 does not say `before` is transitive; the file declares `owl:TransitiveProperty`. Choice: `ttl`-only axiom. With it `after` is transitive by the inverse axiom (`after_transitive`). Using a transitive property as super-property of `intervalBefore` is allowed in OWL 2 DL (it is not used in a cardinality). New (documentation gap).
5. **`hasTime` sub-properties.** 3.1: "The properties :hasTemporalDuration, :hasBeginning and :hasEnd, together with a fourth generic property :hasTime, support the association ..." but only the file states `hasBeginning ⊑ hasTime` and `hasEnd ⊑ hasTime`; A.2 gives `hasTime` a single cell (`:TemporalEntity`) that is its range in 4.2.13. Choice: `ttl`-only axioms; no domain for `hasTime`. New.
6. **Section 6 descriptions differ from 4.2.** (a) 6.9 `intervalIn`: "begins before or is coincident with the beginning of the time interval associated with the context resource, and ends after or is coincident with the end" has no exception, so it admits equal intervals, while 4.2.29 excludes them and `intervalIn` is disjoint with `intervalEquals` (`Iana.in_not_implied`, `iana_in_admits_equals`). (b) 6.12 `intervalOverlappedBy`: "begins before the beginning ... and ends after the beginning" lacks the third clause of 4.2.32 (end of T1 after end of T2); (c) 6.13 `intervalOverlaps`: "begins before the end ..., and ends after the end" lacks "beginning of T1 before beginning of T2" of 4.2.33. Rational counterexamples: `iana_overlaps_weaker`, `iana_overlappedBy_weaker`. The other twelve match (`Iana.*_agrees`). Choice: Section 6 as written, compared. New; possible specification defect (registered IANA text).
7. **Invalid literal in 5.6.** `:inXSDDateTimeStamp "2006-11-05T18:00:00-5:00"^^xsd:dateTimeStamp`: the XSD time-zone offset needs two digits for the hour; `parseDateTimeStamp` rejects it (`ex56_literal_invalid`); with `-05:00` the example gives "no overlap" (`ex56_no_overlap`). New (example only).
8. **GPS week in 5.3.** `:second 64696.102 ; :week "1834"` for 2015-11-01T17:58:16.102Z: seconds into the week are right (a Sunday), but 2015-11-01 is 1869 weeks and 0 days after the GPS epoch 1980-01-06, so the week is 1869 (`ex53_gps_week_wrong`, `ex53_gps_week_1869`). New (example only).
9. **Lincoln birthday formulations (5.4).** Both are said to be representations of the same day; the second (begin 1202752800) is 2008-02-11T18:00Z, midnight of 12 February only at offset +06:00, while the first has no time zone (`ex54_lincoln_formulations_differ`). Also `dc:date "2015-04-21T14:14:03.00"^^xsd:dateTimeStamp` has no time zone, which `xsd:dateTimeStamp` requires (`ex54_dc_date_invalid`), and `dc:`/`skos:` are used but not in the namespace table of Section 2. New (example only).
10. **Property chain in 5.7.** `prov:endedAtTime owl:propertyChainAxiom ( time:hasEnd time:inXSDDateTime )`: `inXSDDateTime` is a datatype property (and deprecated), and OWL 2 allows chains of object properties only, so the axiom is not OWL 2 DL. Choice: constructor `dataPropertyChain` with the natural semantics (`prov_endedAtTime`). New.
11. **Wording "exactly 1" vs "expected".** 4.1.16: "( time:numericPosition exactly 1 ) or ( time:nominalPosition exactly 1 )" and "One of these is expected to be present": the axiom allows both to be present. Choice: transcribed as the union; `TemporalPosition.wellFormed` checks "at least one". New (minor).
12. **`owl:cardinality 0` as integer in the file.** In the deprecated `time:Year`, `owl:cardinality 0 ;` is an `xsd:integer`, while the OWL 2 RDF mapping requires `xsd:nonNegativeInteger` (the other restrictions write `"0"^^xsd:nonNegativeInteger`). Choice: read as exactly 0. New (deprecated class only).
13. **greg namespace.** Section 2: `greg: http://www.w3.org/ns/time/gregorian#`; the Gregorian ontology file declares `@prefix greg: <http://www.w3.org/ns/time/gregorian/>` (`greg_namespace_differs`). Choice: individuals named `greg:X`. New (minor).
14. **`MonthOfYear` is open but a subclass of `DateTimeDescription`.** 4.1.10: "Membership of the class :MonthOfYear is open, to allow for alternative annual calendars and different month names"; `MonthOfYear ⊑ DateTimeDescription ⊑ month only xsd:gMonth`, and 4.3.2 defines `time:generalMonth` ("values up to 20 are permitted, in order to support calendars with more than 12 months") as a restriction of `xsd:string`. In every model no `MonthOfYear` individual has a `generalMonth` month value (`MonthOfYear_no_generalMonth_value`). The 5.2 example uses `ex:Sivan` as `monthOfYear` of a Hebrew description without giving its month. Same family as VOC-5 (earlier audit): the mechanism (string and gMonth value spaces are disjoint) is the same. Possible new specification defect: the "open class" remark cannot be used with the `month` property.
15. **`time:January` unsatisfiable.** Reproduced against the full ontology: `January_unsatisfiable`. Already in the earlier audit (VOC-5, `time_January_unsatisfiable`).
16. **Definitions of the Allen relations are prose.** The ontology has no axiom linking `intervalMeets` etc. to `hasBeginning`/`hasEnd` (earlier audit, "OWL-Time's Allen-relation definitions are only prose"). Here the definitions are Lean definitions (`Iv.*`) and `topo_models` shows that they satisfy all 95 topological axioms; that the axioms do not entail the definitions is not proved. Already known.
17. **Allen relations for non-proper intervals.** `Interval` has instances that are not `ProperInterval` (zero-length), but all relations have domain and range `ProperInterval`; instants are related only by `before`/`after`. Choice: intervals of the model are proper. New (gap, no defect).
18. **Document describes `hasDateTimeDescription` for `DateTimeInterval` but states no cardinality.** 4.1.2: "defined using the multi-element time:DateTimeDescription", but `DateTimeInterval` has no `hasDateTimeDescription exactly 1` and the range of the property is `GeneralDateTimeDescription`. Choice: as stated. New (minor).
