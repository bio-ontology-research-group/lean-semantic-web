# SKOS, PROV, OWL-Time, SOSA/SSN, ORG/DCAT (December 2026 extension): audit of translation observations

Auditor report `ext-vocab`, ids `XVOC-1` to `XVOC-22`. All runs and downloads: 2026-12-11.
Scope: only the observations that the extension (commit `ebb49b9`, compared with `4147eed`) added to or materially
rewrote in `audit/semweb/coverage/{skos,prov,owl-time,sosa-ssn,org-dcat}.md`: SKOS 8-10; PROV 18-19; OWL-Time 7 (new
claim: the second literal `-8:00`), 19-21; SOSA/SSN 15-19; DCAT 9 (new claim: the 6.4.15 Note), 13 (rewritten), 21-26.
Observations that only received a "Review:" note copied from `vocab1.md` / `vocab2.md` (for example PROV 7, 8, 11;
OWL-Time 4, 5, 11, 17, 18; SOSA/SSN 1-14; DCAT 1-8, 10-12, 14-20) add no new claim and are not repeated. No table row
or Completion-pass sentence of these files names a further possible defect without an observation number (checked with
the diff: the only such sentences are the DCAT 6.15 "invented rule" remark, which is about the translator's own check,
and the OWL-Time 4.1.8 "wrong date detected" row, which tests values the translator chose).
Inputs, scripts and raw outputs: `semweb_ext/newdefects/ext-vocab/` (`run_all.sh` lists every command; outputs in `out/`).

## Summary

22 observations (3 SKOS, 2 PROV, 4 OWL-Time, 5 SOSA/SSN, 8 ORG/DCAT).

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 0 | |
| CONFIRMED-NARROW | 15 | 1, 2, 4, 5, 7, 8, 10, 11, 12, 13, 14, 17, 19, 20, 22 |
| KNOWN | 1 | 6 |
| ALREADY AUDITED | 2 | 15, 16 |
| REFUTED | 4 | 3, 9, 18, 21 |

| Impact class | Count | Ids |
|---|---|---|
| WRONG-OR-DIVERGENT-REAL | 1 | 6 |
| DIVERGENT-CONSTRUCTED | 6 | 2, 10, 12, 14, 15, 22 |
| UNIFORM-REPAIR / FOLLOWS-TEXT | 0 | |
| NO-EFFECT | 3 | 11, 13, 18 |
| NOT-TESTED | 1 | 8 |
| n/a (editorial, refuted, or a syntax slip that every parser rejects alike) | 11 | 1, 3, 4, 5, 7, 9, 16, 17, 19, 20, 21 |

No observation of this extension is a defect in normative text with an observable consequence: the new items sit in
examples, informative tables, alignment files or notes. What matters most, in plain words:

1. **SOSA/SSN O&M alignment file (XVOC-12).** The served file writes `owl:disjointUnionOf` on a blank node equivalent to
   `sosa:Procedure`. OWL API (4.5.29 and 5.1.20) keeps the pairwise disjointness of the three procedure classes but drops
   the covering half (OWL API 4 even invents a class `owlapi/error#Error1` equivalent to `sosa:Procedure`), so HermiT and
   Openllet accept a procedure that is none of the three; with a named `DisjointUnion` both reject it. The Lean theorem
   `served_om_procedure_partition` proves the partition for the translator's reading of the file, which is not what the
   OWL tools compute.
2. **SKOS language-tag case (XVOC-2).** The translator's reading ("en" and "EN" are one tag for S14) is the one the cited
   RDF 2004 text and RFC 5646 give, but two SKOS quality tools do not follow it: qSKOS 2.0.4 and Skosify 2.3.0 accept two
   preferred labels tagged `@en` and `@EN` without complaint, and flag the same labels when both are tagged `@en`.
3. **OWL-Time 5.6 (XVOC-6).** The invalid `-5:00` time stamp is not "unreported", as the earlier report NVOC-31 said: a
   user hit it in Protégé and reported it in w3c/sdw#1347 (open since 2022-04-08). Both literals (`-5:00`, `-8:00`) are
   rejected by HermiT (exception), Openllet (inconsistent), Jena (warning) and RDF4J (with datatype checking), and
   silently accepted by rdflib. Both are still in the editors' draft.

Also worth knowing: the translator's claim that DCAT Examples 29 and 30 are inconsistent with the range `locn:Geometry`
is refuted (XVOC-18; the DCAT usage note and LOCN itself say the range admits WKT literals, and no reasoner reports an
inconsistency). The SSN examples contain four Turtle errors that neither the translator nor the errata nor issue
sdw-sosa-ssn#574 mention (XVOC-10), and RDF4J silently resolves the undeclared `ssn:` and `rdfs:` prefixes of
Examples 13, 15 and 25 from its 55 built-in prefixes while Jena and rdflib reject them.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| XVOC-1 | SKOS 1.5 | "the statement in Section 7 below" that broader/narrower are inverse; it is S25 in Section 8 | CONFIRMED-NARROW (editorial) | Not in the SKOS errata; live REC unchanged | n/a |
| XVOC-2 | SKOS 5.4 (S14) | "per language tag" does not say whether `en` and `EN` are one tag | CONFIRMED-NARROW (ambiguity with a clearly intended reading) | Settled by the cited RDF Concepts 2004 6.5 and RFC 5646 2.1.1; not reported to qSKOS | DIVERGENT-CONSTRUCTED: qSKOS and Skosify treat the tags as different |
| XVOC-3 | SKOS App. A, B.5 | The tables agree with the body (no defect claimed) | REFUTED (no defect claimed) | | n/a |
| XVOC-4 | PROV-CONSTRAINTS 2.5 Table 2 (non-normative) | Influence listed twice; Constraint 48 under Invalidation not Start; Inferences 7, 11 and Constraint 49 missing from rows | CONFIRMED-NARROW (informative index) | Not on the PROV errata page; no w3c/prov issue found | n/a |
| XVOC-5 | PROV-O 1.3 Table 1 | No `rdfs` row although 3.1 and the OWL file use `rdfs:` | CONFIRMED-NARROW (editorial) | Not on the errata page (the xsd row is erratum o-1) | n/a |
| XVOC-6 | OWL-Time 5.6 | Both time stamps `-5:00` and `-8:00` are invalid `xsd:dateTimeStamp` | KNOWN | w3c/sdw#1347 (open, 2022, `-5:00` only); earlier NVOC-31 said "not reported"; still in editors' draft | WRONG-OR-DIVERGENT-REAL: user report (Protégé); rdflib accepts, HermiT/Openllet/Jena/RDF4J reject |
| XVOC-7 | OWL-Time 5.1 | `:inXSDDateTimeStamp 2017-04-12T10:30:00+10:00 .` is unquoted, not Turtle | CONFIRMED-NARROW (example) | In the 2017 REC and the 2022 CRD; quoted in the editors' draft by commit 8d5c9f2 (2026-10-10), no issue | n/a (Jena, rdflib, RDF4J all reject; quoted form accepted) |
| XVOC-8 | OWL-Time 4.2.56 (deprecated property) | "smallest non-zero element" cannot literally apply to day and month | CONFIRMED-NARROW (wording; the Note shows the intended reading) | Not reported; unchanged in editors' draft | NOT-TESTED: no implementation computes the implicit interval |
| XVOC-9 | OWL-Time 4.2.37-41 | How an instant relates to a date/month/year value, and to a value without time zone, is not said | REFUTED | 3.3 ("even a time position has a finite extent") gives the reading; the implicit time zone is XML Schema's deliberate choice; `inXSDDateTimeStamp` exists for zone-mandatory positions | n/a |
| XVOC-10 | SSN App. B (examples) | Ex. 1, 2 undeclared `rdfs:`; Ex. 13, 15 undeclared `ssn:`; Ex. 22 stray `.`; plus four more slips found here | CONFIRMED-NARROW (examples) | Not in the errata (entries 1-10) nor in sdw-sosa-ssn#574 | DIVERGENT-CONSTRUCTED: RDF4J accepts Ex. 13, 15, 25, Jena and rdflib reject |
| XVOC-11 | SSN served DUL alignment file | Imports `.../ns/sosa/sampling` without the final slash of the module IRI | CONFIRMED-NARROW (file slip) | Not reported; the 2023 editors' draft no longer imports the module | NO-EFFECT: ROBOT/OWL API follows the redirect and loads the module |
| XVOC-12 | SSN 6.3, served O&M alignment file | `owl:disjointUnionOf` on a blank node equivalent to `sosa:Procedure` | CONFIRMED-NARROW (file outside the OWL 2 mapping) | Not reported; O&M alignment absent from the editors' draft | DIVERGENT-CONSTRUCTED: OWL API drops the covering; HermiT, Openllet accept a procedure of none of the three kinds |
| XVOC-13 | SSN served System Capabilities file | `qualityOfObservation rdfs:isDefinedBy ssn:` (term in the systems namespace) | CONFIRMED-NARROW (file slip) | Not reported; term retired in the editors' draft (sdw-sosa-ssn#215) | NO-EFFECT (annotation) |
| XVOC-14 | SSN 6.3 table vs served O&M file | Table `SF_Specimen.processingDetails ⊑ isResultOf`; file `PreparationStep.processingDetails ⊑ isResultOf` | CONFIRMED-NARROW | Not reported; ISO GOM ontology has only `PreparationStep.processingDetails` (step to process) | DIVERGENT-CONSTRUCTED: with the ISO ontology, HermiT and Openllet make the applied process a `sosa:Sampling` |
| XVOC-15 | DCAT 3 6.4.15 Note | Use of `qualifiedRelation` does not entail `prov:Entity` | ALREADY AUDITED (NVOCB-23) | Note still in the editors' draft (2026-12-10) | DIVERGENT-CONSTRUCTED (re-run: HermiT, Openllet consistent with the subject outside `prov:Entity`) |
| XVOC-16 | DCAT 3 6, 6.9, Ex. 61 | Rewritten observation 13 retracts the Example 61 claim | ALREADY AUDITED (NVOCB-27) | | n/a |
| XVOC-17 | DCAT 3 Ex. 52 | TriG block `ex:testResult { a dcat:Dataset ; ... }` has no subject | CONFIRMED-NARROW (example) | Not reported; unchanged in editors' draft | n/a (Jena, rdflib, RDF4J reject; with subject supplied all accept) |
| XVOC-18 | DCAT 3 6.16.1, Ex. 29, 30 | WKT literal as value of `locn:geometry` with range `locn:Geometry` is inconsistent | REFUTED | The usage note of 6.16.1 and LOCN say the range admits literals; range chosen deliberately in w3c/dx-dcat#177 | NO-EFFECT: owlrl, HermiT, Openllet report no inconsistency |
| XVOC-19 | DCAT 3 Ex. 47, 50, 51 | Missing `;`, a `...` placeholder in an object list, a stray `.` inside `[ ]` | CONFIRMED-NARROW (examples) | Not reported (dx-dcat#184 concerned another example); unchanged in editors' draft | n/a (all three parsers reject) |
| XVOC-20 | DCAT 3 Ex. 16, 17, 60 | `...` placeholder lines, `sid` vs `sid5`, a multi-line short string | CONFIRMED-NARROW (examples) | Not reported; unchanged in editors' draft; Ex. 33-35 have the same `...` lines | n/a (all three parsers reject) |
| XVOC-21 | DCAT 3 Ex. 37, 53, 54, 56 | Untyped roles and series are fragments (no defect claimed) | REFUTED (no defect claimed) | | n/a |
| XVOC-22 | DCAT 3 11.4 | `isVersionOf ⊑ prov:specializationOf` holds only with the PROV-O inverses module, which DCAT does not import | CONFIRMED-NARROW | Not reported (dx-dcat#10 is about pav) | DIVERGENT-CONSTRUCTED: HermiT, owlrl entail it only with the module |

## Details

### XVOC-1: SKOS 1.5 refers to "Section 7" for the inverse of broader and narrower
- Source observation: `coverage/skos.md`, Observation 8.
- Spec text: "This is illustrated, for example, by the statement in Section 7 below that skos:broader and skos:narrower are inverse properties." (1.5, https://www.w3.org/TR/skos-reference/). Section 7 is "Documentation Properties"; the statement is S25 in Section 8.
- Review: confirmed in the saved copy and the live REC (fetched 2026-12-11, same text). Not on the errata page (https://www.w3.org/2006/07/SWD/SKOS/reference/errata). Editorial; no Part B.

### XVOC-2: S14 and the case of language tags
- Source observation: `coverage/skos.md`, Observation 9.
- Spec text: "S14 A resource has no more than one value of skos:prefLabel per language tag." (5.4). The cited [RDF-CONCEPTS] is the 2004 REC, whose 6.5 gives plain literals a tag "normalized to lowercase". RDF 1.1 Concepts 3.3: "Lexical representations of language tags MAY be converted to lower case. The value space of language tags is always in lower case", while term equality compares tags "character by character".
- Review: the translator calls it "not a defect: the cited documents settle it". I agree that the intended reading is clear (tags are compared by value, so `en` = `EN`), but the S14 text itself does not say so, and since RDF 1.1 the two literals are different terms with the same tag value. A reader comparing RDF terms gets the other answer. That is an ambiguity with a clearly intended reading: CONFIRMED-NARROW rather than REFUTED, because two widely used tools take the other reading (below).
- Lean: `s14_tag_case_not_consistent`, `s14_tag_case_same_consistent` state the chosen reading faithfully; they do not claim a defect.
- Prior knowledge: SKOS errata page has nothing; qSKOS issues searched for "language tag" (one unrelated hit, #4).
- Minimal input: `skos9-tagcase.ttl` (prefLabels "dog"@en, "hound"@EN), control `skos9-control.ttl` (both @en).

| Tool | Version | Tag-case input | Control |
|---|---|---|---|
| qSKOS (`analyze -c ipl`) | 2.0.4 (`qSKOS-cmd.jar`) | "Inconsistent Preferred Labels: OK" | FAIL (1) |
| Skosify (`skosify.skosify`) | 2.3.0 | keeps both labels, no message | "more than one prefLabel@en", drops one |
| rdflib `Literal.__eq__` | 7.6.0 | `Literal('a',lang='EN') == Literal('a',lang='en')` is True (keeps `EN` as written) | |

- Raw outputs: `out/skos9-tagcase.qskos.txt`, `out/skos9-control.qskos.txt`, `out/skos9-rdflib-skosify.txt`.
- Field evidence: none found (no report in the qSKOS tracker).
- Impact: DIVERGENT-CONSTRUCTED. Vocabulary publishers who rely on qSKOS or Skosify to enforce S14 miss duplicate preferred labels whose tags differ only in case.

### XVOC-3: Appendix A and B.5 agree with the body
- Source observation: `coverage/skos.md`, Observation 10. The translator claims no defect; I spot-checked the live Appendix A (the `skos:member` range "union of skos:Concept and skos:Collection"; no ranges for prefLabel or notation). REFUTED (no claim). n/a.

### XVOC-4: PROV-CONSTRAINTS Table 2 (summary index)
- Source observation: `coverage/prov.md`, Observation 18.
- Spec text: Table 2 "Summary of inferences and constraints for PROV Types and Relations" in 2.5, headed "This section is non-normative" (https://www.w3.org/TR/prov-constraints/). Rows read from the HTML: "Influence | No specific constraints" (component 2) and "Influence | Inference 15 ... Constraint 23" (component 3); the Invalidation row lists "Constraint 48 (wasAttributedTo-ordering)", whose rules are "IF wasAttributedTo(_at; e,ag,_attrs) and wasGeneratedBy(gen1; ag,...) and wasGeneratedBy(gen2; e,...) THEN gen1 precedes gen2" and "... wasStartedBy(start1; ag,...) and wasGeneratedBy(gen2; e,...) THEN start1 precedes gen2"; the Start row lacks 48; Inference 7 (generation and invalidation) is in neither row; Inference 11 is in neither Generation nor Usage; the Start and End rows lack Constraint 49, whose second rule has wasStartedBy and wasEndedBy.
- Review: every point checked against the saved and the live HTML (identical; two `essential">Influence` cells in both). The table is an informative index; the rule boxes are normative and unaffected. CONFIRMED-NARROW.
- Lean: `table2_sound_except_con48`, `table2_omissions` express exactly these differences against the transcribed rule data.
- Prior knowledge: PROV errata page (https://www.w3.org/2011/prov/errata.html, served copy identical to the saved one) has no PROV-CONSTRAINTS entry; GitHub search of w3c/prov for "summary table" and "wasAttributedTo-ordering": nothing.
- Impact: n/a (an index; no implementation reads it).

### XVOC-5: PROV-O Table 1 has no rdfs row
- Source observation: `coverage/prov.md`, Observation 19. Live Table 1 lists rdf, xsd, owl, prov and "(others) ... used in examples only", while 3.1 says "The properties rdf:type and rdfs:label are used to express prov:type and prov:label". Confirmed; editorial; not on the errata page except the xsd row (erratum o-1). n/a.

### XVOC-6: OWL-Time 5.6, both time stamps invalid
- Source observation: `coverage/owl-time.md`, Observation 7 (the extension added the second literal; the first was NVOC-31).
- Spec text: `:inXSDDateTimeStamp "2006-11-05T18:00:00-5:00"^^xsd:dateTimeStamp` and `"2006-11-05T14:00:00-8:00"^^xsd:dateTimeStamp` (5.6, https://www.w3.org/TR/owl-time/, CRD 15 November 2022; identical in the 2017 REC). XML Schema 1.1 Part 2 requires two hour digits in the time-zone offset.
- Review: confirmed for both literals. KNOWN: w3c/sdw issue #1347 "Bug in Example Use Case" (https://github.com/w3c/sdw/issues/1347, opened 2022-04-08, open, no comments) reports that Protégé rejects `2006-11-05T18:00:00-5:00` and gives the fix `-05:00`; it does not mention `-8:00`. The earlier report (NVOC-31) said "not reported"; that is corrected here. Both literals are still in the editors' draft (`chapters/examples.html` of https://github.com/w3c/sdw-time, commit 0ce7630, 2026-10-30), where the property was also changed to `:inXSDDateTime`.
- Lean: `ex56_literal_invalid`, `Xsd.ex56_literals` (XML Schema lexical space) express the fault faithfully.
- Minimal input: `time56-printed.ttl` (the snippet with the document's prefixes), `time56-fixed.ttl` (`-05:00`, `-08:00`); for the reasoners merged with the served `time.ttl`.

| Tool | Version | Printed | Fixed |
|---|---|---|---|
| Jena `riot --validate` | 6.3.0 | parses; WARN "Lexical form ... not valid for datatype XSD dateTimeStamp" (both) | clean |
| RDF4J Rio, default settings | 5.3.2 | accepts (11 triples) | accepts |
| RDF4J Rio, `VERIFY_DATATYPE_VALUES` | 5.3.2 | error "is not a valid value for datatype ...dateTimeStamp" | accepts |
| rdflib | 7.6.0 | accepts silently (no converter for dateTimeStamp; the same text typed `xsd:dateTime` is `ill_typed=True`) | accepts |
| HermiT (OWL API 4.5.29) | 1.4.5.456 | `MalformedLiteralException` | consistent |
| Openllet (OWL API 5.1.20) | 2.6.5 | inconsistent | consistent |

- Raw outputs: `out/time-parse.txt`, `out/time56-rdflib-datatype.txt`, `out/time56-reasoners.txt`.
- Field evidence: the user report above (Protégé).
- Impact: WRONG-OR-DIVERGENT-REAL in the weak sense that a user reported the published example failing; the tools that check the value agree with XML Schema, rdflib lets it through. Anyone copying the example gets an inconsistent ontology in DL reasoners.

### XVOC-7: OWL-Time 5.1, unquoted time stamp
- Source observation: `coverage/owl-time.md`, Observation 19.
- Spec text: `:inXSDDateTimeStamp  2017-04-12T10:30:00+10:00 .` (5.1; live CRD and 2017 REC).
- Review: confirmed. The editors' draft quotes it (`"2017-04-12T10:30:00+10:00"^^xsd:dateTimeStamp`) since commit 8d5c9f2 "Clean up bad xrefs to DateTimeStamp" (2026-10-10, https://github.com/w3c/sdw-time); no issue records it; the TR is unchanged. Example only: CONFIRMED-NARROW.
- Implementations (`out/time-parse.txt`): Jena 6.3.0 "Triples not terminated by DOT" (line 8), rdflib 7.6.0 BadSyntax (line 8), RDF4J 5.3.2 "Expected '.', found '-'". The quoted form parses in all three. Lean `Xsd.ex51_dateTimeStamp` checks the quoted reading.
- Impact: n/a (uniform rejection; the slip only makes the example unusable).

### XVOC-8: "smallest non-zero element" (4.2.56)
- Source observation: `coverage/owl-time.md`, Observation 20.
- Spec text: "The beginning and end of the interval coincide with the limits of the smallest non-zero element of the value." Note: "this rule cannot be used for intervals whose duration is more than one rank smaller than the starting time - e.g. the first minute or second of a day, the first hour of a month, or the first day of a year ... Because of this essential ambiguity, use of this property is not recommended and it is deprecated." (4.2.56, `time:xsdDateTime`, deprecated).
- Review: taken literally, day and month of an `xsd:dateTime` are never zero, so the rule would always stop at the day, and the Note's examples "first hour of a month" and "first day of a year" could not arise. The Note shows the intended reading (an element counts as "zero" when it is at its first value). The property is deprecated and the Note already concedes the ambiguity, so the slip has little weight: CONFIRMED-NARROW. Unchanged in the editors' draft; not reported.
- Lean: `impliedUnit`, `xsdDateTime_first_minute_ambiguous` model the Note's reading; they do not claim more.
- Impact: NOT-TESTED. No implementation that computes the implicit interval of `time:xsdDateTime` is known to me; reasoners treat the literal as an opaque `xsd:dateTime`.

### XVOC-9: positions with `xsd:date`, `gYear`, `gYearMonth`, and without time zone
- Source observation: `coverage/owl-time.md`, Observation 21.
- Spec text: "Position of an instant, expressed using xsd:date" (4.2.37; likewise 4.2.40, 4.2.41); "even a time position has a finite extent, corresponding to the precision or temporal unit used" (3.3); "expressed using xsd:dateTimeStamp, in which the time-zone field is mandatory" (4.2.39).
- Review: 3.3 gives exactly the reading the translator adopts (the position is precise only to its unit, so the instant lies in the day, month or year). The optional time zone is inherited from XML Schema, which leaves the implicit time zone to the processor on purpose, and OWL-Time offers `inXSDDateTimeStamp` for the zone-mandatory case. A careful reader has no second reading that the document allows. REFUTED.
- Lean: `Xsd.InstantDescFull.consistent`, `inXSDDateTime_implicit_tz` take the implicit time zone as a parameter, a sound modelling choice. No Part B.

### XVOC-10: Turtle errors in the SSN examples
- Source observation: `coverage/sosa-ssn.md`, Observation 15.
- Spec text: the 25 examples of Appendix B and 7.3 of https://www.w3.org/TR/vocab-ssn/ (saved copy identical to the live one, md5 `afe49c52...`), extracted to `ssn-examples/exNN.ttl` exactly as printed.
- Review: the three faults the translator names are real: Examples 1 and 2 use `rdfs:` without declaring it; Examples 13 and 15 type nodes `ssn:Property` with no `ssn:` prefix; Example 22 ends a statement with `.` before `rdfs:comment`. Running the parsers on all 25 examples finds four more that neither the translator, the errata page (entries 1-10) nor issue sdw-sosa-ssn#574 (https://github.com/w3c/sdw-sosa-ssn/issues/574, open, which lists four other slips) mention:
  - Examples 1 and 2: the `rdfs:comment` strings use single `"` quotes across a line break, which Turtle forbids (RDF4J stops there: "Illegal carriage return or new line in literal").
  - Example 9: `sosa:resultTime "2017-06-02-T03:00:00-7:00"^^xsd:dateTime` is not a valid `xsd:dateTime` (stray `-` before `T`, one-digit offset hour).
  - Example 21: line 103 `ssn-system:qualityOfObservation <observation/1087#quality> ;` is followed by a new subject, a syntax error.
  - Example 25: uses `rdfs:label` without declaring `rdfs:`.
  Examples 4-7 are fragments without prefix declarations, by design. Examples are informative: CONFIRMED-NARROW. Example 14's final `;` is erratum 1 (known).
- Lean: `ex1_ex2_checks`, `ex13_ex15_use_ssn_term`, `ex18_ex20_ex22_known` transcribe the intended graphs; no claim beyond the slips.
- Implementations (`out/ssn-examples-parse.txt`):

| Example | Jena 6.3.0 | rdflib 7.6.0 | RDF4J Rio 5.3.2 |
|---|---|---|---|
| 1, 2 | error: undefined prefix rdfs | error | error: newline in literal |
| 9 | warning: invalid dateTime | warning: cannot convert | accepts |
| 13, 15 | error: undefined prefix ssn | error | accepts (29 and 25 triples; `ssn:` expanded to `http://www.w3.org/ns/ssn/`) |
| 14 | error (erratum 1) | error | error |
| 21 | error line 108 | error | error |
| 22 | error: literal as predicate | error | error |
| 25 | error: undefined prefix rdfs | error | accepts (94 triples) |

  RDF4J's parser has 55 built-in prefixes by default (`BasicParserSettings.NAMESPACES`, `out/ssn-rdf4j-default-prefixes.txt`), so it accepts documents that the Turtle grammar rejects ("undefined prefix" is an error in RDF 1.1 Turtle 6.3).
- Field evidence: issue #574 notes that published works copy these examples; no report of these particular slips found (GitHub search of w3c/sdw-sosa-ssn for "syntax example", "prefix example", "turtle"). PR #350 "minor syntax fixes in examples" (2025) concerns the 2023 draft's examples; not checked one by one.
- Impact: DIVERGENT-CONSTRUCTED: on the document's own examples, RDF4J accepts three that Jena and rdflib reject. Users who test copied snippets with RDF4J do not see the error.

### XVOC-11: DUL alignment imports the Sample Relations module without the final slash
- Source observation: `coverage/sosa-ssn.md`, Observation 16.
- Spec text: served `https://www.w3.org/ns/ssn/dul` has `owl:imports <http://www.w3.org/ns/sosa/sampling>`; the module's ontology IRI is `<http://www.w3.org/ns/sosa/sampling/>` (served file re-fetched 2026-12-11, same imports).
- Review: confirmed, a file slip (Section 6.1 and the alignment are non-normative). OWL 2 Structural Specification 3.2 expects the import IRI to be the ontology IRI or the version IRI, so the import is formally a mismatch. CONFIRMED-NARROW.
- Lean: `served_dul_sampling_import_iri`, faithful.
- Implementations: `curl` shows `http://www.w3.org/ns/sosa/sampling` redirects to `https://www.w3.org/ns/sosa/sampling/` and serves the module as Turtle. ROBOT 1.9.11 (OWL API 4.5.29) `merge --input ssn-dul-live.ttl` loads it: the merged output contains the module's `sampling:SampleRelationship` (8 occurrences) and DUL; log empty (`out/sosa16-robot-merge.log`).
- Prior knowledge: no issue found; the 2023 editors' draft (`ssn/rdf/ontology/alignments/sosa-dul.ttl` on the gh-pages branch of w3c/sdw-sosa-ssn) imports only DUL and `sosa:`.
- Impact: NO-EFFECT with network import resolution. Offline catalogues that map ontology IRIs to files were not tested.

### XVOC-12: disjoint union on a blank node in the O&M alignment file
- Source observation: `coverage/sosa-ssn.md`, Observation 17 (with NVOCB-9, which left this NOT-TESTED).
- Spec text: served O&M alignment `sosa:Procedure owl:equivalentClass [ rdf:type owl:Class ; owl:disjointUnionOf ( sosa-om:ActuationProcedure sosa-om:ObservationProcedure sosa-om:SamplingProcedure ) ]`, with the comment "sosa:Procedure is a union of the subsets". Section 6.3 is not marked non-normative.
- Review: OWL 2 `DisjointUnion` takes a named class; the triple pattern has no image in the OWL 2 RDF mapping. Intent (a partition of `sosa:Procedure`) is clear from the comment. CONFIRMED-NARROW (a file defect of an alignment module).
- Lean: `served_om_procedure_partition` proves the partition under the translator's reading (the blank class is declared and the disjoint union is read on it). That reading is not what OWL tools compute; the theorem holds for the model, not for the file as tools parse it.
- Minimal input: `sosa17-data.ttl` (one individual typed observation and sampling procedure), `sosa17-cover2.ttl` (a `sosa:Procedure` typed with the complements of all three classes), control file `sosa17-om-named-control.ttl` (the same axiom on the named class `sosa:Procedure`); each merged with `sosa.ttl` by `merge_strip.py` (ontology headers and imports removed).

| Tool | Disjointness (`sosa17-data`) | Covering (`sosa17-cover2`), served file | Covering, named control |
|---|---|---|---|
| OWL API 4.5.29 parse | pairwise `DisjointClasses`; `EquivalentClasses(owlapi/error#Error1, sosa:Procedure)` | no covering axiom | `DisjointUnion(sosa:Procedure ...)` |
| HermiT 1.4.5.456 | inconsistent | consistent | inconsistent |
| Openllet 2.6.5 (OWL API 5.1.20) | inconsistent | consistent | inconsistent |

- Raw outputs: `out/sosa17-cover2.txt`, `out/sosa17-owlapi.txt`, `out/sosa17-cover.txt` (the last two from an earlier run whose merged file kept two ontology headers; they show the parsed axioms and the error class).
- Prior knowledge: GitHub search of w3c/sdw-sosa-ssn for `disjointUnionOf`: nothing; the editors' draft has no O&M alignment file (OMS terms moved into the core).
- Impact: DIVERGENT-CONSTRUCTED: the file's intended "every procedure is one of the three" is lost in OWL API based tools; the disjointness survives. Affects only users who reason with the O&M alignment and rely on the covering.

### XVOC-13: `qualityOfObservation` defined by `ssn:`
- Source observation: `coverage/sosa-ssn.md`, Observation 18. Served System Capabilities file: `ssn-system:qualityOfObservation ... rdfs:isDefinedBy ssn: .`; the other 30 `ssn-system:` terms say `ssn-system:` (the second `ssn:` triple belongs to `ssn:System`, correctly). Confirmed in the saved and the live file. Annotation only: NO-EFFECT. The term was retired in the editors' draft (https://github.com/w3c/sdw-sosa-ssn/pull/215). Lean `core_isDefinedBy` is faithful.

### XVOC-14: `processingDetails` in the O&M table and file
- Source observation: `coverage/sosa-ssn.md`, Observation 19.
- Spec text: 6.3 table "iso19156-sp:SF_Specimen.processingDetails ... sosa:isResultOf"; served file `<http://def.isotc211.org/iso19156/2011/Specimen#PreparationStep.processingDetails> rdfs:subPropertyOf sosa:isResultOf`.
- Review: confirmed. I checked the ISO TC 211 ontology for ISO 19156:2011 Specimen (`Specimen.rdf` from https://github.com/ISO-TC211/GOM, `isotc211_GOM_harmonizedOntology/iso19156/2011/`; the def.isotc211.org IRI returns 404): it has no `SF_Specimen.processingDetails`; it has `PreparationStep.processingDetails` with domain `PreparationStep`, range `SF_Process` and label "thePreparationStep" (and, contradictorily, `PreparationStep ⊑ ∀processingDetails.PreparationStep`), and the specimen-to-step link is `SF_Specimen.thePreparationStep`. So the table names a property the ISO ontology lacks (it follows the UML attribute name), and the file uses one that, with the ISO ontology loaded, links a preparation step to a process. The table's intent (a specimen is the result of its preparation step) fits `sosa:isResultOf`; the file's row does not. CONFIRMED-NARROW.
- Lean: `served_om_vs_printed`, faithful (records the difference only).
- Minimal input: `sosa19-data.ttl`, `sosa19-q.ttl` (a step with `PreparationStep.processingDetails ex:proc`, plus the probe "ex:proc is not a sosa:Sampling"), merged with the served O&M file, `sosa.ttl` and the ISO `Specimen.rdf`.
- Implementations (`out/sosa19-hermit.txt`): HermiT 1.4.5.456 infers `ex:step sosa:isResultOf ex:proc`, `ex:proc sosa:hasResult ex:step`, and types `ex:proc` as `SF_Process`, `PreparationStep` and `sosa:Sampling`; with the probe, HermiT and Openllet 2.6.5 both report inconsistency (the process is entailed to be a sampling act).
- Prior knowledge: GitHub search of w3c/sdw-sosa-ssn for `processingDetails` finds only #104, #132, #139 (OMS alignment work, not this row).
- Impact: DIVERGENT-CONSTRUCTED: under the file the procedure applied in a preparation step becomes a `sosa:Sampling`, which neither the table nor SOSA intends; no real data found.

### XVOC-15: DCAT Note 6.4.15 on `prov:Entity`
- Source observation: `coverage/org-dcat.md`, Observation 9 (extension "the Note in 6.4.15 ... is false").
- The extension copies the reviewer's own finding NVOCB-23 (`vocab2.md`): ALREADY AUDITED. Re-checked independently: `dcat9-note.ttl` adds the two missing statements of 6.4.15 and 6.13 to the served `dcat.ttl` and PROV-O, uses `dcat:qualifiedRelation` and asserts that the subject is not a `prov:Entity`: HermiT 1.4.5.456 and Openllet 2.6.5 both say consistent (`out/dcat9-note.txt`), so the Note's entailment does not hold. The DCAT editors' draft (`TR/index.html` of https://github.com/w3c/dx-dcat, commit 91a1d7a, 2026-12-10) still has the Note, now with "Domain: dcat:Resource", which does not change the result. Lean `note_entity_not_entailed` is faithful.

### XVOC-16: DCAT observation 13 rewritten
- Source observation: `coverage/org-dcat.md`, Observation 13. The rewrite withdraws the Example 61 claim and keeps the five file-only domains, exactly as NVOCB-27 concluded: ALREADY AUDITED. n/a.

### XVOC-17: DCAT Example 52, TriG block without subject
- Source observation: `coverage/org-dcat.md`, Observation 21.
- Spec text: "# The graph is expressed according to TRIG syntax not TTL ... ex:testResult { a dcat:Dataset ; dqv:hasQualityMeasurement ex:measurement_complianceToDWBP ; dqv:hasQualityAnnotation ex:errors . }" (Example 52, https://www.w3.org/TR/vocab-dcat-3/; saved and live identical).
- Review: inside the graph the predicate-object list has no subject; not valid TriG. Example only: CONFIRMED-NARROW. The example also uses the prefixes `iso:` (and Example 60 `gsp:`) that are not in the namespace table; for parsing I added placeholder prefixes (`dcat-examples/PREFIXES.txt`).
- Implementations (`out/dcat-examples-parse.txt`): Jena 6.3.0 "Out of place: [KEYWORD:a]", rdflib 7.6.0 BadSyntax, RDF4J 5.3.2 "Expected ':'". With `ex:testResult` supplied as subject (`ex52-subject-fixed.trig`) all three accept 22 quads.
- Prior knowledge: not reported (w3c/dx-dcat and w3c/dxwg searched for "trig"); unchanged in the editors' draft of 2026-12-10.
- Impact: n/a (uniform rejection).

### XVOC-18: WKT literal as value of `locn:geometry`
- Source observation: `coverage/org-dcat.md`, Observation 22.
- Spec text: "Range: locn:Geometry. Usage note: The range of this property (locn:Geometry) allows for any type of geometry specification. E.g., the geometry could be encoded by a literal, as WKT (geosparql:wktLiteral [GeoSPARQL]), or represented by a class, as geosparql:Geometry" (6.16.1).
- Review: the translator says the examples are inconsistent with the range. Nothing in DCAT or LOCN makes `locn:Geometry` disjoint from literals; under RDFS and the OWL 2 RDF-Based Semantics a literal value simply falls in the class extension. The usage note says the literal is allowed, and LOCN itself (served `http://www.w3.org/ns/locn`) gives WKT and GML literal examples for `locn:geometry` with `rdfs:range locn:Geometry`. The DCAT WG moved the range from `rdfs:Literal` back to `locn:Geometry` on purpose to allow both (https://github.com/w3c/dx-dcat/issues/177, closed 2021-03-08; https://github.com/w3c/dxwg/pull/1303). The "range violation" comes from the translator's checker, which treats a class range as excluding literals. REFUTED. One true residue: in OWL 2 DL a property cannot take both literal and individual values, so OWL API reads `locn:geometry` as an annotation property (punning violation in the DL profile check); that is a known LOCN design trade-off, not a DCAT defect.
- Lean: `ex29_30_geometry` reports the checker's "range" result; it does not express a specification defect.
- Implementations (`out/dcat22-geometry.txt`, LOCN + Example 29): owlrl 7.6.2 RDFS+OWL RL closure, no `owl:Nothing` member, no error; HermiT 1.4.5.456 consistent; Openllet 2.6.5 consistent; OWL API 4.5.29 DL profile: `IllegalPunning` on `locn:geometry`.
- Impact: NO-EFFECT.

### XVOC-19: Turtle errors in DCAT Examples 47, 50, 51
- Source observation: `coverage/org-dcat.md`, Observation 23. Confirmed: Example 47 lacks `;` after `prov:agent <http://validator.example.org/>`; Example 50 has `ex:testBP1, ex:testBP2, ..., ex:testBP35`; Example 51 has `earl:outcome earl:fail .` inside `[ ]`. Jena 6.3.0, rdflib 7.6.0 and RDF4J 5.3.2 all reject the three (`out/dcat-examples-parse.txt`). Not reported (dx-dcat#184 "Example 47 seems to be missing relation links" concerned a different Example 47 of the 2020 draft); unchanged in the editors' draft of 2026-12-10. Examples are informative: CONFIRMED-NARROW. n/a.

### XVOC-20: DCAT Examples 16, 17, 60
- Source observation: `coverage/org-dcat.md`, Observation 24. Confirmed: Examples 16 and 17 contain lines that are only `...` (deliberate elision, but not Turtle), Example 17 links `<https://dcat.example.org/sid>` but describes `<https://dcat.example.org/sid5>` (a real slip), and Example 60 puts a line break inside a `"..."` string (a real slip: Jena "Broken token (newline in string)", RDF4J "Illegal carriage return or new line in literal"). Examples 33, 34 and 35 have the same `...` lines, which the observation does not list. All three parsers reject 16, 17, 33-35, 60. Unchanged in the editors' draft. CONFIRMED-NARROW. n/a.

### XVOC-21: untyped roles and series in DCAT examples
- Source observation: `coverage/org-dcat.md`, Observation 25. The translator states "No defect claimed": REFUTED (no claim). n/a.

### XVOC-22: `dcat:isVersionOf` and `prov:specializationOf`
- Source observation: `coverage/org-dcat.md`, Observation 26.
- Spec text: "prov:generalizationOf and prov:specializationOf are semantically broader than their sub-properties dcat:hasVersion and dcat:isVersionOf, respectively" (11.4). The term definition of `dcat:hasVersion` gives "Sub-property of: prov:generalizationOf"; `dcat:isVersionOf` is its inverse (7, file line 1168). PROV-O Appendix B only reserves the name `prov:generalizationOf`; it is defined in the separate inverses module (`prov:generalizationOf owl:inverseOf prov:specializationOf`). The served DCAT file imports `<http://www.w3.org/ns/prov-o#>`, not the inverses module.
- Review: confirmed. The sentence of 11.4 states a sub-property relation that the DCAT file plus PROV-O does not entail; it needs a module DCAT neither imports nor cites. PROV-O asks modelers to use the reserved inverse names, so DCAT's use of the name is legitimate; the gap is the missing link. CONFIRMED-NARROW.
- Lean: `isVersionOf_sub_specializationOf` proves the relation from the file plus the inverse axiom in `dcatExternalMore`; faithful as a conditional result.
- Minimal input: `dcat26-data.ttl` (`ex:busStops2023 dcat:isVersionOf ex:busStops`, `ex:busStops dcat:hasVersion ex:busStops2024`), merged with the served `dcat.ttl` and PROV-O, with and without the inverses module.
- Implementations (`out/dcat26.txt`): HermiT 1.4.5.456 and owlrl 7.6.2 derive `prov:specializationOf` for both versions only when the inverses module is present; without it neither does.
- Prior knowledge: w3c/dx-dcat search for `generalizationOf` finds only #10 (pav sub-properties); w3c/dxwg #1505, #1633 concern pav.
- Impact: DIVERGENT-CONSTRUCTED: a PROV-aware query over DCAT version data misses the specialisations unless the user adds the PROV-O inverses module by hand.

## Tools and versions

| Tool | Version | Use |
|---|---|---|
| Apache Jena `riot` | 6.3.0 (installed by the earlier SPARQL audit) | Turtle/TriG parsing and datatype validation |
| RDF4J Rio | 5.3.2 (jars of the earlier audit; small drivers `RioCheck.java`, `RioDump.java`) | parsing, with and without `VERIFY_DATATYPE_VALUES` |
| rdflib | 7.6.0 (new venv under the scratch dir) | parsing, literal checks, merging |
| owlrl | 7.6.2 | RDFS + OWL RL closure |
| Skosify | 2.3.0 | SKOS S14 cleanup |
| qSKOS | 2.0.4 (`qSKOS-cmd.jar` of the earlier audit) | SKOS quality check `ipl` |
| OWL API | 4.5.29 (inside ROBOT 1.9.11) and 5.1.20 | parsing, DL profile |
| HermiT | 1.4.5.456 | consistency, types, property values |
| Openllet | 2.6.5 | consistency |
| ROBOT | 1.9.11 | import resolution (`merge`) |
| Java | OpenJDK 21.0.11, `-Xmx1g`/`-Xmx2g` | |

Specification texts: saved copies under `semweb-audit-scratch/full/<name>/src/`, each compared with the live official
document on 2026-12-11 (SKOS REC, PROV-O and PROV-CONSTRAINTS, OWL-Time CRD 2022-11-15, SSN REC, DCAT 3 REC: all
identical in the passages cited). Editors' drafts read from GitHub: w3c/sdw-time (`chapters/*.html`, main branch),
w3c/sdw-sosa-ssn (gh-pages), w3c/dx-dcat (`TR/index.html`, gh-pages, commit 91a1d7a).

## Not done

- Konclude was not run (every reasoning question here was settled by HermiT and Openllet agreeing); the PROV validators
  were not needed, since the two PROV items are an index table and a namespace table.
- XVOC-11: import resolution through offline catalogue files (Protégé `catalog-v001.xml`) was not tested.
- XVOC-10: the examples of the 2023 SSN editors' draft were not parsed one by one, so whether the four additional slips
  survive there is unknown.
- XVOC-8: no implementation of the implicit interval of `time:xsdDateTime` was found to test.
- No search of published datasets for the SKOS case-only duplicate tags (XVOC-2) or for copied SSN/DCAT example
  snippets; the impact classes rest on the constructed inputs and the cited reports only.
