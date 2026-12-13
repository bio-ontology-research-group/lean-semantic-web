# OWL 2 RL in RIF, PROV-DC, RML, POWDER, HTML+RDFa and Microdata to RDF: audit of translation observations

Auditor: Claude Sonnet 5.5, 12 Dec 2026. Group `new-map-rules`, id prefix NMRX. Inputs, commands and raw outputs: `semweb_ext/newdefects/new-map-rules/` (`COMMANDS.md`, `cases/`, `outputs/`). `$DATA` = `<scratch>`. The `grddl` coverage file has no observation on the work list.

## Summary

23 observations (8 `owl-rl-rif`, 6 `rml`, 5 `powder`, 4 `html-rdfa`).

Verdicts: CONFIRMED-NORMATIVE 5 (NMRX-11, 15, 17, 18, 19); CONFIRMED-NARROW 12 (NMRX-2, 3, 4, 5, 6, 7, 8, 13, 16, 20, 21, 23); KNOWN 6 (NMRX-1, 9, 10, 12, 14, 22); REFUTED 0.

Impact: DIVERGENT-CONSTRUCTED 5 (NMRX-12, 15, 17, 18, 19); FOLLOWS-TEXT 2 (NMRX-8, 11); UNIFORM-REPAIR 7 (NMRX-9, 10, 13, 20, 21, 22, 23); NOT-TESTED 9 (NMRX-1 to 7, 14, 16). WRONG-OR-DIVERGENT-REAL: none found.

Status of the documents: OWL 2 RL in RIF and PROV-DC are W3C Working Group Notes (no normative status; the RIF Note's mapping appendices are its whole content, so a defect there still breaks the rule set it gives). POWDER Formal, Grouping and DR are W3C Recommendations (2009). HTML+RDFa 1.1 Second Edition is a Recommendation (2015); RDFa Core is a Recommendation. Microdata to RDF Second Edition is an Interest Group Note (2014). RML-Core, RML-IO, RML-FNML are Draft Community Group Reports maintained on GitHub (Core 16 Mar 2026, FNML 7 Dec 2026); their repositories were checked on 12 Dec 2026.

What matters most:
1. **POWDER IRI-set templates (NMRX-15, 17, 18, 19).** I ran the W3C reference stylesheet `powder2powderS.xsl` (first stage) with Saxon-HE 12.5 on one POWDER document. It emits exactly the template regular expressions of FORMAL Table 3. Saxon's own XPath `fn:matches` (the syntax the text names) rejects every one of them with `FORX0002 ... Escape character ':' not allowed`; Xerces in XML-Schema mode rejects 3 of 4 templates; libxml2 and elementpath accept most. After repair, the templates give results the GROUP text does not: `http://evil.example.net/?r=://example.com/` is in `includehosts example.com`; `http://www.example.com/` is not in `includeports 80`; `excludequerycontains a=1&b=2` excludes an IRI with only `a=1`.
2. **RML-Core join semantics (NMRX-11).** The text says a join condition holds when the child result "is equal to" the parent result. On the specification's own Example 4 (child values 116 and 117, parent value 116) RMLMapper 8.1.0 produces no `ex:hasImage` triple; with one child value it does. The example's output needs "some child value equals some parent value". Not in the issue tracker.
3. **RML-Core blank-node graph names, join-condition count, UnsafeIRI (NMRX-9, 10, 12).** All three are open or discussed issues of the RML-Core repository (#281, #259, #265/#72) and the text on the editor's main branch still has them (a pull request for the first is open).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NMRX-1 | `owl-rl-rif` Obs 4; OWL 2 RL in RIF, sections 4.3.2, 4.3.3 and 7 (property chain and key rules) | Rules use ?next (chain) and ?key, ?v, ?tl (sameKey) that are not quantified, which RIF-BLD forbids | KNOWN (?next: Proposed Erratum 1; the _sameKey variables are new) | RIF errata page, Proposed Erratum 1, editor "looks like a bug", live Note unchanged | NOT-TESTED |
| NMRX-2 | `owl-rl-rif` Obs 7; OWL 2 RL in RIF, sections 4.3.1 and 7 (eq-diff2, eq-diff3, prp-adp, cax-adc) | func:index-of returns a list but pred:numeric-not-equal needs numbers, so the four rules do not fire as written | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-3 | `owl-rl-rif` Obs 8; OWL 2 RL in RIF, section 7 (prp-ap facts) | Eight prp-ap facts, owl:versionInfo missing | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-4 | `owl-rl-rif` Obs 12; OWL 2 RL in RIF, section 8.2 (eq-diff2, eq-diff3 templates) | "!= x" and "!= ?X" instead of "!= ?x" | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-5 | `owl-rl-rif` Obs 16; OWL 2 RL in RIF, section 8.2 (prp-key template) | One variable ?v for all key properties | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-6 | `owl-rl-rif` Obs 17; OWL 2 RL in RIF, section 8.2 (prp-adp, cax-adc templates) | Pattern misses the owl:members triple, so the loop has no list | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-7 | `owl-rl-rif` Obs 24; PROV-DC Note, section 3.2 (When mappings) | Uses prov:wasGeneratedAtTime, which PROV-O does not define | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-8 | `owl-rl-rif` Obs 28; PROV-DC Note, Table 8 | dct:hasVersion subPropertyOf prov:hadRevision makes every version a revision | CONFIRMED-NARROW | none found | FOLLOWS-TEXT |
| NMRX-9 | `rml` Obs 1; RML-Core sections 8, 8.4, 10 and 12.1.1 | Graph maps: IRI only in 8, 8.4, 12.1.1, but blank nodes in section 10 and its example | KNOWN (issue 281 open, pull request 288 open) | kg-construct/rml-core issue 281 | UNIFORM-REPAIR |
| NMRX-10 | `rml` Obs 2; RML-Core sections 9.1 and 9.2 | Referencing object map "MUST have one or more join condition" but none is needed for equal sources | KNOWN (issue 259 open) | kg-construct/rml-core issue 259 | UNIFORM-REPAIR |
| NMRX-11 | `rml` Obs 3; RML-Core section 9.2 | "Satisfied if ... is equal to" on lists; Example 4 needs one common value | CONFIRMED-NORMATIVE | none found | FOLLOWS-TEXT |
| NMRX-12 | `rml` Obs 9; RML-Core section 8.3.1 note, Example 10 and section 12.2 | rml:UnsafeIRI example prints an IRI with a space that section 12.2 turns into a data error | KNOWN (issue 265 closed as duplicate of 72) | kg-construct/rml-core issues 265 and 72 | DIVERGENT-CONSTRUCTED |
| NMRX-13 | `rml` Obs 13; RML-IO section 3.1 | Reference formulation "MUST be specified" and "By default" a default is given | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NMRX-14 | `rml` Obs 22; RML-FNML sections 4.2.1 and 6.4 | One condition value per iteration versus Example 6 filtering value by value | KNOWN (issue 48 open) | kg-construct/rml-fnml issue 48 | NOT-TESTED |
| NMRX-15 | `powder` Obs 1; POWDER Formal Semantics, sections 1.1, 4.2 and 4.3 (Table 3 templates) | Templates use escapes such as backslash-colon that XML Schema regular expressions do not have | CONFIRMED-NORMATIVE | none found (errata page has no entry) | DIVERGENT-CONSTRUCTED |
| NMRX-16 | `powder` Obs 2; POWDER Formal Semantics, section 4.3 | "matches" and "does not match" both hold for a resource with two names | CONFIRMED-NARROW | none found | NOT-TESTED |
| NMRX-17 | `powder` Obs 3; POWDER Formal Semantics, section 4.2 (Table 3 host template) | Unanchored template matches "://example.com/" inside a query string | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NMRX-18 | `powder` Obs 4; POWDER Grouping of Resources, sections 2.1.4.2 and 2.1.5, and Formal Table 3 | Default-port rule in the text, but the template needs an explicit port | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NMRX-19 | `powder` Obs 7; POWDER Formal Semantics 4.2.1 and Grouping of Resources 2.6 | excludequerycontains with two pairs excludes on either pair, the complement reading excludes on both | CONFIRMED-NORMATIVE | none found | DIVERGENT-CONSTRUCTED |
| NMRX-20 | `html-rdfa` Obs 2; RDFa Core section 7.5 step 13 (used by HTML+RDFa Examples 7, 8, 10) | A skipped element drops its own vocab | ALREADY AUDITED (NRDFA-2): same passage, found in the earlier audit with verdict CONFIRMED-NARROW | earlier audit NRDFA-2; no issue found | UNIFORM-REPAIR |
| NMRX-21 | `html-rdfa` Obs 3; HTML+RDFa 1.1, section 5.4.1 step 1 | Infoset step stores the [prefix] (xmlns) instead of the [local name] | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NMRX-22 | `html-rdfa` Obs 14; Microdata to RDF Second Edition, section 6.3 step 7 | Fragment is not part of the path component, so the vocab is cut at the wrong place | KNOWN (rewritten in the Third Edition editor's draft) | w3c/microdata-rdf, editor's draft | UNIFORM-REPAIR |
| NMRX-23 | `html-rdfa` Obs 17; Microdata to RDF Second Edition, section 6.3 step 9.4 | No termination guard for items that refer to each other | CONFIRMED-NARROW | related open issue 23 on the memory scope | UNIFORM-REPAIR |

## Details

### NMRX-1: free variables in the _checkChain and _sameKey rules
- Source observation: `owl-rl-rif` Obs 4.
- Spec text: "?start[?p->?next]" (OWL 2 RL in RIF, section 4.3.2 and Appendix 7, `full/owl-rl-rif/src/rif-owl-rl.txt`); "?u[rdf:first->?key rdf:rest->?tl]" (section 4.3.3, same file). Status: W3C Working Group Note, 5 Feb 2013; not normative, but it is the rule set the Note publishes.
- Review: RIF-BLD requires that "all the free variables in φ occur among the variables ?V[1] ... ?V[n] in the quantification part" (`rif/src/rif-bld.txt`, universal rules, line 339), so the printed rules are not well formed BLD or Core rules. ?next is in the quantifier-free position; for the sameKey rules ?key, ?v and ?tl are missing from `Forall ?u ?x ?y`. Verdict KNOWN: the ?next case is Proposed Erratum 1 on the RIF errata page (the editor answered "Agreed, looks like a bug"); the ?key, ?v, ?tl case is the same defect and not listed. The live Note (fetched 12 Dec 2026, `dl/rifowl.txt`) is unchanged.
- Lean: `appendix7_illFormed` records the defect; faithful.
- Prior knowledge: https://www.w3.org/2005/rules/wiki/RIF_Errata (saved copy `rif/src/errata2.txt`), Proposed Erratum 1. Web search for the sameKey variant found nothing.
- Minimal input: none (a syntactic property of the text).
- Implementations: NOT-TESTED. No RIF consumer can be installed here (none on PyPI, npm, Maven Central that run RIF Core; earlier rounds reached the same conclusion, `audit/semweb/newdefects/rules.md`).
- Field evidence: none found.
- Impact class: NOT-TESTED. Affects whoever feeds the Appendix 7 rule set to a BLD-validating consumer.

### NMRX-2: func:index-of used as a number
- Source observation: `owl-rl-rif` Obs 7.
- Spec text: "External( pred:numeric-not-equal ( ?iz1 ?iz2 ) )" (OWL 2 RL in RIF, sections 4.3.1 and 7, `full/owl-rl-rif/src/rif-owl-rl.txt`). RIF-DTB (saved in `rif/src/rif-dtb.txt`, section 4.11.4.10): "Returns the ascending list of all integers, i>=0, such that External( func:get(?list,i) ) = ?matchValue."
- Review: RIF-DTB gives `func:index-of(List(0 1 2 3 4) 2) = List(2)`, a list; `pred:numeric-not-equal` is "true whenever pred:numeric-equal is false", and the domains of numeric-equal are numeric value spaces; outside the domain "the truth value ... is left unspecified". So the rule bodies compare lists with a numeric predicate. The intended reading (an index number) is clear; for lists without duplicates the Profiles rows agree. Document is a Note: CONFIRMED-NARROW.
- Lean: `numericNotEqual_idx_literal`, `cmp_eq_diff2`; faithful to the two readings.
- Prior knowledge: not in the RIF errata page (grep for index-of). Not searched further.
- Minimal input: none.
- Implementations: NOT-TESTED (no RIF engine).
- Field evidence: none found.
- Impact class: NOT-TESTED.

### NMRX-3: owl:versionInfo missing from the prp-ap facts
- Source observation: `owl-rl-rif` Obs 8.
- Spec text: "T(ap, rdf:type, owl:AnnotationProperty) for each built-in annotation property of OWL 2 RL" (`full/owl-rl-rif/src/owl2-profiles.txt`, table of rules, prp-ap); the RIF Note lists eight facts ending "owl:incompatibleWith[rdf:type->owl:AnnotationProperty]" (`rif-owl-rl.txt`, Appendix 7). OWL 2 Structural Specification, section 5.5 lists nine built-in annotation properties: "The owl:versionInfo annotation property can be used to provide an IRI with a string that describes the IRI's version." (`owl2-syntax-copy.txt`).
- Review: the omission is real and also in the live Note. The effect is small: no rule of the Note uses owl:AnnotationProperty in a body, so only the entailment of the declaration triple `owl:versionInfo a owl:AnnotationProperty` is lost.
- Lean: `prp_ap_missing_versionInfo`, `cmp_prp_ap`; faithful.
- Prior knowledge: none found.
- Minimal input: `cases/NMRX-8.py` (OWL 2 RL closure of the empty graph with owlrl, for comparison only).
- Implementations: no RIF consumer. For comparison only:

| Tool | Version | Result |
|---|---|---|
| owlrl (OWL 2 RL, Python) | 7.6.2 | `http://www.w3.org/2002/07/owl#versionInfo True` (all nine typed; `outputs/NMRX-8.owlrl.txt`) |

- Field evidence: none found.
- Impact class: NOT-TESTED for RIF consumers. A Python OWL 2 RL implementation types all nine, i.e. follows the Profiles table, not the Note's list.

### NMRX-4: "!= x" and "!= ?X" in the eq-diff templates
- Source observation: `owl-rl-rif` Obs 12.
- Spec text: "for(?y in ?l, != ?X) {" (OWL 2 RL in RIF, section 8.2, eq-diff3, `full/owl-rl-rif/src/rif-owl-rl.txt`); the eq-diff2 template has "for(?y in ?l, != x)".
- Review: typographic slips in the template language; the neighbouring prp-adp and cax-adc templates use "!= ?x" and the intent is plain. Identical in the live Note. If ?X is read as a fresh variable nothing is skipped and every member is reported different from itself, which is the Lean model's result. CONFIRMED-NARROW.
- Lean: `cmp_eq_diff3`; faithful to the literal reading.
- Prior knowledge: none found.
- Minimal input: none. Implementations: NOT-TESTED (no engine for the section 8 template language; it has no reference implementation).
- Field evidence: none found.
- Impact class: NOT-TESTED.

### NMRX-5: one ?v for all keys in the prp-key template
- Source observation: `owl-rl-rif` Obs 16.
- Spec text: "?x[?key->?v] ?y[?key->?v]" inside "for(?key in ?u) {" (OWL 2 RL in RIF, section 8.2, prp-key, `rif-owl-rl.txt`).
- Review: the template expands to one conjunction with a single ?v, so two individuals are identified only if all key properties have the same value. The Profiles row uses distinct ?z[1] to ?z[n]; the Appendix 7 recursive rules (_sameKey) are correct on this point because each recursion step has its own binding of ?v. So only the generated-rule algorithm of section 8.2 is wrong. Still a Note: CONFIRMED-NARROW.
- Lean: `cmp_prp_key` (false for the printed template, true with one variable per key); faithful.
- Prior knowledge: none found. Minimal input: none. Implementations: NOT-TESTED (no engine).
- Field evidence: none found. Impact class: NOT-TESTED.

### NMRX-6: prp-adp and cax-adc templates iterate over the axiom node
- Source observation: `owl-rl-rif` Obs 17.
- Spec text: "(?l rdf:type owl:AllDisjointClasses)" followed by "for(?x in ?l)" (OWL 2 RL in RIF, section 8.2, `rif-owl-rl.txt`). The eq-diff2 template has the correct pattern "(?a owl:members ?l)".
- Review: in the OWL 2 RDF mapping the axiom node carries `owl:members` to the list, so ?l (the axiom node) is not a list and the loop emits nothing. Appendix 7 (fixed rule set) uses "?r[owl:members -> ?l]" and is right. Same text in the live Note. CONFIRMED-NARROW.
- Lean: `cmp_prp_adp`, `cmp_cax_adc`; faithful.
- Prior knowledge: none found. Minimal input: none. Implementations: NOT-TESTED.
- Field evidence: none found. A different project issue exists that an OWL 2 RL implementation ignores these axioms (https://github.com/fabio-rovai/open-ontologies/issues/454, title only, not related to the template text).
- Impact class: NOT-TESTED.

### NMRX-7: prov:wasGeneratedAtTime in the PROV-DC When mappings
- Source observation: `owl-rl-rif` Obs 24.
- Spec text: "prov:wasGeneratedAtTime ?date;" (PROV-DC, section 3.2, saved `full/owl-rl-rif/src/prov-dc.txt`, 7 occurrences). Table 4 and the prose use "prov:generatedAtTime".
- Review: PROV-O (https://www.w3.org/ns/prov-o, fetched 12 Dec 2026) has no term `wasGeneratedAtTime`; `generatedAtTime` exists. The live Note still has the 7 occurrences (grep of `dl/provdc.html`). Slip in a non-normative Note: CONFIRMED-NARROW. The 2012 and 2013 working drafts used the same spelling (web search result titles, not read in full).
- Lean: `complex_uses_wasGeneratedAtTime`; faithful.
- Prior knowledge: none found (searched the web; one 2015 comment mentions generatedAtTime in the direct mappings only).
- Minimal input: `cases/NMRX-24.py`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| rdflib on PROV-O Turtle | 7.6.0 | `wasGeneratedAtTime as subject: False` and `generatedAtTime as subject: True` (`outputs/NMRX-24.rdflib.txt`) |

This shows the term is undefined, not what a consumer does with it.
- Field evidence: none found. Impact class: NOT-TESTED (no consumer of these templates exists to run).

### NMRX-8: dct:hasVersion is made a sub-property of prov:hadRevision
- Source observation: `owl-rl-rif` Obs 28.
- Spec text: "dct:hasVersion rdfs:subPropertyOf prov:hadRevision Inverse property of dct:isVersionOf." (PROV-DC, Table 8, `prov-dc.txt`). Table 6 says wasRevisionOf is a sub-property of isVersionOf and "West Side Story" is "a version (adaptation) of "Romeo and Juliet", but not a revision."
- Review: with hadRevision the inverse of wasRevisionOf (PROV-O gives only the annotation `:inverse "hadRevision"`; `prov:hadRevision` is not a declared property in the PROV-O file) and hasVersion the inverse of isVersionOf, the sub-property direction in Table 8 says every version is a revision, the opposite of Table 6. The consistent direction would be hadRevision subPropertyOf hasVersion. Same in the live Note. Informative Note: CONFIRMED-NARROW.
- Lean: `version_becomes_revision`; faithful.
- Prior knowledge: none found.
- Minimal input: `cases/NMRX-28.py` (Tables 6 and 8 plus the two inverse statements).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| owlrl OWL 2 RL closure | 7.6.2 | `derived prov:wasRevisionOf(WestSideStory,RomeoAndJuliet): True` (`outputs/NMRX-28.owlrl.txt`) |

- Field evidence: none found.
- Impact class: FOLLOWS-TEXT (a reasoner draws the odd consequence on the constructed input). Affects users who load the PROV-DC mapping into a reasoner.

### NMRX-9: blank-node graph names
- Source observation: `rml` Obs 1.
- Spec text: "a graph map (rml:GraphMap) is a rule that SHOULD generate an IRI." and "If the term map is a graph map: rml:IRI, rml:URI" (RML-Core sections 8 and 8.4) and "Target graphs a set of zero or more IRIs" (section 12.1.1), all in `full/rml/src/rml-core.txt`; section 10 lists "blank node named named graphs" and has an example with `rml:termType rml:BlankNode` on a graph map. Status: Draft Community Group Report, 16 Mar 2026; sections not marked non-normative are normative.
- Review: confirmed contradiction. KNOWN: kg-construct/rml-core issue 281 (opened 1 Dec 2026, still open) lists exactly these sections; a pull request 288 "A graph map can generate a blank node ..." is open. On the main branch (`spec/section/termmap.md`, `output.md`, fetched 12 Dec 2026) the text is still as in the saved copy.
- Lean: `allowedTermType`, `addTriples`; the choice (accept blank nodes at generation) agrees with the repair proposed in the issue.
- Prior knowledge: https://github.com/kg-construct/rml-core/issues/281, https://github.com/kg-construct/rml-core/issues/146 (closed, agreed that blank-node graph names are allowed), https://github.com/kg-construct/rml-core/pull/288.
- Minimal input: `cases/NMRX-1.rml.ttl` (section 10, third example, on the Example 1 data).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| RMLMapper | 8.1.0-r380 | `<http://data.example.com/image/116> <http://example.com/ns#height> "600" _:genid31116 .` (`outputs/NMRX-1.rmlmapper.txt`) |

- Field evidence: the issue itself. Impact class: UNIFORM-REPAIR (the one engine tested follows section 10 and the example, not section 8.4 or 12.1.1). Affects mapping authors who want graph names from data.

### NMRX-10: "one or more join condition" versus none needed
- Source observation: `rml` Obs 2.
- Spec text: "one or more join condition (rml:joinCondition) properties, whose values MUST be join conditions." (RML-Core section 9.1, `rml-core.txt`) and "triples map are not effectively equal, then the referencing object map MUST have one or more join conditions." (section 9.2). Examples 15 and 17 have none.
- Review: confirmed; the draft is internally inconsistent. KNOWN: issue 259 "referencing object map definition" (opened 22 Jan 2026, open) points out the same MUST versus "no join condition is required"; the editor agreed it "reads somewhat awkward". Main branch `spec/section/joinconditions.md` line 12 is unchanged.
- Lean: zero join conditions allowed; same repair.
- Prior knowledge: https://github.com/kg-construct/rml-core/issues/259.
- Minimal input: `cases/NMRX-2.rml.ttl` (Example 15 with `rml:IRI` instead of `rr:IRI`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| RMLMapper | 8.1.0-r380 | `<http://data.example.com/image/116> <http://example.com/ns#hasThumbnail> <http://www.example.com/image/481989943> .` (`outputs/NMRX-2.rmlmapper.txt`) |

The object differs from the example's printed `.../image/116/thumbnail` because the example's output does not follow its own subject map (not an entry here).
- Field evidence: the issue. Impact class: UNIFORM-REPAIR (accepts a missing join condition, as the examples do). Affects spec readers and validators (a SHACL check from the MUST would reject Example 15).

### NMRX-11: join condition compares lists for equality
- Source observation: `rml` Obs 3.
- Spec text: "A join condition is satisfied if the result of evaluating the child map against the logical source of the current triples map is equal to the result of" (RML-Core section 9.2, `rml-core.txt`; the sentence continues "evaluating the parent map against the logical source of the referenced triples map."). Example 4: child "$.Images[*].ID", parent "$.ID", expected output `<http://data.example.com/album/43> ex:hasImage <http://data.example.com/image/116> .`
- Review: for the album the child expression has two results (116 and 117), for the parent image one (116). Read as equality of the evaluation results (lists), the condition fails and the example output is not produced. The reading "some child value equals some parent value" matches both examples. Examples are non-normative but the sentence is normative and the divergence shows on a concrete input, so the two readings differ observably. The text is unchanged in the live version. Searches in rml-core issues for join with several values found only issues 74 and 76 (not about this). No earlier report found.
- Lean: `joinValuesMatch` (some-value reading). Faithful to the repair; the literal reading is not modelled.
- Prior knowledge: none found (kg-construct/rml-core issue search, "join condition list values" and related queries).
- Minimal input: `cases/NMRX-3.rml.ttl` (Examples 3 and 4 with the Example 1 data); controls `NMRX-3b` (one child value) and `NMRX-3c` (parent file with both IDs).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| RMLMapper | 8.1.0-r380 | two child values: no `ex:hasImage` line (4 lines, `outputs/NMRX-3.rmlmapper.txt`); also none with both IDs in the parent (`NMRX-3c`); one child value: `<http://data.example.com/album/43> <http://example.com/ns#hasImage> <http://data.example.com/image/116> .` (`outputs/NMRX-3b.rmlmapper.txt`) |
| morph-kgc | 2.10.0 | NOT-TESTED: reads the old `rml:source` literal form only; with a literal source and the new vocabulary it produced 0 triples even for the type triples, so the run does not reach the join |

- Field evidence: none found.
- Impact class: FOLLOWS-TEXT (RMLMapper follows the literal equality, and so fails the specification's own Example 4). Affects mappings that join on array-valued references, as in the specification's own example.

### NMRX-12: Example 10 and UnsafeIRI against the IRI-validity rule
- Source observation: `rml` Obs 9.
- Spec text: "term map MUST use rml:UnsafeIRI as term type." (RML-Core section 8.3.1 note); Example 10 prints "<http://data.example.com/author/Zoë Krüger>"; section 12.2: "2. If value is a valid absolute IRI [RFC3987], then return an IRI generated from value." followed by "raise a data error" when no valid IRI results.
- Review: a space is not allowed in an RFC 3987 IRI, so by section 12.2 Example 10 raises a data error, and UnsafeIRI could only ever differ from IRI on values that are already valid. Confirmed. KNOWN: issue 265 ("What's the use of rml:UnsafeURI / rml:UnsafeIRI ?", opened 19 Mar 2026) reports exactly this with test case RMLTC0027b, closed 23 Mar 2026 as a duplicate of the open issue 72, where a maintainer says "an engine should still raise an error on an invalid URI". The Example 10 text is unchanged on the main branch (`spec/section/termmap.md`). Counted KNOWN.
- Lean: `example10_data_error`; faithful.
- Prior knowledge: https://github.com/kg-construct/rml-core/issues/265, https://github.com/kg-construct/rml-core/issues/72.
- Minimal input: `cases/NMRX-9.rml.ttl` (Example 10 mapping on a one-record JSON file), `cases/NMRX-9b.rml.ttl` (same with default term type).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| RMLMapper | 8.1.0-r380 | `<http://data.example.com/author/Zo%C3%AB%20Kr%C3%BCger> <http://example.com/name> "Album 1" .` for UnsafeIRI and for the default (`outputs/NMRX-9.rmlmapper.txt`, `NMRX-9b`): UnsafeIRI is ignored, and the encoding is URI-style, unlike Example 9 |
| morph-kgc | 2.10.0 | `ValueError: Found an invalid subject termtype. Found values {'http://w3id.org/rml/UnsafeIRI'}. Subject maps must be http://w3id.org/rml/IRI, http://w3id.org/rml/BlankNode or http://w3id.org/rml/RDFstarTriple.` (`outputs/NMRX-9.morph-kgc.txt`) |

- Field evidence: issue 265, issue 72, and RMLMapper issue 219 mentioned in issue 72 (percent-encoding of `mailto:` addresses; not opened).
- Impact class: DIVERGENT-CONSTRUCTED (neither engine produces what Example 10 prints; they differ from each other). Affects authors who want unencoded IRIs.

### NMRX-13: reference formulation "MUST be specified" and has a default
- Source observation: `rml` Obs 13.
- Spec text: "The reference formulation MUST be specified in the case that the data source is a relational database, CSV, TSV, XML, or JSON data sources." and "By default rml:SQL2008Query for databases, rml:CSV for CSV and TSV data sources. XPath for XML and JSONPath for JSON and JSONL data sources." (RML-IO section 3.1, `full/rml/src/rml-io.txt`). Draft Community Group Report; still present in the live draft.
- Review: confirmed self-contradiction with a clearly intended reading (the default applies); the examples omit it. Issue search (rml-io, "reference formulation default", "MUST") found issues 29, 37, 45, 87, none on this. CONFIRMED-NARROW.
- Lean: `refFormulationMust`, `defaultRefFormulation`; faithful to both.
- Prior knowledge: none found.
- Minimal input: `cases/NMRX-13.rml.ttl` (CSV without formulation), `cases/NMRX-13b.rml.ttl` (with `rml:CSV`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| RMLMapper | 8.1.0-r380 | `<http://example.com/p/1> <http://example.com/ns#name> "Alice" .` in both (`outputs/NMRX-13.rmlmapper.txt`) |
| morph-kgc | 2.10.0 | `Exception: No source type could be retrieved for some mapping rules.` (`outputs/NMRX-13.morph-kgc.txt`; it does not read the new source form, so the run does not test the passage) |

- Field evidence: none found. Impact class: UNIFORM-REPAIR (one engine tested; default used).

### NMRX-14: one condition value versus value-by-value filtering
- Source observation: `rml` Obs 22.
- Spec text: "If the condition evaluates to false ("false"^^xsd:boolean), evaluates to null, or produces an error, the expression map generates no value for that" (RML-FNML section 4.2.1, `full/rml/src/rml-fnml.txt`); Example 6: "Because only two values (10 and 25) satisfy the condition score != 0, only two triples are emitted for that iteration:". Draft Community Group Report 7 Dec 2026; section 4.2.1 is normative, section 6 is an example.
- Review: the normative semantics gives one condition outcome per iteration; the example filters the three values separately. The reading in the example is clearly intended. KNOWN: kg-construct/rml-fnml issue 48 "clarify condition shortcut wrt multivalues" (opened 15 Jan 2025, open) says the function "is run for each value. Specific description about the behaviour in multivalue cases will be provided". The main branch (`spec/section/fnml.md` line 67) is unchanged. Issue 92 (condition count) is open too.
- Lean: `applyCondition`; models a mixed reading.
- Prior knowledge: https://github.com/kg-construct/rml-fnml/issues/48.
- Minimal input: `cases/NMRX-22.rml.ttl` (Example 6 with the RMLMapper function `idlab-fn:notEqual`), control `NMRX-22c.rml.ttl` (condition always false).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| RMLMapper | 8.1.0-r380 | NOT-TESTED: the always-false control still emits `<http://example.com/item/item1> <http://example.com/ns#validScore> "0" .` (`outputs/NMRX-22c.rmlmapper.txt`), so `rml:condition` is ignored |

- Field evidence: the issue. Impact class: NOT-TESTED.

### NMRX-15: POWDER template regular expressions use escapes that XML Schema regular expressions lack
- Source observation: `powder` Obs 1.
- Spec text: "reg conforms with regular expression syntax, AND" (POWDER Formal Semantics 4.3, `full/powder/src/powder-formal.txt`) with the syntax named in section 1.1 as XML Schema "as modified by XQuery 1.0 and XPath 2.0 Functions and Operators"; Table 3 host template `\:\/\/(([^\/\?\#]*)\@)?([^\:\/\?\#\@]+\.)?var(\:([0-9]+))?\/`. W3C Recommendation, 1 Sep 2009.
- Review: XML Schema (and F&O) single-character escapes are only `\n \r \t \\ \| \. \? \* \+ \( \) \{ \} \- \[ \] \^` (F&O adds `\$`); `\:`, `\/`, `\#`, `\@`, `\&` are not among them. The text's own escaping rule in section 4.1 escapes also `! " % , ; = > _ ~` and the backtick, so even its own output of that rule fails. The errata page (last revised 8 Nov 2010) has no entry. The reference stylesheet `powder2powderS.xsl` (http://www.w3.org/2007/powder/powder2powderS.xsl) generates these regular expressions.
- Lean: `example44_strict_empty`; faithful to the strict reading.
- Prior knowledge: none found. A 2008 public-powderwg thread "String Matching -> Reg Ex is not always easy" (https://lists.w3.org/Archives/Public/public-powderwg/2008Mar/0011.html, title only, not read) concerns the regex design.
- Minimal input: `cases/NMRX-P.powder.xml`, `cases/powder_templates.txt`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Saxon-HE `fn:matches` on the reference stylesheet's output | 12.5 | `ERROR err:FORX0002 Syntax error at char 2 in regular expression: Escape character ':' not allowed` for every regex (`outputs/NMRX-P.saxon-xquery-eval.txt`) |
| Xerces-J RegularExpression, XML Schema mode | 2.12.2 | `hosts-template	ERROR	ParseException: This expression is not supported in the current option setting.` (`outputs/NMRX-P1.xerces.txt`; hosts, ports, query templates fail; the scheme template compiles) |
| libxml2 XSD pattern facet (lxml) | 6.2.1 / 2.14.6 | `querycontains-template SCHEMA-ERROR` and `doc-escape-rule-underscore SCHEMA-ERROR`; hosts and ports templates accepted (`outputs/NMRX-P1.libxml2.txt`) |
| elementpath `fn:matches` | 4.8.0 | all templates accepted (`outputs/NMRX-P1.elementpath.txt`) |

- Field evidence: none found.
- Impact class: DIVERGENT-CONSTRUCTED (the strictest engine rejects the reference output, others accept). Affects a POWDER processor that uses a conformant XPath or XSD regular-expression library.

### NMRX-16: a resource with two names is in a class and its complement
- Source observation: `powder` Obs 2.
- Spec text: "sss does not match the regular expression reg, AND" next to "sss matches the regular expression reg, AND" (POWDER Formal Semantics 4.3, `powder-formal.txt`), each under "there exist literal sss^^xsd:string and URI reference uuu".
- Review: the logic is right as stated: with two names uuu1, uuu2 for one resource x (possible under RDF semantics) the existential holds for both conditions, so x is in `matchesregex` and `notmatchesregex` of the same value, and the "_not" classes of Example 3-8b are not complements. The text says the not-classes are used "to define the complements of iriset classes". That the same resource has two IRIs in a POWDER document is an unusual case, and POWDER describes resources "identified by IRI". I did not find text that excludes it. CONFIRMED-NARROW (a gap in the design, no normative contradiction).
- Lean: `two_names_breaks_exclusivity`; the model exists.
- Prior knowledge: none found.
- Minimal input: none. Implementations: NOT-TESTED. matchesregex and notmatchesregex are defined by the text itself (IEXT conditions); no OWL reasoner or POWDER processor evaluates them, so any run would only check asserted triples, not the passage.
- Field evidence: none found. Impact class: NOT-TESTED.

### NMRX-17: the host template is not anchored
- Source observation: `powder` Obs 3.
- Spec text: `\:\/\/(([^\/\?\#]*)\@)?([^\:\/\?\#\@]+\.)?var(\:([0-9]+))?\/` (POWDER Formal Table 3, hosts; `powder-formal.txt`). Only the schemes and resources templates use `^`.
- Review: the formal text says expressions are matched with XML Schema regular expressions "as modified by" F&O, i.e. `fn:matches` semantics, which search for a substring. So `://example.com/` inside a query string matches. The Grouping text describes `includehosts` as a constraint on the host. Operational and formal layers disagree, and section 1.2 of the Formal document requires results "indistinguishable" between the layers. The W3C reference stylesheet emits the template unchanged.
- Lean: `disagree_unanchored`; faithful.
- Prior knowledge: none found in the POWDER errata page or by web search. An unrelated project fixed the same class of bug in an `includeHosts` option (https://github.com/BrightSec/cypress-har-generator/pull/653, title only).
- Minimal input: `cases/NMRX-P.powder.xml`, `cases/powder_eval.xq`, `cases/powder_eval_repaired.xq`, `cases/powder_eval_elementpath.py`.
- Implementations (candidate `http://evil.example.net/?r=://example.com/` against `includehosts example.com`):

| Tool | Version | Result |
|---|---|---|
| Saxon-HE `fn:matches` on the reference stylesheet output, backslashes before `: / # @ &` dropped (needed, see NMRX-15) | 12.5 | `hosts	http://evil.example.net/?r=://example.com/	true` (`outputs/NMRX-P.saxon-xquery-eval-repaired.txt`) |
| elementpath `fn:matches`, raw regex | 4.8.0 | `hosts	http://evil.example.net/?r=://example.com/	True` (`outputs/NMRX-P.elementpath-eval.txt`) |

- Field evidence: none found. Impact class: DIVERGENT-CONSTRUCTED (formal layer admits an IRI the operational layer does not). Affects a POWDER-S consumer.

### NMRX-18: includeports and the default port
- Source observation: `powder` Obs 4.
- Spec text: "If the port is specified, but it is the default port for the scheme, it is removed." (POWDER Grouping 2.1.4.2, `full/powder/src/powder-grouping.txt`) and "the candidate resource's IRI does not specify the port, the candidate resource IS an element of the set IF all other conditions are met." (2.1.5); the ports template of Formal Table 3 needs an explicit port (`\:var\/`).
- Review: after canonicalisation an explicit `:80` is removed, so the template never sees a default port; the text then wants `http://www.example.com/` in `includeports 80`, which the template does not give. Formal section 1.2 requires indistinguishable results. Confirmed on the reference stylesheet output. The 2007 Grouping draft had the opposite rule (web search snippet); the 2009 text was changed without the template.
- Lean: `disagree_default_port`; faithful.
- Prior knowledge: none found in the errata page.
- Minimal input: as NMRX-17 (set `ports`).
- Implementations (set `includeports 80`):

| Tool | Version | Result |
|---|---|---|
| elementpath `fn:matches` | 4.8.0 | `ports	http://www.example.com/	False` and `ports	http://www.example.com:80/	True` (`outputs/NMRX-P.elementpath-eval.txt`) |
| Saxon-HE `fn:matches`, repaired backslashes | 12.5 | same two results (`outputs/NMRX-P.saxon-xquery-eval-repaired.txt`) |

- Field evidence: none found. Impact class: DIVERGENT-CONSTRUCTED. The `:80` form that matches is not a canonical IRI.

### NMRX-19: excludequerycontains with several pairs
- Source observation: `powder` Obs 7.
- Spec text: "For each resulting sub string, q, create an includeregex or excluderegex as appropriate" (POWDER Formal 4.2.1, `powder-formal.txt`); "Atomic negation is achieved by complementing each IRI constraint that includes certain IRI" (Grouping 2.6, `powder-grouping.txt`); Grouping 2.1.2: "Including two or more name/value pairs in an includequerycontains or excludequerycontains means that all those pairs must be present in the query string for the candidate IRI to be a member of the set."
- Review: one excluderegex per pair, all of which must fail to match, excludes an IRI that has either pair. The complement of "contains both pairs" excludes only IRIs with both. The text of 2.1.2 for the exclude constraint is itself incoherent. The reference stylesheet implements the either-reading.
- Lean: `disagree_exclude_query`; faithful.
- Prior knowledge: none found.
- Minimal input: as NMRX-17 (set `exq`: `excludequerycontains a=1&b=2`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Saxon-HE reference stylesheet 12.5 + elementpath 4.8.0 | see above | `exq	http://x.org/p?a=1	False` (an IRI with only one of the pairs is excluded; the complement reading says member) (`outputs/NMRX-P.elementpath-eval.txt`) |

- Field evidence: none found. Impact class: DIVERGENT-CONSTRUCTED.

### NMRX-20: a skipped element drops its @vocab
- Source observation: `html-rdfa` Obs 2.
- Spec text: "evaluation context is a copy of the current context" (RDFa Core section 7.5 step 13, `full/rdfa/src/rdfa-core.txt`, line 2822 ff.: the copy has "the language and list of IRI mappings values replaced with the local values"); HTML+RDFa Examples 7, 8 and 10 use `<div vocab="http://schema.org/">` (`full/html-rdfa/src/html-rdfa.txt`, lines 417, 445, 494). RDFa Core is a Recommendation (2015 Second Edition and later).
- Review: the earlier audit found the same defect as NRDFA-2 (`audit/semweb/newdefects/rdfa.md`); repeated here with the same three processors. No issue found for it. Intended reading is clear from the examples. CONFIRMED-NARROW.
- Lean: `Params.skipPassesVocab`; faithful.
- Prior knowledge: NRDFA-2 (this repository); no erratum known.
- Minimal input: `cases/NMRX-rdfa2.html`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| pyRdfa3 | 3.6.5 | `... <http://schema.org/name> "Bob" .` (`outputs/NMRX-rdfa2.pyrdfa3.txt`) |
| rdfa-streaming-parser | 3.1.0 | `_:df_0_0 <http://schema.org/name> "Bob" .` |
| rdf-rdfa | 3.3.0 | `_:g4800 <http://schema.org/name> "Bob" .` |

The literal text would leave `name` unexpanded.
- Field evidence: none found beyond the examples. Impact class: UNIFORM-REPAIR (3 of 3).

### NMRX-21: Infoset step stores [prefix] instead of [local name]
- Source observation: `html-rdfa` Obs 3.
- Spec text: "For each attribute in the [namespace attributes] list that has a [prefix] value, create an [IRI" (HTML+RDFa 1.1, section 5.4.1 step 1, `full/html-rdfa/src/html-rdfa.txt`, line 678; continued "mapping] by storing the [prefix] as the value to be mapped"). Recommendation, 17 Mar 2015; same text in the live version.
- Review: for `xmlns:ps="..."` the Infoset attribute has [prefix] `xmlns` and [local name] `ps`. Section 5.3 says the tuple is (namespace name, local name, value) with the local name `foo`, and Example 13 expects a mapping from `ps`. So the step should say [local name]. Section 5.4 is a helper "for the sake of clarity" and the examples fix the result. CONFIRMED-NARROW. No issue found in the document's tracker (repository not locatable via GitHub search by the name `w3c/html-rdfa`; the HTML+RDFa errata page says none, according to the earlier audit XMAP).
- Lean: `infosetStep1Literal`, `chk_xmlns`; faithful.
- Prior knowledge: none found.
- Minimal input: `cases/NMRX-rdfa3.xhtml`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| pyRdfa3 | 3.6.5 | `<http://example.org/a> <https://w3id.org/payswarm#name> "Alice" .` (`outputs/NMRX-rdfa3.pyrdfa3.txt`) |
| rdfa-streaming-parser | 3.1.0 | same line |
| rdf-rdfa | 3.3.0 | same line |

- Field evidence: none found. Impact class: UNIFORM-REPAIR (3 of 3 map `ps`). These parse XML with namespace-aware APIs, not by the printed step, so the test shows the practice, not the algorithm.

### NMRX-22: vocab from the itemtype
- Source observation: `html-rdfa` Obs 14.
- Spec text: `SOLIDUS U+002F ("/") or NUMBER SIGN U+0023 ("#") from the path component of type.` (Microdata to RDF Second Edition, section 6.3 step 7, `full/html-rdfa/src/microdata-rdf.txt`, line 726). Interest Group Note, 16 Dec 2014; section 3.1 (non-normative prose) says the prefix is made "by stripping either the fragment content or last path segment".
- Review: a URL fragment is not part of the path, so the literal result for `http://purl.org/vocab/frbr/core#Work` is `http://purl.org/vocab/frbr/`, against `.../core#` in section 3.1. KNOWN as fixed: the Third Edition editor's draft (https://w3c.github.io/microdata-rdf/, fetched 12 Dec 2026) no longer contains step 7 or "path component"; the algorithm was rewritten around "current vocabulary", and section 3.1 text is kept. The repository's issue 10 removed the vocabulary registry and contextual property URIs.
- Lean: `vocabFromType`, `vocabFromPathLiteral`; faithful.
- Prior knowledge: https://github.com/w3c/microdata-rdf/issues/10 and the editor's draft.
- Minimal input: `cases/NMRX-md14.html`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| microdata-rdf-streaming-parser | 3.1.0 | `df_0_0 http://purl.org/vocab/frbr/core#title T ^^http://www.w3.org/2001/XMLSchema#string` (`outputs/NMRX-md14.microdata-rdf-streaming-parser.txt`) |
| rdf-microdata (Ruby) | 3.3.0 | NOT-TESTED: does not load (missing racc; `outputs/NMRX-md14.rdf-microdata.txt` is the error log) |

- Field evidence: none found. Impact class: UNIFORM-REPAIR (the one parser run follows section 3.1).

### NMRX-23: no termination guard for items that refer to each other
- Source observation: `html-rdfa` Obs 17.
- Spec text: "If value is an item, then generate the triples for value using context. Replace value" (Microdata to RDF Second Edition, section 6.3 step 9.4, `microdata-rdf.txt`, line 734).
- Review: memory fixes only the subject (step 1, "let subject be the subject of that entry"); step 9 then enumerates the properties again, so with two items that reach each other through `itemref` the procedure does not stop. The Third Edition editor's draft makes memory global but still has the same recursion without a stop (lines 618 to 640 and 764). Related open issue: https://github.com/w3c/microdata-rdf/issues/23 (memory scope, 24 Dec 2014). Informative Note: CONFIRMED-NARROW.
- Lean: `chk_md_cycle` (fuel-bounded); the Lean model needs a modelling choice because the literal algorithm diverges.
- Prior knowledge: issue 23 (related, not the same).
- Minimal input: `cases/NMRX-md17.html` (two persons that know each other through itemref).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| microdata-rdf-streaming-parser | 3.1.0 | `END triples=8` (cyclic `schema:knows` edges between the two items; terminates; `outputs/NMRX-md17.microdata-rdf-streaming-parser.txt`) |
| rdf-microdata (Ruby) | 3.3.0 | NOT-TESTED (racc missing) |

- Field evidence: none found. Impact class: UNIFORM-REPAIR (the one parser run terminates, i.e. does not follow the literal algorithm).

## Tools and versions

Java 21.0.11, Python 3.12.12, node 20, Ruby 3.3. RMLMapper 8.1.0-r380; morph-kgc 2.10.0; Saxon-HE 12.5 (XSLT 2 and XQuery, `fn:matches`); Xerces-J 2.12.2; lxml 6.2.1 with libxml2 2.14.6; elementpath 4.8.0; owlrl 7.6.2; rdflib 7.6.0; pyRdfa3 3.6.5; rdfa-streaming-parser 3.1.0; rdf-rdfa 3.3.0; microdata-rdf-streaming-parser 3.1.0. New install: only the Python venv with owlrl and rdflib (20 MB) and one Ruby gem (rdf-microdata, 1.3 MB) under `$DATA/newdefects/new-map-rules/`. Everything else was reused.

## Not done

- GRDDL: no observation on the work list.
- No RIF consumer was run (NMRX-1 to 7 are judged from text); NMRX-3, 7 and 8 have only side checks with OWL and RDF libraries that are not RIF consumers.
- morph-kgc 2.10.0 cannot read the new RML source form, so it served only NMRX-12 (rejects UnsafeIRI) and not the join, graph or CSV cases. SDM-RDFizer, carml and RMLStreamer were not tried (legacy RML only, or not installed).
- RMLMapper 8.1.0 ignores `rml:condition`, so NMRX-14 is untested; no other FNML engine was tried.
- POWDER: no complete POWDER processor was run; I ran the reference stylesheet (first stage only; the second stage `powderBase2powderS.xsl` was not exercised) and regular-expression engines on its output. The operational side ("candidate IRI is in the set") is judged from the Grouping text.
- Ruby rdf-microdata does not load (racc missing, native build failed), so NMRX-22 and 23 have one implementation each.
- The W3C mailing-list archives (public-powderwg, public-rif-comments, public-prov-comments) were searched by web search only; the HTML+RDFa and RDFa Core issue trackers could not be located on GitHub, so "none found" for NMRX-20 and 21 means the saved errata and earlier audit only.
