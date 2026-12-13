# PROV-N and PROV-SEM, PROV-DC, VoID, DQV, vCard, DCMI Terms, OntoLex, ODRL Formal Semantics: audit of translation observations

Group `new-vocab`, id prefix NVX. No observations were assigned for `dcat-ap` and `schema-org`.
All "live" copies were fetched on 2026-12-12; they are in `semweb_ext/newdefects/new-vocab/cases/` with the date in the file name.

## Summary

20 observations. Verdicts: CONFIRMED-NORMATIVE 1, CONFIRMED-NARROW 14, KNOWN 4, REFUTED 1.
Impact: WRONG-OR-DIVERGENT-REAL 1, DIVERGENT-CONSTRUCTED 5, FOLLOWS-TEXT 1, NO-EFFECT 4, NOT-TESTED 9 (the five PROV-SEM entries, the three ODRL entries, and one pure typo).

The results that matter most:

- NVX-13 (OntoLex concept set): the formal definition "skos:inScheme min 1 LexicalConcept" is wrong (it should use the inverse of inScheme). It is already reported (ontolex issue 14, 2017). HermiT on the published W3C `ontolex.rdf` plus the SKOS core ontology finds `ConceptSet` unsatisfiable; the GitHub repository's `ontolex.owl` fixed this in 2023 but the W3C namespace file and the specification text (also the draft 1.1) still have the old form.
- NVX-14 (OntoLex translatableAs): the stated property-chain axiom is ill-typed and cannot be written in OWL as the document states it. The published `vartrans.rdf` instead declares the chain as implying `translatableAs`, in the order isSenseOf, translation, sense. With the document's own 6.2.2 data nothing is derived (HermiT and JFact agree). With data that fits the chain order, HermiT and JFact derive `translatableAs` and make every node both a LexicalEntry and a LexicalSense. Not known to the issue tracker, still present in draft 1.1.
- NVX-7 (PROV-DC): all six printed CONSTRUCT queries are not valid SPARQL (rdflib and Jena ARQ both reject them) and, once the punctuation is repaired, they emit `prov:wasGeneratedAtTime`, a term that PROV does not define, so the complex mapping never produces `prov:generatedAtTime`.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NVX-1 | `prov-n` Obs 5; PROV-N (Recommendation) section 3.2.4 Primary Source | MUST sentence says prov:Primary-Source, example and reserved list say prov:PrimarySource | CONFIRMED-NARROW | Not in the errata page; no issue found | DIVERGENT-CONSTRUCTED |
| NVX-2 | `prov-n` Obs 15; PROV-SEM (Working Group Note) Semantics 32, influence | "at least one of the following hold" instead of "all of" | CONFIRMED-NARROW | Errata page: none reported | NOT-TESTED |
| NVX-3 | `prov-n` Obs 16; PROV-SEM Semantics 27, attribution | attribution id said to denote an association | CONFIRMED-NARROW | Errata page: none reported | NOT-TESTED |
| NVX-4 | `prov-n` Obs 17; PROV-SEM Component 8, influences | Influences union omits Attributions | CONFIRMED-NARROW | Errata page: none reported | NOT-TESTED |
| NVX-5 | `prov-n` Obs 19; PROV-SEM Constraint 50, typing of derivations | typeOf(e1,activity) for a derivation source; PROV-CONSTRAINTS says entity | CONFIRMED-NARROW | Errata page: none reported | NOT-TESTED |
| NVX-6 | `prov-n` Obs 22; PROV-SEM Semantics 26, end | end event time forced equal to endTime, start has no such clause | CONFIRMED-NARROW | Errata page: none reported | NOT-TESTED |
| NVX-7 | `prov-dc` Obs 8; PROV-DC (Working Group Note) section 3.3.2, complex mappings | queries use prov:wasGeneratedAtTime, which PROV does not define | ALREADY AUDITED (NMRX-7): same passage of the same document, reached independently with verdict CONFIRMED-NARROW | Errata page: none reported; still present live | FOLLOWS-TEXT |
| NVX-8 | `void-dqv` Obs 7; VoID (Interest Group Note) section 5.2 | linkset void:subset DBpedia reverses the direction of the property | CONFIRMED-NARROW | No erratum found | NO-EFFECT |
| NVX-9 | `void-dqv` Obs 19; DQV (Working Group Note) section 4.2.1 | range xsd:anySimpleType for properties whose values are datatype IRIs | CONFIRMED-NARROW | A different range complaint exists (too narrow); this one not found | DIVERGENT-CONSTRUCTED |
| NVX-10 | `void-dqv` Obs 31; vCard ontology (Interest Group Note) section 2.7 MEMBER | prose limits members to Individual or Organization, file allows any Kind | CONFIRMED-NARROW | None found | NO-EFFECT |
| NVX-11 | `dc-terms` Obs 2; DCMI Metadata Terms, term format | range-includes value dcterms:Extent is not defined | CONFIRMED-NARROW | Related issues 32 and 58 in dcmi/usage; not this one | NO-EFFECT |
| NVX-12 | `dc-terms` Obs 3; DCMI Metadata Terms, term coverage | range-includes value dcterms:Period is a datatype, not a class | REFUTED | n/a | NO-EFFECT |
| NVX-13 | `ontolex` Obs 1; OntoLex community report section 3.6 Concept Set | skos:inScheme min 1 LexicalConcept has the wrong direction | KNOWN | ontolex/ontolex issue 14, fixed in repository OWL file 2023, not in text | WRONG-OR-DIVERGENT-REAL |
| NVX-14 | `ontolex` Obs 2; OntoLex community report section 6.2.3 translatableAs | sub-property of an ill-typed chain, not OWL-expressible | CONFIRMED-NORMATIVE | Not found in the issue tracker; present in draft 1.1 | DIVERGENT-CONSTRUCTED |
| NVX-15 | `ontolex` Obs 3; OntoLex community report section 7.1 Linguistic Catalog | SubPropertyOf a class (voaf:Vocabulary) instead of a range | KNOWN | Fixed in draft 1.1 branch (commit 8bfe6758) | DIVERGENT-CONSTRUCTED |
| NVX-16 | `ontolex` Obs 4; OntoLex community report section 4.4 propertyRange | range description says "first position" (copied from domain) | KNOWN | ontolex/ontolex issue 22, fixed in draft 1.1 (pull request 89) | NOT-TESTED |
| NVX-17 | `ontolex` Obs 5; OntoLex community report section 2.3 namespaces | skos prefix declared as http://www.w3.org/2004/02/skos# | KNOWN | Fixed in draft 1.1 branch (commit 8bfe6758) | DIVERGENT-CONSTRUCTED |
| NVX-18 | `odrl-semantics` Obs 1; ODRL Formal Semantics (Community Group draft report) section Behaviour | "three values" followed by two | CONFIRMED-NARROW | No issue found; still present at commit a8080595 | NOT-TESTED |
| NVX-19 | `odrl-semantics` Obs 3; ODRL Formal Semantics section Evaluation Report, ProhibitionReport | conditionReport "of the Permission" in ProhibitionReport | CONFIRMED-NARROW | No issue found | NOT-TESTED |
| NVX-20 | `odrl-semantics` Obs 10; ODRL Formal Semantics, Introduction and sections on prohibitions and obligations | violation defined only in text marked "TO BE DELETED" | CONFIRMED-NARROW | No issue found; related issue 70 open | NOT-TESTED |

## Details

### NVX-1: PROV-N primary source value is spelled two ways
- Source observation: `prov-n` Obs 5.
- Spec text: "derivationExpression with attribute prov:type='prov:Primary-Source'." (PROV-N section 3.2.4, `prov-n.txt`, https://www.w3.org/TR/prov-n/). The example in the same section has "[ prov:type='prov:PrimarySource' ])" and the reserved value list of section 3.7.3.1 has prov:PrimarySource.
- Status: W3C Recommendation (30 April 2013), the sentence is normative ("MUST").
- Review: the MUST sentence names a value that exists nowhere else in PROV (PROV-DM, PROV-O `prov:PrimarySource`, the PROV-N example and reserved-value list). A careful reader would take the example and the list, so the intended reading is clear. Two conformant readings do give different results (see below), which is why this is a normative sentence with an observable effect, but the intended reading is unambiguous, so I chose the weaker verdict. CONFIRMED-NARROW.
- Lean: the observation has no theorem (the spelling is a parameter `Stmt.isPrimarySource`); nothing to check.
- Prior knowledge: PROV errata page (saved as `prov-errata.txt`, last edit 2023): only erratum n-1 (xsd namespace) for PROV-N. The live Recommendation still has the hyphen (fetched 2026-12-12). The Provenance WG's tracker was the W3C mailing list; the GitHub repository w3c/prov reports 0 open issues and the issue searches returned nothing. A web search found no report.
- Minimal input: `cases/nvx1_primary_hyphen.provn` and `cases/nvx1_primary_nohyphen.provn`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| python prov (PROV-N parser and RDF writer) | 3.3.1 (rdflib 7.6.0) | hyphen input becomes a plain derivation with the unknown type; PrimarySource input becomes a qualified primary source |

  Decisive lines of `outputs/NVX-1.prov-py.txt`: for the hyphenated spelling `prov:Primary-Source ;` (an unknown type on a prov:Derivation), for the other spelling `prov:qualifiedPrimarySource ex:sourceId1 .`. ProvToolbox 2.5.0 (Java) was downloaded but its 2.x line has no RDF module, so it could not test this; it was deleted.
- Field evidence: none found.
- Impact class: DIVERGENT-CONSTRUCTED (one tool tested): the tool follows the reserved-value spelling, not the MUST sentence. Affects authors who copy the sentence rather than the example.

### NVX-2: PROV-SEM influence semantics says "at least one of"
- Source observation: `prov-n` Obs 15.
- Spec text: "and only if at least one of the following hold:" (PROV-SEM, Semantics 32, saved as `prov-sem.txt` in the prov-n source directory; https://www.w3.org/TR/prov-sem/).
- Status: W3C Working Group Note (30 April 2013), non-normative; all other semantic clauses say "holds if and only if:".
- Review: read literally, the well-formedness conditions (which also begin with [WF]) are alternatives, so a well-formed identifier alone would satisfy any influence formula. Every other clause is a conjunction; the same clause also writes match(W,deriv,attrs) instead of the influence. Plainly an editing slip. CONFIRMED-NARROW (a Note, intended reading clear).
- Lean: no theorem cited (choice made: all conditions); not checked further.
- Prior knowledge: errata page says "None reported" for PROV-SEM; live text unchanged (fetched 2026-12-12). No GitHub issue found (w3c/prov reports 0 open issues).
- Minimal input: none. Implementations: NOT-TESTED, no installable implementation of the PROV-SEM model theory exists that I know of or could find (prov, ProvToolbox and prov-validator implement PROV-CONSTRAINTS only).
- Field evidence: none. Impact class: NOT-TESTED.

### NVX-3: PROV-SEM attribution semantics says the identifier denotes an association
- Source observation: `prov-n` Obs 16.
- Spec text: "[WF] id denotes an association assoc=ρ(id)∈Associations." (PROV-SEM Semantics 27, `prov-sem.txt`). The same slip pattern appears in Semantics 21: "[WF] The identifier a denotes an activity act=ρ(id)∈Activities."
- Status: Working Group Note, non-normative.
- Review: Component 8 and the instance-to-structure construction have a separate set Attributions, and attributedTo is a function on Attributions; the clause then writes attributedTo(assoc), which would be undefined for an association. PROV-CONSTRAINTS Constraint 53 (REC) makes wasAttributedTo and wasAssociatedWith identifiers pairwise disjoint (I checked the live text: both are in the set of relation names), which the literal reading would violate. Copy-paste slip from Semantics 26; intended reading clear. CONFIRMED-NARROW.
- Lean: no theorem; not checked. Prior knowledge: errata "None reported"; unchanged live. No issues.
- Minimal input: none. Implementations: NOT-TESTED (see NVX-2). Field evidence: none. Impact class: NOT-TESTED.

### NVX-4: PROV-SEM Component 8 leaves Attributions out of Influences
- Source observation: `prov-n` Obs 17.
- Spec text: "A set Influences=Events∪Associations∪Communications∪Delegations∪Derivations⊆Objects" (PROV-SEM Component 8, `prov-sem.txt`). The prose just above lists "Attributions between entities and agents" among the disjoint subsets, and the axiom "If attributedTo(id)=(e,ag) then influenced(id)=(e,ag)." requires attributions to be influences.
- Status: Working Group Note.
- Review: the later construction of a structure from an instance does include Attributions ("Influences=Events∪Associations∪Attributions∪Communications∪Delegations∪..."), so the Component 8 formula is the odd one out. The pairwise-disjointness sentence beneath also omits Attributions. CONFIRMED-NARROW.
- Lean: no theorem cited. Prior knowledge: errata none; unchanged live; no issues.
- Minimal input: none. Implementations: NOT-TESTED (see NVX-2). Field evidence: none. Impact class: NOT-TESTED.

### NVX-5: PROV-SEM Constraint 50 types the source of a derivation as an activity
- Source observation: `prov-n` Obs 19.
- Spec text: "wasDerivedFrom(id,e2,e1,a,g2,u1,attrs)⇒typeOf(e2,entity)∧typeOf(e1,activity)∧typeOf(a,activity)" (PROV-SEM Constraint 50, `prov-sem.txt`; the clause without activity ends the same way).
- Status: Working Group Note restating a constraint of PROV-CONSTRAINTS (Recommendation).
- Review: I fetched the live PROV-CONSTRAINTS (`cases`-independent, saved under the scratch `live` directory): its Constraint 50 reads "'entity' ∈ typeOf(e2) AND 'entity' ∈ typeOf(e1) AND 'activity' ∈ typeOf(a)." So the Recommendation is right and the Note's restatement has a transcription error; together with the disjointness of entities and activities the printed clause makes every derivation invalid. CONFIRMED-NARROW.
- Lean: `constraint50_derivation_as_printed_fails` (ProvN/SemRules.lean): the statement says that under a structure satisfying the PROV axioms a satisfied derivation formula cannot satisfy typeOf(e1,activity); it expresses the claim given the model of Component 3 (entities and activities disjoint). Faithful; I read the statement, not the proof.
- Prior knowledge: errata none; unchanged live. No issue found.
- Minimal input: none. Implementations: NOT-TESTED. PROV-CONSTRAINTS validators use the Recommendation's text, not the Note's. Field evidence: none. Impact class: NOT-TESTED.

### NVX-6: PROV-SEM end-event semantics forces end times to be equal
- Source observation: `prov-n` Obs 22.
- Spec text: "The event happened at the end of act2, that is, ρ(t)=endTime(act2)=time(evt)." (Semantics 26) against "The event happened at time t, that is, ρ(t)==time(evt)." (Semantics 25, start). Section 6.2 says PROV-CONSTRAINTS does not require the times of several start or end events of an activity to match when no activity statement exists.
- Status: Working Group Note.
- Review: endTime is a function on activities (value arbitrary, "some zero value", when there is no activity statement), so two wasEndedBy formulas for one activity with different times t1 and t2 have no model, although the instance is valid under PROV-CONSTRAINTS and Theorem 41 claims every valid instance has a model. The start clause has no such equation. The asymmetry is real and contradicts the Note's own discussion. CONFIRMED-NARROW (a Note; the fix is to drop the equation as in Semantics 25).
- Lean: `two_ends_same_time` proves the equality of times from two end formulas; it expresses the literal consequence faithfully (statement read, proof not checked).
- Prior knowledge: errata none; unchanged live. No issue found.
- Minimal input: none. Implementations: NOT-TESTED (see NVX-2). Field evidence: none. Impact class: NOT-TESTED.

### NVX-7: PROV-DC complex mappings use an undefined property
- Source observation: `prov-dc` Obs 8.
- Spec text: "prov:wasGeneratedAtTime ?date;" (PROV-DC sections 3.3.2.2 to 3.3.2.7, `prov-dc.txt`; https://www.w3.org/TR/prov-dc/). Table 4 and the files `prov-dc-ttl.ttl` use `prov:generatedAtTime`.
- Status: W3C Working Group Note; the CONSTRUCT queries are the definition of the "complex mappings" of the Note, but the Note itself is non-normative.
- Review: `prov:wasGeneratedAtTime` is in no PROV file (grep of `prov.ttl`, `prov-o.ttl`, `prov-aq.ttl` finds only `generatedAtTime`). Section 3.1 (Direct mappings) says that applying them to Example 1 infers a resource that was "prov:generatedAtTime at two different times", which only the direct mapping does. Typo with clear intended reading. CONFIRMED-NARROW. Further findings while testing: none of the six printed queries parses (a ";" or "." in the wrong place after "_:activity a prov:Activity, prov:Create;" and "_:usedEntity a prov:Entity." followed by a predicate), and the saved `prov-dc-ttl.ttl` has `dct:dateCopyRighted` (capital R) where the DCMI term is `dateCopyrighted`.
- Lean: `date_mappings_use_undefined_term` and `example1_dates_disagree` (ProvDc/Checks.lean): they are `decide` checks on the transcribed queries; they express the defect correctly as long as the transcription is faithful (statement read only).
- Prior knowledge: errata page "None reported" for PROV-DC; the live Note still has it (7 occurrences, fetched 2026-12-12). Mailing list threads of 2012 discuss the mapping, none this typo (found via web search: https://lists.w3.org/Archives/Public/public-prov-wg/2012Jun/0254.html is the feedback thread).
- Minimal input: `cases/ex1.ttl` (Example 1), `cases/q_*.rq` (queries verbatim from the Note with two prefix lines), `cases/q_created_punct_fixed.rq`, `cases/q_created_control_generatedAtTime.rq`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| rdflib | 7.6.0 | as printed: all six queries rejected; repaired: emits wasGeneratedAtTime, no generatedAtTime |
| Apache Jena ARQ | 3.13.1 | as printed: all six queries rejected; repaired: same output |

  Decisive lines: `outputs/NVX-7.rdflib-as-printed.txt`: "ERROR ParseException Expected ConstructQuery, found '_'  (at char 189), (line:9, col:4)"; `outputs/NVX-7.rdflib.txt`: "prov:generatedAtTime triples: 0" (printed property) and "prov:generatedAtTime triples: 1" (control query with the correct property); `outputs/NVX-7.arq.txt` contains `<http://www.w3.org/ns/prov#wasGeneratedAtTime> "2012-02-28" .`.
- Field evidence: none found.
- Impact class: FOLLOWS-TEXT (after repairing punctuation both engines emit exactly the undefined term). Affects anyone implementing the complex DC to PROV mapping from the Note.

### NVX-8: VoID section 5.2 example reverses void:subset
- Source observation: `void-dqv` Obs 7.
- Spec text: "void:subset :DBpedia;" in the block of `:DBpedia_Geonames a void:Linkset` and "The example expresses that the DBpedia dataset contains a linkset of 252,000 links to Geonames." (VoID section 5.2, `void.txt`; https://www.w3.org/TR/void/).
- Status: W3C Interest Group Note (3 March 2011), informative.
- Review: the vocabulary labels void:subset "has subset" (`void-lov-2011-03-06.n3`) and section 4.4 writes `:DBpedia void:subset :DBpedia_shortabstracts`, container first. Section 5.2 writes the linkset as the subject, so the triple says the linkset contains DBpedia. Note that the prose of section 4.1 ("if the linkset :DBpedia_Geonames is a subset of DBpedia") and of section 5.1 ("making the linkset a void:subset of the respective target datasets") uses the same reversed direction, so the Note is internally consistent only in the reversed reading; the property definition and 4.4 contradict it. Intended reading is clear from the sentence under the example. CONFIRMED-NARROW.
- Lean: `ex5_2_contradicts_reading`: the statement derives a contradiction between the example and a containment semantics for void:subset; it depends on the modelling choice `SubsetSem` (extension of the part included in the container). Faithful given that choice.
- Prior knowledge: no erratum found (W3C Note page, web search); the live Note still has the example (fetched 2026-12-12).
- Minimal input: `cases/nvx_void_52.ttl`, `cases/run_void.py`.
- Implementations: rdflib 7.6.0 only; this is not a conformance question for any tool. `outputs/NVX-8.rdflib.txt`: "linksets that contain a dataset (what 5.2 literally says): [('DBpedia_Geonames', 'DBpedia')]" and "datasets that have a linkset as subset (4.4 meaning): []". It only shows that a consumer query for the 4.4 meaning finds nothing in data written like 5.2.
- Field evidence: none found (no real VoID file with a linkset written in the 5.2 direction was looked up; limited search only).
- Impact class: NO-EFFECT (no tool distinguishes the readings).

### NVX-9: DQV expectedDataType has range xsd:anySimpleType but takes datatype IRIs
- Source observation: `void-dqv` Obs 19.
- Spec text: "rdfs:range xsd:anySimpleType ;" (`dqv.ttl`, property dqv:expectedDataType; the Note, section 4.2.1, has "Range: xsd:anySimpleType"; https://www.w3.org/TR/vocab-dqv/).
- Status: W3C Working Group Note (15 December 2016) with its published ontology file, same range in both. Informative.
- Review: the values in all examples are datatype IRIs (`xsd:boolean`, `xsd:double`), i.e. resources, while xsd:anySimpleType is the class of literal values. (Several examples also contain the typo `xsd:interger`.) Under OWL 2 a datatype range makes the property a data property, which cannot take IRI values. The intended range is rdfs:Datatype or similar. CONFIRMED-NARROW since the Note is informative and the property is typed only rdf:Property.
- Lean: `hard_findings_are_expectedDataType` was not found under that name; the check is in `VoidDqv/DqvExamples.lean` (findings of the form `resourceForDatatype`) and flags the values of this property. Plausible, not checked further.
- Prior knowledge: a different complaint about this range (that a simple type is too narrow) was raised in 2016 (https://lists.w3.org/Archives/Public/public-dwbp-comments/2016Mar/0004.html, via web search, not opened in full). The live ontology still has anySimpleType (fetched 2026-12-12). No GitHub issue (w3c/dwbp search returned 0).
- Minimal input: `cases/dqv-spec-file.ttl` (the published ontology), `cases/nvx_dqv_metrics.ttl`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| OWL API with HermiT | 4.5.29 with 1.4.5.456 (inside ROBOT 1.9.11) | loads the range as DataPropertyRange; the IRI values become annotation assertions; consistent |
| owlrl (RDFS and OWL-RL closure) | 7.6.2 on rdflib 7.6.0 | infers `xsd:boolean a xsd:anySimpleType` without complaint |
| OpenLlet | 2.6.5 | crashed (NoSuchMethodError, API mismatch); not counted |

  Decisive lines: `outputs/NVX-9.owlapi-hermit-openllet.txt`: "AX AnnotationAssertion(<http://www.w3.org/ns/dqv#expectedDataType> <http://example.org/downloadURLAvailabilityMetric> <http://www.w3.org/2001/XMLSchema#boolean>)" and "AX DataPropertyRange(<http://www.w3.org/ns/dqv#expectedDataType> xsd:anySimpleType)"; `outputs/NVX-9.owlrl.txt`: "RDFS_Semantics xsd:boolean rdf:type xsd:anySimpleType inferred: True".
- Field evidence: none found.
- Impact class: DIVERGENT-CONSTRUCTED: OWL API silently demotes the values to annotations, RDFS and OWL-RL closure treat the IRI as a member of the datatype. Affects users who reason over DQV metric definitions.

### NVX-10: vCard MEMBER prose is stricter than the ontology file
- Source observation: `void-dqv` Obs 31.
- Spec text: "Must point to other Individual or Organization objects." (vCard ontology Note, table of section 2.7, `vcard.txt`; https://www.w3.org/TR/vcard-rdf/); the file `vcard.ttl` has "rdfs:range <#Kind>." for hasMember.
- Status: W3C Interest Group Note (22 May 2014), informative; the ontology file is the machine-readable definition.
- Review: a range of Kind (also Group and Location) is weaker than the prose. A range cannot express "Individual or Organization" without a union, and RFC 6350 (section 6.1.4, text fetched from the RFC editor) says group members "can be other vCards or other types of entities", so the prose is stricter than its own source. Real but harmless mismatch. CONFIRMED-NARROW.
- Lean: `member_prose_stronger_than_file`: a Group with a Location member passes the file check and fails the prose check; faithful.
- Prior knowledge: none found.
- Minimal input: `cases/vcard-spec-file.ttl`, `cases/nvx_vcard_members.ttl` (a group with a nested group and a Location member).
- Implementations: OWL API 4.5.29 with HermiT 1.4.5.456, JFact 4.0.4 and ELK 0.6.0. `outputs/NVX-10.owlapi-reasoners.txt`: "hermit: consistent=true", "jfact: consistent=true", "elk: consistent=true".
- Field evidence: none found. Impact class: NO-EFFECT (all accept the nested group and the Location member; nothing enforces the prose).

### NVX-11: DCMI format lists dcterms:Extent, which is not defined
- Source observation: `dc-terms` Obs 2.
- Spec text: "dcam:rangeIncludes dcterms:Extent, dcterms:MediaType ;" (`dublin_core_terms.ttl`, term format; the HTML page lists "Range Includes http://purl.org/dc/terms/MediaType http://purl.org/dc/terms/Extent"; https://www.dublincore.org/specifications/dublin-core/dcmi-terms/).
- Status: DCMI Metadata Terms (DCMI Recommendation-level vocabulary, release of 2020 and later); dcam:rangeIncludes is defined (`dublin_core_abstract_model.ttl`) as "A suggested class for values of this property.", not a formal range.
- Review: the DCMI namespace defines `extent` (property), `SizeOrDuration` and `MediaTypeOrExtent` (classes), but no class `Extent`. rdflib finds exactly one dangling target among all rangeIncludes, domainIncludes, range and domain objects. Verified in the current published file too. CONFIRMED-NARROW.
- Lean: `dangling_refs` shows it is the only unresolved reference (not read further).
- Prior knowledge: related but different issues in https://github.com/dcmi/usage/issues/32 (broken ranges), /58 (union classes with "Or" in the name) and /79 (Extent and format); none reports this reference (GitHub search of the dcmi organisation for "dcterms:Extent" returned 0). Not fixed in the file fetched 2026-12-12.
- Minimal input: `cases/dct-terms-saved.ttl`, `cases/dct-terms-live-20261212.ttl`, `cases/run_dct_dangling.py`.
- Implementations: rdflib 7.6.0. `outputs/NVX-11.rdflib.txt`: " undefined target: <http://purl.org/dc/dcam/rangeIncludes> <http://purl.org/dc/terms/format> -> http://purl.org/dc/terms/Extent" (both files).
- Field evidence: none; no consumer of rangeIncludes (a hint property without formal semantics) was tested.
- Impact class: NO-EFFECT (no inference depends on it).

### NVX-12: DCMI coverage lists dcterms:Period, a datatype
- Source observation: `dc-terms` Obs 3.
- Spec text: "dcam:rangeIncludes dcterms:Jurisdiction, dcterms:Location, dcterms:Period ;" (`dublin_core_terms.ttl`, term coverage).
- Review: dcam:rangeIncludes means "A suggested class for values of this property"; in RDFS rdfs:Datatype is a subclass of rdfs:Class, so a datatype is an allowed value. dcterms:Period is the DCMI Period encoding scheme, meant for literal values such as the temporal coverage of a record; the comment of coverage says "Temporal topic may be a named period, date, or date range". The class PeriodOfTime is the range of the sub-property temporal. Deliberate design, not a defect. REFUTED.
- Lean: `rangeIncludes_datatypes` records the observation only.
- Prior knowledge: n/a. Implementations: rdflib 7.6.0 confirms the typing. `outputs/NVX-12.rdflib.txt`: " Period is typed: ['<http://www.w3.org/2000/01/rdf-schema#Datatype>'] used by <http://purl.org/dc/terms/coverage>". Field evidence: none. Impact class: NO-EFFECT.

### NVX-13: OntoLex ConceptSet definition uses skos:inScheme in the wrong direction
- Source observation: `ontolex` Obs 1.
- Spec text: "EquivalentClass: skos:inScheme min 1 LexicalConcept" (section 3.6, `ontolex.txt`; https://www.w3.org/2016/05/ontolex/). The saved OWL file has the same restriction.
- Status: Final Community Group Report (10 May 2016), not a W3C standard; the report does not mark parts normative; its definition blocks are the formal definition of the model and the OWL file is generated from it.
- Review: inScheme goes from a concept to its scheme, so the restriction describes things that are in a lexical-concept scheme; skos:inScheme has range ConceptScheme and Concept is disjoint with ConceptScheme in SKOS, so every ConceptSet is unsatisfiable once SKOS is merged. Strongly confirmed (below).
- Lean: `conceptSet_as_written`, `exConceptSet_violations`, `exConceptSet_inverse_reading`: statement read; they express the literal consequence faithfully.
- Prior knowledge: KNOWN. https://github.com/ontolex/ontolex/issues/14 ("skos:inScheme has a Range, which causes Reasoner error", opened 2017-03-22, closed); pull request https://github.com/ontolex/ontolex/pull/34 (merged 2023-06-22) changes the repository's `Ontologies/ontolex.owl` to use the inverse of inScheme. Not fixed in the published W3C `ontolex.rdf` (fetched 2026-12-12) and not in the specification text: the draft 1.1 branch (commit 8bfe6758, 2026-12-01) still says "skos:inScheme min 1 [=Lexical Concept=]".
- Minimal input: `cases/ontolex-live-20261212.rdf`, `cases/ontolex-github-master-20261212.owl`, `cases/skos-core-live-20261212.rdf`, `cases/nvx_ontolex_conceptset.ttl`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| OWL API with HermiT | 4.5.29 with 1.4.5.456 | published W3C file plus SKOS core: ConceptSet unsatisfiable; repository file: satisfiable and a scheme with a concept in it is classified ConceptSet |
| OWL API with JFact | 4.0.4 | same classification result without SKOS merged (satisfiability with SKOS was run on HermiT only) |

  Decisive lines of `outputs/NVX-13.owlapi-reasoners.txt`: "hermit sat(http://www.w3.org/ns/lemon/ontolex#ConceptSet)=false" (W3C file with SKOS core), "hermit sat(http://www.w3.org/ns/lemon/ontolex#ConceptSet)=true" (repository file with SKOS core), "jfact entailed type http://example.org/cs http://www.w3.org/ns/lemon/ontolex#ConceptSet = false" (W3C file) against "... = true" (repository file).
- Field evidence: the user report in issue 14 (reasoner error in Protege; a 2021 comment explains the SKOS range and disjointness).
- Impact class: WRONG-OR-DIVERGENT-REAL. Affects every user who loads the published OntoLex file together with SKOS under a reasoner.

### NVX-14: OntoLex translatableAs is a sub-property of an ill-typed chain
- Source observation: `ontolex` Obs 2.
- Spec text: "Subproperty of: isSenseOf o translation o sense" (section 6.2.3, `ontolex.txt`).
- Status: Final Community Group Report; the formal blocks are its definition of the model. The saved OWL file of the OntoLex core does not contain vartrans, so I used the published `vartrans.rdf` (fetched 2026-12-12).
- Review: (a) isSenseOf goes from a sense to an entry and translation from a sense to a sense, so the chain as written is not composable for entries; the composition from entry to entry is sense, translation, isSenseOf. (b) "sub-property of a chain" cannot be stated in OWL 2 (only "chain implies property"). (c) The published `vartrans.rdf` has `owl:propertyChainAxiom (isSenseOf translation sense)` on translatableAs, i.e. the opposite inclusion, with the same ill-typed order. So the document and the file disagree, and neither derives translatableAs from the document's own example in 6.2.2. Two readings give different results on concrete input. I rate this CONFIRMED-NORMATIVE because the formal characterisation in the report is unsatisfiable as typed and contradicts its machine-readable counterpart; if you consider the report's formal blocks informative, the weaker verdict applies.
- Lean: `translatableAs_as_written` (literal consequence: every translatableAs source is also a LexicalSense) and `translatableAs_chains` (the literal chain relates nothing in the 6.2.2 example, the typed chain does); they depend on the modelling choice `subPropOfChain` (translatableAs below the chain, as the document prints). Faithful to the document, not to the OWL file.
- Prior knowledge: not found in https://github.com/ontolex/ontolex issues (searches for translatableAs return only unrelated pull requests 83 and 118); still present in the draft 1.1 text ("is sense of o translation o sense", commit 8bfe6758).
- Minimal input: `cases/ontolex-live-20261212.rdf`, `cases/vartrans-live-20261212.rdf`, `cases/nvx_ontolex_622.ttl` (6.2.2 data with types added), `cases/nvx_ontolex_chain_literal.ttl` (data fitting the chain order).
- Implementations: OWL API 4.5.29 with HermiT 1.4.5.456 and with JFact 4.0.4, both agree. `outputs/NVX-14.owlapi-reasoners.txt`: "hermit entailed op http://example.org/zip_code http://www.w3.org/ns/lemon/vartrans#translatableAs http://example.org/postleitzahl = false" (also jfact) for the 6.2.2 data; "hermit entailed op http://example.org/a http://www.w3.org/ns/lemon/vartrans#translatableAs http://example.org/d = true" (also jfact) for the chain-order data, where HermiT also types a, b, c and d as both LexicalEntry and LexicalSense.
- Field evidence: none found.
- Impact class: DIVERGENT-CONSTRUCTED (document and file differ, the intended inference is never drawn). Affects users who expect translatableAs to follow from sense translations.

### NVX-15: OntoLex linguisticCatalog is declared a sub-property of a class
- Source observation: `ontolex` Obs 3.
- Spec text: "SubPropertyOf: voaf:Vocabulary" (section 7.1, `ontolex.txt`).
- Status: Final Community Group Report.
- Review: voaf:Vocabulary is a class (7.2 types the ontology as an instance of it). The published `lime.rdf` has `rdfs:range voaf:Vocabulary` for lime:linguisticCatalog, so the report's block is a transcription slip with a clear intended reading. Fixed in draft 1.1 (`<range>voaf:Vocabulary</range>`). Verdict KNOWN (fixed in the draft 1.1 branch of https://github.com/ontolex/ontolex at commit 8bfe6758, 2026-12-01); the 2016 report and its HTML form are unchanged. No issue found for this specific slip.
- Lean: no theorem beyond `axLinguisticCatalog` (transcription as written); not checked.
- Minimal input: `cases/nvx_lime_literal.ttl`, `cases/lime-live-20261212.rdf`.
- Implementations: OWL API 4.5.29 with HermiT 1.4.5.456. `outputs/NVX-15.owlapi-hermit.txt`: the literal reading gives "AX SubObjectPropertyOf(<http://www.w3.org/ns/lemon/lime#linguisticCatalog> <http://purl.org/vocommons/voaf#Vocabulary>)" and "UseOfUndeclaredObjectProperty: Use of undeclared object property: <http://purl.org/vocommons/voaf#Vocabulary>" (outside OWL 2 DL); the published file gives "AX ObjectPropertyRange(<http://www.w3.org/ns/lemon/lime#linguisticCatalog> <http://purl.org/vocommons/voaf#Vocabulary>)".
- Field evidence: none. Impact class: DIVERGENT-CONSTRUCTED (literal reading is not OWL 2 DL; the published file is fine).

### NVX-16: OntoLex propertyRange description repeats the domain wording
- Source observation: `ontolex` Obs 4.
- Spec text: "The propertyRange property specifies a constraint on the type of arguments that can be used at the first position of the property that is referenced by the given sense." (section 4.4, `ontolex.txt`).
- Review: copy from propertyDomain; pure editorial slip. The published `synsem.rdf` comment says "restriction on the range". KNOWN: https://github.com/ontolex/ontolex/issues/22 (closed); fixed in draft 1.1 by https://github.com/ontolex/ontolex/pull/89 (merged 2026-11-23): "...at the second position...". No Part B work for a pure typo. Impact class: NOT-TESTED (typo).

### NVX-17: OntoLex conventions declare the SKOS prefix with the wrong namespace
- Source observation: `ontolex` Obs 5.
- Spec text: "@prefix skos: <http://www.w3.org/2004/02/skos#>." (section 2.3, `ontolex.txt`). The report says it assumes these namespaces "in all examples".
- Status: Final Community Group Report.
- Review: the SKOS namespace is http://www.w3.org/2004/02/skos/core#; the OWL file uses it. A reader who copies the examples with the stated prefix gets IRIs that are not SKOS terms. Typo with clear intended reading; fixed in draft 1.1 (`@prefix skos: <http://www.w3.org/2004/02/skos/core#> .`, commit 8bfe6758). KNOWN (fixed in draft 1.1); I did not find the issue that triggered the fix.
- Lean: `conventionPrefixes` transcribes it; symbolic names make the axioms unaffected.
- Minimal input: `cases/nvx_ontolex_36_docprefix.ttl` (the 3.6 concept-set example with the prefix as printed, plus a control with the real SKOS IRI).
- Implementations: OWL API 4.5.29 with HermiT 1.4.5.456 and JFact 4.0.4. `outputs/NVX-17.owlapi-reasoners.txt`: "hermit entailed op http://example.org/consumption1 http://www.w3.org/2004/02/skos/core#inScheme http://example.org/conceptLexicon = false" (printed prefix) against "hermit entailed op http://example.org/consumption2 ... = true" (real prefix); jfact gives the same two lines.
- Field evidence: none. Impact class: DIVERGENT-CONSTRUCTED (examples copied literally do not use SKOS).

### NVX-18: ODRL Formal Semantics announces three behaviour values and lists two
- Source observation: `odrl-semantics` Obs 1.
- Spec text: "In this case, the behaviour input can have three values:" followed by open and closed (section Behaviour, `formal-semantics.rendered.txt`; https://w3c.github.io/odrl/formal-semantics/). The repository's test-suite README (`repo/examples/README.md`) says the Behaviour file contains "default, close, or open".
- Status: W3C ODRL Community Group draft report maintained on GitHub (https://github.com/w3c/odrl); no conformance section; the document says its interpretation is subordinate to the ODRL model and vocabulary.
- Review: counting slip (a default value, spelled differently in the README, may have been intended as the third). Live text checked at the latest commit a8080595 (2026-12-02): unchanged. CONFIRMED-NARROW.
- Lean: none cited. Prior knowledge: no issue in w3c/odrl found by search (issues 174 and 175 are about unknown values).
- Minimal input: none. Implementations: NOT-TESTED. I installed the open-source `odrl-evaluator` 0.6.0 (SolidLabResearch) from npm, but running it was refused by the permission system, so I deleted it; its report vocabulary also differs from this document. Field evidence: none. Impact class: NOT-TESTED.

### NVX-19: ProhibitionReport repeats the Permission wording for conditionReport
- Source observation: `odrl-semantics` Obs 3.
- Spec text: "conditionReport: a ConditionReport for every condition (duty) of the Permission;" appears in both PermissionReport and ProhibitionReport (section Evaluation Report, `formal-semantics.rendered.txt`).
- Status: Community Group draft (same as NVX-18); the ProhibitionReport paragraph was added on 2026-11-19 (commit 974cf96e).
- Review: a prohibition has no conditions (duties) in the ODRL model, only an `odrl:remedy`; the line is a copy of the permission text. Editorial slip. CONFIRMED-NARROW.
- Lean: none. Prior knowledge: no issue found. Minimal input: none. Implementations: NOT-TESTED (see NVX-18). Field evidence: none. Impact class: NOT-TESTED.

### NVX-20: ODRL Formal Semantics defines violation only in text marked for deletion
- Source observation: `odrl-semantics` Obs 10.
- Spec text: "which Prohibitions and Obligations have been violated or fulfilled." (Introduction); "violated when the regulated action with all refinements satisfied can no longer be performed;" appears only inside the block that opens with "ODL VERSION TO BE DELETED" (section on obligations; the prohibition section has the same marking). (`formal-semantics.rendered.txt`)
- Status: Community Group draft (see NVX-18).
- Review: the report vocabulary offers controlState prohibited/not-prohibited and deonticState fulfilled/not-set for conditions; the word violated is defined only in the marked blocks (the active text near line 409 of the HTML source is inside a comment). Editorial state of a draft in progress (commit 34f33efe of 2026-12-01 corrected the obligation text; issue https://github.com/w3c/odrl/issues/70 is open). CONFIRMED-NARROW.
- Lean: none. Prior knowledge: no issue found that reports it. Minimal input: none. Implementations: NOT-TESTED (see NVX-18). Field evidence: none. Impact class: NOT-TESTED.

## Tools and versions

- OWL API 4.5.29, HermiT 1.4.5.456, JFact 4.0.4, ELK 0.6.0, all inside ROBOT 1.9.11 (`robot.jar` of an earlier round); OpenLlet 2.6.5 (crashed on the OWL API of ROBOT, not counted); JDK 21.0.11.
- Python 3.12 venv of an earlier round: rdflib 7.6.0, owlrl 7.6.2, prov 3.3.1.
- Apache Jena ARQ 3.13.1 (earlier round).
- Maven 3.9.9 and ProvToolbox 2.5.0 were downloaded for NVX-1 and deleted (no RDF module in that release).
- Commands: `semweb_ext/newdefects/new-vocab/COMMANDS.md`. Inputs in `cases/`, raw outputs in `outputs/`.
- Sources read live: PROV-N, PROV-SEM, PROV-CONSTRAINTS, PROV-DC, VoID, DQV, RFC 6350, DCMI terms (ttl), OntoLex and its vartrans, lime and synsem files, SKOS core, GitHub issues and branches of ontolex/ontolex, dcmi/usage, w3c/odrl.

## Not done

- No test of the PROV-SEM entries (NVX-2 to NVX-6): no implementation of the PROV-SEM model theory is available.
- ODRL entries (NVX-18 to NVX-20): the npm `odrl-evaluator` could not be run (permission refused) and uses a different report model; no other implementation of the document exists.
- NVX-1 was tested on one implementation only (python prov); ProvToolbox 2.5.0 has no RDF writer.
- Lean theorems were read as statements only; no Lean compilation was done. The theorem named `hard_findings_are_expectedDataType` does not exist under that name (NVX-9).
- NVX-8 and NVX-9: no search of real VoID or DQV data for the cases.
- Prior-knowledge searches for the PROV, VoID, DQV and vCard Notes were web search and the GitHub search API; mailing-list archives were not searched exhaustively.
