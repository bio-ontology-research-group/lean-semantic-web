# In the wild: vocabularies

Date of runs: 2026-12-10. Scratch (jars, venv, downloads): `/mnt/data2/leechuck/semweb-audit-scratch/vocabularies/wild/`. Test inputs, drivers and captured output: `semweb_ext/wild/vocabularies/` (`run-all.sh` regenerates `results.txt`).

## Tools tested (name, version, how obtained)

| Tool | Version | How obtained / used |
|---|---|---|
| OWL API (profile checker, parser) | 5.1.9 | jars in `/home/leechuck/minimize/hermit_cp`; driver `java/Tools.java`, `S27.java`, `Punn.java` |
| HermiT | 1.4.6 | same directory |
| Openllet | 2.6.5 | Maven Central `openllet-distribution-2.6.5.jar` (needed `jaxb-api-2.3.1` + `javax.activation-api-1.2.0` on Java 21) |
| ROBOT (bundles its own OWL API 4.x, ELK, HermiT, JFact, Whelk) | 1.9.11 | GitHub release `robot.jar`; `validate-profile`, `reason --reasoner ELK/HermiT/JFact/Whelk` |
| owlready2 (bundled HermiT) | 0.51 | pip, virtualenv in scratch (its Pellet failed: Java class-file version mismatch, unrelated) |
| skosify | 2.3.0 | pip |
| qSKOS command line | 2.0.4 | GitHub release `qSKOS-cmd.jar` |
| James Cheney's PROV-CONSTRAINTS checker (Prolog, commit 58e84d9, 20 Feb 2013; Cheney is a PROV-CONSTRAINTS editor) | - | `git clone https://github.com/jamescheney/prov-constraints`; SWI-Prolog 10.0.0 from conda-forge via micromamba |
| prov-check (SPARQL validator, Groth) | master | `git clone https://github.com/pgroth/prov-check`, run with rdflib 7.6.0 (repo pins 4.2.2) |
| Files | W3C-served `prov-o.owl`, `prov-o.ttl`, `prov.ttl` (Last-Modified 3 Sep 2025), `skos-owl1-dl.rdf`, `core.rdf`, `skos-xl.rdf`, `time.ttl`, fetched 2026-12-10 | curl |

## VOC-1: PROV-CONSTRAINTS normal form not unique  -> IMPLEMENTATIONS DIVERGE (constructed input only)

- Implementations:

| Tool | Version | Result on witness I = {wasInformedBy(a2,a1), used(a2,e0), wasStartedBy(a3,e0,a1)} | Matches spec text? |
|---|---|---|---|
| Cheney checker, shipped clause order (Inference 5 before 9) | 58e84d9 | `normalize(I)` has 8 statements, with a fresh entity (invented generation and use); no `wasGeneratedBy(e0,a1)` | No: spec text says order does not matter |
| Cheney checker, Inference 9 clause moved before 5 (`semweb_ext/wild/vocabularies/voc1/swap-inference9-first.diff`) | modified copy | `normalize(I)` has 7 statements, no fresh entity | Same input, different normal form |
| Cheney checker, either order, input I + `wasGeneratedBy(e0,a1)` (the conclusion of Inference 9) | 58e84d9 | 7 statements | Spec says applying one inference preserves equivalence; shipped order gives 8 vs 7 |
| Cheney checker `valid(I)`, either order | 58e84d9 | valid | Validity verdict is not affected |
| prov-check (SPARQL, no existential inference, so no normal form) on the witness in PROV-O form | master | `True` (valid) | agrees on validity |

- Honest caveat: the Prolog checker matches existential variables by unification (the `\+ member(...)` test unifies the fresh entity with `e0`). So it never adds `wasGeneratedBy(e0,a1)` after Inference 5 has fired. Its numbers (8 vs 7, counting the influence statements of Inference 15) therefore differ from the spec-literal 6 vs 4 in the audit, but the cause is the same: a restricted chase whose result depends on rule order, and a shipped clause order that makes NF(I) differ from NF(I + conclusion of Inference 9). I did not check that the checker is otherwise spec-faithful.
- Real data with the pattern: not searched for a real PROV document with this shape (wasInformedBy + used + wasStartedBy by the same pair of activities); only the constructed witness.
- Reports: none found. The W3C PROV Implementation Report (https://www.w3.org/TR/prov-implementations/) has no occurrence of "normal form", "equivalen" or "isomorph" (grep on the downloaded page). Validators are judged on valid/invalid test cases only, which this defect does not change.
- What implementers do: Cheney's code normalises with first-applicable-rule order and compares nothing for isomorphism; prov-check checks constraints without normalising. Nobody I could run exposes equivalence by normal form, so there is no observable wrong verdict. Repair: define equivalence by homomorphic equivalence or the core, as the audit proposes.

## VOC-2: PROV-O punning (wasRevisionOf, specializationOf) not OWL 2 DL  -> IMPLEMENTATIONS SILENTLY REPAIR (with real data and user reports of the diagnostics)

- Implementations (all on the files as published, 2026-12-10):

| Tool | Version | Result | Matches spec text? |
|---|---|---|---|
| OWL API DL profile checker | 5.1.9 | `prov-o.owl` and `prov-o.ttl`: not DL, 9 violations, all `IllegalPunning` (also on `prov.ttl`: 211 violations incl. 32 punning) | file is not OWL 2 DL (the document never claims DL) |
| ROBOT `validate-profile --profile DL` | 1.9.11 | "PROFILE VIOLATION ERROR", exit code 1; the same file after deleting the two `AnnotationProperty` declarations, the two `AnnotationPropertyRange` axioms and the two header `ObjectPropertyAssertion`s: "in profile", exit 0, and the OWL API DL checker then reports 0 violations | the three removals are enough to repair |
| ROBOT `validate-profile --profile Full` | 1.9.11 | in profile | |
| HermiT / Openllet / structural reasoner | 1.4.6 / 2.6.5 / OWL API | consistent, 0 unsatisfiable classes; on added individuals they infer the sub-property consequences correctly (`specializationOf` gives `alternateOf` and Entity types; `wasRevisionOf` gives `wasDerivedFrom`, `wasInfluencedBy`; an added `Activity` type on the range of `specializationOf` gives inconsistency) | punned properties are treated as object properties |
| ROBOT `reason` with ELK, HermiT, JFact, Whelk | 1.9.11 | all run, no error, no log message for the punning. ELK and JFact do not derive the property assertions, but they also fail to on the repaired file, so this is an unrelated limitation, not the punning | |
| owlready2 + HermiT | 0.51 | prints "WARNING: ObjectProperty ...specializationOf belongs to more than one entity types: [owl.AnnotationProperty, owl.ObjectProperty, prov.alternateOf]; I'm trying to fix it..." (same for wasRevisionOf), then treats both as object properties. Control: unpunned `hadPrimarySource` behaves the same, so no wrong answer is caused | |

- Real data with the pattern:
  - The published files still have it: `prov-o.owl`, `prov-o.ttl`, `prov.ttl` from w3.org (Last-Modified 3 Sep 2025), 9 years after the report below.
  - DataONE ProvONE (https://github.com/DataONEorg/sem-prov-ontologies, `provenance/ProvONE/v1/owl/provone.owl`): imports `http://www.w3.org/ns/prov#`; OWL API reports 33 `IllegalPunning` violations on the closure, and ProvONE itself uses `prov:specializationOf` as a header annotation (line 25). HermiT and Openllet still call it consistent.
  - MIAPA (an OBO ontology that imports PROV-O): OBO-CI log of 23 Oct 2018 (https://github.com/lhunter-lab/obo-ci, `docs/dashboard-view/log/classify/miapa_hermit.log.txt`, `miapa_elk.log.txt`): OWL API logs "ERROR Illegal redeclarations of entities: reuse of entity http://www.w3.org/ns/prov#wasRevisionOf in punning not allowed" (and for specializationOf), then HermiT and ELK runs end in BUILD SUCCESS.
  - Copies of the pattern: GitHub code search `prov:wasRevisionOf a owl:AnnotationProperty` reports total_count 4000 (e.g. `incf-nidash/nidm-specs` `nidm/nidm-experiment/imports/prov-o`, `incf-nidash/PyNIDM` `src/nidm/terms/imports/prov-o`, `CenterForOpenScience/SHARE` `trove/vocab/static_vocab/prov.turtle`, `CAIRNepal/heritagegraphontology` `ontology/imports/prov-o.ttl`); I did not open each, so "4000" is the search engine's count of files matching, not a verified count of DL-violating files.
  - Local patched copies: none found (searched file names `prov-o.ttl` on GitHub; the copies I looked at are verbatim). No OBO/BioPortal listing was searched.
- Reports:
  - W3C public-prov-comments, 4 May 2017, Stian Soiland-Reyes, "Illegal punning in prov-o.ttl, prov.ttl imports broken" (reply by Ivan Herman, 12 May 2017: https://lists.w3.org/Archives/Public/public-prov-comments/2017May/0003.html). He gives the OWL API error, profile counts "OWL2_DL 9" (the same 9 I get) and asks to remove the two AnnotationProperty declarations. The W3C reply wants an erratum first and coordination with the file maintainer; the file is still unchanged.
  - https://github.com/evoinfo/miapa/issues/24 (Nov 2016, still open): Protege shows the "Illegal redeclarations" pair on loading MIAPA; a maintainer answers on 4 May 2017 "It's a bug in the PROV ontology file."
  - https://github.com/mepuka/ontology-skill (`ontologies/energy-intel/docs/validator-report.md`, 2026; appears to be agent-written, treat as weak): `robot validate-profile` fails on a merged closure with "Cannot pun" violations including `prov:wasRevisionOf`, accepted as "upstream", release gate switched to `robot reason`.
  - https://github.com/ITriskMgr/ComplianceOntology `docs/alignments.md`: "PROV-O object properties are not reused as OWL axioms, so that CAO stays in OWL 2 DL without punning" (a design workaround, not a bug report).
- What implementers do (for a repair): OWL API keeps both declarations and logs an error (OWL API 4 in 2018); reasoners and owlready2 take the object-property reading; ROBOT users stop running `validate-profile` or drop the annotation declarations. The fix users asked for is the three removals above (declarations, ranges, header assertions); my run shows they are sufficient for DL.

## VOC-3: SKOS S27 and S46 not OWL 2 DL axioms  -> WRONG ANSWERS IN THE WILD (known by-design limitation; low severity)

Data = Example 27 of the SKOS Reference (`A broader B. B broader C. A related C`), Example 26 (`A broader B. A related B`), Example 29 (via `narrower`), exactMatch+broadMatch (direct and via exactMatch transitivity). Under OWL Full semantics all are inconsistent once S27/S46 are added. Constraint added to `skos-owl1-dl.rdf` (the informative DL subset). Files in `semweb_ext/wild/vocabularies/tests/` and `.../java/S27.java`.

| Tool | Version | S27 + Ex.26 | S27 + Ex.27 | S27 + Ex.29 | S46 + exact/broad direct | S46 + exact/broad via transitivity |
|---|---|---|---|---|---|---|
| OWL API DL profile | 5.1.9 | not DL (`UseOfNonSimplePropertyInDisjointPropertiesAxiom`) | same | same | same | same |
| HermiT | 1.4.6 | throws "Non-simple property ... appears in disjoint properties axiom" | throws | throws | throws | throws |
| Openllet | 2.6.5 | inconsistent (correct) | **consistent (wrong)** | **consistent (wrong)** | inconsistent (correct) | **consistent (wrong)** |
| ROBOT + HermiT | 1.9.11 | triple `owl:propertyDisjointWith` dropped by the parser (ERROR logged, exit 0), reasoner says consistent; as `AllDisjointProperties`: throws | same | - | throws | throws |
| ROBOT + JFact | 1.9.11 | "Non simple role used as simple" (error) | same | - | same | same |
| ROBOT + ELK | 1.9.11 | consistent (ignores property disjointness) | consistent | - | consistent | consistent |
| ROBOT + Whelk | 1.9.11 | inconsistent | inconsistent | - | inconsistent | inconsistent |
| weakened S27 (`related` disjoint with `broader`), OWL API / HermiT / Openllet | | DL | consistent on Ex.27 (misses it) | | | |

- Cause matches the finding: Openllet prints "WARNING ... Ignoring transitivity and/or complex subproperty axioms for broaderTransitive / exactMatch" and then answers with transitivity removed. Whelk, which does not enforce the OWL 2 DL restriction, matches the Full-semantics answer on every case.
- Validators (data in `skosdata/`):

| Tool | S27 (Ex.26 direct, Ex.27 transitive) | S46 (direct, via transitivity, exactMatch+relatedMatch) |
|---|---|---|
| qSKOS 2.0.4 (`rc`, `mc`) | detects both (`Relation Clashes: FAIL (1)`; pair A-B resp. A-C) | detects all three (`Mapping Clashes: FAIL (1)`) |
| skosify 2.3.0 | detects both ("connected by both skos:broaderTransitive and skos:related, removing skos:related") and repairs by deleting `skos:related` | silent: no warning, nothing removed, for all three |

- Real data with the pattern: Suominen and Mader, "Assessing and Improving the Quality of SKOS Vocabularies", J. Data Semantics 3 (2014), https://link.springer.com/article/10.1007/s13740-013-0026-0 (I read the preprint https://eprints.cs.univie.ac.at/3707/1/skosquality.pdf, Table 7): qSKOS Relation Clashes (S27) in 13 of 24 vocabularies, e.g. DBpedia categories 10,219, SNOMED 1,234, RAMEAU 337, Reegle 317, EARTh 61, GTAA 37, STW 5, GEMET 2, AGROVOC 1; hierarchy levels spanned up to 38 (DBpedia), 26 (RAMEAU), 7 (SNOMED). Mapping Clashes (S46): Reegle only, 2 (exactMatch inferred transitively against broadMatch, mappings to GEMET and DBpedia). The paper concludes S27 "is violated by the majority of the vocabularies we examined" and suggests the condition "could be considered overly strict". qSKOS wiki (https://github.com/cmader/qSKOS/wiki/Quality-Issues) names AGROVOC c_118 / c_2969 as an S27 example. I did not re-run these vocabularies: a 2026 download of STW (zbw.eu, 24 Nov 2026 release) has 0 relation and 0 mapping clashes in qSKOS (they were fixed since); GEMET's server returned 503; AGROVOC/LCSH/EuroVoc/UNESCO not fetched.
- Reports: none found that a DL reasoner returned a wrong SKOS answer; the practice in the literature is validators (qSKOS, skosify) rather than reasoners. The 2014 paper treats S27/S46 as validator checks.
- What implementers do: qSKOS computes S27 as a path in the hierarchy graph and S46 as a pairwise SPARQL-style check; skosify implements only S27 (deletes `related`). The audit's repair (state S27/S46 as validation conditions, or give a DL-expressible approximation with the caveat that it misses Example 27) is what the tools do. Openllet's silent dropping of transitivity is the wrong-answer source.

## VOC-4: SKOS-XL file omits S58 and mis-numbers S58-S61  -> IMPLEMENTATIONS DIVERGE (constructed input only)

- Implementations (`tests/xl-clash.ttl`: concept `c` with `xl:prefLabel L` and `xl:altLabel L`, merged with `core.rdf` + `skos-xl.rdf`):

| Tool | Version | Published `skos-xl.rdf` only | plus `AllDisjointProperties(prefLabel, altLabel, hiddenLabel)` (S58) |
|---|---|---|---|
| HermiT | 1.4.6 | consistent | inconsistent |
| Openllet | 2.6.5 | consistent | inconsistent |
| ROBOT + Whelk | 1.9.11 | not run on the first case | inconsistent |
| qSKOS `dlv` with `-xl` | 2.0.4 | reports the clash (`c ("foo"@en, PREF_LABEL), c ("foo"@en, ALT_LABEL)`), same on plain SKOS labels | n/a |

  S58 is expressible in OWL 2 DL (the label properties are simple; OWL API profile reports only an unrelated reserved-vocabulary item for `rdf:List`). So a reasoner over the normative file accepts what the document forbids; the document says "inconsistent". (Spec-side: Examples 85-87 style clashes.)
- Real data with the pattern: not searched (no real XL vocabulary with a clashing label was looked for).
- Reports: none found.
- What implementers do: validators check disjoint labels directly (qSKOS `dlv`); nobody relies on the file for S58.

## VOC-5: OWL-Time deprecated `time:January` unsatisfiable  -> IMPLEMENTATIONS DIVERGE (on the published file itself, not a constructed input; no user reports)

- Implementations on `https://www.w3.org/2006/time` (Turtle, fetched 2026-12-10):

| Tool | Version | Result |
|---|---|---|
| Openllet | 2.6.5 | consistent, **1 unsatisfiable class: `time:January`** (nothing else) |
| HermiT | 1.4.6 | consistent, 0 unsatisfiable classes |
| ROBOT + HermiT, JFact, ELK, Whelk | 1.9.11 | no unsatisfiable class reported (JFact logs "A known datatype for xsd:gMonth / gDay / gYear / duration cannot be found; literal will be replaced with rdfs:Literal") |
| OWL API DL profile | 5.1.9 | 402 violations (392 undeclared annotation properties, 7 undeclared datatypes, 3 reserved vocabulary), no punning |

  The Openllet result is what the audit predicts under XSD value spaces; HermiT and the others are conformant (xsd:gMonth is outside the OWL 2 datatype map), so the tools disagree rather than one being wrong.
- Real data with the pattern: the file itself (`:January ... owl:hasValue "--01" ; owl:onProperty :month`, plain string) and its copies: GitHub code search `"--01" owl:hasValue time:month` returns 190 files, e.g. `open-metadata/OpenMetadata` `openmetadata-spec/src/main/resources/rdf/ontology-packs/owl-time/owl-time.ttl`, `LinDA-tools/LindaWorkbench` `bin/util/data/vocabularies/time.n3`. The 2006 working draft had `"--01"^^xsd:gMonth` (https://github.com/dbpedia/ontology-tracker, `ontologies/www.w3.org/time/W3C Working Draft/2006-09-27.n3`), which confirms the typed literal was lost when the class was restored.
- Reports: none found (GitHub issue search for "time:January unsatisfiable" and variants: 0 relevant hits).
- Extra observation (not in the audit): ROBOT 1.9.11 reports "Input ontology contains 6 triple(s) that could not be parsed" for `time:generalDay`, `generalMonth`, `generalYear` (`owl:onDatatype xsd:string` and `owl:withRestrictions` stated directly on the named datatype in `time.ttl`, lines 707-717 for generalMonth). The OWL API therefore drops these datatype definitions and the datatypes are left undefined for OWL 2 tools. I did not check the OWL 2 RDF mapping text for the exact rule; this is probably because the mapping needs `owl:equivalentClass` to a datatype restriction.
- What implementers do: nothing visible; the class is deprecated, and the only tool that notices is one with broader XSD support.

## Not tested / could not obtain

- ProvValidator (Southampton web service) and ProvToolbox's validation service: online services, not run (read-only rule); the ProvToolbox release has no downloadable assets, and its `prov-nf` module is a different canonical form. The Python `prov` package 3.3.1 was installed but I did not check whether it implements any constraint or normal-form code. amateescu/prov (PHP) validator: not run (no PHP).
- The W3C PROV-CONSTRAINTS test cases were not run against Cheney's checker (the test-case page is old, `dvcs.w3.org`); prov-check was run only on the witness, not its own test files (its test lists are file names without the data).
- SKOS Play, PoolParty checker: online/commercial, not run. Real vocabularies (AGROVOC, GEMET, LCSH, EuroVoc, UNESCO, BARTOC/LOV search) were not run, except STW; S27/S46 prevalence is taken from the published paper, not reproduced.
- BioPortal, OBO Foundry and LOV were not searched for ontologies importing PROV-O; only GitHub code search (rate-limited to 10 queries a minute) and ProvONE, PML 3.0, MIAPA were examined. A local corpus under `~/ore2015` contains only an empty `pool_sample`.
- Protege itself, Jena and RDF4J reasoners, Konclude and the Kobayashi-MaRust `km` binary were not tried.
- OWL API "strict" loading: my driver produced empty ontologies for every file, including SKOS files, so I discarded that test as a driver problem.
