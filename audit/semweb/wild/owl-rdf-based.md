# In the wild: owl-rdf-based
Scratch: /mnt/data2/leechuck/semweb-audit-scratch/owl-rdf-based/wild/ . Inputs, scripts and outputs: semweb_ext/wild/owl-rdf-based/ .
Test inputs: o1 = OWLRDF-1 witness, o2 / o3 = OWLRDF-2 witnesses (functional syntax, files `cases/o?.ofn`), o4 = OBO-style definition with two
different xrefs on the same definition text plus a doubly annotated one. The auditor's Turtle graphs c1-c3 were also run.

## Tools tested (name, version, how obtained)
- OWL API 4.5.29 (the copy inside ROBOT 1.9.11; `robot.jar` from the ROBOT GitHub release; `robot --version` = 1.9.11; pom.properties inside says owlapi-api 4.5.29). Driver `RT.java` compiled against it.
- OWL API 5.1.9 (jars in /home/leechuck/minimize/hermit_cp).
- ROBOT 1.9.11 (`java -jar robot.jar convert`).
- py-horned-owl 3.0.0 (pip, venv in scratch; wraps horned-owl, RDF reader and writer).
- owlready2 0.51, rdflib 7.6.0, funowl 0.2.3, pronto 2.7.4 (pip). funowl only has a forward mapping (FSS -> rdflib graph), no RDF reader; pronto was not used (OBO-model library, no axiom level).
- Real data: hp.owl, go.owl, cl.owl, mondo.owl downloaded from purl.obolibrary.org/obo on 2026-12-10 (current releases).
- OWL API 5.5.1 jar was downloaded but not run (needs RDF4J 4.x and other dependencies, no Maven here). Jena/ONT-API, Protege (OWL API based), Konclude, km: not tested.

## OWLRDF-1: annotated AnnotationAssertion cannot be parsed back by the literal reverse mapping -> IMPLEMENTATIONS SILENTLY REPAIR
- Implementations (functional syntax o1 -> RDF/XML and Turtle -> reload; also the auditor's c1.ttl):

| tool | version | result on o1 / c1 | matches spec text? |
|---|---|---|---|
| OWL API (default, non-strict) | 4.5.29 and 5.1.9 | `AnnotationAssertion(Annotation(q "1") p A "a")` recovered exactly, 4 axioms before and after, both RDF/XML and Turtle | no (spec predicts parse failure; tool does the sensible thing) |
| ROBOT convert | 1.9.11 | FSS -> TTL -> FSS identical | no (same engine) |
| py-horned-owl (horned-owl RDF reader/writer) | 3.0.0 | FSS -> RDF/XML -> reload: annotated assertion recovered, 5 components before and after | no |
| owlready2 | 0.51 | triple store, keeps the owl:Axiom node and annotation on save; no axiom-level parse | not applicable |
| OWL API strict mode (`setStrict(true)`) | 4.5.29 and 5.1.9 | c1: yields plain `AnnotationAssertion(p A "a")` plus a stray `AnnotationAssertion(q _:genid "1")` on the reification node: annotation lost, reification left over | looks like the literal-spec outcome, BUT the cause is different: strict mode does the same to a plain annotated SubClassOf (OWL API issue 1185, reproduced with its example on 4.5.29 and 5.1.9), where the spec has an explicit row. So not evidence for this defect. |
| funowl | 0.2.3 | forward mapping emits exactly the c1 graph (1 owl:Axiom node), no reverse | forward only |

- Real data with the pattern: extremely common. Raw count of `owl:Axiom` reifications whose property is not a logical-axiom property (that is, annotated annotation assertions): HP 63,195; GO 131,783; CL 59,070; MONDO 351,091 (of 398,507 reification nodes). Top properties: synonyms, definition (IAO:0000115), hasDbXref. OWL API 5.1.9 loads HP, GO and CL with exactly these numbers of annotation assertions carrying axiom annotations (63,195 / 131,783 / 59,070), so nothing is lost. horned-owl 3.0.0 reads CL with the same 200,868 annotation assertions as OWL API. MONDO was counted in the raw XML only, not loaded.
- Reports: no issue found that traces to the spec defect. OWL API issue 1185 (open, "Strict Turtle parsing incorrectly converts axiom annotations into separate AnnotationAssertion axioms", https://github.com/owlcs/owlapi/issues/1185) shows a strict parser that does not handle owl:Axiom at all. Searches of owlcs/owlapi, ontodev/robot, phillord/horned-owl, owlcs/ont-api (gh search) found nothing about annotated annotation assertions failing to round trip in default mode.
- What implementers do: they read an `owl:Axiom` node as annotating the main triple irrespective of the triple's kind (also for annotation assertions), i.e. the repair suggested in the audit. No implementation tested treats the annotation triple as a plain annotation first.

## OWLRDF-2: two axioms or two ontology annotations that differ only in annotations -> split result
Verdict: **axioms: IMPLEMENTATIONS SILENTLY REPAIR; ontology annotations: IMPLEMENTATIONS DIVERGE (constructed input only)**. Overall verdict for the finding: IMPLEMENTATIONS DIVERGE (constructed input only), because the divergence is real but no real data has the ontology-annotation pattern.

- Implementations:

| tool | version | two annotated axioms (o2 / c2) | two annotated ontology annotations (o3 / c3) |
|---|---|---|---|
| OWL API | 5.1.9 | both SubClassOf kept after RDF/XML and Turtle round trip (5 axioms before and after) | FSS load keeps 2; after RDF/XML or Turtle reload only 1 (q="1" kept in all runs); c3.ttl load keeps 1 |
| OWL API | 4.5.29 | both kept | FSS load already gives only 1 annotation (q="1"); c3.ttl load keeps q="1" or q="2" varying from run to run (kept "1" 8 times, "2" 2 times in 10 runs, `out/c3_nondeterminism.txt`) |
| ROBOT | 1.9.11 | both kept (o2 FSS -> TTL -> FSS, and c2.ttl -> FSS) | FSS -> TTL -> FSS keeps one annotation, drops the other without warning |
| py-horned-owl | 3.0.0 | both kept; RDF written by OWL API read correctly | reads OWL API's RDF with two reifications and keeps both (5 components), but its own RDF/XML output of o3 is malformed: one `owl:Annotation` node whose `owl:annotatedSource` is another annotation node; reload gives 4 components and a wrong annotation `Annotation(Annotation(p "v") Annotation(q "1") p "v")`. Annotation q="2" is lost. Cause is horned-owl's writer, related pattern but not attributable to the spec text |
| owlready2 | 0.51 | all reifications kept on save (triple store) | all kept |
| OWL API strict mode | 4.5.29 / 5.1.9 | annotations turned into separate assertions on blank nodes (issue 1185 behaviour) | 5.1.9: one ontology annotation plus separate assertions; 4.5.29: keeps one, no stray assertions |

  Reading: for axioms, both tools follow the "round" reading and round trip exactly (no tool reproduced the parse failure the one-match-at-a-time reading predicts). For ontology annotations, tools lose one of the two annotations silently, in line with the one-match reading, and 4.5.29 is non-deterministic. Neither tool reports an error.
- Real data with the pattern:
  - Axiom case: one real instance found. In CL (cl.owl, 2026-12-10 download) the triple `CL_4023064 oboInOwl:hasRelatedSynonym "CGE interneuron"` carries two `owl:Axiom` nodes, one with `hasDbXref "PMID:20130169"` and one with `"PMID:37824663"` (both with synonym type OMO_0003000). OWL API 4.5.29 and 5.1.9 and horned-owl 3.0.0 load both as separate annotated assertions (ROBOT/OWL API 4 and 5 give the same). HP, GO and MONDO: 0 triples reified twice (script `cnt.py`, streaming count over 63,254 / 131,783 / 398,507 reification nodes). So the pattern is rare (1 in 62,297 reified triples in CL) and handled correctly.
  - Ontology annotation case: none. The four OBO ontologies contain no `owl:Annotation` reification nodes at all. The local ORE 2015 sample directory contains only 2 files, none with reifications. Not found elsewhere (no wider search done).
- Reports: ROBOT issue 1099 (closed, "merging multiple instances of the same axiom with different sets of axiom annotations", https://github.com/ontodev/robot/issues/1099), ROBOT 734 (open, duplicate_definition should consider axiom annotations), ROBOT 1239 (closed, `repair --merge-axiom-annotations` removing axioms it should not) show that same-axiom-different-annotation merges are a live practical topic in OBO, but these concern merging at the axiom level in OWL API objects, not the RDF parse; they show the pattern exists and is kept apart by design. horned-owl issue 330 (closed, "an annotation on an ontology annotation (`owl:Annotation` reification) is dropped silently", https://github.com/phillord/horned-owl/issues/330) is a neighbouring ontology-annotation reification defect (single reification, the horned-owl reader). No report found for "two ontology annotations differing only in annotations".
- What implementers do: for axioms, all reifications of the shared main triple are processed independently (so the "round" reading). For ontology annotations, OWL API collapses annotations with the same property and value (it appears to key them without the nested annotations), which loses data; a repair for the spec should say that reifications are processed per node and the main triple is removed only after the last reification is consumed.

## Not tested / could not obtain
- OWL API 5.5.1 (jar downloaded, dependencies missing, no Maven), Jena ONT-API, Protege GUI (same parser as OWL API), rdflib-based OWL tools beyond owlready2 (no axiom parsing), pronto, funowl reverse direction (no RDF reader), HermiT/ELK (reasoners, not relevant).
- MONDO through OWL API (only counted in raw XML).
- Real data for ontology-annotation duplicates: searched only HP, GO, CL, MONDO and the 2-file ORE sample; no BioPortal/GitHub code search done.
- Caveat on OWL API 4.5.29 FSS loading: it drops the second annotation of o3 already at functional-syntax parse time; this is not an RDF issue and was not investigated further.
