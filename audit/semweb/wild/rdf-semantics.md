# In the wild: rdf-semantics

Test inputs, runner programs and captured outputs: `semweb_ext/wild/rdf-semantics/` (`data/*.ttl`,
`data/probes.tsv`, `run_owlrl.py`, `java/JenaProbe.java`, `java/R4jProbe.java`, `owlrl.out`, `jena.out`, `rdf4j.out`).
Method: load each witness graph S, let the reasoner materialise, then ask a SPARQL ASK for the entailed triple E
(for "empty graph" witnesses: ASK for an IRI or blank node that occurs nowhere in S).
Scratch: `/mnt/data2/leechuck/semweb-audit-scratch/rdf-semantics/wild/`.

## Tools tested (name, version, how obtained)
- rdflib 7.6.0 + owlrl 7.6.2 (pip into a venv; `RDFS_Semantics`, four settings of axiomatic_triples / datatype_axioms / rdfs_closure)
- Apache Jena 5.2.0 (Maven Central binary tarball), `ReasonerRegistry.getRDFSReasoner()` at levels full, default, simple; also `getOWLMicroReasoner()`
- Eclipse RDF4J 5.1.3 (Maven Central jars), `SchemaCachingRDFSInferencer` on a MemoryStore (the old `ForwardChainingRDFSInferencer` no longer exists in 5.x)
- pyoxigraph 0.5.14 installed, but Oxigraph has no entailment regime: not run.
- W3C test suite files read from w3c/rdf-tests (`rdf/rdf11/rdf-mt/az-tests`, `sparql/sparql11/entailment`).

## RS-1: completeness fails for RDFS on IRIs occurring only in E  -> NO PRACTICAL EFFECT FOUND
- Probe: empty graph, ASK `ex:zzz a rdfs:Resource`. Every tool answers false (owlrl, Jena all levels, RDF4J). So all tools behave like the
  RDF 1.1 closure, which is the literal reading of the appendix; none implements the spec-true entailment (a materialising reasoner
  cannot, as the set of IRIs is infinite). Real consequence: asking about an IRI absent from the data returns false, as the spec's own closure does.
- Divergence on IRIs that DO occur in S (data `ex:zzz ex:p ex:o`): subject and object get `a rdfs:Resource` in owlrl, Jena full, RDF4J.
  The predicate `ex:p a rdfs:Resource` (needs rdf1 then rdfs4a): Jena full yes; owlrl only when axioms are on; RDF4J SchemaCaching NO; Jena default/simple (no Resource typing at all) no.
  This is an implementation gap, not caused by RS-1 (RS-1 is about IRIs absent from S).
- Real data: not applicable (a query for an IRI absent from the data).
- Reports: w3c/rdf-semantics#46 (known to the WG, closed). No tool issue found (gh search in apache/jena, eclipse-rdf4j/rdf4j, RDFLib/OWL-RL).
- Repair hint: no implementer applies "rdfs4 to E"; a decision procedure would have to rewrite the query, not the data.

## RS-2: completeness fails for RDF on the value-space condition  -> NO PRACTICAL EFFECT FOUND
- Probe: empty graph, ASK `?x a xsd:string` and `?x a rdfs:Literal`. False in owlrl (all four settings), Jena (all), RDF4J.
  Nobody materialises the value-space typing for strings that are not in the data. This is the RDF 1.1 closure behaviour, i.e. the same
  "incomplete" answer as the Appendix, so the theorem is false but no practical result changes.
- Real data: none relevant (the entailment needs a variable-only query).
- Reports: w3c/rdf-semantics#44 (closed, fixed by rdfD1a in 1.2). Nothing in tool trackers.
- No divergence between tools and no tool contradicts the spec text; the effect is nil.

## RS-3: container-membership axioms only for rdf:_n in E, not in S  -> IMPLEMENTATIONS DIVERGE (constructed input only)
Probes (S = `ex:a rdf:_5 ex:b`; expected by the spec's semantics: `ex:a rdfs:member ex:b`, `rdf:_5 a rdfs:ContainerMembershipProperty`, `rdf:_5 a rdf:Property`):

| tool | version | S: rdf:_5 as predicate -> rdfs:member / CMP typing | S: `ex:a ex:p rdf:_5` -> `rdf:_5 a rdf:Property` | S: `rdf:_5 ex:p ex:c` -> `rdf:_5 a rdf:Property` | matches spec text? |
|---|---|---|---|---|---|
| owlrl RDFS_Semantics, no axioms | 7.6.2 | no / no | no | no | yes (misses it, like the literal appendix) |
| owlrl with axiomatic triples | 7.6.2 | no / no for rdf:_5 alone; yes for a contiguous rdf:_1.._k present in S (FALDO file: member and CMP derived for rdf:_2) | no | no | partly: adds axioms for rdf:_n in S, but only contiguous from _1 (source `Closure.py`: loop stops at the first missing n) |
| Jena RDFS "full" | 5.2.0 | yes / yes | no | no | no: derives what the appendix closure cannot, for predicate use |
| Jena RDFS "default", "simple" | 5.2.0 | no / no | no | no | yes |
| Jena OWL micro | 5.2.0 | no / no | no | no | yes |
| RDF4J SchemaCachingRDFSInferencer | 5.1.3 | yes / yes | no | no | no: derives member and CMP typing for predicate use |

- Two tools of the same standard disagree on the RDFS witness (Jena full and RDF4J derive `rdfs:member`; owlrl without axioms, Jena default/simple do not).
- Nobody derives the typing when rdf:_n occurs only as subject or object (the RDF-entailment witness); this matches the spec closure and
  is a true incompleteness of all tested tools (the axiom `rdf:_5 a rdf:Property` is entailed in RDF interpretations).
- Real data with the pattern: rdf:_n in predicate position is routine (every RDF/XML rdf:li, rdf:Seq/Bag). Example:
  FALDO "bag of regions" example, https://github.com/OBF/FALDO/blob/cd22e84e7ca3cd11fbeac5ba6d193d5230f9373c/insdcfaldo.ttl (lines 44-49),
  `:bagOfRegionsExample rdf:_1 :region1 ; rdf:_2 :region2 ; rdfs:member ...`. With the explicit rdfs:member triples removed
  (`data/real_faldo_insdc_nomember.ttl`), owlrl without axioms does NOT derive `rdfs:member :region2` or `rdf:_2 a CMP`, Jena default/simple/OWL-micro
  derive member but not the CMP typing, Jena full and RDF4J derive both. So the tools disagree on a real file, but the pattern in the real file
  (explicit rdfs:member) hides it; no user-visible wrong answer on the file as published. ORE 2015 sample (`~/ore2015/pool_sample`, 2 files) had no rdf:_n.
  Scale of real use not measured (GitHub code search rate-limited after 4 queries).
- Reports: none found (gh issue search in apache/jena, eclipse-rdf4j/rdf4j, RDFLib/OWL-RL for ContainerMembershipProperty, rdfs:member, rdf:_1: no hits).
  The W3C SPARQL 1.1 entailment test `rdfs12` ("RDFS inference test containers", w3c/rdf-tests) only queries `rdf:_2` directly and needs no inference.
- What implementers do: Jena full and RDF4J treat `rdf:_n` in predicate position as a container membership property (the sensible
  reading of ter Horst's "S or G"); owlrl follows Horst's "maximum n" idea but loses non-contiguous indices. A repair should say "occurs in S or E" as PR #204
  does, and say it also for subject and object positions.

## RS-4: GrdfD1 and language-tagged strings  -> NO PRACTICAL EFFECT FOUND (all tested reasoners agree; none derives the typing)
- Probe: S = `ex:a ex:p "chat"@fr`; ASK `?x a rdf:langString`, and ASK with the literal itself as subject.
  owlrl (all four settings), Jena (all levels, OWL micro), RDF4J: false in every case (also false for `"chat"@fr a rdfs:Literal`).
  So no tool follows the inclusive reading of GrdfD1. Typed literals: `"x"^^xsd:string a xsd:string` and `"5"^^xsd:integer a xsd:integer`
  are derived only by owlrl with datatype axioms on (true); Jena and RDF4J: false.
  This matches the literal reading of the appendix for langString but is not "wrong" w.r.t. any tool's own spec; it is a divergence from
  the semantics (RDF 1.1 Semantics requires langString typing; W3C `az-tests/langstring001`->`langstring002` states exactly this entailment).
- The W3C test (`rdf/rdf11/rdf-mt/az-tests/langstring001.ttl` -> `langstring002.ttl`, regime RDFS, recognised datatype rdf:langString) is real,
  and its README says it is "not part of the Working Group's endorsed test suite, as it tests corner-cases that are of limited practical interest,
  and are not known to be supported by any implementation." That agrees with what we measured. (Same suite, `horst-complete-rules001`: entailment of
  `baz2 a foo` via a blank-node superproperty; all three tools derive it.)
- Why implementers do not derive it: the rule needs a literal in subject position (a generalized triple). OWL-RL issue
  https://github.com/RDFLib/OWL-RL/issues/63 (open): users report the "offensive" inferred triple `"..."^^xsd:dateTime a xsd:dateTime`
  breaks parsing in GraphDB; "other reasoners (GraphDB) do not generate statements with literals as first component". RDF4J's model cannot even represent a literal subject.
  So practice deliberately drops what GrdfD1 produces; the repair for tool builders is the spec's own remark that the rules need generalized RDF.
- Real data: any data with language-tagged strings (everywhere); but only a query with a literal-typed pattern shows the difference.

## RS-5: monotonicity statements in Sections 7.2 and 9.2 are reversed  -> NO PRACTICAL EFFECT FOUND
- Nothing to execute: the sentences carry no conformance requirement and no implementation turns on them. Tested only the underlying facts that
  the reversed sentence contradicts: the empty graph RDFS-entails `aaa a rdfs:Resource` but not RDF-entails it (by construction; no tool
  answers entailment queries on an empty graph, see RS-1). Searched issue trackers of apache/jena, eclipse-rdf4j/rdf4j, RDFLib/OWL-RL for
  "D-entailment" and "RDFS entailment": no report traced to the sentence. WG already knows it (#202, PR #203).

## Not tested / could not obtain
- GraphDB, Stardog, Virtuoso, AllegroGraph, Blazegraph (commercial/heavy; rule sets not run). Stardog/GraphDB documentation not read for this report.
- Jena rule-based reasoner variants beyond RDFS full/default/simple and OWL micro (e.g. custom `rdfs-fb.rules`), Jena `riot --rdfs`.
- Older versions (Jena 3/4, RDF4J 3/4, owlrl 6.x) were not run: only the current ones.
- A decision-procedure style check of true entailment (RS-1, RS-2) is not possible with materialising reasoners; the tests show only that they do not derive the entailment.
- Corpus counts of real data for the rdf:_n pattern (GitHub rate limit; ORE sample too small).
