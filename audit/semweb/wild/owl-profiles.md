# In the wild: owl-profiles

Inputs, scripts and captured outputs: `semweb_ext/wild/owl-profiles/`. Scratch: `/mnt/data2/leechuck/semweb-audit-scratch/owl-profiles/wild/`.

## Tools tested (name, version, how obtained)
- owlrl 7.6.2 (rdflib 7.6.0): pip, venv in scratch. OWL 2 RL rule engine in Python.
- reasonable 0.4.4: pip. Rust OWL 2 RL engine.
- HermiT 1.4.6 (via ROBOT 1.9.11 jar from GitHub releases, and the local jar with OWL API 5.1.9).
- ELK (the version bundled in ROBOT 1.9.11).
- KM 1.9.1 (`/mnt/data1/leechuck/km-work/rel191-assets/km-linux-x86_64/km`).
- Konclude v0.7.0-1138 (`~/konclude-build/Release/Konclude`, OWL/XML input made by ROBOT).
- Profile checkers: ROBOT 1.9.11 `validate-profile` (OWL API 4.x), and OWL API 5.1.9 `OWL2ELProfile`/`OWL2RLProfile` (`java/ProfileCheck.java`).
- Rule files read (not run): VLog `examples/rules/owl/rules`, SANSA `owl_rl.rules`, CogniPy `cls.owlrl.jena`, Apache Jena `owl-fb.rules`, fluree/db and cortexdb OWL RL code (raw GitHub files).
- Local corpus: 1,920 ORE-style ontologies in functional syntax (`.../kobayashi-marust/v150-corpus/files`); `~/ore2015` has only 2 files. The BioPortal copy (1,249 files) was not scanned (scan too slow, killed).

## PROF-1: no RL/RDF rule for qualified data max-cardinality  -> IMPLEMENTATIONS DIVERGE (constructed input only)
- Implementations (witness `prof1-rl-data-maxqc.ofn`, A subClassOf DataMaxCardinality(1 dp xsd:integer), a:A, dp 5 and 6):

| tool | version | result | matches spec text? |
|---|---|---|---|
| ROBOT/OWL API RL checker | 1.9.11; OWL API 5.1.9 | witness is in OWL 2 RL | yes (witness valid) |
| HermiT | 1.4.6 | inconsistent | Direct Semantics: yes |
| KM | 1.9.1 | inconsistent (`explain inconsistent`: entailed) | Direct Semantics: yes |
| Konclude | 0.7.0 | inconsistent | Direct Semantics: yes |
| owlrl (RL rules) | 7.6.2 | no error, nothing derived (also with RDFS+OWLRL) | yes (rules miss it); contradicts PR1 |
| control, unqualified `owl:maxCardinality 1`, owlrl | 7.6.2 | 5 sameAs 6 derived; error raised once `5 differentFrom 6` is added by hand (owlrl has no dt-diff for numeric literals, so even the control needs that help) | rule cls-maxc2 works |
| reasonable | 0.4.4 | no error | rules miss it |

- Rule sets: none of VLog, SANSA, CogniPy, Jena `owl-fb.rules`, owlrl, fluree, cortexdb mentions `owl:onDataRange`; all cls-maxqc rules need `owl:onClass` (grep of the fetched files). So every engine follows Tables 4-9 literally and has the gap. In owlrl the cause matches the defect: `owlrl/OWLRL.py` reads only `OWL.onClass` for `maxQualifiedCardinality`.
- Real data: the pattern `DataMaxCardinality(1 P DR)` (qualified, data range present) occurs in 8 of 1,920 corpus files, e.g. ore_ont_8666 (`endLifespanVersion xsd:dateTime`), ore_ont_8250 (`hasIPPort xsd:integer`), ore_ont_9899 (`qu:definitionURI xsd:string`), ore_ont_11357 (typon `dateEntered`). None of the 8 is an OWL 2 RL ontology under OWL API 5.1.9 (other violations), and I did not look for an actual inconsistency in them. So: pattern present, an RL-conformant real ontology that is hit was not found.
- Reports: GitHub issue search (4 queries) and web search found no report of this gap. GitHub code search was rate-limited after a few queries, so that search is partial.
- What implementers do: nothing; they implement the tables. Repair as in the audit: add cls-maxdqc rules with `owl:onDataRange` (the engines' existing cls-maxqc code only needs the type test `T(y, rdf:type, ?d)` replaced by a datatype test).

## PROF-2: prp-key fires on anonymous individuals  -> IMPLEMENTATIONS DIVERGE (constructed input only)
- Implementations (`prof2-rl-key-anonymous-premise.ofn`; conclusion `D(a)`; tested by adding `not D(a)` and checking consistency):

| tool | version | result | matches spec text? |
|---|---|---|---|
| owlrl | 7.6.2 | derives `_:b sameAs :a` and `:a a :D` (also for a named b) | follows RL rule; contradicts Direct Semantics, so contradicts PR1 |
| HermiT | 1.4.6 | consistent: D(a) not entailed (with named b: inconsistent) | Direct Semantics: yes |
| KM | 1.9.1 | not inconsistent (named b: inconsistent) | Direct Semantics: yes |
| reasonable | 0.4.4 | no sameAs even for a named b: prp-key not implemented | n/a |
| Konclude | 0.7.0 | hung (60 s, killed) on the anonymous-individual file; cause unknown, no result | not tested |

- Real data: no `HasKey(` axiom in the 1,920 corpus files (the 11 hits for "hasKey" are not key axioms), so the pattern does not occur there; no BioPortal scan.
- Reports: W3C public-owl-comments, Sept 2011 (https://lists.w3.org/Archives/Public/public-owl-comments/2011Sep/0000.html, read): an ontology with `HasKey(owl:Thing () (ex:p))` and an anonymous individual; Pellet says inconsistent, HermiT consistent, FaCT++ throws an exception; Motik's reply (Sept 2011/0001) says keys do not apply to blank nodes, per the NAMED condition. This is a real divergence among DL reasoners on the same cause (named versus anonymous in keys), not about RL rules. Also the 2009 WG mails cited in the audit.
- What implementers do: DL reasoners HermiT and KM follow the Direct Semantics (NAMED only); RL engines (owlrl, VLog's prp-key rule, which has no type guard) follow the rule literally. Repair: restrict PR1 to O1 without anonymous individuals, or guard prp-key. Openllet/Pellet was not run.

## PROF-3: EL range/chain restriction bypass through EquivalentObjectProperties  -> IMPLEMENTATIONS SILENTLY REPAIR
- Implementations (`prof3-el-range-equivalence.ofn`; control `prof3-control-bad.ofn` without the equivalence):

| tool | version | result | matches literal text? |
|---|---|---|---|
| ROBOT validate-profile EL | 1.9.11 | NOT in EL: "Last property in chain not in imposed data range" for range on :s2 | no (rejects; counts equivalence) |
| OWL API EL profile | 5.1.9 | not in EL, same message | no |
| both, control | same | not in EL | yes |
| HermiT | 1.4.6 | entails the subsumption (P and Q classified equivalent), for witness and control | semantics fine |
| ELK | in ROBOT 1.9.11 | does not derive it, for witness and control alike (cause not examined; not specific to the equivalence) | n/a |
| KM `profile` | 1.9.1 | reports `el_rbox_safe: true` for both witness and the plain bad control, so it is not an EL profile check of this restriction | not comparable |

- Real data: 6 corpus files contain chains, EquivalentObjectProperties and ObjectPropertyRange together (ore_ont_12955, 15695, 16630, 2012, 714, 7532). OWL API flags 4 of them (e.g. ore_ont_714, ore_ont_15695 with OBO RO ranges) for the range-chain rule; I did not determine whether any violation arises only through an equivalence. No case of the bypass found. No other checker (only the two OWL API versions) was available to test the literal reading.
- Reports: none found.
- What implementers do: OWL API counts EquivalentObjectProperties (and likely sub-property hierarchy) when deciding "range imposed on last chain property": exactly the repair (read 9.2.2 equivalence into 2.2.6).

## Not tested / could not obtain
- Openllet/Pellet (no Maven; release jar not a runnable bundle in time), RDF4J/GraphDB owl2-rl ruleset (file not found at guessed URL), RDFox, Oracle, Stardog, EYE, Nemo, VLog (rules read only, not run), Jena rules (no owl2-rl rule set; only read), Konclude on PROF-2.
- BioPortal scan, and any search beyond the local ORE-style corpus; GitHub code search for real RL ontologies (rate limit).
