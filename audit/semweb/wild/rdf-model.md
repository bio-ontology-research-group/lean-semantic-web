# In the wild: rdf-model

All runs on 2026-12-10, scratch in `/mnt/data2/leechuck/semweb-audit-scratch/rdf-model/wild/`; inputs, scripts and
captured outputs (small) in `semweb_ext/wild/rdf-model/{canon,dm,lang}/`.

## Tools tested (name, version, how obtained)

| Tool | Version | Obtained | Used for |
|---|---|---|---|
| pyoxigraph (`Dataset.canonicalize(RDFC_1_0)`) | 0.5.14 | pip in venv | RDFC-1.0, lang tags |
| rdf-canonize (JS, Digital Bazaar) | 5.0.0 | npm | RDFC-1.0 (also URDNA2015 option) |
| PyLD `jsonld.normalize` | 3.3.0 | pip | URDNA2015 (it rejects "RDFC-1.0") |
| Ruby rdf-normalize | 0.7.0 (rdf 3.3.4) | gem | `algorithm: :rdfc10` |
| Titanium RDFC (Java) | 4.1.1 (+ n-quads 2.2.0) | Maven Central jars | RDFC-1.0 |
| json-gold (Go) | 0.9.1 | go module | URDNA2015 |
| sophia_c14n (Rust) | 0.10.0 | crates.io | RDFC-1.0 (sha256) |
| rdflib | 7.2.1 | pip | lang tags; no dataset canonicalization (`to_canonical_graph` is graph-only, Carroll), so not usable on the quad witnesses |
| Apache Jena riot/arq | 4.10.0, 5.2.0, 6.3.0 | apache archive tarballs | lang tags |
| RDF4J (Rio + MemoryStore) | 5.1.4 | Maven Central via maven 3.9.9 | lang tags |
| N3.js | 2.13.12 | npm | lang tags |
| Ontop CLI (`bootstrap`, `materialize`, H2 2.2.224) | 5.5.0 | GitHub release zip | Direct-Mapping-like default mapping |
| RDF::RDB2RDF DirectMapping (Perl, SQLite) | 0.008 | cpanm local-lib | Direct Mapping |
| W3C RDB2RDF test cases + implementation report | 2012 | w3.org | test expectations, results |

## RDFMODEL-4: RDFC-1.0 gives different canonical forms to isomorphic datasets -> IMPLEMENTATIONS DIVERGE (constructed input only)

Method: each witness was written as N-Quads; 100 copies per witness with random bijective blank-node relabelling
and random quad order (`canon/gen.py`, seed 1); every copy canonicalized; output lines sorted and SHA-256 hashed;
count of distinct hashes. A control (triangle of blank nodes plus a named-graph quad) is included.

| Tool | issue233 witness | Champin minimal | Hafeok IRI-graph | control |
|---|---|---|---|---|
| pyoxigraph 0.5.14 | 2 forms (53/47) | 2 | 2 | 1 |
| rdf-canonize 5.0.0, default | rejects as "poison" (Maximum deep iterations exceeded) | rejects | 2 forms | rejects (!) |
| rdf-canonize 5.0.0, `maxWorkFactor: Infinity` | 2 forms | 2 | 2 | 1 |
| Ruby rdf-normalize 0.7.0 | 2 | 2 | 2 | 1 |
| PyLD 3.3.0 (URDNA2015) | 2 | 2 | 2 | 1 |
| Titanium RDFC 4.1.1 | 2 | 2 | 2 | 1 |
| json-gold 0.9.1 (URDNA2015) | 2 | 2 | 2 | 1 |
| sophia_c14n 0.10.0 | 2 | 2 | 2 | 1 |
| rdflib 7.2.1 | not applicable (no quad canonicalization) | | | |

Matches spec text? No: RDFC-1.0 s3.1 says isomorphic datasets give the same result; seven of seven runnable
implementations break that on the three witnesses (rdf-canonize only when its work limit is lifted).
Two further findings from the same runs:
- Cross-implementation disagreement, not just instability. On the issue-233 witness the output hashes fall into
  two families of two forms each: {pyoxigraph, rdf-canonize, Ruby} give `a750e4cc7525`/`4436854d1881`;
  {PyLD, Titanium, json-gold, sophia} give `514eb846fbf6`/`70446a5a207d` (they label the ground-subject node
  c14n1 where the first family says c14n2). On Champin's and Hafeok's witnesses all implementations produce the
  same two forms (`93d2284e1ce1`/`ae14c276f61a`; `06a7c5d7d016`/`51debfd09f2b`). The control gives the
  same single hash everywhere (`b36982b01cbd`). So for the tie in issue-233 even the set of outputs depends on the
  implementation. (The issue lists only two forms for pyoxigraph/Varve; dotNetRDF, not run, gave a third.)
- rdf-canonize's default `maxWorkFactor=1` rejects both witnesses 233 and Champin (and my benign control, which
  is a 3-cycle of blank nodes): it refuses instead of giving a wrong answer, but for an unrelated reason (the poison
  guard counts tied nodes). It does not catch the Hafeok IRI-graph witness, which gets 2 forms by default.
- The split is roughly 50/50 depending only on input order and labels (e.g. 53/47, 49/51), as expected for a tie
  broken by input order.

Prevalence (`canon/sweep.py`, pyoxigraph, 2,000 random datasets per row, each canonicalized after 8 random
relabellings; 4-6 blank nodes, 5-9 quads):

| Graph names | datasets with more than one canonical form |
|---|---|
| default graph only (triples) | 0 of 6,000 |
| IRI graph name or default | 2 of 6,000 (0.03%) |
| blank-node graph name or default | 0 of 6,000 |

So triple-only data (the whole VC / JSON-LD / Turtle world) never triggered it; it needs named graphs in a
particular symmetric shape.
- Real data with the pattern: none found. I had no corpus of real quads with blank graph names; `~/ore2015` is
  an empty sample directory. Pattern exists only in the constructed witnesses (Varve property test, Champin's
  minimal example, Hafeok's IRI-graph example). Champin himself writes the graphs are "very corner-case-ish, and
  will not occur in the wild" (w3c/rdf-canon#233, comment 1 Nov 2026).
- Reports: w3c/rdf-canon#233 (open, ErratumRaised): reported by an implementer from a property-based test
  (Varve), confirmed as a spec bug by P.-A. Champin, who also reproduced it in Sophia and YoucTagh (which prints a
  hash-clash warning). Impact discussion in the issue is limited to "Data Integrity signatures"; no VC-ecosystem
  issue (w3c/vc-data-integrity, digitalbazaar/rdf-canonize) mentioning it was found by `gh search issues`.
  Consequence if hit: two signers/verifiers using different libraries, or the same library with different input
  order, canonicalize the same dataset differently, so a signature fails to verify. Not shown on any real credential.
- What implementers do: Titanium/pyld/json-gold/sophia/oxigraph/ruby all follow the text and leave the tie to
  input order; YoucTagh warns on a duplicate hash; rdf-canonize aborts via its work limit. Repair options named by
  Champin in the issue: detect duplicate n-degree hashes in step 5.3 and reject as poison (non-breaking), or add
  the reference node position / full quad (including graph name) to s4.7.3 (changes outputs, for RDFC 2.0).
  Hafeok's note that the graph name is also dropped should be part of any repair.
- Verdict note: borderline between this verdict and WRONG ANSWERS IN THE WILD. A developer report exists, but its
  inputs come from a generated test, not from a real dataset.

## RDFMODEL-5: language-tag case in RDF 1.1 -> WRONG ANSWERS IN THE WILD (implementations disagree; reports exist)

Input (`lang/lang.nt`, `lang/lang.ttl`): `<s> <p> "a"@en , "a"@EN`.

| Tool | version | triples | note |
|---|---|---|---|
| rdflib | 7.2.1 | 1 | lower-cases; `ASK {?s ?p "a"@EN}` true |
| pyoxigraph | 0.5.14 | 1 | lower-cases; COUNT 1 |
| N3.js | 2.13.12 | 1 | lower-cases (language 'en' for both) |
| RDF4J (Rio, MemoryStore) | 5.1.4 | 1 | lower-cases |
| Jena | 4.10.0 | 2 | keeps case: LANG() gives "EN" and "en"; COUNT 2 |
| Jena | 5.2.0 / 6.3.0 | 1 | now lower-cases (riot output prints `@en` twice; COUNT 1) |

So Jena up to 4.x and the other four disagree on the triple count, and Jena changed in 5.x. RDF 1.1 permits both
("MAY be converted to lower case"), so every row matches the spec text; the defect is that the text allows both.
Canonical form of `_:b <p> "a"@EN . _:c <p> "a"@en .` under RDFC-1.0: pyoxigraph and Ruby rdf-normalize print both
as `"a"@en` (and give one hash for the two spellings); PyLD, rdf-canonize and Titanium keep `@EN` and `@en`,
so their hashes differ from the first group (`lang/lang_results.txt`). This reaches signatures.
- Real data: not searched for mixed-case duplicates in a corpus; no corpus available. The pattern (tags such as
  `en-GB`, `zh-Hans` next to lower-case spelling) is ordinary in real data.
- Reports (read): apache/jena#2039 (Oct 2023, A. Seaborne): "The issue has come to prominence because of work
  on RDF canonicalization ... Signing and Verifiable Credentials ... rely on RCH. So syntax matters, not the value.
  Jena5 will switch to normalized language tags. Data should be reloaded to be safe." apache/jena#2125 (dup).
  eclipse-rdf4j/rdf4j#478 (Sesame 2.8 lower-cased; Sesame 4+ preserves; user wanted `en-US` kept) and #6553
  (Dec 2026, make LANG() casing configurable). w3c/rdf-canon#155 ("it is not clear whether `"foo"@en` and
  `"foo"@EN` are expected to be represented differently or identically in canonical N-Quads (but a few
  implementations I have tested represent them both as `"foo"@en`)", G. Kellogg: wait for RDF 1.2).
- What implementers do: converge on lower-casing at parse time (Jena 5, RDF4J, rdflib, Oxigraph, N3.js), which is
  the RDF 1.2 rule (tags compare case-insensitively, canonical form lower-case).

## RDFMODEL-1: Direct Mapping, informative Appendix A, duplicate rows / `table(r)` -> IMPLEMENTATIONS DIVERGE (constructed input only)

Witness: `T(a INT)` with row (1) twice (`dm/w1_dup.sql`); twin tables `T1(a)`, `T2(a)` each with (1) (`dm/w1b_twin.sql`).
Normative s3 and the W3C test suite expect one blank node per row.
- W3C test suite (read from https://www.w3.org/2001/sw/rdb2rdf/test-cases/): DirectGraphTC0005 (D005: three rows,
  two identical, no PK; expected graph has three distinct blank nodes `_:a`, `_:b`, `_:c`) and DirectGraphTC0012
  (D012, two tables, duplicates, no PK; six blank nodes).
- Implementation report (https://www.w3.org/TR/rdb2rdf-implementations/, 14 Aug 2012), DM table: TC0005 and
  TC0012 `failed` for D2RQ (HSQLDB), `passed` for XSPARQL (MySQL, PostgreSQL), ultrawrap, SWObjects (three DBs),
  RDF-RDB2RDF (PostgreSQL, SQLite), db2triples (MySQL, PostgreSQL).
- D2RQ's deviation is deliberate (d2rq/d2rq#135, R. Cyganiak, 22 Jun 2012): "we support the Direct Mapping only as
  an R2RML default mapping ... not required to preserve duplicate rows in tables without primary keys, because
  R2RML cannot express such mappings. This is why 5 and 12 fail." Issue #74 also points to RDB2RDF WG tracker ISSUE-79
  where he argued the spec should change.
- Run by me:

| Tool | version | `T` with duplicate row (1),(1) | matches s3? |
|---|---|---|---|
| Ontop `bootstrap` + `materialize` (H2) | 5.5.0 | mapping subject is `_:ontop-bnode-1{a}`, a blank node built from the cell values; output has one `a <T>` triple and one `T#a 1` triple (not two of each), i.e. the duplicate rows merge | no (and Ontop's bootstrap is not claimed to be the Direct Mapping) |
| RDF::RDB2RDF DirectMapping (SQLite) | 0.008 | two distinct blank nodes, each typed `T` with `T#a 1` | yes |
| Twin tables, Ontop | 5.5.0 | separate nodes typed T1 / T2 | n/a (no clash because blank nodes are per mapping) |
| Twin tables, RDF::RDB2RDF | 0.008 | separate nodes | n/a |

The Appendix A "value reading" (merge) therefore exists as real behaviour (D2RQ, Ontop), but nobody reads Appendix A
as the algorithm; it is a deliberate engineering choice (R2RML cannot express the occurrence-indexed node). The
`table(r)` ill-typing (twin tables) has no implementation effect.
- Real data: not searched (needs real keyless tables). The suite's own D005/D012 are the only cases.
- What implementers do: skip normative behaviour when their engine cannot express it (R2RML-based engines).

## RDFMODEL-2: Appendix A drops literal triples for unary foreign-key columns -> NO PRACTICAL EFFECT FOUND

No implementation follows Appendix A here. Witness `dm/w2_fk.sql` (People/Addresses plus Student with FK=PK).
- Ontop 5.5.0 materialize: `<People/ID=7> <People#addr> 18`, `<People/ID=7> <People#ref-addr> <Addresses/ID=18>`
  and `<Student/ID=7> <Student#ref-ID> <People/ID=7>` all present, i.e. s3, not Appendix A (`dm/w2_fk.mat.ttl`).
- W3C test DirectGraphTC0009 (single-column FK Student.Sport -> Sport.ID) expects both
  `<Student/ID=10> <Student#Sport> 100` and `<Student#ref-Sport> <Sport/ID=100>`: the suite follows s3.
- RDF::RDB2RDF 0.008 on SQLite crashes on foreign keys ("prepare failed: near FROM", DirectMapping.pm line 411),
  a tool bug unrelated to this defect; not counted.
- D2RQ (`--w3c`), db2triples, ultrawrap: passed TC0009 in the 2012 report (read), not re-run.
- Reports: none found for Appendix A.

## RDFMODEL-3: literal and reference property IRIs coincide (`ref-addr`) -> IMPLEMENTATIONS DIVERGE (constructed input only)

Witness `dm/w3_clash.sql`: `T(ID PK, addr INT REFERENCES U, "ref-addr" INT)`, T(1,5,9), U(5).
- Ontop 5.5.0 `bootstrap` generates both `T#ref-addr` as object property (from the FK) and as data property (from the
  column) with the same IRI; `materialize` then fails with `MappingOntologyMismatchException: http://ex.org/T#ref-addr is
  declared as an object property in the ontology, but is used as a data property in the triplesMap` (`dm/w3_clash.obda`).
  Cause matches the defect (same IRI for two property kinds). Ontop's bootstrap is not the W3C Direct Mapping, but it
  uses the same naming scheme, so this shows the practical outcome: a tool that checks property kinds fails.
  Tools that do not type-check (RDF::RDB2RDF) would just emit both triples; not runnable here (crashes on FKs).
- Real data with a column named `ref-<other column>` next to a foreign key: not found. `gh search code` for
  `"ref-` in `.sql` files returned only fuzzy matches (not checked individually), so treat as not found.
- Reports: none found (searched ontop/ontop and d2rq/d2rq issues for the clash and for MappingOntologyMismatch).

## Not tested / could not obtain
- D2RQ `generate-mapping --w3c`: no release binary on GitHub or d2rq.org (404); not built from source. Evidence
  taken from the 2012 report and d2rq issues #74/#135.
- db2triples (Maven 2.2) and ultrawrap, XSPARQL, SWObjects: not run (MySQL/PostgreSQL drivers, or not available).
- morph-kgc (installed 2.10.0) has no default Direct Mapping; pip `rdb2rdf` 0.1.3 ("PyRDB2RDF") contains only a stub
  module. Neither is a Direct Mapping implementation.
- dotNetRDF, Varve, YoucTagh, Comunica/jsonld.js canonicalization: not run (no .NET; others skipped); their results
  are quoted from issue #233 only.
- rdflib RDFC: none exists; its graph canonicalization is a different algorithm and works on graphs only.
- No real-data corpus with named graphs and blank nodes was available, so RDFMODEL-4 has no real-data count
  beyond the random sweep.
- RDF 1.1 language tags: Oxigraph tested through pyoxigraph only (not the CLI); no real mixed-case corpus scanned.
