# In the wild: shacl

Scripts, inputs and captured outputs: `semweb_ext/wild/shacl/` (run scripts `run_*.sh`, `run_rudof.py`, `js/`-scripts, `out/*.txt`).
Scratch installs: `/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/`.
All SHACL-1/2/3 witnesses are the auditor's files in `semweb_ext/cases/shacl/`. I added `datatype-multi-*.ttl` (11 literal/datatype pairs) and `zero-length-control-shapes.ttl` / `zero-length-present-shapes.ttl` (controls) in `semweb_ext/wild/shacl/`; `tests.txt` lists the runs.

## Tools tested (name, version, how obtained)

| Tool | Version | How |
|---|---|---|
| pySHACL (rdflib 7.6.0) | 0.40.2 | pip, venv |
| Apache Jena SHACL (`bin/shacl validate`) | 6.3.0 | Maven Central `apache-jena-6.3.0.tar.gz` |
| TopBraid SHACL (`org.topbraid:shacl`, `ValidationUtil.validateModel`, Jena 6.0.0 inside) | 1.5.0 | Maven (own Maven 3.9.9), small Java driver `TB.java` |
| RDF4J ShaclSail | 5.3.2 | Maven, driver `R4.java`; data loaded first (validation off), then shapes added in a transaction that validates |
| rdf-validate-shacl (Zazuko) | 0.7.0 | npm |
| rudof (`pyrudof`) | 0.3.43, modes Native and Sparql | pip |
| Corese `corese-command validate` | 4.6.2 | Maven standalone jar |

Not tested: shacl-js (TopQuadrant) and dotNetRDF (not trivial; shacl-js is an old pre-W3C-final engine with its own bug list, not run). RDF4J's standalone "validator" is the same ShaclSail code.

## SHACL-1: "recursive shape" misses the sibling dependency -> IMPLEMENTATIONS DIVERGE (constructed input only)

Witness data `ex:x ex:p ex:x`. "Liar" = no consistent reading (spec fixes no result); "truth" = two consistent readings. `conf` = reported `sh:conforms`.

| Test | pySHACL 0.40.2 | Jena 6.3.0 | TopBraid 1.5.0 | RDF4J 5.3.2 | rdf-validate-shacl 0.7.0 | Corese 4.6.2 | rudof 0.3.43 |
|---|---|---|---|---|---|---|---|
| liar (sibling = P itself) | error "Validation path too deep!" | StackOverflowError | conf true | conf true | RangeError (stack) | conf true | refuses: "negative cycles (non-stratified): [ex:P]" |
| truth-teller | error (path too deep) | StackOverflowError | conf false | conf false | stack error | conf false | refuses (non-stratified) |
| variant liar (no shape own sibling) | conf true + ShapeRecursionWarning | StackOverflowError | conf false ("Less than 1 values have shape ex:Q") | conf true | stack error | conf true | refuses: cycle [ex:N, ex:P] |
| variant truth-teller | conf true + warning | StackOverflowError | conf true | conf false | stack error | conf false | refuses: cycle [ex:N, ex:P] |

- Spec contradiction: by the spec these graphs have no recursive shape, so a result must exist. Three of seven engines give no answer (stack overflow or "too deep") on at least one witness: Jena and rdf-validate-shacl on all four, pySHACL on the first two; rudof refuses all four, with an unbounded recursion through sibling checking (Jena trace: `QualifiedValueShape.conformsSiblings -> conforms -> ValidationProc.execValidateShape -> ...`).
- Disagreement: on the variant truth-teller TopBraid and pySHACL say conforms, RDF4J and Corese say violation (both are legitimate fixpoints). On the variant liar, which has no fixpoint at all, TopBraid says violation while pySHACL, RDF4J and Corese say conforms. So the answer depends on the engine, as predicted.
- rudof is the one engine that implements the repair: it builds a dependency graph that includes sibling edges (negative edges) and rejects the shapes graph up front.
- Caveat on RDF4J: shapes-first loading gave a violation only because the empty data violated qualifiedMinCount 1; data-first (the table) is the meaningful run.

Real data with the pattern:
- `sh:qualifiedValueShapesDisjoint` is used in real shapes, but not in a self-dependent way. GitHub code search (`gh search code`, which returns at most 100 hits per query; GitHub's `total_count` estimate for the term is about 1,600 files) gave 190 distinct files in 88 repos over several extension-filtered queries. I downloaded the 111 RDF-syntax files and parsed them with rdflib (`analyze_qvsd.py`, output `out/qvsd-analysis.txt`): 27 files (2 failed to parse) contain 60 shapes with `sh:qualifiedValueShapesDisjoint true`, 53 of them with at least one sibling. I computed for each whether it is on a cycle of "refers" (spec definition) and on a cycle of "refers plus sibling edges": 0 on both. 
- Real (non-test-suite) users: BrickSchema/Brick `bricksrc/root_class_shapes.ttl` (DDAHU must have exactly one Hot_Deck and one Cold_Deck, https://github.com/BrickSchema/Brick), IATA-Cargo/ONE-Record air/house waybill SHACL shapes (4 and 3 disjoint shapes), Informasjonsforvaltning/skos-ap-no-begrep (4), sp4plm/SPLM `shacl_reqs.ttl` (4), lreis2415/geovalidator, Music-Metadata-Tools/MerMEId-MeLODy `configuration/letter.shacl`, smart-data-models Brick-1.3.0 shapes. Siblings there are plain class/nodeKind checks; none refers back.
- So the defect is not triggered by any real shapes graph found. Limit: GitHub search is capped at 100 results per query and I downloaded about 6% of the roughly 1,600 matching files.

Reports:
- rudof issue #930 (https://github.com/rudof-project/rudof/issues/930, opened 1 Nov 2026, closed 2 Nov, "Released in 0.3.36"): "The sibling shapes of `sh:qualifiedValueShapesDisjoint` get no edge ... A cycle that runs only through a sibling (graph 3) ... is missed even with `recursion_semantics = none`". Graph 3 there is `:Q1 ... qualifiedValueShapesDisjoint true`, `:Q2 sh:qualifiedValueShape :X`, `:X sh:property :Q1`, which is the shape of our variant witness. Independent discovery by an implementer of the same gap; fixed. The reporter found it by analysing the code, not from user shapes.
- Apache Jena #4511 (open, 7 Dec 2026): NPE in disjoint-sibling validation with a shared property shape (a different bug, shows sibling code is lightly exercised). RDF4J #2858 "SHACL - complete qualified value shapes implementation" (open). pySHACL #213 and #164 (closed) are qualified-value-shape issues unrelated to recursion.
- W3C data-shapes #47, #92 (siblings semantics, closed), #1199 and #565 (recursion, open) do not mention the sibling/recursion gap (as the audit already found).

What implementers do (useful for a repair): rudof's rule is the simplest repair: add an edge from P to each of its sibling shapes (as a negative edge) in the "refers" graph, then apply the ordinary recursion test. Engines without such a test recurse until the stack is exhausted (Jena, rdf-validate-shacl, pySHACL's depth limit).

## SHACL-2: zero-length path at a focus node absent from the data graph -> IMPLEMENTATIONS DIVERGE FROM THE SPEC TEXT, AGREE WITH EACH OTHER (constructed input only)

Shapes: `sh:targetNode ex:a`, path `sh:zeroOrMorePath ex:p`, `sh:minCount 1`; data `ex:b ex:p ex:c` (`ex:a` not in data). Control: same with plain path `ex:p` (must give a violation). Second control: target `ex:b` (present in data) with path `ex:q*` where `ex:q` does not occur.

| Engine | star path, absent target | plain path control | star path, present target |
|---|---|---|---|
| pySHACL, Jena, TopBraid, RDF4J, rdf-validate-shacl, Corese, rudof (Native and Sparql) | conforms (focus node itself is the value) | violation | conforms |

- All seven engines (eight configurations) give the same answer, "conforms", which differs from the literal 1.1 + 3.7 reading (empty value-node set, so minCount 1 violated) but is the intuitive reading (path evaluated from the focus node, zero-length step returns the focus node). No divergence between engines; they all deviate from the literal text in the same way. The controls show the test input is sound (violation is reported for the plain path in every engine).
- Real data: GitHub code search for `sh:zeroOrMorePath` (about 1,600 files by GitHub's estimate, I downloaded 32 RDF files from the first 100 hits; `analyze_zero.py`): 13 files contain star/optional paths in a property shape; 0 of those shapes sit under a node shape with `sh:targetNode`. All 13 are SHACL-SHACL copies, dash.ttl, or the RML shapes, which use class targets. So no real use of the pattern found (zero-length path + `sh:targetNode` + target not in data). Multi-term queries (`sh:zeroOrMorePath sh:targetNode`) return nothing in `gh search code`, so this is a weak negative.
- Reports: nothing found on the trackers for the absent-target case (pySHACL #129/#130/#342, RDF4J #5130 are about missing support or path order). W3C test `path-zeroOrMore-001` has `ex:InvalidResource1 rdf:type rdfs:Resource` in the data, so every target occurs in the data graph (the audit's claim confirmed by reading the test file).
- Verdict choice: the engines do not disagree with each other, so this is a spec-text problem rather than an implementation problem. In the brief's terms it is closest to IMPLEMENTATIONS SILENTLY REPAIR: every tested engine deviates from the literal text in the same, sensible direction.

What implementers do: evaluate the path from the focus node; zero-length returns the focus node even if it is not in the data graph. Repair: say so in 3.7 (value nodes of a path from focus node f include f for zero-length paths), and require focus nodes need not occur in the data graph.

## SHACL-3: sh:datatype and ill-typed literals outside SPARQL's operand list -> IMPLEMENTATIONS DIVERGE (constructed input only; the datatypes are very common in real shapes and related user reports exist)

Test (`datatype-multi-*`): one focus node, one property per literal, `sh:datatype` = the literal's own datatype. "flag" means a violation reported.

| Literal | pySHACL | Jena | TopBraid | RDF4J | rdf-validate-shacl | Corese | rudof (both modes) |
|---|---|---|---|---|---|---|---|
| "2017-02-30"^^xsd:date | flag | flag | flag | flag | accept | flag | accept |
| "hello"^^xsd:date | flag | flag | flag | flag | flag | flag | accept |
| "2017-02-30T00:00:00"^^xsd:dateTime | flag | flag | flag | flag | accept | flag | flag |
| "25:00:00"^^xsd:time | flag | flag | flag | flag | accept | flag | accept |
| "2017-13"^^xsd:gYearMonth | accept | flag | flag | flag | accept | flag | accept |
| "P1X"^^xsd:duration | flag | flag | flag | flag | flag | flag | accept |
| "http://a b"^^xsd:anyURI | accept | accept | accept | flag | accept | accept | accept |
| "abc"^^xsd:integer | flag | flag | flag | flag | flag | flag | flag |
| "300"^^xsd:byte | flag | flag | flag | flag | flag | flag | flag |
| "yes"^^xsd:boolean | flag | flag | flag | flag | flag | flag | flag |
| "1,5"^^xsd:decimal | flag | flag | flag | flag | flag | flag | flag |
| "2017-02-28"^^xsd:date (valid control) | accept | accept | accept | accept | accept | accept | accept |

(Single-witness `datatype-date` run: pySHACL 2 violations, Jena 2, TopBraid 2, RDF4J 2, Corese violation, rdf-validate-shacl 1 (only "hello"), rudof conforms. Jena and pySHACL also print a parser warning "Lexical form '2017-02-30' not valid for datatype XSD date".)

- Result: the three readings of the spec text all occur. rudof implements the literal 17.1 reading (only core numeric/boolean/dateTime types: "2017-02-30" date accepted, but dateTime "2017-02-30T..." rejected; duration, time, date not checked). Most engines check every datatype they can parse (extended reading). rdf-validate-shacl checks only a regex-like lexical form and accepts calendar-impossible dates (2017-02-30, 25:00:00) but rejects "hello". So a data graph with `"2017-02-30"^^xsd:date` conforms in rdf-validate-shacl and rudof and fails in five other engines; "2017-13"^^xsd:gYearMonth fails in four engines and passes in pySHACL, rdf-validate-shacl and rudof.
- Real data: `sh:datatype xsd:date` appears in about 9,800 files on GitHub, `xsd:dateTime` about 6,400, `xsd:anyURI` about 4,300, `xsd:gYear` about 1,300, `xsd:duration` about 830, `xsd:time` about 350 (GitHub code-search `total_count`, 10 Dec 2026, an estimate). So the non-core datatypes are very common in shapes. I did not look for real data graphs that contain ill-formed date literals; the defect needs them to show up, and the pattern is only demonstrated on the constructed literals.
- Reports (user/developer):
  - RDF4J #4149 (closed, 2022): "SHACL validation should check ill-typed literals (as specified by SPARQL 1.1)": a user report where ShaclSail accepted an ill-typed `xsd:integer`; fixed. That shows users expect ill-typed literals to fail the datatype check.
  - TopQuadrant/shacl #10 (closed, 2017): `"0000"^^xsd:gYear` rejected as ill-typed (XSD 1.0 vs 1.1 year zero): an engine rejecting a datatype outside the SPARQL list by its own datatype parser.
  - pySHACL #151 (open, 2022): xsd:date/xsd:dateTime validation question, a user surprised that a value of the wrong lexical type passes.
  - W3C test `datatype-ill-formed` covers `"300"^^xsd:byte` and `"c"^^xsd:byte` only; no non-SPARQL datatype test (read the test files in w3c/data-shapes `gh-pages`).
  - SHACL WG #142 and #1298 (known to the audit) touch integers only.
- Verdict note: no real data graph with an ill-formed non-core literal was found (not searched for), so the divergence is shown only on constructed literals. The tracker reports above show users do rely on ill-typed literals being rejected.

What implementers do (useful for a repair): the dominant choice is "check lexical validity for every datatype the processor knows" (Jena, TopBraid, RDF4J, Corese, pySHACL for most). A repair is to say: a literal matches the datatype if its datatype IRI is equal and the lexical form is in the lexical space of the datatype whenever the processor knows the datatype (and which XSD 1.0/1.1 version), with a list for the minimum set (e.g. all XSD built-ins).

## SHACL-4: sequence path mapping has no base case (editorial) -> NOT TESTED

Editorial slip; I ran no sequence-path test and read no tracker report on it. (The W3C suite has sequence-path tests, not run by me.)

## Not tested / could not obtain

- shacl-js (TopQuadrant) and dotNetRDF not run (not cheap; shacl-js is superseded).
- W3C implementation report not read in detail; I only read the relevant test files (datatype-ill-formed, path-zeroOrMore-001, qualifiedValueShapesDisjoint tests exist).
- Real data graphs with ill-formed non-core literals not searched for.
- GitHub code search is capped at 100 results/query and rate-limited, so the real-data counts are samples (111 and 32 files).
- Mailing lists and Stack Overflow not searched (GitHub trackers only).
