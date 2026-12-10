# In the wild: rif

Scope note. No RIF-PRD engine could be run: none of the RIF implementations listed by the W3C
(SILK, OntoBroker, fuxi, riftr, Eye/RIF translator, JRules, Oracle OBR, RIF4J+IRIS, RIFle) is
available as a working binary today (see the last section). RIF-1 was therefore tested on the
*analogous question* in engines that do run: a fact with `"01"^^xsd:integer`, a rule or pattern
asking for `"1"^^xsd:integer`. That shows what implementers do with value-versus-spelling; it does
not show that a RIF engine exchanges documents wrongly. Test inputs, scripts and captured output:
`semweb_ext/wild/rif/` (see `RUN.md.txt` there). Tools live under
`/mnt/data2/leechuck/semweb-audit-scratch/rif/wild/`.

## Tools tested (name, version, how obtained)

| Tool | Version | How obtained |
|---|---|---|
| Apache Jena (ARQ, rule reasoner, TDB2, RIOT) | 6.3.0 | release tarball from Maven Central (`org/apache/jena/apache-jena/6.3.0`), Java 21 |
| Eclipse RDF4J (MemoryStore, SPARQL) | 5.3.2 | Eclipse SDK zip (6.1.0 needs Java 25, so not used) |
| rdflib | 7.6.0 | `uv pip install` in a venv |
| pyoxigraph (Oxigraph) | 0.5.14 | same venv |
| owlrl (OWL-RL closure over rdflib) | 7.6.2 | same venv |
| pySHACL | 0.40.2 | same venv |
| EYE (SWI-Prolog/WASM build, N3) via eye-js | npm `eyereasoner` 21.1.28 (swipl-wasm 7.0.10) | `npm i` |
| Nemo (Datalog) | `nmo` 0.10.1 | GitHub release binary (knowsys/nemo) |
| riftr (RIF Core/BLD in Python 2 + SWI-Prolog) | git `bc4bb00` (2010-06-18) | source only, cloned from GitHub; needs Python 2 and swipl, not available |
| FuXi (RIF Core to Rete, Python) | git `29b6d7b` (2015-08-01) | source only |
| RIF4J (+ IRIS) | 0.3.1 jars (2010-12) | SourceForge; IRIS jar not obtainable, bytecode read with `javap` only |

Not tested because not obtainable: SILK, OntoBroker, IBM JRules/ODM, Oracle OBR, VampirePrime,
Drools translators, Jena RIF support (none exists in Jena 6.3.0), RIFle (not tried), RDF4J SPIN
(removed from current RDF4J; SPIN-era releases not tried), TopBraid.

## RIF-1: RIF-PRD matches constants by spelling, BLD/Core by value  -> IMPLEMENTATIONS DIVERGE (constructed input only)

The divergence is real for the analogous question; RIF engines themselves were not run, and no
W3C test or public RIF document contains the pattern.

Test: `data.ttl` = `ex:s ex:p "01"^^xsd:integer`; ask for `"1"^^xsd:integer` as a triple pattern
or rule body (the PRD reading of RIF-1 is "match by spelling", the BLD reading is "match by value").
"Spelling" means the engine keeps `01` and does not match `1`; "value" means it matches.

- Implementations (what was run):

| Tool (version) | Result on `"01"` fact vs `"1"` pattern/rule | Matches by | Matches PRD text (spelling) or BLD (value)? |
|---|---|---|---|
| Jena 6.3.0, `ModelFactory.createDefaultModel()` (graph class `GraphMemValue`): find/contains, ARQ BGP, and forward and backward rules `(?x ex:p '1'^^xsd:integer) -> ...` | matches; rule fires | value | BLD-like |
| Jena 6.3.0, same data in a `GraphMemFast` / "same term" graph and in `DatasetFactory.create()` (DatasetGraphInMemory) | no match; rule over a same-term-graph Model does not fire; `ASK{ex:s ex:p 1}` false | spelling | PRD-like |
| Jena 6.3.0 TDB2 in-memory | matches; stored and returned as `"1"` (spelling lost on load) | value (by canonicalising on store) | BLD-like |
| Jena rule builtins `equal(?v,1)`, `ge/le` | fire | value | BLD-like |
| Jena, `"+1"^^xsd:decimal` vs `'1'^^xsd:decimal`, and `"1"^^xsd:integer` vs `'1.0'^^xsd:decimal` | all match (also an integer-1 pattern matches a decimal `+1`) | value across datatypes | BLD-like (integer and decimal share a value space in RIF too) |
| RDF4J 5.3.2 MemoryStore SPARQL (programmatic add and Turtle parse) | pattern `1` or `"1"^^xsd:integer`: false; pattern `"01"^^xsd:integer`: true; `FILTER(?x=1)` true; `sameTerm` false; CONSTRUCT-as-rule with `"1"` derives 0 triples | spelling in patterns, value in `=` | PRD-like for atoms, BLD-like for `=`; the same split as PRD 2.2.1 (equality by value, atoms by membership) |
| rdflib 7.6.0 with `NORMALIZE_LITERALS=False` | pattern `"1"`/`1`: false; `"01"`: true; `FILTER(?x=1)` true; `sameTerm` false; `"+1"^^decimal` vs `"1"^^decimal`: false | spelling | PRD-like |
| rdflib 7.6.0 default | the literal is rewritten to `"1"` when the Literal is created or parsed, so `"01"` never exists; everything matches | value, by normalising on input | BLD-like (silent repair) |
| pyoxigraph 0.5.14 | `Literal("01")` is accepted but the store holds `"1"^^xsd:integer`; patterns `1` and `"01"` both match; `"+1"^^decimal` stored as `"1"` | value, by canonicalising on store | BLD-like (silent repair) |
| owlrl 7.6.2 (OWL 2 RL closure), `ex:C owl:equivalentClass [onProperty ex:p; hasValue "1"^^xsd:integer]`, fact `"01"` | with rdflib normalisation off: `ex:s a ex:C` NOT derived, with or without `datatype_axioms`; with default rdflib normalisation: derived | spelling unless rdflib rewrote the literal | OWL 2 RL has the datatype-equality rule (dt-eq) for such literals; owlrl does not apply it to this input, so it deviates from OWL 2 RL, not just from RIF |
| pySHACL 0.40.2, `sh:hasValue "1"^^xsd:integer` / `sh:in` on data `"01"` (normalisation off) | violation (no match) | spelling | not a rule engine; SHACL specifies term equality, so this is correct |
| EYE (eye-js 21.1.28) | the fact `"01"^^xsd:integer`, `"+1"^^xsd:integer`, bare `01` are all rewritten to `1` at parse; a body with bare `1` matches all of them; a body with the quoted form `"1"^^xsd:integer` matches nothing, not even a fact written as `"1"^^xsd:integer` (control run, see `eye_out.txt`); `"1.0"^^xsd:decimal` matches its own spelling and `math:equalTo 1` | value for bare numerals, via canonicalising; quoted typed numerals in rule bodies behave as a different term | BLD-like for numerals; the quoted-form result looks like an EYE quirk, not evidence for RIF-1 |
| Nemo 0.10.1, turtle import then rules with `"1"^^xsd:integer`, `1`, `"01"^^xsd:integer` | all three match; import stores integer 1 | value (native integers) | BLD-like |

  Conclusion for the tested engines: the field splits. Engines that parse numerals into native values
  (Nemo, EYE, Oxigraph, TDB2, rdflib default, legacy Jena in-memory graph) behave like BLD; engines
  that keep the term as written (RDF4J, rdflib with normalisation off, Jena's newer same-term graphs,
  owlrl on un-normalised input) behave like PRD 2.2.1. A single product can do both (Jena: value in
  `GraphMemValue`, term in `GraphMemFast`; RDF4J: term in patterns, value in `=`).

- Source reading of RIF-era engines (not run):
  - riftr (`src/riftr/prolognode.py`): `IntValue.__init__` sets `self.value = int(lexrep)`, so integer
    constants are compared by value (BLD-like).
  - RIF4J 0.3.1 (`rif4j-iris-0.3.1.jar`, class `RifToIrisConstantMapper`, `javap -c`): constants are
    built with IRIS `CanonicalFactory.createTerm(type, text)`, i.e. typed IRIS terms (value-based).
  - FuXi (`lib/Rete/AlphaNode.py`): `defaultIntraElementTest` compares rdflib terms with `!=`;
    rdflib compares lexical form and datatype (per the rdflib results above) unless it normalised on
    parse. `ReteToken.concatenateTerms` hashes `str(term)` and `__eq__` is `hash(self)==hash(other)`;
    `str()` of a Literal drops the datatype, so tokens differing only in datatype share a hash (read, not run).
  So the RIF-era engines I could read lean to value comparison, i.e. they follow BLD and repair PRD 2.2.1.
- W3C test suite: all 88 approved test pages were downloaded (`/mnt/data2/leechuck/semweb-audit-scratch/rif/wild/web/tests/`)
  and scanned. 44 numeric typed literals occur in 11 pages; none has a non-canonical spelling (no leading
  zeros, plus signs, trailing-zero decimals, exponents). Equality in condition, `Builtin literal-not-identical`
  and the RDF-combination constant-equivalence tests concern other issues. So the suite cannot detect RIF-1 and
  no implementation report mentions it.
- Real data with the pattern: the *non-canonical spelling* exists in real data, the rule-versus-fact mismatch is
  not shown. Wikidata's RDF dump writes quantities as `wikibase:quantityAmount "+123"^^xsd:decimal`
  (https://www.mediawiki.org/wiki/Wikibase/Indexing/RDF_Dump_Format, fetched 2026-12-10). A rule or query asking
  for `"123"^^xsd:decimal` matches that on value-based engines (Jena `GraphMemValue`, Oxigraph, Nemo; I tested
  `"+1"^^xsd:decimal` in Jena, rdflib and Oxigraph, see `python_out.txt`, `jena_variants_out.txt`) and fails on
  term-based ones (rdflib with normalisation off). No local corpus: `~/ore2015` is empty.
- Reports:
  - Jena issue 1867 (https://github.com/apache/jena/issues/1867, closed 2023-07-01): `Graph#contains` and
    `Graph#find` disagree for a double written `0.1` vs `0.10` in GraphMem vs DatasetGraphInMemory. Maintainer: "I'm
    in favour of term-equality" for new graphs; the new graphs "are 'same term' graphs"; `GraphMem` "can stay as
    is for perfect legacy". Issue 3615 (https://github.com/apache/jena/issues/3615, closed 2025-12-09): the
    `matches` contract "is experimentally node.sameValueAs"; fix is to make `Triple.matches` "strictly wildcard
    and same term". This is exactly the value-versus-spelling choice, decided toward spelling for matching, with
    value matching kept only for the Model API.
  - rdflib issue 3658 (https://github.com/RDFLib/rdflib/issues/3658, open): serializer rewrites a non-canonical typed literal bare on round trip, a consequence of normalising on input.
  - RDF4J issue 6047 (https://github.com/eclipse-rdf4j/rdf4j/issues/6047, open): `FILTER` equality on an ill-typed integer literal; related but a different bug.
  - No RIF mailing-list or tracker report of the RIF-1 problem found (searched W3C implementation-report posts and the
    approved-test list).
- What implementers do (useful for a repair): production-rule and RDF engines that care about performance index
  by term or by canonical value; the choice is made once at load time (canonicalise to value, as Oxigraph, EYE,
  Nemo, TDB2 and rdflib default do) or kept as the written term with value comparison only in `=` (RDF4J, Jena
  same-term graphs, PRD 2.2.1). A repair of PRD 2.2.1 that matches RIF-BLD is "the fact base Phi is closed under
  same-value constants of data types, or constants are canonicalised before matching"; that is what the
  load-time-canonicalising engines already do.

## RIF-2: safe Core rule with numeric-add has no PRD final state  -> IMPLEMENTATIONS DIVERGE (constructed input only)

The witness is the W3C working group's own approved test, so it is "constructed", but by the WG.

- W3C test cases (read at https://www.w3.org/2005/rules/wiki/Chaining_strategy_numeric-add_1 and `_2`, archived read-only wiki):
  - "Chaining strategy numeric-add 1": Core, PositiveEntailmentTest, contributor Axel Polleres, approved at F2F11
    (2008-09-26). Premise `ex:a(1)` and `Forall ?x (ex:a(External(func:numeric-add(?x 1))) :- ex:a(?x))`;
    conclusion `ex:a(3)`. Description: a forward-chaining engine should find it, but "the minimal model itself
    is infinite, so a naive engine ... may not terminate"; "backward-chaining engines may find it hard,
    depending on how they implement `func:numeric-add`".
  - "numeric-add 2" (BLD): `ex:a(?x) :- And(ex:a(External(func:numeric-add(?x 1))) External(pred:numeric-greater-than(?x 0)))` with `ex:a(10)`,
    conclusion `ex:a(3)`; hard for forward chaining, backward chaining finds it, the guard ensures termination.
    Related: `numeric-subtract 1` and `2`.
  - Note the test conclusion `ex:a(3)` is an *entailment test*, not a PRD final-state test; it presupposes a
    query-driven or bounded reading.
- What the implementation reports say (W3C list https://www.w3.org/2005/rules/wiki/Implementations; no table of per-test results exists on the wiki, only mailing-list reports):
  - Oracle Business Rules (Gary Hallmark, 2009-11-05, https://lists.w3.org/Archives/Public/public-rif-comments/2009Nov/0003.html):
    machine-readable report with 18 entries (two ids duplicated): 11 pass, 1 fail (`All_Builtins`), 6 "no XML";
    `Chaining_strategy_numeric-add_1` and `numeric-subtract_2` are marked pass; `Core_Safeness`, `Core_Safeness_2`,
    `Factorial_Forward_Chaining` also pass; `Core_NonSafeness` is "no XML". The report does not say how the
    forward-chaining product reached `ex:a(3)` in an infinite model; I cannot tell whether it used a bound or a goal.
  - IBM WebSphere ILOG JRules PRD proof of concept (Changhai Ke, 2009-09-18, https://lists.w3.org/Archives/Public/public-rif-wg/2009Sep/0051.html):
    "we are unsure that RIF-PRD is usable enough and it is highly possible that we encounter blocking issues";
    had not run the PRD test cases.
  - EYE (Jos De Roo, 2009-10, https://lists.w3.org/Archives/Public/public-rif-comments/2009Oct/0012.html): 220 builtin
    tests, includes `(1 1) func:numeric-add 2` pass; builtin-only, not the chaining test.
  - OntoBroker, SILK, riftr and RIF4J reports (same list) do not mention the chaining tests.
- Implementations (analogous program `a(1). a(?x+1) :- a(?x).` run in forward and backward engines):

| Tool (version) | Result | Matches spec text? |
|---|---|---|
| Jena 6.3.0 rules, FORWARD_RETE, `(ex:s ex:a ?x) sum(?x,1,?y) -> (ex:s ex:a ?y)` | `OutOfMemoryError: Java heap space` in `RETEEngine.runAll` at -Xmx2g (`JenaInf.java fwd`) | yes: no final state |
| Jena 6.3.0 rules, BACKWARD, ask `ex:a(3)` | true | entailment found, as BLD says |
| Nemo 0.10.1 `a(?y) :- a(?x), ?y = ?x + 1 .` | does not stop within 20 s (exit 124), resident memory only 38 MB, so a loop rather than a blow-up | yes: no final state |
| EYE (eye-js 21.1.28) forward rule with `(?x 1) math:sum ?y`, `deductive_closure` | no output within 40 s | yes: no final state |
| EYE, query `{:s :a 3} => {:s :a 3}`, forward-rule and `<=` backward-rule variants | no answer within 60 s in three variants; inconclusive (probably my rule shapes; EYE's `math:sum` with an unknown first operand was not checked) | not established |

  So forward engines do what PRD says (no final state), backward engines find the entailment, and
  the WG record says the same. No tested engine gives a result that contradicts Core 6's "so that ...
  coincide" in a way the WG did not already document.
- Real data with the pattern: only the W3C test itself (and its numeric-subtract siblings, named as related
  tests on the page); I did not scan the other approved tests for further infinite-model rules.
- Reports: Core Sec. 1 and 6.2 of the spec, the test text, and the mailing-list thread cited in the audit; no user bug report found.
- What implementers do: forward engines either loop (Jena, Nemo, EYE closure) or are run with a goal or bound;
  backward engines use a guard like test 2 (`numeric-greater-than(?x 0)`). A repair of the Core sentence is
  therefore "coincide when the PRD run terminates", or a PRD notion of the limit of a fair run.

## RIF-3: PRD conformance clause is met by a consumer that never halts  -> NO PRACTICAL EFFECT FOUND

- Implementations: not testable; conformance is a property of a document/consumer pair, no PRD conformance
  checker or published PRD pass/fail table exists. Nothing run.
- Real data / reports: the only PRD implementation reports are the two above (Oracle: 11 passes of 18 listed
  entries incl. PRD tests Modify, Retract, Frames; IBM: proof of concept, not conformance). Neither claims
  conformance by non-termination, and the rule-engine behaviour in RIF-2 (loop on infinite model) is the
  behaviour the clause tolerates, not an observed abuse. No erratum, thread or issue found that traces to the
  soundness-only definition (searched: W3C implementation-report posts, public-rif-wg/comments 2009, Jena, RDF4J issue trackers).
- What implementers do: they report "pass" per test with an expected final state or an entailment; the
  vacuous-conformance reading is not used by anyone I could find.

## Not tested / could not obtain

- Every RIF-native implementation: SILK, OntoBroker 5.3, JRules, Oracle OBR (proprietary), VampirePrime and RIFle
  (not tried), riftr (needs Python 2 and SWI-Prolog, neither present; the project site riftr.org does not answer),
  FuXi (Python 2 era, 2015 last commit, not installed; source read only), RIF4J (IRIS dependency jar not
  downloadable within the time box; bytecode read only). Therefore RIF-1 and RIF-2 were never run on an actual
  RIF-PRD consumer, and the claim "a RIF-PRD engine gives a different final state from BLD" is not demonstrated
  on a RIF engine.
- RDF4J SPIN or SHACL-AF rules, Jena SHACL rules, TopBraid, owlready2, Souffle-over-RDF, GraphDB/Stardog rules: not tried (SHACL
  was only checked in pySHACL, as constraint matching, not rule derivation).
- EYE: only the eye-js WASM build (21.1.28) was used, not the native Prolog EYE; its query-mode result on numeric-add is inconclusive.
- Tool outputs are in `semweb_ext/wild/rif/*_out.txt`; the Jena `sameTerm(?x,1)` result flips with the ARQ optimizer
  (true with it on, false with `ARQ.optimization=false`, on the value-based in-memory graph; in `jena_out.txt`).
  That is a Jena issue next to, not part of, this audit.
