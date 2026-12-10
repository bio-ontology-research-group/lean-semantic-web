# In the wild: owl-structural

All inputs, harness sources (Probe.java, Scan.java) and captured outputs (probe_output.txt, probe_anon_output.txt, scan_*.tsv) are in `semweb_ext/wild/owl-structural/`. Scratch (jars, downloads) in `/mnt/data2/leechuck/semweb-audit-scratch/owl-structural/wild/`.

## Tools tested (name, version, how obtained)
- OWL API 4.5.29 profile checker `OWL2DLProfile` (inside ROBOT 1.9.11 shaded jar from GitHub releases; also ROBOT `validate-profile --profile DL`), HermiT as bundled there.
- OWL API 5.1.9 + HermiT 1.4.6 (jars already in `/home/leechuck/minimize/hermit_cp`).
- JFact 5.0.3 (Maven Central) on OWL API 5.1.9.
- Openllet 2.6.5 (Maven Central `openllet-distribution`) on OWL API 5.1.9.
- Konclude 0.7.0-1138 (local build `~/konclude-build/Release/Konclude`), input OWL/XML made with ROBOT.
- KM (Kobayashi-MaRust) `km profile`, local build `/mnt/data1/leechuck/km-work/rel192/km-linux-x86_64/km` (dated 3 Dec 2026).
- Java 21. Harness: functional syntax -> profile check -> save RDF/XML -> reload -> profile check -> reasoner consistency.

## OWLSTRUCT-1: n-ary EquivalentObjectProperties escapes the simple-role definition -> IMPLEMENTATIONS SILENTLY REPAIR (profile checkers) / NO REAL DATA; reasoners that skip the check give wrong answers on any non-simple input, not because of this defect
Witnesses: `nary-equiv-simple-role.ofn` (spec witness: ternary equivalence, Transitive(t), Functional(r)); `nary-card.ofn` (same ternary equivalence, ClassAssertion(MaxCardinality(1 r) a), r(a,b), r(b,c), b != c; correct answer: inconsistent, since r is transitive so r(a,c)); `binary-card.ofn` (same with two binary equivalences); `direct-transitive-card.ofn` (r transitive directly; control).

- Implementations:

| tool | version | functional syntax | after RDF/XML round trip | matches literal spec text? |
|---|---|---|---|---|
| OWL API profile | 4.5.29 | NOT OWL 2 DL (non-simple r in Functional / MaxCardinality) | NOT DL | no: applies equivalence pairwise |
| OWL API profile | 5.1.9 | NOT DL | NOT DL | no: same |
| ROBOT validate-profile | 1.9.11 | NOT DL ("Use of non-simple property in functional axiom") | (same engine) | no |
| HermiT | 1.4.6 (and bundled in ROBOT) | throws IllegalArgumentException "Non-simple property r ... in the cardinality restriction" for ternary, binary and RDF forms | same | no: rejects |
| JFact | 5.0.3 | ReasonerInternalException "Non simple role used as simple: r" (ternary and binary) | same (message names t) | no: rejects |
| KM | rel192 | "out of fragment ... requires a simple object property, r non-simple" | not run | no: rejects |
| Openllet | 2.6.5 | consistent=true (WRONG; correct is inconsistent), no error, ternary and binary alike | consistent=true | accepts, but also accepts the direct-transitive control (consistent=true), so the cause is that Openllet does not enforce the simple-role restriction at all |
| Konclude | 0.7.0 | "consistent" (WRONG) for ternary and binary | not run (input already OWL/XML) | accepts; same caveat as Openllet (not run on the direct control) |

  Sanity control (`control-incons.ofn`, no transitivity, r(a,b), r(a,c), b != c, max 1): Openllet and HermiT both say inconsistent, so the wrong answers above come from ignoring transitivity inside cardinality restrictions.
  The ternary RDF/XML round trip: OWL API splits it into 2 (4.x) or 3 (5.x) binary axioms; all tools see no difference after the split because they already treated n-ary pairwise.
- So: the literal text (ternary axiom passes) is implemented by NO tool tested. Every profile checker and every reasoner that checks simplicity applies pairwise closure. The RDF/functional divergence the audit describes does not occur in these tools. The two tools that give wrong answers (Openllet, Konclude) do so on every non-simple input including the binary and direct forms, so that is not evidence for this defect.
- Real data with the pattern: none found. Scanned 22 OBO ontologies (bfo, ro, pato, cl, doid, hp, mp, envo, so, iao, obi, zfa, xao, geno, eco, oae, chiro, cio, duo, fix, ogms, omo; downloaded from purl.obolibrary.org on 10 Dec 2026): only eco and geno contain EquivalentObjectProperties (2 each, all binary, `OBI_0000293 = inverse(OBI_0000295)` style). GitHub code search (`EquivalentObjectProperties extension:ofn/owl/owx/omn`, 144 files from non-KM repos, 134 parsed or regexed): the only ternary axioms are reasoner-output lines in `ragarwa2/fiesta-priv` `HermitResults.owl` (e.g. `EquivalentObjectProperties(sosa:madeObservation base_ontology#hasService ObjectInverseOf(sosa:madeBySensor))`), which has no transitive property and no cardinality restriction. The OWL API scan over 135 files found 0 files with a >=3-argument axiom that loaded (99.owl failed to parse). No ontology combining a >=3-way equivalence, a transitive/composite member and a cardinality use. (Local `~/ore2015` has only 2 sample files; not informative.)
- Reports: GitHub issues in owlcs/owlapi for "simple property equivalent" and "OWL2DLProfile" (#1159, #1158, #723, #650) are about other profile bugs, none about n-ary equivalence. No developer statement found.
- What implementers do (useful for repair): treat every n-ary EquivalentObjectProperties as all pairwise edges (OWL API `OWLObjectPropertyManager`). Repair text: "if Ax contains EquivalentObjectProperties(OPE1 ... OPEn), then OPEi -> OPEj for all i, j".

## OWLSTRUCT-2: Theorem DS1 false as stated -> NO PRACTICAL EFFECT FOUND
Not run. The counterexample needs a reasoner-supplied datatype map D' with an extra datatype IRI that an ontology also defines with DatatypeDefinition. I did not check whether the tested reasoners (HermiT, JFact, Openllet, Konclude, KM) expose a user-extensible datatype map, and I did not search for real data. Informative section, no normative dependence; verdict is a lack of evidence, not a tested negative.

## OWLSTRUCT-3: single facet function in the Direct Semantics datatype map -> NO PRACTICAL EFFECT FOUND
Not run: a notational problem in a mathematical definition; I know of no implementation that builds a datatype map as an object, but did not check. No real data or reports searched.

## OWLSTRUCT-4: third anonymous-individual condition rejects the spec's own example -> IMPLEMENTATIONS DIVERGE (constructed input only, spec example)
Inputs: `anon-third-condition.ofn` (Francis example), `anon-neg-cycle.ofn`, `anon-neg-double-edge.ofn` (the two negative examples of 11.2), plus `anon-two-assertions`, `anon-one-assertion`, `anon-same-named-twice`, `anon-ok-chain` (my variants; with declarations).

| input | spec says | OWL API 4.5.29 / 5.1.9 profile (and ROBOT) | KM rel192 |
|---|---|---|---|
| Francis (_:a1, 3 named children + 1 parent) | satisfies (informative) / literal text rejects | in DL | REJECT ("tree ... has no node with at most one assertion to a named individual") |
| negative 1 (sibling 3-cycle of anonymous) | violates | IN DL (wrong) | REJECT (cycle) |
| negative 2 (hasChild + hasDaughter between same anon pair) | violates | IN DL (wrong) | REJECT |
| _:a1 with Francis->_:a1 and _:a1->Meg | literal rejects, per-named-individual reading accepts | in DL | REJECT |
| _:a1 with only Francis->_:a1 | accept | in DL | ok |
| _:a1 with Francis->_:a1 and _:a1 hasParent Francis | literal rejects; per-named reading rejects (2 assertions with the same a) | in DL | REJECT |
| chain _:a1 (Francis, Meg) - _:a2 (Chris) | accept under both (a2 has one) | in DL | ok |

  HermiT 1.4.6 answers consistent=true on all of these (it does not check). So: the OWL API checkers (4.5.29 and 5.1.9) do not check the forest conditions at all (they accept even the spec's own negative examples), and KM implements the literal condition and therefore rejects the spec's own positive Francis example. These tools disagree on the spec example; the reading in KM is exactly the literal text, so its behaviour is the observable consequence of OWLSTRUCT-4 (a user feeding the spec's example to a literal checker is told it is not DL).
- Real data with the pattern: none. Scanned the 22 OBO files above and 135 GitHub files for anonymous individuals in ObjectPropertyAssertions: OBO has 0; GitHub has 4 files with 1-10 anonymous individuals (all test fixtures from tool repositories, none with an anonymous individual that has >=2 named assertions: `anonWith>=2named=0`, `treesRejectedByLiteralCond3=0`). The pattern occurs only in the spec example and our variants.
- Reports: owlcs/owlapi issues search "anonymous individual profile": 0 results. No user report found; the 2009 public-owl-wg thread concerns conditions 1-2 only (already cited in the audit).
- What implementers do (useful for a repair): OWL API ignores the section entirely; the only implementation that checks it (KM) follows the literal text. Repair: state the condition per named individual ("for each named individual a, at most one assertion between _:x and a"), or drop it if roll-up works without it (audit argument), matching the example.

## Not tested / could not obtain
- Owlready2 0.51 with its bundled Pellet: installed, but the bundled Pellet's Jena fails under Java 21 (UnsupportedClassVersionError); not pursued. Openllet (a Pellet fork) covers that family.
- ELK 0.4.3: jar not fetched; ELK ignores cardinality (EL), so the simple-role question does not arise.
- FaCT++ not obtained (JFact tested instead). OWL API 5.5.x not run (5.1.9 only).
- Konclude on the direct-transitive control and on the RDF round trip; KM on the RDF round trip.
- ORE 2015 corpus is only 2 files locally; BioPortal/LOV not searched; GitHub search is a sample (144 files), not exhaustive; Wikidata/other sources not relevant.
