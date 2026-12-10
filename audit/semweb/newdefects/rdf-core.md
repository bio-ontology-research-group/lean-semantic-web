# RDF 1.1 Concepts, RDF 1.1 Semantics, RDF 1.2 Concepts and Semantics (new parts): audit of translation observations

Group rdf-core, id prefix NRDF. Auditor did not write the translations. Coverage files:
`audit/semweb/coverage/rdf-semantics.md` (O1-O15), `rdf12.md` (1-13), `rdf-concepts.md` (1-11).
Inputs, runners and raw outputs: `semweb_ext/newdefects/rdf-core/`. Date of work: 10 December 2026.

## Summary

39 observations.

| Verdict | Count | Ids |
|---|---|---|
| CONFIRMED-NORMATIVE | 1 | NRDF-1 |
| CONFIRMED-NARROW | 10 | NRDF-3, 5, 10, 12, 17, 20, 21, 22, 31, 32 |
| KNOWN | 4 | NRDF-2, 13, 16, 28 |
| ALREADY AUDITED | 11 | NRDF-4, 7, 8, 9, 11, 14, 25, 26, 29, 30, 34 |
| REFUTED | 13 | NRDF-6, 15, 18, 19, 23, 24, 27, 33, 35, 36, 37, 38, 39 |

Impact (only where Part B applies): UNIFORM-REPAIR 2 (NRDF-1, NRDF-2); NO-EFFECT 1 (NRDF-16);
NOT-TESTED 5 (NRDF-3, 17, 20, 21, 22). No WRONG-OR-DIVERGENT-REAL, no DIVERGENT-CONSTRUCTED.

The results that matter most:

1. **NRDF-1.** The table "Some rdfs-valid triples" in Section 9 of RDF 1.1 Semantics, and again in the
   RDF 1.2 Candidate Recommendation Draft and the current editor's draft, says `rdf:XMLLiteral rdf:type
   rdfs:Class` and `rdf:HTML rdf:type rdfs:Class` hold in every RDFS interpretation. They do not: RDF 1.1
   made both datatypes optional ("MAY fail to recognize"), and no axiom or condition mentions them
   otherwise. The rows are left over from RDF 1.0; the RDF 1.2 draft adds rdf:JSON as a third optional
   datatype but not to the table, and added rdfs:Proposition to the table in 2026 without noticing. Three
   RDFS reasoners (Jena 5.2.0, RDF4J 5.1.3, owlrl 7.6.2) all derive the XMLLiteral row (because they
   still recognize rdf:XMLLiteral, as in RDF 1.0) and none derives the rdf:HTML row: practice follows the
   semantic conditions, not the table. Not found in errata or issue trackers.
2. **NRDF-2.** The Appendix D.1 example ("... does not entail `_:yyy ex:property ex:foo .`") is false
   under every entailment regime; it was reported on www-rdf-logic in January 2007 and never corrected in
   RDF 1.1; RDF 1.2 drops the appendix for an unrelated reason. All four tested systems (20 runs) find
   the "non-entailed" graph entailed.
3. **NRDF-3 / NRDF-20.** New (not found reported): for generalized graphs with a blank node in predicate
   position, "a graph is simply entailed by any of its instances", the "if" half of interpolation and
   Skolemization property 1 are false, because blank nodes range over IR while an IRI may denote a
   property outside IR. The claims are informative and the normative sentence "All the definitions ...
   apply unchanged to generalized RDF" is not itself false; RDF and RDFS interpretations are unaffected
   (IP is inside IR there). The same holds for RDF 1.2. No implementation decides simple entailment on
   generalized graphs, so there is nothing to test.

Also: the RDF 1.2 Appendix B satisfiability proof (NRDF-16) and the Herbrand-model gap in the
interpolation proof are already reported (issue #205, PRs #206 and #207, 2-3 December 2026).

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NRDF-1 | RDF 1.1 Sem. §9 (same in RDF 1.2 CRD §9) | rdfs-valid table lists XMLLiteral and HTML as classes; not valid when they are not recognized | CONFIRMED-NORMATIVE | not found; #194 edited the table without noticing | UNIFORM-REPAIR |
| NRDF-2 | RDF 1.1 Sem. App. D.1 | reification example claims a non-entailment that holds | KNOWN | www-rdf-logic 2007Jan/0022-0023; appendix removed in RDF 1.2 (#85) | UNIFORM-REPAIR |
| NRDF-3 | RDF 1.1 Sem. §4, §5.3, §6 | instance / interpolation / Skolem claims fail for blank-node predicates in generalized graphs | CONFIRMED-NARROW | not found (Hayes 2006 asserts the opposite) | NOT-TESTED |
| NRDF-4 | RDF 1.1 Sem. §7, §9 | langString value space vs lower-cased tags | ALREADY AUDITED | rdf-semantics.md, rejected candidate | - |
| NRDF-5 | RDF 1.1 Sem. §7.1, §8 | I(rdf:langString) not fixed by D-interpretation conditions | CONFIRMED-NARROW | not found | - |
| NRDF-6 | RDF 1.1 Sem. §4 | "maps into" in isomorphism | REFUTED | Concepts §3.6 governs | - |
| NRDF-7 | RDF 1.1 Sem. §7.2, §9.2 | monotonicity sentences reversed | ALREADY AUDITED | RS-5, #202, PR #203 | - |
| NRDF-8 | RDF 1.1 Sem. App. A | ex:c vs ex:e in second example | ALREADY AUDITED | #139 | - |
| NRDF-9 | RDF 1.1 Sem. §6 | Skolem property 3 with shared blank nodes | ALREADY AUDITED | rdf-semantics.md, "Checked and found sound" | - |
| NRDF-10 | RDF 1.1 Sem. App. A | freshness of rdfD1's _:nnn unstated | CONFIRMED-NARROW | not found | - |
| NRDF-11 | RDF 1.1 Sem. App. A | GrdfD1 and language-tagged strings | ALREADY AUDITED | RS-4 | - |
| NRDF-12 | RDF 1.1 Sem. §8.1.1 | "recognizing {xsd:integer}" read literally has no RDF interpretations | CONFIRMED-NARROW | not found; same text in RDF 1.2 | - |
| NRDF-13 | RDF 1.1 Sem. App. A | mismatched bracket | KNOWN | erratum 5, fixed in RDF 1.2 | - |
| NRDF-14 | RDF 1.1 Sem. App. A | RDFS completeness fails | ALREADY AUDITED | RS-1, #46 | - |
| NRDF-15 | RDF 1.1 Sem. §7.1 | D with a non-datatype IRI | REFUTED | precondition of the definition | - |
| NRDF-16 | RDF 1.2 Sem. App. B | satisfiability proof model wrong for triple terms; Herbrand model ill-defined | KNOWN | #205 (open), PRs #206, #207 | NO-EFFECT |
| NRDF-17 | RDF 1.2 Sem. §9 | rdfs:Proposition "exactly" the propositions, condition gives only inclusion | CONFIRMED-NARROW | not found | NOT-TESTED |
| NRDF-18 | RDF 1.2 Sem. §7, Concepts §5 | langString value space vs lower-cased tags | REFUTED | Concepts 1.2 §3.4 case-insensitive tags | - |
| NRDF-19 | RDF 1.2 Concepts §3.4.2 | literal value keeps tag case | REFUTED | same sentence | - |
| NRDF-20 | RDF 1.2 Sem. §5 | IS into IR ∪ IP vs blank nodes into IR (same as NRDF-3) | CONFIRMED-NARROW | not found | NOT-TESTED |
| NRDF-21 | RDF 1.2 Sem. §5.3 | FEXT-based satisfaction accepts triples with undefined facts | CONFIRMED-NARROW | not found | NOT-TESTED |
| NRDF-22 | RDF 1.2 Concepts §3.2 | "appears" recurses only through the object | CONFIRMED-NARROW | not found | NOT-TESTED |
| NRDF-23 | RDF 1.2 Sem. §5 | IL and case-equal literals | REFUTED | they are one term | - |
| NRDF-24 | RDF 1.2 Concepts §2 | "classic vs full" in task brief | REFUTED | brief, not spec | - |
| NRDF-25 | RDF 1.2 Sem. §8.1.1 | rdfD1 and language-tagged strings | ALREADY AUDITED | RS-4 | - |
| NRDF-26 | RDF 1.2 Sem. §7.2, §9.2 | monotonicity reversed | ALREADY AUDITED | RS-5, #202 | - |
| NRDF-27 | RDF 1.2 Sem. §8 | rdf:reifies has no special condition | REFUTED | translator: not a defect | - |
| NRDF-28 | RDF 1.2 Sem. §4 | "triple term term" | KNOWN | PR #209 | - |
| NRDF-29 | RDF 1.1 Concepts §4.1 | dataset isomorphism condition 6 | ALREADY AUDITED | rdf-model.md rejected candidates; erratum 27, fixed in 1.2 | - |
| NRDF-30 | RDF 1.1 Concepts §4.1 | "nodes" of a dataset undefined | ALREADY AUDITED | same entry | - |
| NRDF-31 | RDF 1.1 Concepts §4.1 | M(p) undefined for predicates that are not nodes | CONFIRMED-NARROW | fixed in RDF 1.2 §4.1 rewrite; "URIs" is erratum 29 | - |
| NRDF-32 | RDF 1.1 Concepts §5, §5.4 | rdf:langString "has no datatype" yet is a recognized datatype IRI | CONFIRMED-NARROW | not found | - |
| NRDF-33 | RDF 1.1 Concepts §3.3 | value pair holds tag as written or lower-cased | REFUTED | "value space of language tags is always in lower case" | - |
| NRDF-34 | RDF 1.1 Concepts §3.3 | language-tag case and term equality | ALREADY AUDITED | RDFMODEL-5 | - |
| NRDF-35 | RDF 1.1 Concepts §5.4 | IRIs allocated for non-normative datatypes | REFUTED | coherent | - |
| NRDF-36 | RDF 1.1 Concepts §3.3 | lang-tagged literal with other datatype | REFUTED | "if and only if" clause | - |
| NRDF-37 | RDF 1.1 Concepts §5.2-5.3 | exactly one value vs isEqualNode | REFUTED | equality defined by isEqualNode | - |
| NRDF-38 | RDF 1.1 Concepts §3.5 | "do not occur anywhere else" global | REFUTED | deliberate | - |
| NRDF-39 | RDF 1.1 Concepts §5.1 | xsd:string value space exclusion | REFUTED | delegated to XSD | - |

## Details

### NRDF-1: rdfs-valid table lists rdf:XMLLiteral and rdf:HTML as classes

- Source observation: `rdf-semantics.md` O6.
- Spec text: "Other triples which must be true in all RDFS interpretations include the following. This is
  not a complete set. ... rdf:XMLLiteral rdf:type rdfs:Class . rdf:HTML rdf:type rdfs:Class ." (RDF 1.1
  Semantics §9, https://www.w3.org/TR/rdf11-mt/#rdfs-interpretations) against "Two other datatypes
  rdf:XMLLiteral and rdf:HTML are defined in [RDF11-CONCEPTS]. RDF-D interpretations MAY fail to
  recognize these datatypes." (§8) and "The datatype IRIs rdf:langString and xsd:string MUST be recognized
  by all RDF interpretations." The RDF 1.2 CRD (https://www.w3.org/TR/rdf12-semantics/, 24 September 2026)
  keeps both rows, adds "Three other datatypes — rdf:XMLLiteral, rdf:HTML, and rdf:JSON —" as optional, and
  does not list rdf:JSON in the table. The editor's draft (w3c/rdf-semantics `spec/index.html`, last
  commit 24 September 2026) still has both rows.
- Review: §9 is normative and the table is not marked as an example or note. I checked every RDF and
  RDFS axiom and semantic condition of RDF 1.1: neither IRI occurs in them. The only route to
  `I(rdf:XMLLiteral) ∈ IC` is "for every IRI aaa in D, I(aaa) is in ICEXT(I(rdfs:Datatype))" plus
  `rdfs:Datatype rdfs:subClassOf rdfs:Class`, which needs the IRI in D. With the default D =
  {rdf:langString, xsd:string} an RDFS interpretation can map rdf:XMLLiteral to any element outside IC,
  so the triple is not valid. The rows are a remnant of RDF 1.0, where rdf:XMLLiteral was built in (the
  2004 axioms contained `rdf:XMLLiteral rdf:type rdfs:Datatype`). rdf:HTML never had that status, so its
  row was wrong from the day it was added. A table of consequences carries no conformance requirement,
  but it is a false statement in normative text, so CONFIRMED-NORMATIVE (low impact). If doubt about the
  status of the table is preferred, the fallback is CONFIRMED-NARROW.
- Lean: `rdfsValid_xml_html_fail` and `xmlLiteral_class_not_entailed` (Models.lean) build an explicit
  RDFS interpretation with D = {rdf:langString, xsd:string} that falsifies both rows; they express the
  defect faithfully (D_rdf is the document's default D).
- Prior knowledge: errata page (https://www.w3.org/2001/sw/wiki/RDF1.1_Errata): nothing. w3c/rdf-semantics
  issues searched for "XMLLiteral", "rdfs-valid": only #194 (M. Schneider's review, May 2026,
  https://github.com/w3c/rdf-semantics/issues/194), which asked to add `rdfs:Proposition rdf:type
  rdfs:Class` to the same table (done) and did not mention these rows. w3c/rdf-concepts and
  w3c/rdf-star-wg trackers: nothing. Web search: nothing.
- Minimal input: `t1-rdfs-valid.ttl` (one triple), `t1-check.rq` (checks the two rows, two controls, and
  three extra rows).
- Implementations (raw: `out-t1-jena.txt`, `out-t1-rdf4j.txt`, `out-t1-py.txt`):

  | Tool | XMLLiteral a Class | HTML a Class | note |
  |---|---|---|---|
  | Jena 5.2.0 RDFS reasoner, levels full and default | yes | no | also XMLLiteral a Datatype |
  | Jena 5.2.0 RDFS level simple | no | no | no axioms at this level |
  | RDF4J 5.1.3 SchemaCachingRDFSInferencer | yes | no | also XMLLiteral a Datatype |
  | owlrl 7.6.2 RDFS_Semantics (axiomatic triples on) | yes | no | |
  | owlrl 7.6.2 OWLRL_Semantics | yes | no | HTML a Datatype yes, but no Datatype-to-Class step |

  All three derive the XMLLiteral row only because they still treat rdf:XMLLiteral as recognized (RDF 1.0
  axioms), which is consistent with the normative conditions for their D. None derives the rdf:HTML row:
  practice follows the conditions, not the table.
- Side finding (not one of the observations, not pursued): none of the three RDFS reasoners derives
  `rdf:langString rdf:type rdfs:Datatype`, which RDF 1.1 RDFS entailment requires ("for every IRI aaa in
  D, I(aaa) is in ICEXT(I(rdfs:Datatype))", with rdf:langString in D). owlrl in OWL RL mode does.
- Field evidence: none found.
- Impact: UNIFORM-REPAIR. Affects readers and anyone who builds test cases or axiom lists from the table;
  no tested reasoner follows the HTML row.

### NRDF-2: Appendix D.1 reification example claims a false non-entailment

- Source observation: `rdf-semantics.md` O7.
- Spec text: nine triples about `_:xxx` and `_:yyy`, then "does not entail `_:yyy ex:property ex:foo .`"
  (RDF 1.1 Semantics Appendix D.1, informative, https://www.w3.org/TR/rdf11-mt/#reification). Identical
  in RDF 1.0 Semantics §3.3.1 (https://www.w3.org/TR/2004/REC-rdf-mt-20040210/).
- Review: blank nodes are existential and blank nodes in different graphs are distinct, so the conclusion
  (with `_:yyy` mapped to `_:xxx`) is an instance of a subgraph of the premise: simply entailed, hence
  entailed in every regime. Read with shared blank nodes (premise plus conclusion as one graph), it is
  still entailed (map both to `_:xxx`). The intended point (that properties of one statement token do not
  transfer to another) needs IRIs instead of blank nodes. Real error in an informative appendix; known.
- Lean: `reification_example_entailed`, `reification_example_entailed_shared` (Rules.lean), via the
  decision procedure proved sound and complete for finite graphs without blank-node predicates. Faithful.
- Prior knowledge: KNOWN. Axel Polleres, "weird example in RDF-MT document", www-rdf-logic, January 2007
  (https://lists.w3.org/Archives/Public/www-rdf-logic/2007Jan/0022.html), answered by Denny Vrandečić
  ("looks like a bug indeed ... The doc should have used URIs here instead of blank nodes",
  https://lists.w3.org/Archives/Public/www-rdf-logic/2007Jan/0023.html). Not in the RDF 1.1 errata. RDF
  1.2 removes the whole appendix "because it had no semantic content" (w3c/rdf-semantics #85,
  https://github.com/w3c/rdf-semantics/issues/85), so it is gone there, not corrected. The RDF 1.1
  entailment tests (w3c/rdf-tests `rdf/rdf11/rdf-mt/manifest.ttl`) have statement-entailment tests about
  a triple vs its reification, none about this example.
- Minimal input: `t2-reif-premise.ttl`, `t2-reif-conclusion.ttl`; `t2-ask.rq` (the conclusion as a basic
  graph pattern with a blank node, i.e. simple entailment), `t2-ask-shared.rq` (shared reading).
- Implementations (raw: `out-t2.txt`): all ASK true, 20 of 20 runs.

  | Tool | t2-ask | t2-ask-shared |
  |---|---|---|
  | Jena 5.2.0 ARQ, no reasoner and RDFS full/default/simple | true | true |
  | RDF4J 5.1.3, with and without RDFS inferencer | true | true |
  | rdflib 7.6.0, plain and with owlrl 7.6.2 RDFS / OWL RL | true | true |
  | pyoxigraph 0.5.14 | true | true |

- Field evidence: the 2007 thread above.
- Impact: UNIFORM-REPAIR (every system treats the conclusion as entailed, as the formal semantics
  requires). Affects only readers of RDF 1.1 Semantics.

### NRDF-3: instance, interpolation and Skolemization claims fail for generalized graphs with blank-node predicates

- Source observation: `rdf-semantics.md` O2 (and `rdf12.md` 9, see NRDF-20).
- Spec text: "All the definitions in this document apply unchanged to generalized RDF triples, graphs, and
  datasets." (§4, normative); "A graph is simply entailed by any of its instances" and the interpolation
  lemma (§5.3, marked Informative); "sk(G) simply entails G" (§6, Informative); "The semantics described
  in this document applies to the generalization without change" (Appendix A). Simple interpretation:
  "A mapping IS from IRIs into (IR union IP)"; blank nodes: "A from blank nodes to IR".
- Review: G = `ex:a _:b ex:c`, H = `ex:a ex:p ex:c`. H is an instance of G. Take IR = {r}, IP = {p} with
  p not in IR, IS(ex:p) = p, IEXT(p) = {<r,r>}: H is true, but G needs some x in IR with <r,r> in IEXT(x),
  and the only x in IR is not in IP. So H does not simply entail G; the same model refutes Skolemization
  property 1 for G and the "if" half of interpolation. The definitions themselves do apply to generalized
  graphs, so the normative sentence is true; what fails are informative claims. In RDF and RDFS
  interpretations IP ⊆ IR, so those regimes are unaffected, and Appendix A applies its rules only with a
  legal RDF conclusion. CONFIRMED-NARROW.
- Lean: `interpolation_generalized_fails` (Simple.lean) states exactly the instance/non-entailment pair
  above. `SimpleInterp` has `IS_range : IR (IS i) ∨ IP (IS i)` and blank-node values in IR, matching the
  text. Faithful.
- Prior knowledge: not found. Pat Hayes on public-rdf-dawg (30 January 2006,
  https://lists.w3.org/Archives/Public/public-rdf-dawg/2006JanMar/0333.html) states the opposite: "the
  entailments defined in the RDF spec all hold between 'generalized RDF' graphs ... the lemmas stated
  there all apply". Searched w3c/rdf-semantics issues ("blank node predicate", "generalized") and the web.
- Minimal input: none saved (the case cannot be expressed to any tool, see below).
- Implementations: NOT-TESTED. No available system decides simple entailment between generalized graphs;
  SPARQL forbids blank nodes in predicate position and treats a predicate variable as a match, not as an
  existential over IR.
- Impact: NOT-TESTED. Affects only people reasoning about simple entailment on generalized RDF.

### NRDF-5: I(rdf:langString) is not fixed by the D-interpretation conditions

- Source: `rdf-semantics.md` O3. Spec: §7.1 fixes I(aaa) only "For every other IRI aaa in D"; §8: "x is
  in the value space of I(aaa)" for every aaa in D. §7 prose: rdf:langString is "interpreted to refer to
  a datatype". The value space of I(rdf:langString) is therefore given only in prose; a careful reader
  takes the prose. Same structure in RDF 1.2 §7.1/§8. CONFIRMED-NARROW (gap with a clear intended
  reading). Not found reported. No Part B.

### NRDF-10: freshness of the blank node introduced by rdfD1

- Source: O10. Appendix A says the blank node is "allocated to the literal"; §8.1.1's pattern does not
  say. Both readings give sound rules; one per literal is the stated intent in Appendix A. CONFIRMED-NARROW
  (informative, editorial). No Part B.

### NRDF-12: "RDF entails recognizing {xsd:integer}"

- Source: O12. Read literally, an RDF interpretation recognizing exactly {xsd:integer} does not exist
  (§8 requires rdf:langString and xsd:string), so everything would be entailed. The union reading is
  obviously intended. CONFIRMED-NARROW, editorial; same wording in RDF 1.2 §8.1.1. No Part B.

### NRDF-16: RDF 1.2 Appendix B proofs (satisfiability model, Herbrand model)

- Source observation: `rdf12.md` 2.
- Spec text: "Consider the simple interpretation with universe {x} union all (abstract) triple terms which
  can be formed from x, IEXT(x)= <x,x>, ... IT(yyy,x,zzz) = <yyy,x,zzz> ... This interpretation
  satisfies every RDF graph." and the Herbrand model "n is in IP ... only when the triple <a n b> is in
  the graph" (RDF 1.2 Semantics Appendix B, non-normative).
- Review: for `ex:a ex:p <<( ex:a ex:p ex:a )>>` the object denotes `<x,x,x>`, and `<x,<x,x,x>>` is not in
  IEXT(x). The statement (every graph is satisfiable) is true. In the Herbrand model a predicate that
  occurs only inside a triple term is not in IP, so IT is undefined there, and IR is not closed under IT.
  Real errors in an informative proof.
- Lean: `appB_model_fails` refutes the written model; `every_graph_satisfiable` proves the statement with a
  repaired model. Faithful.
- Prior knowledge: KNOWN. w3c/rdf-semantics #205 (D. Arndt, 2 December 2026, open,
  https://github.com/w3c/rdf-semantics/issues/205) and PR #206 (IEXT(x) = IR × IR); PR #207 (3 December
  2026, https://github.com/w3c/rdf-semantics/pull/207) rewrites the Herbrand model with IP = all predicates
  appearing in G and IR closed under IT, which is the second half of the observation.
- Impact: NO-EFFECT (proof only; no system implements it).

### NRDF-17: rdfs:Proposition "exactly the set of propositions" vs a one-way condition

- Source observation: `rdf12.md` 3.
- Spec text: "RDFS also introduces the class rdfs:Proposition, whose extension is exactly the set of
  propositions as defined in 5.3" (§9, normative) and the only condition "If exist x,y,z such that
  IT(x,z,y)=r then < r,I(rdfs:Proposition)> is in IEXT(I(rdf:type))".
- Review: the condition gives IPR(I) ⊆ ICEXT(I(rdfs:Proposition)) only; nothing excludes other members.
  The prose sentence and the table disagree. Whether this changes any entailment: IT values are not
  observable in RDFS without equality (the editors make this point for injectivity in #199,
  https://github.com/w3c/rdf-semantics/issues/199), so I expect none, but I did not prove it. The
  swapped variables in "IT(x,z,y)" are bound variables and harmless (the wording comes from the 2025
  proposal in #69, https://github.com/w3c/rdf-semantics/issues/69). Also, the prose relies on IPR, which
  is defined in the non-normative §5.3. CONFIRMED-NARROW.
- Lean: `RdfsInterp.IPR_subset_Proposition` transcribes the inclusion only; it shows the modelling choice,
  not a consequence.
- Prior knowledge: not found (#69, #185, #190, #194 discuss rdfs:Proposition, not the "exactly").
- Implementations: NOT-TESTED (no RDFS reasoner with RDF 1.2 triple-term support available here; the
  RDF 1.2 test `triple-terms-propositions` tests only the inclusion direction).

### NRDF-20: RDF 1.2, IS into IR ∪ IP vs blank nodes into IR

- Source: `rdf12.md` 9. Same argument and same counterexample as NRDF-3; RDF 1.2 §4 repeats "All the
  definitions in this document apply unchanged to generalized RDF ..." and extends it to symmetric RDF;
  the claims in §5.3 are non-normative. CONFIRMED-NARROW, not found reported, NOT-TESTED.

### NRDF-21: RDF 1.2 §5.3 satisfaction via asserted facts

- Source: `rdf12.md` 4. Spec: "FEXT(G, I, A) = { IT( [I+A](s), I(p), [I+A](o) ) | s p o. is in G }" and
  "An interpretation I (simply) satisfies a graph G if and only if ... FEXT(G,I,A) are a subset of
  F(I)". If I(ex:p) is in IR but not IP, IT is undefined for that triple; read as set-builder notation
  with undefined members dropped, `ex:a ex:p ex:b` would be satisfied, while §5.1 makes it false. §5.3 is
  non-normative and calls this a "general definition of satisfiability", so two definitions of
  "satisfies" can disagree. Intended reading (every triple must give a defined fact) is clear.
  CONFIRMED-NARROW. Lean `satisfies_iff_facts` proves agreement under the intended reading. Not found
  reported. NOT-TESTED (no implementation uses this definition).

### NRDF-22: "appears in" recurses only through the object

- Source: `rdf12.md` 8. Spec (RDF 1.2 Concepts §3.2): "If the object of t is an RDF triple t2, then any
  RDF term appearing in t2 also appears in t." In symmetric and generalized RDF (non-normative §7) a
  triple term can be the subject, and the Semantics' patterns ("Any triple ttt such that "sss"^^ddd
  appears in ttt", GrdfD1, Grdfs14) and Semantics' claim that its definitions apply unchanged to
  symmetric RDF then do not reach terms inside a subject triple term. Only matters outside RDF proper.
  CONFIRMED-NARROW, not found reported. NOT-TESTED (no implementation of the generalized closure).

### NRDF-31: dataset isomorphism applies M to predicates that need not be nodes

- Source: `rdf-concepts.md` 3. Spec (RDF 1.1 Concepts §4.1): "a bijection M between the nodes, triples and
  graphs ... M(<s, p, o>)= <M(s), M(p), M(o)>". A predicate need not be a node; "M is the identity map on
  literals and URIs" gives the intended reading. RDF 1.2 Concepts §4.1 replaces M by an "isomorphic
  RDF-term mapping" on all terms, which removes the gap. The "URIs" wording is erratum 29 (editorial).
  CONFIRMED-NARROW. No Part B (no implementation computes dataset isomorphism from this text; the
  related condition-6 problem is erratum 27).

### NRDF-32: rdf:langString "has no datatype" yet is a recognized datatype IRI

- Source: `rdf-concepts.md` 7. Concepts §5: "No datatype is formally defined for this IRI"; §3.3 requires
  it as datatype IRI; RDF Semantics §7 resolves it ("classified as a datatype IRI, and interpreted to
  refer to a datatype, even though no L2V mapping is defined for it", and gives its value space). Clear
  intended reading across the two documents. CONFIRMED-NARROW (weak). No Part B.

### One-line items

- NRDF-4 (O4): ALREADY AUDITED, `audit/semweb/rdf-semantics.md` "Candidates rejected" (Concepts says tag
  value space is lower case).
- NRDF-6 (O1): REFUTED. Semantics §4 lists "isomorphic" among the terms taken from RDF Concepts, whose
  §3.6 defines it by a bijection; the informal sentence is not the definition.
- NRDF-7 (O5): ALREADY AUDITED, RS-5 (w3c/rdf-semantics #202, PR #203).
- NRDF-8 (O8): ALREADY AUDITED (#139, fixed in RDF 1.2).
- NRDF-9 (O9): ALREADY AUDITED, rdf-semantics.md "Checked and found sound" (property 3 with disjoint
  blank nodes).
- NRDF-11 (O11): ALREADY AUDITED, RS-4.
- NRDF-13 (O13): KNOWN, RDF 1.1 erratum 5, fixed in RDF 1.2 (w3c/rdf-semantics #2).
- NRDF-14 (O14): ALREADY AUDITED, RS-1 (#46).
- NRDF-15 (O15): REFUTED. "Let D be a set of IRIs identifying datatypes" is a precondition.
- NRDF-18 (`rdf12.md` 6): REFUTED. RDF 1.2 Concepts §3.4: "Two [BCP47]-complying strings that differ
  only by case represent the same language tag", so pairs with lower-cased tags are all pairs of a string
  and a language tag.
- NRDF-19 (`rdf12.md` 7): REFUTED, same sentence: the tag as written and its lower-case form are the same
  language tag, so term-equal literals have equal values.
- NRDF-23 (`rdf12.md` 5): REFUTED. `"chat"@fr` and `"chat"@FR` are the same literal in RDF 1.2, and IL is
  a function on literals.
- NRDF-24 (`rdf12.md` 1): REFUTED; a mismatch between the task brief and the draft, not a spec defect.
- NRDF-25 (`rdf12.md` 10): ALREADY AUDITED, RS-4.
- NRDF-26 (`rdf12.md` 11): ALREADY AUDITED, RS-5 (#202).
- NRDF-27 (`rdf12.md` 12): REFUTED; the translator records it as not a defect, and the axioms are the
  intended content.
- NRDF-28 (`rdf12.md` 13): KNOWN for "triple term term" (PR #209,
  https://github.com/w3c/rdf-semantics/pull/209); the second half (one constructor for triple and
  triple term) is a modelling note, not a defect.
- NRDF-29 (`rdf-concepts.md` 4): ALREADY AUDITED, `audit/semweb/rdf-model.md` "Candidates rejected"
  (KNOWN as RDF 1.1 erratum 27, fixed in RDF 1.2).
- NRDF-30 (`rdf-concepts.md` 5): ALREADY AUDITED, same entry ("the 'nodes' of a dataset are undefined").
- NRDF-33 (`rdf-concepts.md` 2): REFUTED by RDF 1.1 Concepts §3.3 "The value space of language tags is
  always in lower case"; this is also the reason the earlier audit rejected NRDF-4.
- NRDF-34 (`rdf-concepts.md` 1): ALREADY AUDITED, RDFMODEL-5.
- NRDF-35 (`rdf-concepts.md` 6): REFUTED; allocating an IRI for a non-normative datatype in a normative
  section is coherent.
- NRDF-36 (`rdf-concepts.md` 8): REFUTED; §3.3's "if and only if" well-formedness clause excludes the case.
- NRDF-37 (`rdf-concepts.md` 9): REFUTED; for rdf:HTML and rdf:XMLLiteral the document defines value
  equality by isEqualNode, so "exactly one value" holds up to that equality (both datatypes
  non-normative).
- NRDF-38 (`rdf-concepts.md` 10): REFUTED; a global freshness condition is intended and cannot be checked
  locally.
- NRDF-39 (`rdf-concepts.md` 11): REFUTED; the informative value-space column points to XSD, which defines
  the exclusion.

## Tools and versions

| Tool | Version | Use |
|---|---|---|
| Apache Jena | 5.2.0 (RDFSRuleReasoner levels full, default, simple; ARQ) | NRDF-1, NRDF-2 |
| Eclipse RDF4J | 5.1.3 (MemoryStore, SchemaCachingRDFSInferencer) | NRDF-1, NRDF-2 |
| rdflib + owlrl | 7.6.0 + 7.6.2 (RDFS_Semantics, OWLRL_Semantics, axiomatic triples on) | NRDF-1, NRDF-2 |
| pyoxigraph | 0.5.14 (no reasoning) | NRDF-1 control, NRDF-2 |
| OpenJDK | 21.0.11 | |

All reused from the earlier audit's installs under `$DATA/semweb-audit-scratch/rdf-semantics/wild/`.
Commands in `semweb_ext/newdefects/rdf-core/COMMANDS.md`; runners `JenaRdfs.java`, `Rdf4jRdfs.java`,
`run_py.py`. GitHub issue and PR texts consulted read-only with `gh api` (saved under the scratch
directory, not in the repository).

## Not done

- No proof that "exactly" vs inclusion for rdfs:Proposition (NRDF-17) leaves RDFS entailment unchanged;
  argued only.
- NRDF-3/20/21/22 could not be run: no implementation decides simple entailment on generalized or
  symmetric graphs, or uses the §5.3 fact-based definition.
- No RDF 1.2 RDFS reasoner with triple-term support was tested.
- Mailing-list archives were searched only through web search, not read month by month; the
  w3c/rdf-concepts and w3c/rdf-star-wg trackers were searched by keyword only.
- The side finding in NRDF-1 (no tested RDFS reasoner derives `rdf:langString rdf:type rdfs:Datatype`)
  was not investigated further.
- No Lean file was compiled.
