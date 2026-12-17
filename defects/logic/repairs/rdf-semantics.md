# RdfSemantics: specification repairs

Findings: `defects/logic/rdf-semantics.md`. Lean: `LeanSemanticWeb/Logic/RdfSemantics.lean`
(compiles with zero errors; every theorem below depends only on `propext`, `Classical.choice`,
`Quot.sound`).

## Lean coverage

| Finding | Defect in Lean | Repair in Lean | Not formalised |
|---|---|---|---|
| RS-1 | yes: consistency, entailment over full RDFS interpretations, and non-derivation (`rs1_completeness_fails_full`) | on witness, plus general local soundness of the new rule (`repair_rs1`, `repair_rdfs4E_sound`, `repair_rdfs_contains_old`) | completeness of the repaired closure in general; datatype identity ("I(aaa) is the datatype identified by aaa") |
| RS-2 | yes (`rs2_completeness_fails`) | on witness, plus general soundness of rdfD1a (`repair_rs2`, `repair_rdfD1a_sound`) | general completeness; datatype identity |
| RS-3 | yes, RDF (RDF 1.1 and 1.2 CRD closures) and RDFS (RDF 1.1 closure), with consistency (`rs3_rdf_completeness_fails`, `rs3_rdfs_completeness_fails_full`) | on witness, plus soundness of the added axioms (`repair_rs3_rdf`, `repair_rs3_rdfs`, `repair_cmpS_sound`) | RDFS case for the RDF 1.2 CRD closure; general completeness |
| RS-4 | yes, both readings (`rs4_readings_diverge`) | on witness, plus soundness of GrdfD1 on language-tagged and xsd:string literals (`repair_rs4`, `repair_grdfD1_lang_sound`, `repair_grdfD1_str_sound`) | BCP 47 tag syntax; rdf:dirLangString literals |
| RS-5 | yes (`rs5_dentails_not_simple`, `rs5_rdfs_not_rdf_full`) | yes, general (`repair_rs5`) | the xsd:decimal lexical map is implemented only for the "d+" and "d+.d+" forms |

**Gap closed in this round:** RDFS-consistency of the RS-1 and RS-3 premises. `RdfsInterpS` transcribes
every RDFS semantic condition of Section 9; `rdfsModel` is an explicit RDFS interpretation of it.
`rs1_premise_rdfs_consistent` and `rs3_premise_rdfs_consistent` prove that the premises are true in it.
The new full-form theorems state that entailment holds over all `RdfsInterpS`, not only the weakened
`RdfsInterpW`.

**Gaps left:**
- **Completeness of the repaired rules is not proved.** No one has proved it for RDF 1.1 or 1.2
  (w3c/rdf-semantics#76, #190), and it is a research-size task.
- **Datatypes are abstract domain elements**, not "the datatype identified by" their IRI.
- **Triple terms (RDF 1.2) are not modelled.**

## RS-1: fresh IRIs of E are not typed rdfs:Resource

- **Amended text:** RDF 1.1, Appendix A, second procedure. Insert after old step 3 ("If no triples were
  added in step 2., add the RDF (and RDFS) axiomatic triples which contain rdf:_1."):
  > Apply the rules GrdfD1 (and rdfs1, rdfs4a and rdfs4b) to the triples of E, adding their
  > conclusions to the set.

  This is the RDF 1.2 CRD repair, step 4: "Apply the rule GrdfD1 (and rdfs1 and rdfs4) but using E
  instead of S in the antecedent." I adopt it. It is sufficient for RS-1 because every IRI and literal
  of E becomes typed rdfs:Resource. Blank nodes of E also become typed, but harmlessly: such a triple
  is a valid entailment under any instance.
- **Why:** it is the smallest change, and the WG already chose it (issue #46).
  - Rejected: adding `aaa rdf:type rdfs:Resource` for every IRI as an axiom. That gives an infinite set
    and breaks finiteness of the closure.
  - Reasoners that materialise RDFS (Jena, RDF4J) only answer for terms in the data, so they never
    meet the case.
- **Compatibility:** the closure only grows. Every previously derived entailment stays; new ones are
  only RDFS tautologies about E's terms.
- **Lean:**
  - `repair_rs1`: the repaired RDFS closure entails E1.
  - `repair_rdfs4E_sound`: the added rule is sound in every RDFS interpretation.
  - `repair_rdfs_contains_old`: the repaired closure contains the RDF 1.1 closure, so no previous
    derivation is lost.

## RS-2: the value-space condition entails `_:x rdf:type ddd` from nothing

- **Amended text:** RDF 1.1 Section 8.1.1. Add the RDF 1.2 pattern verbatim:
  > rdfD1a | any S | for ddd in D with non-empty value space | `_:nnn rdf:type ddd .`

  In Appendix A step 4, old text "Apply the rules GrdfD1 and rdfD2 (and the rules rdfs1 through
  rdfs13)" becomes:
  > Apply the rules GrdfD1, rdfD1a and rdfD2 (and the rules rdfs1 through rdfs13) ..., where rdfD1a
  > is applied once for each ddd in D, with a blank node that does not occur in S or E.

  The last clause is PR #204's wording ("using for each ddd a distinct blank node _:nnn that does not
  occur in S or E"). It improves the CRD, which lists rdfD1a among rules applied "to exhaustion"; read
  literally, that would create infinitely many fresh blank nodes.
- **Why:** this is the WG's fix (#44). Applying the rule once keeps the closure finite.
- **Compatibility:** the closure gains one blank-node triple per datatype in D. No previous result
  changes.
- **Lean:**
  - `repair_rs2`: the repaired closure entails E2.
  - `repair_rdfD1a_sound`: for both datatypes in D11, every RDF interpretation satisfies
    `_:n rdf:type ddd`.

## RS-3: container-membership axioms only for rdf:_n occurring in E

- **Amended text:** RDF 1.1, Appendix A, second procedure, step 2. Old text: "For each container
  membership property IRI which occurs in E, add the RDF (and RDFS) axiomatic triples which contain that
  IRI." New text (identical to open PR #204):
  > For each container membership property IRI which occurs in S or E, add the RDF (and RDFS)
  > axiomatic triples which contain that IRI.

  Same change in step 2 of the first procedure ("For every container membership property IRI which
  occurs in E, ...").

  Optional simplification, which is what the Lean model uses: step 3 becomes "Add the RDF (and RDFS)
  axiomatic triples which contain rdf:_1." (unconditionally). PR #204 keeps the condition "If no
  triples were added in step 2". Both are sound. The unconditional form keeps the old closure inside
  the new one.
- **Why:** this restores ter Horst's own procedure ("appears in either S or G", 2005), which RDF 1.1
  mis-transcribed.
  - PR #204's text is sufficient. I adopt it.
  - Rejected: adding all rdf:_n axioms. That makes the closure infinite.
- **Compatibility:** the closure grows by at most four triples per rdf:_n in S. Entailments to
  `rdf:Property` and `rdfs:member` from data that uses rdf:_n become derivable. Nothing previously
  derived is lost (`repair_rdf_contains_old`, `repair_rdfs_contains_old`).
- **Lean:**
  - `repair_rs3_rdf`: the repaired RDF closure entails E3.
  - `repair_rs3_rdfs`: the repaired RDFS closure entails E3', via rdfs12 and rdfs7.
  - `repair_cmpS_sound`: the added axioms hold in every RDFS interpretation, for every n ≥ 1.

## RS-4: does GrdfD1 match language-tagged strings?

- **Amended text:** RDF 1.1 Appendix A, GrdfD1. Old: "xxx aaa "sss"^^ddd . for ddd in D" ⇒
  ""sss"^^ddd rdf:type ddd .". New (in the RDF 1.2 style "Any triple ttt such that ..."):
  > GrdfD1 | any triple ttt such that lll appears in ttt, where lll is a literal whose datatype IRI
  > ddd is in D (for a language-tagged string, ddd is rdf:langString; for a directional
  > language-tagged string, ddd is rdf:dirLangString) | `lll rdf:type ddd .`

  rdfD1 gets the same wording.
- **Why:** it makes the reading explicit that listing rdf:langString in D already implies. Under the
  other reading that listing would be idle.
  - Rejected: an extra rule for language-tagged strings only. The single rule is simpler.
  - Rule engines that implement the rule on the datatype of the literal (as most RDF libraries expose
    it) already behave this way.
- **Compatibility:** no change under the intended reading. Engines that matched only `^^`-literals gain
  `"..."@tag rdf:type rdf:langString`.
- **Lean:**
  - `repair_rs4`: the repaired closure, with `litDT true`, entails E4.
  - `repair_grdfD1_lang_sound` and `repair_grdfD1_str_sound`: the rule is sound in every RDF
    interpretation for language-tagged strings and for xsd:string literals.
  - Not proved for `"sss"^^rdf:langString` without a tag: no such legal literal exists, and IL is
    unconstrained on it in the model.

## RS-5: reversed monotonicity statements

- **Amended text:**
  - Section 7.2, old: "so that if D ⊂ E and S E-entails G then S must D-entail G. ... so if S D-entails
    G then S simply entails G." New:
    > so that if D ⊂ E and S D-entails G then S must E-entail G. ... so if S simply entails G then S
    > D-entails G.
  - Section 9.2, old: "if S RDFS entails E then S also RDF entails E". New:
    > if S RDF entails E then S also RDFS entails E

  This matches open PR #203 (#202). I adopt it; it is sufficient.
- **Why:** it follows from the subclass relation that the sentences themselves invoke ("every RDFS
  interpretation is an RDF interpretation").
- **Compatibility:** prose only; no entailment changes.
- **Lean:** `repair_rs5`, in general:
  - every simple entailment is a {xsd:decimal}-entailment, and every RDF entailment is an RDFS
    entailment (over full RDFS interpretations);
  - the inclusions are strict, by the original witnesses.
