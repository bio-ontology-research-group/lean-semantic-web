# Vocabularies: repairs and Lean coverage

Lean module: `LeanSemanticWeb/Logic/Vocabularies.lean` (compiles, no sorry/axiom/native_decide; new repair theorems depend on at most `propext`, `Quot.sound`). Findings: `defects/logic/vocabularies.md`. No implementation was run for this task.

## Lean coverage

| ID | Defect certified in Lean | Repair certified in Lean | NOT formalised |
|---|---|---|---|
| VOC-1 | yes, for Inferences 5, 6, 9 only, under both readings (sequential `Step`, parallel `parRound`) | yes: equivalence-relation laws in general; on witness for both readings | Inferences 7-8, 10-21 and the uniqueness constraints; validity of the witness (argued by inspection); that the chase result is hom-equivalent in general (cited from Fagin et al., not proved) |
| VOC-2 | no (hand-typed illustration only; evidence is the downloaded file and the OWL API output) | no (illustration `repair_provO_no_punning` on hand-typed list) | the file itself, the six-vs-five count, any OWL profile check |
| VOC-3 | partly: non-simplicity computed on a hand-typed 12-role hierarchy; the SKOS conditions are transcribed | yes for the checker: sound (`repair_clash_sound`), flags Ex. 27, not Ex. 25 | completeness of the checker (no proof that unflagged graphs have a model); the OWL 2 Section 11.2 definition itself (restated, not imported) |
| VOC-4 | no (illustration: two hand-typed lists) | no (illustration `repair_xl_header`) | the RDF file; the numbering mismatch |
| VOC-5 | yes, given the hypothesis that xsd:string and xsd:gMonth value spaces are disjoint | yes: model with a January instance (`repair_time_January_satisfiable`) | that the Turtle literal is xsd:string (RDF 1.1 fact, not formalised); OWL 2 datatype-map behaviour |

Gaps closed in this round: the parallel-round reading and repaired equivalence for VOC-1; a general soundness theorem for the VOC-3 check. Left open: see last column.

## VOC-1: normal forms and equivalence

**Amended text** (PROV-CONSTRAINTS Section 7.1). Old: "Appendix A gives a proof that normalization terminates and produces a unique (up to isomorphism) normal form." New: "Appendix A gives a proof that normalization terminates. Normal forms obtained by different orders of application need not be isomorphic, but any two are homomorphically equivalent." Old: "Two valid PROV instances are equivalent if they have isomorphic normal forms." New: "Two valid PROV instances are equivalent if their normal forms are homomorphically equivalent, that is, there are substitutions, leaving constants fixed and mapping existential variables to terms, mapping each normal form into the other." In Section 2, replace "(whose normal forms exist and are unique up to isomorphism)" by "(whose normal forms exist and are unique up to homomorphic equivalence)", and in Section 7.1 replace "(This is because a valid instance has a unique normal form up to isomorphism [DBCONSTRAINTS].)" by "(This is because the normal forms of a valid instance are unique up to homomorphic equivalence [DBCONSTRAINTS].)".

**Why**: the cited database result (Fagin et al.) gives exactly homomorphic equivalence. Alternatives rejected: fixing a rule order (the spec explicitly allows any order and any equivalent algorithm); taking the core of the normal form (unique up to isomorphism, but needs a core computation, which is NP-hard in general). Homomorphic equivalence is checkable by two homomorphism searches; for the small normal forms of PROV this is what a validator would do.

**Compatibility**: instances with isomorphic normal forms stay equivalent; pairs like I0 and I0 + `wasGeneratedBy(e0,a1)` become equivalent (they were not under the parallel reading, and ill-defined under the sequential one). Validity verdicts are unchanged.

**Lean**: `repair_homEq_refl`, `repair_homEq_symm`, `repair_homEq_trans` (an equivalence relation); `repair_iso_implies_homEq` (coarser than isomorphism, positive examples preserved); `repair_witness_seq` (the two normal forms of the witness are equivalent); `repair_witness_par` (parallel reading: I0 and J1 equivalent, so "applying an inference preserves equivalence" holds on the witness). Not proved: that in general all chase outcomes are homomorphically equivalent.

## VOC-2: PROV-O file and "five axioms"

**Amended text** (PROV-O Section 1): Old: "With the exception of five axioms, PROV-O conforms to the OWL-RL profile [OWL2-PRIMER]." New: "With the exception of six axioms, PROV-O conforms to the OWL-RL profile [OWL2-PRIMER]." Table 5 (Appendix A): add the row `prov:qualifiedInfluence rdfs:domain [ owl:unionOf (prov:Activity prov:Agent prov:Entity) ]`; Table 6: add `prov:qualifiedInfluence` / `rdfs:domain` / `prov:Influence`? (the file has no such closest-superclass domain axiom; if none is wanted, state "(implied: owl:Thing)"). Ontology file `prov-o.owl`: delete the two `owl:AnnotationProperty` declarations for `prov:wasRevisionOf` and `prov:specializationOf`, and in the ontology header replace `prov:specializationOf <.../prov-o>` and `prov:wasRevisionOf <.../prov-o-20130312>` by `dct:isVersionOf` and `owl:priorVersion`.

**Why**: the header statements are metadata about the ontology, for which standard annotation properties exist; keeping the object-property declarations preserves all PROV-O inferences. Rejected: renaming the object properties (breaks every user).

**Compatibility**: ontology-header triples change; no instance data or entailments change; OWL 2 DL loaders stop rejecting the file for punning (the undeclared Dublin Core annotation properties still need declarations).

**Lean**: `repair_provO_no_punning` is an ILLUSTRATION on a hand-typed list (certified: no property IRI with two kinds). It is not evidence about the file.

## VOC-3: SKOS S27 / S46 outside OWL 2 DL

**Amended text** (Section 8.4, after S27; same after S46): New note: "In OWL 2, S27 and S46 would be DisjointObjectProperties axioms; as `skos:broaderTransitive` and `skos:exactMatch` are transitive (S24, S45) and hence not simple, these axioms are outside OWL 2 DL and are meaningful only under the OWL 2 RDF-Based or Direct Semantics-for-Full reading (owl:propertyDisjointWith). Two properties are disjoint if no pair of resources is in both of their extensions. A conformance checker may detect violations of S27 by testing whether any pair linked by skos:related is also linked by the transitive closure of skos:broader or skos:narrower (in either direction)." Appendix C.2: replace "[OWL-SEMANTICS] [OWL-REFERENCE]" by "[OWL-SEMANTICS] [OWL-REFERENCE], with property disjointness (S13, S27, S46, S58) interpreted as above".

**Why**: documents the definition the examples already rely on and gives implementers the closure check; matches tools such as qSKOS/skosify that use graph checks. Rejected: changing S27 to `broader` (loses Example 27, see `weakening_misses_ex27`), or dropping transitivity of exactMatch (breaking change).

**Compatibility**: no existing data changes status; the amended text only documents behaviour.

**Lean**: `repair_clash_sound` (any graph flagged by the closure check has no model of the S-conditions: the check is sound), `repair_flags_ex27`, `repair_ex25_not_flagged`; earlier: `s27_not_DL`, `weakening_misses_ex27`. Completeness of the check is not proved.

## VOC-4: SKOS-XL RDF file

**Amended text** (`skos-xl.rdf`): header list "These are: S51 S55 S56 S57" becomes "S51 S55 S56 S57 S58"; comments on `labelRelation` become S59 (ObjectProperty), S60 (domain), S61 (range), S62 (Symmetric); add to `skosxl:prefLabel`, `altLabel`, `hiddenLabel` the comment `<!-- S58 (not formally stated) --> rdfs:comment "skosxl:prefLabel, skosxl:altLabel and skosxl:hiddenLabel are pairwise disjoint properties."`.

**Why**: mirrors how the core SKOS file records S13. **Compatibility**: comments only; no triple semantics change.

**Lean**: `repair_xl_header` (illustration, hand-typed lists).

## VOC-5: OWL-Time `time:January`

**Amended text** (`time.ttl`): Old: `owl:hasValue "--01" ; owl:onProperty :month` New: `owl:hasValue "--01"^^xsd:gMonth ; owl:onProperty :month`. (Alternative: delete the deprecated class.)

**Why**: matches the typed values (`"--04"^^xsd:gMonth`) used elsewhere and the `allValuesFrom xsd:gMonth` restriction; deletion would drop a class kept deliberately for backward compatibility. **Compatibility**: instances of `time:January` become possible; nothing that is satisfiable today changes.

**Lean**: `repair_time_January_satisfiable` (a model with a January instance exists under the repaired literal; the unrepaired version is `time_January_unsatisfiable`).
