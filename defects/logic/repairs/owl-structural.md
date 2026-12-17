# OwlStructural: specification repairs

Findings: `defects/logic/owl-structural.md`. Lean: `LeanSemanticWeb/Logic/OwlStructural.lean`, section "Repairs". All theorems listed here compile with no `sorry`. They depend at most on `propext`, `Classical.choice` and `Quot.sound`.

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| OWLSTRUCT-1 n-ary equivalence vs simple roles | partly | yes (general, for the whole witness class); round-trip agreement on witness only | Undecidability of counting on transitive roles (cited, not proved); top/bottom properties; general equivalence of the n-ary and RDF-split forms under the repair |
| OWLSTRUCT-2 DS1 false | yes (data part) | partly (general proof on a monotone fragment, plus the witness) | Object part, complements and rdfs:Literal in definitions, lexical/facet spaces, the full entailment direction |
| OWLSTRUCT-3 one ⋅FS for all datatypes | yes | yes (both repairs coincide for all v, x on the modelled pair) | Facets other than minInclusive; real numbers modelled as halves n/2 |
| OWLSTRUCT-4 anonymous condition 3 vs example | yes (on the example) | yes (general: repair accepts everything the old text accepted; example accepted; negatives rejected) | General correctness of the executable forest test; the computation of trees; that rolling-up works under the repaired condition |

Gaps closed in this round:
- Property-hierarchy restriction met by the OWLSTRUCT-1 witness: `AxA_no_chains`, together with `AxA_lit_edges_empty`.
- RDF round-trip divergence: `AxA_roundtrip_divergence`.
- General repair theorems for OWLSTRUCT-1, OWLSTRUCT-2 (fragment), OWLSTRUCT-3 and OWLSTRUCT-4.

---

## OWLSTRUCT-1: n-ary EquivalentObjectProperties in the property hierarchy

- **Amended text** (Syntax 11.1, definition of →).
  Old: "if Ax contains an axiom EquivalentObjectProperties( OPE1 OPE2 ), then OPE1 → OPE2 and OPE2 → OPE1 hold; and"
  New: "if Ax contains an axiom EquivalentObjectProperties( OPE1 ... OPEn ), then OPEi → OPEj holds for each 1 ≤ i ≤ n and each 1 ≤ j ≤ n; and"
- **Why this repair**: It matches the normative RDF mapping, which splits the axiom into binary ones, and it matches deployed behaviour (the OWL API's `OWLObjectPropertyManager` uses `walkPairwise`). I rejected the alternative of a general sentence "n-ary axioms abbreviate their binary pairs": it is wider than needed, and it is wrong for DisjointClasses-style constructs that have the duplicate-argument problem (errata no. 6).
- **Compatibility**: Only functional-syntax, OWL/XML or Manchester documents (or API-built ontologies) that use an equivalence axiom with three or more arguments, a composite member and a simple-role context on another member. These lose OWL 2 DL status, which they would already lose after an RDF round trip. RDF documents are unaffected.
- **Lean**:
  - `repair_equiv_member_not_simple` (general): under the repaired rule, any member of an equivalence axiom with a composite member is not simple. This holds for any arity and any ontology, so the whole witness class is excluded.
  - `repair_roundtrip_agrees`: the n-ary witness and its RDF split are both rejected, so the round trip no longer changes the result.
  - `repair_keeps_positive`: a ternary equivalence without transitivity still passes.
  - Supporting lemma: `mem_pairs`.

## OWLSTRUCT-2: Theorem DS1

- **Amended text** (Direct Semantics, Section 3, Theorem DS1).
  Old: "Let O1 and O2 be OWL 2 DL ontologies over a vocabulary V and D = ( NDT , NLS , NFS , ⋅ DT , ⋅ LS , ⋅ FS ) a datatype map such that each datatype mentioned in O1 and O2 is rdfs:Literal, a datatype defined in the respective ontology, or it occurs in NDT."
  New: "Let O1 and O2 be OWL 2 DL ontologies over a vocabulary V and D = ( NDT , NLS , NFS , ⋅ DT , ⋅ LS , ⋅ FS ) a datatype map such that each datatype mentioned in O1 and O2 is rdfs:Literal, a datatype defined in the respective ontology, or it occurs in NDT, and such that no datatype defined in O1 or O2 occurs in NDT'."
  The new clause refers to D', so move the sentence after the definition of D', or add it at the end of the D' sentence.
  Also, in the proof, after "one can assume that each defined datatype has been recursively replaced with its definition", add: "(this is possible because, by assumption, no defined datatype occurs in NDT')".
- **Why this repair**: It is the minimal condition under which the proof's unfolding step is valid. The alternative, forbidding in Syntax 11.2 the definition of any datatype supported by some reasoner, cannot be stated syntactically, because the datatype map is not part of the ontology. Implementations are unaffected; the section is informative.
- **Compatibility**: None. No document changes status; only the informative theorem's scope narrows.
- **Lean**:
  - `repair_DS1_witness_excluded`: the counterexample violates the new hypothesis.
  - `repair_DS1_fragment` (general on a fragment): for ontologies made of datatype definitions whose right-hand sides are built from datatypes and intersections, if the defined datatypes are outside NDT' and D' extends D, then every model w.r.t. D extends to a model w.r.t. D'. This is the consistency direction of the repaired DS1 on that fragment.
  - Not covered: complements, rdfs:Literal, the object part, lexical and facet spaces.

## OWLSTRUCT-3: one facet function for all datatypes

- **Amended text** (Direct Semantics 2.1 and 2.2).
  Old: "For each datatype DT ∈ NDT and each pair ( F , v ) ∈ NFS(DT), the interpretation function ⋅ FS assigns to ( F , v ) the set ( F , v )FS ⊆ (DT)DT."
  New: "For each datatype DT ∈ NDT and each pair ( F , v ) ∈ NFS(DT), the interpretation function ⋅ FS assigns to DT and ( F , v ) the set ( F , v )FS_DT ⊆ (DT)DT."
  Old: "( F , v )FS for each ( F , v ) ∈ NFS(DT) are required to coincide with the definitions for DT in the OWL 2 datatype map."
  New: "( F , v )FS_DT for each ( F , v ) ∈ NFS(DT) are required to coincide with the definitions for DT in the OWL 2 datatype map."
  Old (2.1, VFA): "VFA is the set of pairs ( F , lt ) for each constraining facet F, datatype DT ∈ NDT, and literal lt ∈ VLT such that ( F , ( LV , DT1 )LS ) ∈ NFS(DT), where LV is the lexical form of lt and DT1 is the datatype of lt."
  New: "VFA is the set of triples ( DT , F , lt ) for each constraining facet F, datatype DT ∈ NDT, and literal lt ∈ VLT such that ( F , ( LV , DT1 )LS ) ∈ NFS(DT), where LV is the lexical form of lt and DT1 is the datatype of lt."
  Old (2.2): "⋅ FA is the facet interpretation function that is defined as ( F , lt )FA = ( F , (lt)LT )FS for each ( F , lt ) ∈ VFA."
  New: "⋅ FA is the facet interpretation function that is defined as ( DT , F , lt )FA = ( F , (lt)LT )FS_DT for each ( DT , F , lt ) ∈ VFA."
  Table 3, DatatypeRestriction row, old: "(DT)DT ∩ ( F1 , lt1 )FA ∩ ... ∩ ( Fn , ltn )FA"; new: "(DT)DT ∩ ( DT , F1 , lt1 )FA ∩ ... ∩ ( DT , Fn , ltn )FA".
- **Why this repair**: Syntax Section 4 is already per datatype ("Each such pair is mapped to a subset of the value space of the datatype"). The alternative, dropping "⊆ (DT)DT" and mapping each pair to its widest set, is shorter, but needs a global "widest set" that the OWL 2 map does not define for every facet. Both give the same data ranges, because Table 3 intersects with (DT)DT.
- **Compatibility**: None. No entailment changes.
- **Lean**:
  - `FS_unsatisfiable`: the defect.
  - `FS_indexed_satisfiable`: the repaired definition is satisfiable.
  - `repair_FS_readings_coincide` (general for all v, x): after intersecting with (DT)DT, the indexed set equals the widest set.

## OWLSTRUCT-4: third anonymous-individual condition

- **Amended text** (Syntax 11.2, Restrictions on the Usage of Anonymous Individuals).
  Old: "each tree in F contains at least one anonymous individual _:x such that the set Ax contains at most one assertion of the form ObjectPropertyAssertion( OPE _:x a ) or ObjectPropertyAssertion( OPE a _:x ) with a a named individual."
  New: "each tree in F contains at least one anonymous individual _:x such that, for each named individual a, the set Ax contains at most one assertion of the form ObjectPropertyAssertion( OPE _:x a ) or ObjectPropertyAssertion( OPE a _:x )."
- **Why this repair**: This is the only reading under which the spec's own example is OWL 2 DL, and it is strictly weaker than the current text, so nothing currently in OWL 2 DL leaves it. Deleting the condition is a plausible alternative, since rolling up with ObjectHasValue and owl:topObjectProperty seems to need neither reading. I did not adopt it, because that sufficiency is argued, not proved. OWL API 5's DL profile does not check the forest conditions at all (per the review), so neither option changes deployed checkers.
- **Compatibility**: Ontologies in which every tree's candidate roots link to several distinct named individuals, such as the spec's Francis example, become OWL 2 DL. No ontology loses OWL 2 DL status.
- **Lean**:
  - `repair_cond3_weaker` and `repair_cond3_trees` (general): old condition implies repaired condition, per vertex and per tree partition.
  - `repair_anon_examples`: the Francis example passes all three repaired conditions, and the cyclic and diamond negative examples are still rejected.
  - Supporting lemmas: `len_filter_mono`, `namedOf_isNamed`.
