# DOL 1.0 and GeoSPARQL 1.1: audit of translation observations

Saved documents: `full/dol/src/DOL-1.0.txt` (OMG formal/18-09-02, text of the PDF) and `full/geosparql/src/22-047r1.html` (OGC 22-047r1, GeoSPARQL 1.1). Paths of saved files are relative to `<scratch>/`. Test inputs and raw outputs: `semweb_ext/newdefects/new-dol-geo/` (`cases/`, `outputs/`, `COMMANDS.md`). Ids: NDG-1..10 are dol Obs 1,2,3,4,5,6,7,8,10,16; NDG-11..20 are geosparql Obs 2,3,4,6,10,16,19,20,22,24.

Status of the documents. DOL 1.0 is an adopted OMG specification (October 2018); clause 9 (abstract syntax) and clause 10 (semantics) are normative, Annex M (examples) is informative. It is the only version; I found no later DOL version or published errata list (the OMG page needs JavaScript, so this is an absence of evidence from the pages I could read, not a check of OMG's issue database). GeoSPARQL 1.1 is an approved OGC Standard (publication date 2024-01-29); the clauses and Annexes A and B are normative, Annexes C to G informative. The current published copy (docs.ogc.org/is/22-047r1) is byte-identical in size to the saved copy (1,222,777 bytes). The successor work lives in the repository `opengeospatial/ogc-geosparql`, folder `geosparql-next` (master at commit 0ed6a16, 2026-12-09); I fetched its sections and checked each passage (the "next" column below).

## Summary

20 observations, all handled. Verdicts: CONFIRMED-NORMATIVE 9, CONFIRMED-NARROW 8, KNOWN 3, REFUTED 0. Impact classes: UNIFORM-REPAIR 6, NOT-TESTED 8, FOLLOWS-TEXT 2, WRONG-OR-DIVERGENT-REAL 1, DIVERGENT-CONSTRUCTED 1, NO-EFFECT 2.

The results that matter most:
- GeoSPARQL `sfEquals` (Table 2 and Table 6, pattern TFFFTFFFT, NDG-15): two identical points are not "equal". Apache Jena 6.3.0 and Eclipse RDF4J 5.3.1 both answer false for `sfEquals(POINT(1 1), POINT(1 1))`. A real user reported it against Jena (apache/jena#3988); the maintainer closed it as correct behaviour because the point boundary is empty. The pattern is still in the 1.1 text and in the development branch.
- GeoSPARQL Table 6 gives `geof:sfIntersects` the same patterns as `geof:sfTouches` (NDG-12). Read literally, two overlapping polygons do not intersect. Jena and RDF4J ignore the table and answer true (the text is wrong, practice is consistent).
- DOL 1.0 clause 10 contains several semantic definitions that are wrong as written (hide keeps what it hides, reject/select with a basic OMS, conservative extension with module and whole swapped, correspondence source and target swapped, OMS equivalence without a common realization). The reference tool Hets 0.108.0 does not follow the literal text where it can be reached: `hide p` removes p, and an alignment `B2 = A1` with source symbol second is rejected, which matches the grammar and contradicts the semantic clause. Hets does not implement `select`, `cons-ext` and OMS equivalence in a form I could run, so those entries are NOT-TESTED.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NDG-1 | `dol` Obs 1; DOL 1.0 clause 9.7.3 (mapping identifiers to IRIs) | The algorithm returns an error after the loop over enclosing prefix maps even when a binding was found | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NDG-2 | `dol` Obs 2; DOL 1.0 clause 10.3 (union of global environments) | Union is undefined when two libraries declare the same prefix, so importing a library with the standard prefix block has no semantics | CONFIRMED-NORMATIVE | none found; related Hets issues 1767 and 2112 | NOT-TESTED |
| NDG-3 | `dol` Obs 3; DOL 1.0 clauses 10.3.3.7 and 10.3.3.17 (filtering) | With a basic OMS as filter, reject gives the empty signature and select keeps everything | CONFIRMED-NORMATIVE | none for the text; Hets issue 1739 (filtering has no effect) | NOT-TESTED |
| NDG-4 | `dol` Obs 4; DOL 1.0 clause 10.3.3.12 (reductions) | hide gives the same signature as keep, namely the listed symbols | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NDG-5 | `dol` Obs 5; DOL 1.0 clause 10.3.4.11 (OMS equivalences) | Condition 3 does not force the reducts into Real(Oi), so {p} and {not p} are equivalent with the empty mediating OMS | CONFIRMED-NORMATIVE | none found | NOT-TESTED |
| NDG-6 | `dol` Obs 6; DOL 1.0 clause 10.3.4.13 (conservative extension definitions) | Module and whole are swapped, the inclusion N1 to N2 needs the opposite signature order | CONFIRMED-NORMATIVE | none found | NOT-TESTED |
| NDG-7 | `dol` Obs 7; DOL 1.0 clause 10.3.3.20 (OMS definitions) | The strengths %inconsistent, %unsatisfiable, %notccons, %notmcons impose nothing | CONFIRMED-NARROW | none found | NOT-TESTED |
| NDG-8 | `dol` Obs 8; DOL 1.0 clause 10.3.3.18 (extension) | Several strengths impose no condition; the named inclusion link is never created | CONFIRMED-NARROW | none found | NOT-TESTED |
| NDG-9 | `dol` Obs 10; DOL 1.0 clause 10.3.4.18 (correspondences) | Semantics looks up the generalized term in the source and the symbol in the target; the grammar puts the symbol first | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NDG-10 | `dol` Obs 16; DOL 1.0 clause 10.3.2 (insert) | Network elements are looked up by bare IRI but OMS definitions are stored under the logic-postfixed IRI | CONFIRMED-NARROW | none found | NOT-TESTED |
| NDG-11 | `geosparql` Obs 2; GeoSPARQL 1.1 clause 9.2, Table 2 | The disjoint pattern has ten characters (FF**FF****) | CONFIRMED-NARROW | none found | UNIFORM-REPAIR |
| NDG-12 | `geosparql` Obs 3; GeoSPARQL 1.1 clause 11.3, Table 6 | geof:sfIntersects is given the touches patterns | CONFIRMED-NORMATIVE | none found | UNIFORM-REPAIR |
| NDG-13 | `geosparql` Obs 4; GeoSPARQL 1.1 clauses 10.7.5 and 10.7.7 | hasMetricSpatialResolution and hasMetricSpatialAccuracy are printed as object properties with range xsd:double | CONFIRMED-NARROW | none found | DIVERGENT-CONSTRUCTED |
| NDG-14 | `geosparql` Obs 6; GeoSPARQL 1.1 clause 9.5, Table 5 | within is not equivalent to ntpp plus tpp for equal regions | KNOWN | opengeospatial/ogc-geosparql issue 704, open, not fixed in next | FOLLOWS-TEXT |
| NDG-15 | `geosparql` Obs 10; GeoSPARQL 1.1 clause 9.2, Table 2 (and Table 6) | The equals pattern TFFFTFFFT fails for a point compared with itself | CONFIRMED-NORMATIVE | user report against Jena (apache/jena issue 3988), none against the specification | WRONG-OR-DIVERGENT-REAL |
| NDG-16 | `geosparql` Obs 16; GeoSPARQL 1.1 clauses 10.9.33 and 10.9.3 | Perimeter text refers to a non-existent geof:hasLength; area has return type rdf:Resource | KNOWN | opengeospatial/ogc-geosparql issue 484, open, not fixed in next | NO-EFFECT |
| NDG-17 | `geosparql` Obs 19; GeoSPARQL 1.1 Annex B.2 | The SFA mapping table lists a non-existent perimeterLength and omits functions | CONFIRMED-NARROW | none found | NO-EFFECT |
| NDG-18 | `geosparql` Obs 20; GeoSPARQL 1.1 Annex B.1 | The functions summary contradicts the clause signatures for several functions | CONFIRMED-NORMATIVE | related only: issue 335 (how to read Annex B, closed) | UNIFORM-REPAIR |
| NDG-19 | `geosparql` Obs 22; GeoSPARQL 1.1 clauses 10.9.2 and 10.9.3 | Area must be zero for all geometry types other than Polygon, so a MultiPolygon has area zero | KNOWN | opengeospatial/ogc-geosparql issue 381, closed 2022-08-26, text still present in 1.1 and in next | FOLLOWS-TEXT |
| NDG-20 | `geosparql` Obs 24; GeoSPARQL 1.1 Annex A | Dangling and missing requirement identifiers and class membership | CONFIRMED-NARROW | none found | NOT-TESTED |

## Details

### NDG-1: prefix lookup algorithm always ends in an error
- Source observation: `dol.md` Obs 1.
- Spec text: "break out of the while loop" followed after "end while" by "return an error" (saved file `full/dol/src/DOL-1.0.txt`, clause 9.7.3, algorithm for mapping identifiers in basic OMS to IRIs, normative).
- Review: the pseudocode searches enclosing prefix maps `P`, stores `nsi` and breaks out of the loop, and the next statement after the loop is an unconditional `return an error`. Read literally a prefix declared in the library header (outside the basic OMS) is never usable. The surrounding prose says "the prefix map for a basic OMS is essential to determining the semantics of the basic OMS within the DOL library" and the loop would be pointless otherwise, so the intended reading (error only when the loop finds nothing) is obvious. This is a pseudocode slip, not an ambiguity of meaning; I rate it NARROW.
- Lean: `iriOfIdLiteral` follows the text, `iriOfIdLiteral_ignores_library` proves the effect, `iriOfId` is the repaired version. Faithful.
- Prior knowledge: DOL 1.0 is the only version (omg.org/spec/DOL, page not readable here). No erratum found. Hets issue 1884 ("reject a prefix") and 1618 are about different things.
- Minimal input: `cases/ndg-w2-pfx.dol` (library prefix `ex:` used inside an OWL Manchester OMS), `cases/ndg-w2-pfx2.dol` (undeclared prefix).
- Implementations: 

| Tool | Version | Result |
|---|---|---|
| Hets (reference implementation) | 0.108.0 | resolves `ex:` from the library prefix map: output line `Prefix: ex: <http://example.org/lib#>` appears in the OMS (`outputs/NDG-1.hets-prefix.txt`); an undeclared prefix is kept without error (`Class: qq:A`, `outputs/NDG-1.hets-undeclared-prefix.txt`) |

- Field evidence: none searched beyond the Hets tracker.
- Impact class: UNIFORM-REPAIR (one tool): practice follows the intended reading, not the literal pseudocode. Affects implementers who transcribe the algorithm.

### NDG-2: union of global environments needs disjoint prefix maps
- Source observation: `dol.md` Obs 2.
- Spec text: "defined only if the domains of Γ1 and Γ2 , and of Γ1 .prefix and Γ2 .prefix are disjoint" (`full/dol/src/DOL-1.0.txt`, clause 10.3, normative). Clause 10.3.1.3 gives the semantics of a library import as `Γ ∪ Γ0`, and 10.3.1.1 gives each library its own prefix map.
- Review: for `import L`, the union is of the current environment and the semantics of `L`, whose prefix map is the one declared in `L`. If both declare the same prefix, even with the same IRI, the union is undefined and the library has no semantics. The informative example in Annex M.4 (`library Mereology` imports `PropositionalMereology`, both preceded by "%% repeat prefix declarations from above") does exactly this. Every library that copies the standard `log:`/`ser:` prefix block and imports another such library is affected. Nothing else in the text relaxes the condition (no "or agree on" clause). Conservative reading: the condition is meant to be on conflicting bindings, but that is not what is written; I rate it NORMATIVE because a literal reading makes the specification's own example meaningless.
- Lean: `union_shared_prefix` proves undefinedness; faithful.
- Prior knowledge: no erratum found. Related implementation issues in the Hets tracker (not reports against the specification): spechub/Hets issue 1767 "better error message for clashing prefixes", issue 2112 "Issue warning if DOL prefixes conflict".
- Minimal input: `cases/ndg-w2-A.dol`, `cases/ndg-w2-B.dol` (B declares the prefixes of A and uses `from A.dol get S`), `cases/ndg-w2-C.dol` (uses `import A.dol`).
- Implementations: Hets 0.108.0 accepts B (`outputs/NDG-2.hets-from-get.txt`: last line "Writing file: $DATA/w2/B.pp.dol"), but `from ... get` is a different construct than the library import of 10.3.1.3. For `import A.dol` Hets does not make `S` visible (`outputs/NDG-2.hets-import.txt`: "no input found for: S"). So the passage is not reached.
- Field evidence: none.
- Impact class: NOT-TESTED (Hets does not implement the library-import construct in a way that reaches the union).

### NDG-3: filtering with a basic OMS
- Source observation: `dol.md` Obs 3.
- Spec text: "It is required then that Σ ⊆ Σ0 ." (clause 10.3, semBasic) and "Σ00 = Σ \ Σ0" (clause 10.3.3.17 area, filtering `remove`) (`full/dol/src/DOL-1.0.txt`, normative). 10.3.3.17 evaluates a braced basic OMS filter with the local environment (I, Σ, M, ∆), so the returned Σ0 contains Σ.
- Review: with a basic OMS, `reject { ... }` gives Σ \ Σ0 = ∅ and `select { ... }` gives a signature containing Σ, whatever the braces contain. The symbol-list alternative works (Σ0 is built from the list). The grammar (`BasicOMSOrSymbolList ::= ’{’ BasicOMS ’}’ | SymbolList`) clearly intends both forms. No sentence reinterprets Σ0 for the filter case. NORMATIVE.
- Lean: `Inclusive.diff_of_incl` proves Σ \ Σ0 = ∅; the statement follows the text. Faithful.
- Prior knowledge: nothing against the text. Hets issue 1739 "Static analysis of filtering" (open since 2017): `reject` has no effect; issue 1625 "DOL reject via the API".
- Minimal input: `cases/ndg-w-filt.dol` (select with a symbol list), `cases/ndg-w-reject.dol`, `cases/ndg-w-filt3.dol` (OWL Manchester basic OMS in braces).
- Implementations: Hets 0.108.0 (`outputs/NDG-3.hets-select.txt`: "analysis of select not implemented yet"; `outputs/NDG-3.hets-reject-symbols.txt`: `Both reject p` keeps `pred p : s` and `pred q : s`, so reject is a no-op; the braced basic-OMS form was not accepted by the Hets parser: "unexpected empty ontology").
- Field evidence: Hets issue 1739 (https://github.com/spechub/Hets/issues/1739).
- Impact class: NOT-TESTED for the defect itself (Hets cannot analyse the basic-OMS form). Note that Hets also deviates from the text for symbol lists (reject should remove p).

### NDG-4: reduction semantics of `hide`
- Source observation: `dol.md` Obs 4.
- Spec text: "σ = ι : Σ0 → Φ(Σ), where Σ0 = sem(Γ.{current = (lang 0 , logic0 , ser0 )}, Φ(Σ), O.reduction.symbolList)" (`full/dol/src/DOL-1.0.txt`, clause 10.3.3.12, for `removalKind = remove`). The keep case is "σ is the inclusion of sem(Γ, Σ, O.reduction.symbolList) in Σ".
- Review: clause 10.3.3.13 defines sem of a symbol set as "the smallest sub-signature of Σ containing" the listed symbols. So hide and keep produce the same inclusion of the listed symbols. Nothing complements the set. Compare 10.3.3.19 which does write `Σ \ sem(...)` for remove. The literal reading is unambiguous and wrong. NORMATIVE.
- Lean: `hide_keeps_listed`, `hide_p_example` (hide p from {p, q} gives {p}). Faithful.
- Prior knowledge: none found.
- Minimal input: `cases/ndg-w-hide.dol` (CASL: `Both hide p`, `Both reveal q`).
- Implementations: Hets 0.108.0: `outputs/NDG-4.hets-hide.txt` ends with "spec H = sorts s pred q : s" for `Both hide p`. The literal text would give `{p}`.
- Field evidence: none needed.
- Impact class: UNIFORM-REPAIR (one tool): Hets does the sensible thing. Affects anyone implementing from the text.

### NDG-5: OMS equivalence condition
- Source observation: `dol.md` Obs 5.
- Spec text: "for each i = 1, 2 and each realization Mi ∈ Real(Oi ) there exists a unique realization M ∈ M such that" (`full/dol/src/DOL-1.0.txt`, clause 10.3.4.11, normative), where M is the class of realizations of the mediating OMS. Graph written "N1 → N3 ← N3" (should be N2).
- Review: the condition says every Oi-realization has exactly one extension in M. It does not say that the reducts of M-realizations are Oi-realizations. Counterexample: O1 = {p}, O2 = {not p}, mediating OMS empty (all valuations of p). Real(O1) = {p true}: unique M with that reduct. Real(O2) likewise. The condition holds, yet O1 and O2 have no common realization. The missing "= OMS" case has no semantics at all. Verdict NORMATIVE.
- Lean: `UniqueExt`, `equivalence_p_notp`; faithful (the example is the one above).
- Prior knowledge: none found.
- Minimal input: `cases/ndg-w2-eq.dol`.
- Implementations: Hets 0.108.0 rejects my syntax (`outputs/NDG-5.hets-equivalence.txt`: "unexpected "P" expecting "%" or "<->""), and would need a prover for the check anyway.
- Field evidence: none.
- Impact class: NOT-TESTED (no runnable implementation of the check).

### NDG-6: conservative extension definitions
- Source observation: `dol.md` Obs 6.
- Spec text: "and ι is an inclusion, when Σ ⊆ Sig(O2 ) ⊆ Sig(O1 ) and if c = model-conservative and for each M ∈ Real(O2 )" (`full/dol/src/DOL-1.0.txt`, clause 10.3.4.13, normative; "O1 = d.moduleType.module, O2 = d.moduleType.whole").
- Review: G is the graph N1 → N2 with N1 labelled by the module O1 and N2 by the whole O2, and ι is the inclusion. An inclusion needs Sig(O1) ⊆ Sig(O2); the text demands Sig(O2) ⊆ Sig(O1). The model condition ("each M ∈ Real(O2) has M' ∈ Real(O1) with M'|Σ = M|Σ") and the consequence condition ("O1 |= ϕ implies O2 |= ϕ") are both oriented as if O1 were the extension. The informative use case (clause 7.4: `cons-ext myGalenIsAModule : GALEN of myGalen for ...`) has the whole GALEN with more symbols than the module, so the literal definition is undefined for the intended use. All three places are consistent with names module and whole swapped, so the intended reading is recoverable, but the literal text is wrong, not ambiguous. NORMATIVE.
- Lean: `ConsExtSigCond`, `consExt_same_sig` (signatures must coincide). Faithful.
- Prior knowledge: none found.
- Minimal input: `cases/ndg-w2-ce.dol` (`cons-ext ... : Whole of Module for A, C`).
- Implementations: Hets 0.108.0 does not know `cons-ext` (`outputs/NDG-6.hets-consext.txt`: "unexpected 'M' expecting ... "of", "for", ..." at 18.10).
- Field evidence: none.
- Impact class: NOT-TESTED (construct not implemented in the installed Hets).

### NDG-7: OMS definitions, "not" strengths
- Source observation: `dol.md` Obs 7.
- Spec text: "If O.conservativityStrength is weak-definitional, the semantics is only defined if M is empty or a singleton." (`full/dol/src/DOL-1.0.txt`, clause 10.3.3.20, normative). The conditions listed are model-conservative, consequence-conservative, monomorphic, weak-definitional, definitional. The sibling clause 10.3.2.1 (network definitions) does give "If n.ConservativityStrength is not-model-conservative, the semantics is only defined if the class of" and a not-consequence-conservative case.
- Review: %inconsistent, %unsatisfiable, %notccons, %notmcons appear in the grammar and are described in clause 9 prose ("not-consequence-conservative expresses that this is not the case"), so their meaning is given informally and by analogy; clause 10.3.3.20 omits them. Also undefined if O.oms fails in some supported logic. An omission with a clear intended meaning; NARROW (if unsure, weaker).
- Lean: `inconsistent_vacuous`; faithful to the omission.
- Prior knowledge: none found.
- Minimal input: none run.
- Implementations: not run. Hets accepts annotations like %mcons as proof obligations, but checking needs provers; my attempt to parse `ontology Ok = %inconsistent props p . p end` failed on syntax in 0.108.0 and was not pursued.
- Field evidence: none.
- Impact class: NOT-TESTED.

### NDG-8: extension, missing strength conditions and named link
- Source observation: `dol.md` Obs 8.
- Spec text: "If e.extensionName is present, the inclusion link is labeled with this name." (`full/dol/src/DOL-1.0.txt`, clause 10.3.3.18, normative). Conditions are given for "model-conservative or implied", "consequence-conservative", "definitional".
- Review: %notmcons, %notccons, %mono, %wdef (all in `ExtConservativityStrength` via `ConservativityStrength`) get no condition, and the 10.3.3.18 environment is "Γ00 is Env(Env(Γ, O.oms), O.extension)", which adds no link at all, so the named link has no creation rule. Same pattern as NDG-7: omissions with obvious intent. NARROW.
- Lean: `ext_strengths_vacuous`; faithful.
- Prior knowledge: none found.
- Minimal input: none.
- Implementations: not run (Hets 0.108.0 has no usable test for these strengths, see NDG-7).
- Field evidence: none.
- Impact class: NOT-TESTED.

### NDG-9: correspondences, order of source and target
- Source observation: `dol.md` Obs 10.
- Spec text: "sem(Γ, Σ1 , c.generalizedT erm) = sym1, sem(Γ, Σ2 , c.symbolRef ) = sym2" (`full/dol/src/DOL-1.0.txt`, clause 10.3.4.18, normative). Grammar: "SingleCorrespondence ::= Symbol [Relation] [Confidence] GeneralizedTerm [CorrespondenceId]".
- Review: the grammar puts the symbol first and the generalized term second. The semantics interprets the generalized term in Σ1 (source) and the symbol in Σ2 (target), and uses a field `symbolRef` that does not exist in the syntax. Examples in the document write the source symbol first. So the semantic clause reverses source and target relative to the syntax. Literal reading yields a different mapping on a concrete alignment. NORMATIVE.
- Lean: `semCorr` follows the semantics text; faithful.
- Prior knowledge: none found.
- Minimal input: `cases/ndg-w2-al2.dol` (`A1 = B2`, source symbol first) and `cases/ndg-w2-al3.dol` (`B2 = A1`), OWL Manchester, `alignment AL : O1 to O2`.
- Implementations: Hets 0.108.0 accepts `A1 = B2` and rejects `B2 = A1`:

| Tool | Version | Result |
|---|---|---|
| Hets | 0.108.0 | `A1 = B2`: generated theory states `Class: <file://al2.dol?A1> EquivalentTo: <file://al2.dol?B2>` (`outputs/NDG-9.hets-align-source-first.txt`); `B2 = A1`: "*** Error: non-unique symbol match:[B2] [A1]" (`outputs/NDG-9.hets-align-swapped.txt`) |

  Under the literal semantic clause the swapped form would be the valid one.
- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one tool): the implementation follows the grammar, not the semantic clause.

### NDG-10: network `insert` looks up bare IRIs
- Source observation: `dol.md` Obs 16.
- Spec text: "if iri denotes an OMS in Γ, then a new node named iri and labeled with Γ(iri) and with id is added to" (`full/dol/src/DOL-1.0.txt`, clause 10.3.2) versus "Γ1 = Γ01 [postf ixLogicIRI(O.omsName, I1 ) 7→ (I1 , Σ1 , M1 , ∆1 )]" (clause 10.3.3.20) and OMSReference: "locId = postf ixLogicIRI(O.omsRef, name(Γ.logic))".
- Review: OMS definitions are stored only under logic-postfixed keys (`name?logic=L`), and OMS references look up postfixed keys. `insert` uses `Γ(iri)` on the bare name, so literally no OMS is found. "denotes" leaves room to read it as "denotes via the postfixed key", and the intended reading is clear. NARROW (ambiguity).
- Lean: modelled by looking up bare then postfixed; no theorem of defect.
- Prior knowledge: none found.
- Minimal input: none.
- Implementations: none run (the effect is internal to the semantics; implementations resolve names however they like).
- Field evidence: none.
- Impact class: NOT-TESTED (no observable behaviour to compare).

### NDG-11: disjoint pattern of ten characters
- Source observation: `geosparql.md` Obs 2. The work list prints the pattern with its asterisks removed; the document has `FF**FF****`.
- Spec text: "(FF**FF****)" (`full/geosparql/src/22-047r1.html`, clause 9.2, Table 2, Requirement 8). Table 6 and the Egenhofer Table 3 have "(FF*FF****)".
- Review: ten characters cannot be a DE-9IM pattern. The nine-character form in Table 6 and in Table 3 is the evident intent (1.0 had `FF*FF****`). A typo; NARROW. Still present in `geosparql-next/spec/sections/08-topology_extension.adoc` (`(FF**FF****)` for geo:sfDisjoint, line 54).
- Lean: kept unparsable; checks use Table 6. Faithful.
- Prior knowledge: search of opengeospatial/ogc-geosparql issues for "FF**FF" found only 573 and 704 (other topics). Not fixed in next.
- Minimal input: `cases/ndg-geo-queries.rq` (sfDisjoint on disjoint and overlapping polygons) and `cases/Jts.java`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| JTS | 1.20.0 | `pattern FF**FF**** -> EXCEPTION IllegalArgumentException: Should be length 9: FF**FF****` and `pattern FF*FF**** -> true` (`outputs/NDG-11.jts.txt`) |
| Apache Jena GeoSPARQL | 6.3.0 | `sfDisjoint` far polygons `v="true"^^xsd:boolean`, overlapping `v="false"^^xsd:boolean` (`outputs/NDG-11.jena.txt`) |
| Eclipse RDF4J geosparql | 5.3.1 | direct call: `sfDisjoint(A,F) = "true"^^<http://www.w3.org/2001/XMLSchema#boolean>` (`outputs/NDG-11.rdf4j-direct.txt`) |

- Field evidence: none.
- Impact class: UNIFORM-REPAIR: a JTS-based implementation cannot even parse the Table 2 pattern; all use the correct predicate.

### NDG-12: sfIntersects defined by the touches patterns
- Source observation: `geosparql.md` Obs 3.
- Spec text: "geof:sfIntersects(geom1: ogc:geomLiteral, geom2: ogc:geomLiteral): xsd:boolean" with pattern "(FT******* F**T***** F***T****)" (`full/geosparql/src/22-047r1.html`, clause 11.3, Table 6, Requirement 44, normative). The row for geof:sfTouches carries the identical patterns; Table 2 gives sfIntersects "(T******** *T******* ***T***** ****T****)".
- Review: the Table 6 row is a copy of the touches row. Requirement 44 says the functions are "consistent with their corresponding DE-9IM intersection patterns, as defined by Simple Features", and Table 6 is titled "Defining DE-9IM Intersection Pattern", so there is no escape clause that makes Table 6 non-defining. Table 2 and Table 6 give different semantics for the same relation. Overlapping polygons have matrix 212101212, which matches none of the printed patterns. NORMATIVE. Still in next (`10-geometry_topology_extension.adoc` line 85).
- Lean: `table6_intersects_wrong`; `intersects_rule_defect` for the rewrite rule. Faithful.
- Prior knowledge: no issue found by searching "sfIntersects" (results 28, 642, 510, 11, 212 are other topics). Not fixed in next.
- Minimal input: `cases/ndg-geo-queries.rq` (two overlapping squares), `cases/Jts.java`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| JTS | 1.20.0 | `intersects_overlapping_polygons :: matrix=212101212  pattern FT******* -> false  pattern F**T***** -> false  pattern F***T**** -> false` (`outputs/NDG-12.jts.txt`) |
| Apache Jena GeoSPARQL | 6.3.0 | `NDG-12.sfIntersects_overlapping_polygons :: v="true"^^xsd:boolean` (`outputs/NDG-12.jena.txt`) |
| Eclipse RDF4J geosparql | 5.3.1 | direct call `sfIntersects(A,B) = "true"^^<http://www.w3.org/2001/XMLSchema#boolean>` (`outputs/NDG-12.rdf4j-direct.txt`; through SPARQL the function returned an unbound result in this setup, `outputs/NDG-12.rdf4j-sparql.txt`) |

- Field evidence: none (nobody implements the printed table).
- Impact class: UNIFORM-REPAIR: implementations ignore the table. A reimplementation from the table would be wrong.

### NDG-13: metric resolution and accuracy as object properties
- Source observation: `geosparql.md` Obs 4.
- Spec text: "a rdf: Property, owl: ObjectProperty ;" and "rdfs: range xsd: double ;" for geo:hasMetricSpatialResolution (`full/geosparql/src/22-047r1.html`, clause 10.7.5; same for 10.7.7). The shipped ontology `full/geosparql/src/geo.ttl` has `owl:DatatypeProperty`. The document's own example C.1.1.2.6 (informative) uses `geo:hasMetricSpatialResolution "100"^^xsd:double`.
- Review: an object property with a datatype range is not OWL 2 DL; the document's example uses a literal object. The clause 10 snippets are explanatory renderings of the ontology and the ontology file is right, so the intended reading is obvious and the printed form is a typo. NARROW. Still in next (`09-geometry_extension.adoc` line 295).
- Lean: `doc_metric_resolution_unusable`; faithful for OWL DL typing (the shipped file differs).
- Prior knowledge: searched issues for "hasMetricSpatialResolution": 594, 508, 98 are about the range of hasSpatialResolution and other use cases, not this. Not fixed in next.
- Minimal input: `cases/ndg-obs4-metric.ttl` (printed definition plus the usage of C.1.1.2.6) and `cases/ndg-obs4-metric-fixed.ttl` (DatatypeProperty).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| ROBOT validate-profile (OWL API) | 1.9.11 | printed form: "Cannot pun between properties: <http://www.opengis.net/ont/geosparql#hasMetricSpatialResolution>" and "PROFILE VIOLATION ERROR http://example.org/onto violates profile DL" (`outputs/NDG-13.robot-ndg-obs4-metric.txt`); DatatypeProperty form: "OWL 2 DL Profile Report: [Ontology and imports closure in profile]" (`outputs/NDG-13.robot-ndg-obs4-metric-fixed.txt`) |
| ROBOT reason, HermiT | 1.9.11 | no error output on either file (same files) |

- Field evidence: none searched for published data using the printed form.
- Impact class: DIVERGENT-CONSTRUCTED: a DL profile check rejects the printed definition with the document's own example data and accepts the repaired one. Affects people who copy the snippet from the PDF.

### NDG-14: Table 5 equivalences fail for equal regions
- Source observation: `geosparql.md` Obs 6.
- Spec text: "Table 5 summarizes the equivalences between Egenhofer , RCC8 and Simple Features spatial relations for closed, non-empty regions." and the row "within non-tangential proper part + tangential proper part" (`full/geosparql/src/22-047r1.html`, clause 9.5, normative table).
- Review: for two equal regions the matrix is 2FFF1FFF2: sfWithin (T*F**F***) matches, rcc8ntpp (TFFTFFTTT) and rcc8tpp (TFFTTFTTT) do not. So the claimed equivalence is false for equal regions (equal regions are "within" each other). It is a true error in a normative table with an observable consequence. Reported upstream: issue 704 ("equality case omitted from Table 5 equivalences for sfWithin and sfContains", opened 2026-10-17, open). Still present in next. KNOWN, not fixed.
- Lean: failure recorded; faithful.
- Prior knowledge: https://github.com/opengeospatial/ogc-geosparql/issues/704 (open). Related: issue 573 (editorial mistakes in Annex E).
- Minimal input: `cases/ndg-geo-queries.rq` (equal squares), `cases/Jts.java`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| JTS | 1.20.0 | `within_equal_polygons :: matrix=2FFF1FFF2  pattern T*F**F*** -> true  pattern TFFTFFTTT -> false  pattern TFFTTFTTT -> false` (`outputs/NDG-14.jts.txt`) |
| Apache Jena GeoSPARQL | 6.3.0 | `sfWithin` true, `rcc8ntpp` false, `rcc8tpp` false, `rcc8eq` true on equal polygons (`outputs/NDG-14.jena.txt`) |

- Field evidence: issue 704 only.
- Impact class: FOLLOWS-TEXT (the functions follow the pattern definitions, so the table's claim fails); affects users who replace sfWithin by rcc8ntpp plus rcc8tpp on the strength of Table 5.

### NDG-15: sfEquals pattern fails for points
- Source observation: `geosparql.md` Obs 10.
- Spec text: "(TFFFTFFFT)" for geo:sfEquals in Table 2 and for geof:sfEquals in Table 6 (`full/geosparql/src/22-047r1.html`, clauses 9.2 and 11.3; "All" geometry types). Table 6 introduction: "consistent with their corresponding DE-9IM intersection patterns, as defined by Simple Features".
- Review: the pattern requires the boundary/boundary cell to be T, so geometries with empty boundary (points, closed lines) can never be equal to themselves. A point compared with itself has matrix 0FFFFFFF2. The relation is declared for all geometry types, so the table is wrong for points. (I recall the Simple Features equals pattern as `T*F**FFF*`, which JTS uses; I did not re-verify that against the SFA text here.) NORMATIVE: the pattern is the defining text, and implementations follow it. Still in next (lines 53 and 83 of the adoc sections).
- Lean: `equals_fails_for_points`. Faithful.
- Prior knowledge: no report against the specification found. User report against Jena: apache/jena issue 3988 "Geospatial queries: Do some of the geo functions not work", Fuseki 6.1, `sfEquals` of two identical POINT literals returns false; closed by a maintainer comment "the boundary of a Point is indeed an empty set. Therefore, the expected behavior is to produce 'false'".
- Minimal input: `cases/ndg-geo-queries.rq` (`sfEquals(POINT(1 1), POINT(1 1))`), `cases/R4F.java`, `cases/Jts.java`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| JTS | 1.20.0 | `equals_point_point :: matrix=0FFFFFFF2  pattern TFFFTFFFT -> false` (`outputs/NDG-15.jts.txt`) |
| Apache Jena GeoSPARQL | 6.3.0 | `NDG-15.sfEquals_point_point :: v="false"^^xsd:boolean` and polygon case true (`outputs/NDG-15.jena.txt`) |
| Eclipse RDF4J geosparql | 5.3.1 | direct call `sfEquals(P,P) = "false"^^<http://www.w3.org/2001/XMLSchema#boolean>` (`outputs/NDG-15.rdf4j-direct.txt`) |

- Field evidence: https://github.com/apache/jena/issues/3988 (the Jena maintainer treats the result as correct per DE-9IM).
- Impact class: WRONG-OR-DIVERGENT-REAL: two independent implementations return false for a point equal to itself, a user reported it. Affects anyone testing point equality with `geo:sfEquals`.

### NDG-16: geof:hasLength and the area signature
- Source observation: `geosparql.md` Obs 16.
- Spec text: "For non-areal geometries the result is equivalent to" followed by "geof:hasLength" (clause 10.9.33, geof:perimeter) and "geof: area ( geom: ogc: geomLiteral, units: xsd: anyURI ) : rdf: Resource" (clause 10.9.3) (`full/geosparql/src/22-047r1.html`, normative).
- Review: no function geof:hasLength exists (geo:hasLength is a property); geof:length is meant. The return type rdf:Resource for area contradicts Annex B.1 ("xsd:double") and the sibling `geof:length ... xsd:double`; geof:metricArea's description says it is the unit-less twin. Obvious slips. Reported as issue 484 ("geof:hasLength should be geof:length"). Still present in next (`09-geometry_extension.adoc` line 1984). KNOWN.
- Lean: read as geof:length / xsd:double.
- Prior knowledge: https://github.com/opengeospatial/ogc-geosparql/issues/484 (open since 2023-12-28).
- Minimal input: `cases/ndg-geo-queries.rq` (`geof:hasLength`, `geof:length`, `geof:perimeter` calls).
- Implementations: Jena 6.3.0 returns an unbound result for `geof:hasLength`, `geof:length`, `geof:perimeter` (`outputs/NDG-16.jena.txt`, e.g. "NDG-16.hasLength_function :: (unbound / error)"); RDF4J 5.3.1: "Unknown function 'http://www.opengis.net/def/function/geosparql/hasLength'" (`outputs/NDG-16.rdf4j-sparql.txt`). The Jena results for length and perimeter do not show whether the functions are missing or my unit argument was refused, so only the absence of geof:hasLength is established.
- Field evidence: issue 484.
- Impact class: NO-EFFECT (nobody implements a non-existent function; a typo).

### NDG-17: Annex B.2 SFA mapping table
- Source observation: `geosparql.md` Obs 19.
- Spec text: "perimeterLength" (`full/geosparql/src/22-047r1.html`, Annex B.2, Table B.2, normative annex).
- Review: no function of that name exists in clause 10; the table also omits boundingCircle, metricBuffer, centroid, concaveHull, metricPerimeter (the translator's list; I confirmed the first and the absence of the others from Table B.2). A mapping table with typos; the clause definitions govern. NARROW. Still in next (`ab-functions_summary.adoc` line 208).
- Lean: `B2_checks`.
- Prior knowledge: search for "perimeterLength" in the issue tracker: no hits. Issue 335 (reading of Annex B) is related only.
- Minimal input: `cases/ndg-geo-queries-annexb.rq` (`geof:perimeterLength`).
- Implementations: Jena 6.3.0: "NDG-18.perimeterLength :: (unbound / error)" (`outputs/NDG-18.jena.txt`).
- Field evidence: none.
- Impact class: NO-EFFECT.

### NDG-18: Annex B.1 contradicts the clause signatures
- Source observation: `geosparql.md` Obs 20.
- Spec text: Table B.1 rows "rcc8dcc", "rcc8ecc" (the clauses define rcc8dc and rcc8ec), "geometryN 1x ogc:geomLiteral GeometryCollection (not DGGS) xsd:double" against clause 10.9.x "geof: geometryN ( geom: ogc: geomLiteral, geomindex: xsd: integer ) : ogc: geomLiteral", and "dimension ... xsd:double" against "geof: dimension ( geom: ogc: geomLiteral ) : xsd: integer" (`full/geosparql/src/22-047r1.html`, Annex B.1, normative).
- Review: Annex B is declared normative ("summarizes all the functions defined in GeoSPARQL"). Several rows differ from the clauses in name, arity and datatype (I confirmed geometryN, dimension, the rcc8dcc/rcc8ecc names, getSRID listed twice, sfIntersects "2x Polygon" versus all geometry types; I did not count the 13 the translator reports). A normative summary that contradicts the normative clause is a normative contradiction, with the clause being plainly intended. NORMATIVE.
- Lean: `clauses_vs_B1`; faithful.
- Prior knowledge: issue 335 "How should Annex B (Functions Summary) be interpreted?" (closed 2022-06-01) is about reading the table, not about these contradictions. Not fixed in next (`ab-functions_summary.adoc` still lists perimeterLength).
- Minimal input: `cases/ndg-geo-queries-annexb.rq`.
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Apache Jena GeoSPARQL | 6.3.0 | `NDG-18.dimension :: v="2"^^xsd:integer`; `geometryN_with_index :: v="POINT(1 1)"^^...wktLiteral`; `geometryN_one_arg :: EXCEPTION QueryBuildException: Function 'GeometryNFF' takes two arguments`; `rcc8dc :: true`; `rcc8dcc :: (unbound / error)` (`outputs/NDG-18.jena.txt`) |

- Field evidence: none.
- Impact class: UNIFORM-REPAIR (one tool): Jena follows the clauses, not Annex B.1.

### NDG-19: area of a MultiPolygon
- Source observation: `geosparql.md` Obs 22.
- Spec text: "Must return zero for all geometry types other than Polygon." (`full/geosparql/src/22-047r1.html`, clauses 10.9.2 geof:metricArea and 10.9.3 geof:area, normative).
- Review: literal reading gives zero for a MultiPolygon (also for polygon-like types such as a Polygon with Z, or DGGS cells). The sentence assumes the Simple Features class list; the document's own example C.1.1.2.6 gives a Feature whose geometries are MULTIPOLYGONs. Reported as issue 381 ("why not have the function output a non-zero area for e.g. MultiPolygon? The easiest solution: remove the second sentence"), closed 2022-08-26, but the sentence is still in the 2024 publication and in next (`09-geometry_extension.adoc` lines 1456 and 1467). KNOWN, not fixed in the published standard.
- Lean: `multipolygon_area_zero`; faithful.
- Prior knowledge: https://github.com/opengeospatial/ogc-geosparql/issues/381 (closed); related 447 "Bug in geof:area function"; Jena issue 4265 added the area functions (6.x).
- Minimal input: `cases/ndg-geo-queries.rq` (MULTIPOLYGON of two unit squares, `geof:metricArea`).
- Implementations:

| Tool | Version | Result |
|---|---|---|
| Apache Jena GeoSPARQL | 6.3.0 | `NDG-19.metricArea_multipolygon :: v="0.0e0"^^xsd:double`; the same call on a polygon gives `v="4.923146716438536E10"^^xsd:double` (`outputs/NDG-19.jena.txt`); `geof:area` returned an unbound result for both (cause not investigated) |
| JTS | 1.20.0 | area of the same MultiPolygon: "JTS area of that MULTIPOLYGON = 2.0" (`outputs/NDG-19.jts.txt`) |
| Eclipse RDF4J geosparql | 5.3.1 | no geof:area or geof:metricArea ("Unknown function") |

- Field evidence: issue 381.
- Impact class: FOLLOWS-TEXT: Jena returns 0 for a MultiPolygon area, as the text says. Affects anyone computing areas of multi-part features.

### NDG-20: Annex A cross-references
- Source observation: `geosparql.md` Obs 24.
- Spec text: "/req/geometry-extension/feature-properties" (`full/geosparql/src/22-047r1.html`, requirements class 2 list and abstract test A.12; the requirement itself is "Identifier /req/core/feature-properties", Requirement 7).
- Review: confirmed: class 2 lists a non-existent identifier; Requirement 40 (`/req/geometry-extension/query-functions-non-sf`) is not in the class 2 list (the list has geometry-class, geometry-collection-class, feature-properties, geometry-properties, query-functions, srid-function, sa-functions, wkt-... and so on); A.42 (Requirement 35, DGGS literal) says "Verify that queries involving empty geo:dggsLiteral values return the correct result for a test dataset". Bookkeeping errors in the normative annex and class lists, with no behavioural content; I did not recheck every one of the translator's items (the four DGGS identifiers, A.38-A.41). NARROW.
- Lean: transcribed and checked.
- Prior knowledge: issue 455 (Annex headers mixed) is a different problem; nothing found for these identifiers.
- Minimal input: none.
- Implementations: none can be tested.
- Field evidence: none.
- Impact class: NOT-TESTED (a conformance claim "class 2" would omit Requirement 40; no tool declares conformance classes in a way I could check).

## Tools and versions

- Hets 0.108.0 (hets-server deb from the Hets PPA, Ubuntu 22.04 build, unpacked and run on Debian 13 with two extra libraries); Java 21 (OpenJDK 21.0.11).
- Apache Jena GeoSPARQL 6.3.0 with JTS 1.20.0 and Apache SIS 1.6 (Maven Central, via Maven 3.9.9).
- Eclipse RDF4J queryalgebra-geosparql 5.3.1 (JTS 1.19.0, spatial4j 0.8). Version 6.1.0 needs Java 25.
- ROBOT 1.9.11 (OWL API, HermiT) from an earlier round.
- Source repositories read read-only with `gh`: opengeospatial/ogc-geosparql (master 0ed6a16), spechub/Hets, apache/jena, eclipse-rdf4j/rdf4j. Nothing was posted.

## Not done

- No test reaches the defective passage of NDG-2, NDG-3 (basic-OMS form), NDG-5, NDG-6, NDG-7, NDG-8, NDG-10 (Hets 0.108.0 has no `cons-ext` and no `select`, parses only some DOL forms, and the checks need provers). I did not build Hets from source.
- The DOL 1.0 specification was not compared against an OMG issue database (page not readable); the absence of prior reports is only for what I could search (Hets tracker).
- RDF4J's SPARQL path returned unbound for all geof:sf*/rcc8* calls in my setup; I used direct function calls for NDG-11, NDG-12, NDG-15. The cause was not investigated.
- NDG-20 and NDG-18: I verified a subset of the translator's items, not all.
- The claim that Simple Features defines equals as `T*F**FFF*` (NDG-15) is from memory of the JTS documentation and not tested.
- No search for published ontologies or data hit by NDG-13.
