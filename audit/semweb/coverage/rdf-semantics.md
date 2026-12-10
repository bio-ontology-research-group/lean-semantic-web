# RDF 1.1 Semantics: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RDF 1.1 Semantics | W3C Recommendation, 25 February 2014 | https://www.w3.org/TR/rdf11-mt/ | `$DATA/semweb-audit-scratch/full/rdf-semantics/src/rdf11-mt.html` (text: `rdf11-mt.txt`) |
| RDF 1.1 Errata | wiki page, fetched 10 Dec 2026 | https://www.w3.org/2001/sw/wiki/RDF1.1_Errata | `.../src/rdf11-errata.html` (text: `rdf11-errata.txt`) |

`$DATA` = `$DATA`. The errata page lists five items for Semantics (#5-#8, #12),
all editorial (a closing bracket in Appendix A, "which"/"to" in Appendix B, "there there" in
Appendix C, a name in the references); none changes formal content.

Lean module: `Owl2Verify/SemWeb/Full/RdfSemanticsFull.lean`, importing the six parts
`Owl2Verify/SemWeb/Full/RdfSemanticsFull/{Syntax,Simple,Skolem,Interp,Models,Rules}.lean`,
namespace `Owl2Verify.SemWeb.Full.RdfSemanticsFull`. The earlier fragment module
`Owl2Verify/SemWeb/RdfSemantics.lean` is not imported; its findings RS-1 and RS-5 are
re-proved against the full model.

## Summary

- Inventory: 141 normative or formally stated items (rows below).
- Status: 110 full, 16 simplified, 6 parameter, 9 omitted.
- Lean: 3,812 lines in 7 files; 180 theorems and 9 `example`s; every file compiles with zero
  errors; the main theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Stated claims: the properties of Sections 5.3 and 6 and Appendix C are proved (with the
  restrictions noted in the table); 7 stated claims are proved false (4 of them already in the
  earlier audit: the three monotonicity sentences and the RDFS completeness theorem); 12 are
  listed below as not proved.
- The three most important limits:
  1. Datatypes are a parameter. The XSD lexical spaces and value spaces (RDF Concepts
     Section 5) are not transcribed; a `DatatypeTheory` supplies them, and the worked
     examples use a small hand-written theory whose integer, decimal and boolean parsers
     accept only simple unsigned forms.
  2. The completeness theorem of Appendix A, the NP-completeness and polynomial-closure
     claims, the "lean graph" lemma and Appendix B's finite-model claims are stated, not
     proved. The RDFS completeness theorem is proved false (earlier audit RS-1).
  3. Two results hold only for graphs without blank nodes in predicate position (all RDF
     graphs; not all generalized graphs): "a graph is simply entailed by its instances" and the
     "if" half of interpolation. For generalized graphs they are false, which the document
     does not say (Observation O2).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | Conformance (normative scope, RFC 2119 keywords) | none | omitted | no formal content |
| 3 | Semantic extension and its entailment regime | `SemanticExtension`, `SemanticExtension.Entails` | simplified | an extension is a class of simple interpretations (Section 5: extensions "MUST NOT modify or negate" the simple truth conditions); extensions that change truth conditions cannot be expressed |
| 3 | "MAY impose special syntactic conditions" | `SemanticExtension.wf` | full | |
| 3 | "MUST be monotonic extensions of the simple entailment regime" | `SemanticExtension.MonotonicExt`, `SemanticExtension.monotonic` | full | proved for every extension in this sense |
| 4 | IRIs, blank nodes, literals, terms (from RDF Concepts) | `Iri`, `Literal`, `Term` | simplified | IRI syntax and BCP 47 tag syntax not modelled; IRIs the document names are constructors, others `other s` |
| 4 | Generalized RDF triple, graph; RDF triple well-formedness | `Triple`, `Graph`, `Triple.IsRdf`, `Graph.IsRdf` | full | graphs are sets, possibly infinite |
| 4 | "A name is any IRI or literal" | `Term.isName` | full | |
| 4 | "A typed literal contains two names" | `Term.names`, `Triple.names` | full | |
| 4 | "A vocabulary is a set of names" | `Graph.vocab`, `Graph.hasIri` | full | |
| 4 | Empty graph | `emptyGraph` | full | |
| 4 | Subgraph; triple as singleton; proper subgraph | `Graph.Subgraph`, `Triple.toGraph`, `Graph.ProperSubgraph` | full | |
| 4 | Ground graph | `Graph.Ground`, `Triple.Ground` | full | |
| 4 | Instance (mapping M on blank nodes) | `Term.inst`, `Triple.inst`, `Graph.inst`, `Graph.InstanceOf` | full | total M; unreplaced blank nodes map to themselves |
| 4 | "Any graph is an instance of itself" | `Graph.instanceOf_refl` | full | proved |
| 4 | "an instance of an instance of G is an instance of G" | `Graph.instanceOf_trans` | full | proved |
| 4 | "every triple in H is an instance of at least one triple in G" | `Graph.instance_triples` | full | proved |
| 4 | Instance with respect to a vocabulary | `Graph.InstanceWrt` | full | |
| 4 | Proper instance | `Graph.ProperInstanceOf` | full | |
| 4 | Isomorphic graphs | `Graph.Iso` | simplified | "maps into" read as "onto" (O1); symmetry not proved |
| 4 | "Isomorphic graphs are mutual instances" | `Graph.iso_instance` | simplified | one direction proved |
| 4 | Lean graph | `Graph.Lean` | full | |
| 4 | Lean and non-lean examples | `nonLeanEx_not_lean`, `leanEx_lean` | full | proved |
| 4 | "Ground graphs are lean" | `Graph.ground_lean` | full | proved |
| 4.1 | Union | `Graph.union` | full | |
| 4.1 | Merge | `Graph.merge` | simplified | standardizing apart by the fixed renaming b to 2b, 2b+1; one representative of the merge |
| 4.1 | "The union is always an instance of the merge" | `Graph.union_instance_merge` | full | proved |
| 4.1 | "If graphs have no blank nodes in common, then their merge and union are identical" | `Graph.merge_iso_union` | full | proved, up to isomorphism |
| 4.1 | Rules on sharing blank nodes between documents | none | omitted | concerns concrete syntaxes, no formal content |
| 5 | Simple interpretation, items 1-5 | `SimpleInterp` | full | ambient carrier type `U` holds IR and IP |
| 5 | I(E) for literals and IRIs | `SimpleInterp.den` | full | |
| 5 | Truth of a ground triple | `SimpleInterp.TrueUnder` | full | |
| 5 | Truth of a ground graph | `SimpleInterp.TrueGround` | full | |
| 5 | "If IL(E) is undefined ... any triple containing it will be false" | `SimpleInterp.false_of_undefined_literal` | full | proved |
| 5 | "the empty graph ... is always true" | `SimpleInterp.sat_empty` | full | proved |
| 5 | Subject and object of a true triple are in IR | `SimpleInterp.true_triple_IR` | full | proved |
| 5.1 | [I+A] | `SimpleInterp.plus` | full | |
| 5.1 | Semantic condition for blank nodes | `SimpleInterp.Sat`, `SimpleInterp.SatRestricted`, `SimpleInterp.sat_iff_restricted` | full | A total on all blank nodes; equivalence with A defined only on the blank nodes of E proved |
| 5.1 | Ground graphs: 5.1 condition agrees with Section 5 | `SimpleInterp.sat_ground_iff` | full | proved |
| 5.1.1 | Shared blank nodes example (Alice, Bob, Monica, Ruth) | `familyInterp`, `shared_bnode_example` | full | proved |
| 5.2 | Satisfies, satisfiable | `SimpleInterp.Satisfies`, `SimplySatisfiable` | full | |
| 5.2 | Simple entailment | `SimpleEntails` | full | |
| 5.2 | Logical equivalence | `SimpleEquivalent` | full | |
| 5.2 | Valid process | `ValidProcess` | full | |
| 5.3 | "Every graph is simply satisfiable" | `onePoint`, `every_graph_satisfiable` | full | proved (Appendix C model) |
| 5.3 | Interpolation lemma | `interpolation`, `interpolation_only_if`, `herbrand` | full | proved for arbitrary (also infinite) graphs; "if" half needs no blank node in predicate position (O2) |
| 5.3 | Interpolation fails for generalized graphs with blank-node predicates | `interpolation_generalized_fails` | full | proved counterexample (O2) |
| 5.3 | "This is clearly decidable" | `simpleEntailsB`, `search`, `simpleEntailsB_correct`, `decSimpleEntails` | full | backtracking matcher, proved sound and complete for finite graphs |
| 5.3 | NP-hardness of simple entailment (Carroll) | none | omitted | stated claim, not proved |
| 5.3 | "When E is a ground graph ... checking the subset relationship" | `ground_entails_iff` | full | proved |
| 5.3 | Empty graph entailed by any graph | `empty_entailed` | full | proved |
| 5.3 | Empty graph entails no graph except itself | `empty_entails_only_empty` | full | proved |
| 5.3 | "A graph simply entails all its subgraphs" | `entails_subgraph` | full | proved |
| 5.3 | "A graph is simply entailed by any of its instances" | `instance_entails` | full | proved for graphs without blank-node predicates (O2) |
| 5.3 | Lean graph does not entail a proper instance | `LeanProperInstanceClaim` | omitted | stated as `Prop`, not proved |
| 5.3 | Monotonicity in the premise | `entails_mono` | full | proved |
| 5.3 | Compactness | `compactness` | full | proved for finite E |
| 5.3 | New IRI in E blocks entailment | `new_iri_not_entailed` | full | proved |
| 6 | Skolemization mapping | `Skolemization`, `Skolemization.map`, `Skolemization.apply` | simplified | "new" IRIs: 1:1 on the blank nodes of G and absent from G (absence from every other graph cannot be modelled) |
| 6 | Property 1: sk(G) entails G | `Skolemization.sk_entails` | full | proved for G without blank-node predicates |
| 6 | Property 2: G does not entail sk(G) | `Skolemization.not_entails_sk` | full | proved when G has a blank node |
| 6 | Property 3: sk(G) entails H gives H' with G entails H', H = sk(H') | `Skolemization.entails_skolem_image` | simplified | proved under the hypothesis that H and G share no blank nodes (O9) |
| 6 | Property 4: for H without skolem IRIs, sk(G) entails H iff G entails H | `Skolemization.entails_iff` | full | proved |
| 7 | Datatypes identified by IRIs; set D of recognized IRIs | `DatatypeTheory.ident`, parameter `D : Iri → Prop` | parameter | identification is "external to the semantics" |
| 7 | Lexical-to-value map L2V | `DatatypeTheory.L2V` | parameter | |
| 7 | Value space ("range of the lexical-to-value mapping"); rdf:langString value space | `DatatypeTheory.ValueSpace` | full | rdf:langString pairs use lower-case tags (O4) |
| 7 | Language-tagged pair values | `DatatypeTheory.langPair` | parameter | injective |
| 7 | Ill-typed literal | `IllTyped` | full | |
| 7 | IRIs of RDF Concepts Section 5 "MUST be interpreted as described there" | `DatatypeTheory.StringConforms` (xsd:string only) | parameter | XSD datatypes delegated; only the xsd:string fact of 7.1 is stated |
| 7 | rdf:PlainLiteral "MUST be interpreted" per [RDF-PLAIN-LITERAL] | none | omitted | delegated to another specification; the IRI exists (`Iri.PlainLiteral`) |
| 7 | Other recognized IRIs: mapping "MUST be fixed" | `DatatypeTheory` as a fixed parameter | parameter | |
| 7 | Unknown-datatype literals "SHOULD be treated like IRIs" | `DInterp.UnknownDenote` | simplified | stated as an optional property, not imposed |
| 7 | Well-formed literals (a langString literal carries a tag) | `Literal.WF` | full | from RDF Concepts 3.3 |
| 7 | Example "20.0000"^^xsd:decimal entails "20.0"^^xsd:decimal | `sec7_example` | full | proved with the example theory |
| 7.1 | D-interpretation, rdf:langString condition | `DInterp.lang_cond` | full | |
| 7.1 | D-interpretation, other recognized IRIs condition | `DInterp.dt_cond` | full | values and datatypes enter the universe by injections `val`, `dtv` |
| 7.1 | "x is in the value space of I(aaa)" | `DInterp.InVS` | full | |
| 7.1 | Ill-typed literal makes a graph D-unsatisfiable | `illTyped_unsat`, `illTyped_example` | full | proved |
| 7.1 | rdf:langString has no ill-typed literals | `IllTyped` (case `.lang` is `False`) | full | by definition |
| 7.1 | Ill-typed xsd:string literals are exactly the non-XML-Char ones | `xmlValid`, `StringConforms` | parameter | hypothesis about the delegated datatype |
| 7.2 | D-satisfiable, D-entails | `DSatisfiable`, `DEntails` | full | |
| 7.2 | "A D-unsatisfiable graph D-entails any graph" | `unsat_entails_all` | full | proved |
| 7.2 | "if D ⊂ E and S E-entails G then S must D-entail G" | `Claim72Mono`, `rs5_claim72_false`; correct direction `dEntails_mono` | full | stated claim proved false (RS-5) |
| 7.2 | "Simple entailment is { }-entailment" | `simple_iff_empty_D`, `DInterp.ofSimple` | full | proved |
| 7.2 | "if S D-entails G then S simply entails G" | `Claim72Simple`, `rs5_claim72_false` | full | stated claim proved false (RS-5) |
| 7.2.1 | "25.0"^^xsd:decimal D-entails "25"^^xsd:decimal | `sec721_example1`, `sec721_not_simple` | full | proved |
| 7.2.1 | ... also D-entails "25"^^xsd:integer | `sec721_example2` | full | proved |
| 7.2.1 | General principle: same value, interchangeable literals | `same_value_entails` | full | proved for the example theory |
| 7.2.1 | "Ill-typed literals are the only way in which a graph can be simply D-unsatisfiable" | none | omitted | stated claim, not proved |
| 8 | RDF vocabulary table | `rdfVocabulary` | full | |
| 8 | RDF interpretation: D contains rdf:langString and xsd:string | `RdfInterp.rec_lang`, `RdfInterp.rec_string`, `D_rdf` | full | |
| 8 | RDF condition: x ∈ IP iff <x, I(rdf:Property)> ∈ IEXT(I(rdf:type)) | `RdfInterp.prop_cond` | full | |
| 8 | RDF condition: value spaces of recognized datatypes | `RdfInterp.vs_cond` | full | (O3) |
| 8 | RDF axioms (infinite set) | `rdfAxiomsBase`, `rdfAxiomsCmp`, `rdfAxioms`, `RdfInterp.axioms` | full | |
| 8 | rdf:XMLLiteral, rdf:HTML "MAY fail to recognize" | no constraint | full | D is free |
| 8.1 | RDF entailment, RDF (un)satisfiable | `RdfEntails`, `RdfSatisfiable` | full | |
| 8.1 | RDF axioms are entailed by the empty graph; interpolation fails for RDF | `rdfAxioms_entailed`, `rdf_interpolation_fails` | full | proved |
| 8.1.1 | rdfD1 | `rdfD1_sound`, `RClosure.rdfD1a/b` | full | soundness proved; literal in object position, any well-formed literal with type in D |
| 8.1.1 | rdfD1 example ("123"^^xsd:integer) | `sec811_rdfD1_example` | full | proved, D = {langString, string, integer} (O12) |
| 8.1.1 | rdfD2 | `rdfD2_sound`, `GClosure.rdfD2` | full | soundness proved |
| 8.1.1 | xsd:boolean example | `sec811_boolean_example` | full | proved |
| 8.1.1 | boolean/integer unsatisfiability | `sec811_unsat` | full | proved |
| 9 | RDFS vocabulary table | `rdfsVocabulary` | full | |
| 9 | ICEXT, IC, LV | `SimpleInterp.ICEXT`, `SimpleInterp.IC`, `SimpleInterp.LV` | full | |
| 9 | Conditions: ICEXT(Resource) = IR; ICEXT(langString); ICEXT(aaa) = value space; I(aaa) ∈ ICEXT(Datatype) | `RdfsInterp.c_resource`, `c_langString`, `c_valueSpace`, `c_datatype` | full | |
| 9 | Conditions: rdfs:domain, rdfs:range | `RdfsInterp.c_domain`, `c_range` | full | |
| 9 | Conditions: subPropertyOf reflexive and transitive on IP; subset condition | `RdfsInterp.c_sp_refl`, `c_sp_trans`, `c_sp` | full | |
| 9 | Conditions: x ∈ IC gives subClassOf Resource; subClassOf reflexive and transitive on IC; subset condition | `RdfsInterp.c_sc_resource`, `c_sc_refl`, `c_sc_trans`, `c_sc` | full | |
| 9 | Conditions: ContainerMembershipProperty, Datatype | `RdfsInterp.c_cmp`, `c_dt_literal` | full | |
| 9 | RDFS axiomatic triples (38 + 3 per rdf:_n) | `rdfsAxiomsBase`, `rdfsAxiomsCmp`, `rdfsAxioms`, `RdfsInterp.axiomsS` | full | |
| 9 | "IP = ICEXT(I(rdf:Property))" | `RdfInterp.IP_eq_ICEXT_Property` | full | proved |
| 9 | "all but one of the RDF axiomatic triples can be derived" | none | omitted | stated claim, not proved |
| 9 | Table "Some rdfs-valid triples" | `rdfsValidTriples`, `RdfsInterp.rdfsValid_except_xml_html`, `rdfsValid_xml_html_fail`, `xmlLiteral_class_not_entailed` | full | 21 of 23 proved valid; the XMLLiteral and HTML rows proved invalid (O6) |
| 9.1 | `ex:a rdf:type rdfs:Literal` is consistent | `sec91_literal_consistent` | full | proved |
| 9.2 | RDFS entailment, satisfiability | `RdfsEntails`, `RdfsSatisfiable` | full | |
| 9.2 | "if S RDFS entails E then S also RDF entails E" | `Claim92`, `rs5_claim92_false`; correct direction `rdfsEntails_of_rdfEntails` | full | stated claim proved false (RS-5) |
| 9.2 | Empty graph RDFS-entails "aaa rdf:type rdfs:Resource" | `empty_rdfsEntails_type_resource`, `RdfsInterp.type_resource` | full | proved |
| 9.2.1 | rdfs1 ... rdfs13 (14 rows incl. 4a, 4b) | `rdfs1_sound` ... `rdfs13_sound`; constructors of `GClosure`, `RClosure` | full | each pattern proved sound for every RDFS interpretation |
| 9.2.1 | RDFS-unsatisfiable example (domain xsd:boolean) | `sec921_unsat` | full | proved |
| 10 | Dataset: default graph plus named graphs | `Dataset`, `Dataset.WF` | simplified | names are IRIs or blank nodes, distinct; no separate generalized datasets |
| 10 | "a dataset SHOULD be understood to have at least the same content as its default graph" | `DatasetContentAtLeastDefault` | simplified | a property of any dataset semantics; the document defines none |
| 10 | Example modal-like dataset extension | `Dataset.graphOf`, `ModalDatasetEntails` | simplified | one reading of an informal example |
| 10 | Graph names need not denote their graphs | no constraint | full | nothing links names and graphs |
| A | First procedure (axioms, CMP axioms for E, rules, instance check) | `RClosure`, `RProcedureAccepts` | simplified | rdfD1's blank node from an injective `bn : Literal → Nat` (O10) |
| A | "This process is clearly correct" | `gclosure_rdf_correct`, `gclosure_rdfs_correct` | simplified | proved for the generalized closures; not proved for `RClosure` (fresh blank nodes) |
| A | Incompleteness examples (string literal; subPropertyOf a blank node) | `appA_example1`, `appA_example1_entailed`, `appA_example2`, `appA_example2_entailed` | full | proved derivable with GrdfD1 / rdfs7, rdfs2, and entailed |
| A | Generalized triples, graphs | `Triple` | full | |
| A | GrdfD1 | `GClosure.grdfD1`, `grdfD1_sound` | full | inclusive reading for language-tagged strings (RS-4) |
| A | Generalized RDF (RDFS) closure of S towards E, steps 1-4 | `GClosure` | full | inductive, "to exhaustion" = least closed set |
| A | Executable closure | `rules1`, `rules2`, `ruleStep`, `closeFuel`, `closureStart`, `gclosureList`, `ruleStep_sound`, `closeFuel_sound` | simplified | fuel bounds the rounds; proved contained in `GClosure`; not proved to reach the fixpoint |
| A | Completeness result | `CompletenessClaimRdf`, `CompletenessClaimRdfs`, `rs1_completeness_fails` | full | stated; RDFS version proved false (RS-1); RDF version not refuted here (see earlier RS-2, RS-3) |
| A | "The closures are finite ... decidable and of polynomial complexity" | `ClosureFiniteClaim` | omitted | stated as `Prop`, not proved |
| A | "Every RDF(S) closure ... will contain all RDF(S) tautologies" | none | omitted | informal |
| B | Pre-interpretation over a vocabulary | `PreInterp` | simplified | structure only |
| B | Finite pre-interpretations give the same entailments (bounds N+B+1, (N+B)×(D+1)) | `FinitePreInterpClaim` | simplified | stated (finite universes, no cardinality bound), not proved |
| C | Proofs of the 5.3 and Section 6 results | see 5.3 and 6 rows | full | the Lean proofs follow Appendix C (Herbrand model, one-point model, ks inverse) |
| D | Reification, container, collection vocabularies | `reificationVocabulary`, `containerVocabulary`, `collectionVocabulary` | full | |
| D.1 | Reification example "does not entail _:yyy ex:property ex:foo" | `reification_example_entailed`, `reification_example_entailed_shared` | full | the entailment holds under both readings (O7) |
| D.2 | Bag permutation not entailed | `bag_example_not_entailed` | full | proved for simple entailment only |
| D.2 | Seq gap not entailed | `seq_gap_not_entailed` | full | proved for simple entailment only |
| D.3 | Collection permutation not entailed | `collection_permutation_not_entailed` | full | proved for simple entailment only |
| D.3 | rdf:first / rdf:rest subjects and objects are of type rdf:List | `first_rest_list` | full | proved |

## Validation

Every check below is a `theorem` or `example` in the module, proved by `decide`, `rfl` or a
short proof.

- Section 4: the lean / non-lean example graphs (`nonLeanEx_not_lean`, `leanEx_lean`), and the
  same graphs through the decision procedure (three `example`s in `Skolem.lean`).
- Section 5.1.1: the Alice/Bob shared-blank-node example (`shared_bnode_example`).
- Section 5.3 and Appendix C: every listed property except the lean lemma and NP-hardness.
- Section 6: all four skolemization properties (property 3 under a disjointness hypothesis).
- Section 7: "20.0000" vs "20.0" (`sec7_example`); ill-typed "abc"^^xsd:integer
  (`illTyped_example`); lexical maps of the example theory (four `example`s).
- Section 7.2.1: both decimal/integer examples and their non-simple status.
- Section 8.1.1: the rdfD1 example, the boolean example, the boolean/integer unsatisfiable
  graph.
- Section 9: an explicit RDFS interpretation `rdfsModel` (all 15 RDFS conditions, all RDF
  conditions, all 38 + 3n axiomatic triples checked); 21 of the 23 "rdfs-valid" triples; 9.1
  consistency example; 9.2.1 unsatisfiable example.
- Appendix A: both worked examples derived in the inductive closure and entailed; the second
  also through the executable rules (`example` in `Rules.lean`); soundness of every rule.
- Appendix D: the Bag, Seq and collection non-entailments (simple entailment), the D.3 List
  typing.
- Earlier audit reproduced on the full model: RS-1 (`rs1_completeness_fails`: Appendix A RDFS
  completeness fails on `ex:z rdf:type rdfs:Resource`), RS-5 (`rs5_claim72_false`,
  `rs5_claim92_false`: the monotonicity sentences of 7.2 and 9.2 are reversed).
- No official test-suite cases were run (the RDF 1.1 test suite is in RDF/Turtle manifests;
  no parser is part of this module).

Axioms check (scratch file `$DATA/semweb-audit-scratch/full/rdf-semantics/scratch/axioms.lean`,
33 headline theorems): every one depends on a subset of `propext`, `Classical.choice`,
`Quot.sound`.

## Stated claims not proved

- 5.3: "If E is a lean graph and E' is a proper instance of E, then E does not simply entail
  E'" (`LeanProperInstanceClaim`). The earlier audit notes that the Appendix C proof skips the
  case where the subgraph is E itself.
- 5.3: simple entailment is NP-hard / NP-complete (Carroll's encoding of subgraph
  isomorphism).
- 7.2.1: "Ill-typed literals are the only way in which a graph can be simply
  D-unsatisfiable".
- 9: "all but one of the RDF axiomatic triples can be derived from the RDFS axiomatic triples
  and the semantic conditions".
- Appendix A: completeness for RDF (`CompletenessClaimRdf`; the earlier audit RS-2 and RS-3
  refute it on other witnesses); finiteness, decidability and polynomial complexity of the
  closures (`ClosureFiniteClaim`); "Every RDF(S) closure ... will contain all RDF(S)
  tautologies"; the claim that rdfD1 instead of GrdfD1 gives an incomplete rule set.
- Appendix A: soundness of the first (legal-RDF) procedure `RClosure`.
- Appendix B: finite pre-interpretations with the stated cardinality bounds give the same
  entailments (`FinitePreInterpClaim`, stated without the bounds).
- Appendix D.1: "A reification of a triple does not entail the triple, and is not entailed by
  it"; D.2 / D.3 non-entailments for RDF and RDFS entailment (proved only for simple
  entailment).

Proved false (stated in the document, refuted in Lean): Section 7.2 monotonicity (two
sentences) and Section 9.2 sentence (RS-5); Appendix A RDFS completeness (RS-1); two rows of
"Some rdfs-valid triples" (O6); the Appendix D.1 reification non-entailment (O7).

## Observations

- O1 (Section 4, isomorphism). "Two graphs are isomorphic when each maps into the other by a
  1:1 mapping on blank nodes." Two injective maps "into" each other do not give a bijection
  for infinite graphs, and the next sentence speaks of "an invertible instance mapping".
  Choice: G is mapped onto H by a renaming 1:1 on the blank nodes of G. New; editorial.
- O2 (Sections 4 and 5.3, generalized graphs). Section 4: "All the definitions in this
  document apply unchanged to generalized RDF triples, graphs, and datasets"; Appendix A: "The
  semantics described in this document applies to the generalization without change". For a
  generalized graph with a blank node in predicate position, "A graph is simply entailed by
  any of its instances" and the "if" half of interpolation are false: `ex:a ex:p ex:c` is an
  instance of `ex:a _:b ex:c` but does not entail it, because blank nodes range over IR while
  I(ex:p) may lie in IP outside IR (`interpolation_generalized_fails`). Section 5.3 restricts
  itself to simple entailment but not to non-generalized graphs. Choice: the results are
  proved for graphs without blank-node predicates. New; affects only generalized RDF (used by
  Appendix A, where E is a legal RDF graph, so the appendix is not affected). Possible minor
  defect.
- O3 (Sections 7.1 and 8, I(rdf:langString)). 7.1 fixes I(aaa) only "For every other IRI aaa
  in D", so a D-interpretation leaves I(rdf:langString) unconstrained, yet Section 7 says
  rdf:langString is "interpreted to refer to a datatype" and Section 8 uses "the value space
  of I(aaa)" for every aaa in D. Choice: the value space is taken from the datatype the IRI
  identifies, not from I(aaa). New; editorial.
- O4 (Sections 7 and 9, rdf:langString value space). "The value space of rdf:langString is the
  set of all pairs of a string with a language tag", while the RDFS condition makes
  ICEXT(I(rdf:langString)) the denotations of language-tagged strings, whose tags are lower
  case. With mixed-case tags in the value space no RDFS interpretation would exist. Choice:
  pairs with lower-case tags (RDF Concepts 3.3). Already in the earlier audit (rejected
  candidate).
- O5 (Section 7.2 and 9.2, monotonicity). The three sentences are reversed. Already in the
  earlier audit (RS-5, w3c/rdf-semantics#202); reproduced.
- O6 (Section 9, "Some rdfs-valid triples"). The table lists `rdf:XMLLiteral rdf:type
  rdfs:Class .` and `rdf:HTML rdf:type rdfs:Class .` among "triples which must be true in all
  RDFS interpretations". No RDF or RDFS condition or axiom mentions these IRIs unless they are
  in D, and Section 8 says "RDF-D interpretations MAY fail to recognize these datatypes". The
  explicit RDFS interpretation `rdfsModel` (D = {rdf:langString, xsd:string}) makes both false
  (`rdfsValid_xml_html_fail`, `xmlLiteral_class_not_entailed`). The rows survive from RDF 1.0,
  where rdf:XMLLiteral was built in; the RDF 1.2 Candidate Recommendation Draft (24 September
  2026, saved by the earlier audit) still lists them. Not in the errata or the earlier audit;
  the issue tracker was not searched. Possible new defect (informative table in a normative
  section; low impact).
- O7 (Appendix D.1, reification example). The document says the nine-triple graph "does not
  entail `_:yyy ex:property ex:foo .`". As a separate graph it is simply entailed (map _:yyy to
  _:xxx), and even with the blank nodes shared the premise simply entails itself plus the
  conclusion (map both to _:xxx) (`reification_example_entailed`,
  `reification_example_entailed_shared`). Simple entailment implies every extended entailment,
  so the statement is false in every regime; RDF entailment cannot express "this particular
  statement token has the property". Not in the earlier audit. Possible new defect
  (informative appendix; the example's point is right, the formal claim is not).
- O8 (Appendix A, second example). The document derives "ex:d _:b ex:c . by rdfs7" from
  "ex:d ex:a ex:e"; it should be "ex:d _:b ex:e". Choice: the correct triple. Already in the
  earlier audit (w3c/rdf-semantics#139).
- O9 (Section 6, property 3). "For any graph H, if sk(G) simply entails H then there is a graph
  H' such that G entails H' and H=sk(H')." If H contains a blank node of G, sk(H') replaces it,
  so no H' gives H = sk(H') literally. Choice: proved under the hypothesis that H and G share
  no blank nodes. Already in the earlier audit (proof step noted there).
- O10 (Appendix A, rdfD1 as a rule). The rule introduces "_:nnn" without saying whether it is
  fresh per application or per literal. Choice: one blank node per literal, from an
  injective `bn`, following "the introduced blank node can be used as a substitute for the
  literal in subsequent derivations". New; editorial.
- O11 (Appendix A, GrdfD1 on language-tagged strings). The pattern is written for
  `"sss"^^ddd`; choice: it applies to every literal whose datatype IRI is in D, so
  language-tagged strings are typed rdf:langString. Already in the earlier audit (RS-4).
- O12 (Section 8.1.1). Examples say "RDF entails recognizing {xsd:integer}" and "recognizing
  {xsd:boolean}", but RDF interpretations require D to contain rdf:langString and xsd:string.
  Choice: D is the union. New; editorial.
- O13 (Appendix A, step 4). "with D={rdf:langString, xsd:string)" has a mismatched bracket.
  Errata item 5 (editorial).
- O14 (Appendix A, completeness). The RDFS completeness statement is false on S = empty graph,
  E = `ex:z rdf:type rdfs:Resource` (RS-1, w3c/rdf-semantics#46); reproduced. The RDF case
  (RS-2, RS-3) is not re-proved here.
- O15 (Section 7.1, D containing an IRI that identifies no datatype). "Let D be a set of IRIs
  identifying datatypes" makes this a precondition; if it fails, the condition "I(aaa) is the
  datatype identified by aaa" cannot hold and there are no D-interpretations. Choice: that
  consequence is accepted. New; no impact.
