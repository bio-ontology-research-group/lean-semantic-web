# RDF 1.1 Semantics: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| RDF 1.1 Semantics | W3C Recommendation, 25 February 2014 | https://www.w3.org/TR/rdf11-mt/ | `$DATA/semweb-audit-scratch/full/rdf-semantics/src/rdf11-mt.html` (text: `rdf11-mt.txt`) |
| RDF 1.1 Errata | wiki page, fetched 10 Dec 2026 | https://www.w3.org/2001/sw/wiki/RDF1.1_Errata | `.../src/rdf11-errata.html` (text: `rdf11-errata.txt`) |

`$DATA` = `$DATA`. The errata page lists five items for Semantics (#5-#8, #12),
all editorial (a closing bracket in Appendix A, "which"/"to" in Appendix B, "there there" in
Appendix C, a name in the references); none changes formal content.

Lean module: `Owl2Verify/SemWeb/Full/RdfSemanticsFull.lean`, importing the ten parts
`Owl2Verify/SemWeb/Full/RdfSemanticsFull/{Syntax,Simple,Skolem,Interp,Models,Rules,Complete,Appendices,Containers,Datatypes}.lean`,
namespace `Owl2Verify.SemWeb.Full.RdfSemanticsFull`. The earlier fragment module
`Owl2Verify/SemWeb/RdfSemantics.lean` is not imported; its findings RS-1 and RS-5 are
re-proved against the full model.

## Summary

- Inventory: 172 rows. Status: 150 full, 7 simplified, 11 parameter, 2 omitted, 2 informative.
- Lean: 6,764 lines in 11 files; every file compiles with zero errors; the headline
  theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Stated claims: the properties of Sections 5.3 and 6 and Appendices B and C are proved (with
  the restrictions noted in the table); 10 stated claims are proved false (Section 6 property 3 and 5 others already in
  the earlier audit: the three monotonicity sentences, the RDFS completeness theorem and the
  RDF completeness theorem on two witnesses); 6 are listed below as not proved.
- The three most important limits:
  1. Datatypes: 25 XSD datatypes and rdf:PlainLiteral are transcribed by hand (`XsdT`);
     xsd:double, xsd:float, the date, time and duration datatypes, rdf:HTML and
     rdf:XMLLiteral remain a parameter (a `DatatypeTheory`).
  2. Not proved: NP-hardness of simple entailment, decidability and polynomial complexity of
     the Appendix A closures, the lean-graph lemma for infinite graphs, and the Appendix B
     bounds for D-, RDF- and RDFS-entailment.
  3. Two results hold only for graphs without blank nodes in predicate position (all RDF
     graphs; not all generalized graphs): "a graph is simply entailed by its instances" and the
     "if" half of interpolation. For generalized graphs they are false, which the document
     does not say (Observation O2).

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | Conformance (normative scope, RFC 2119 keywords) | none | informative | no formal content |
| 3 | Semantic extension and its entailment regime | `SemanticExtension`, `SemanticExtension.Entails` | simplified | an extension is a class of simple interpretations (Section 5: extensions "MUST NOT modify or negate" the simple truth conditions); extensions that change truth conditions cannot be expressed |
| 3 | "MAY impose special syntactic conditions" | `SemanticExtension.wf` | full | |
| 3 | "MUST be monotonic extensions of the simple entailment regime" | `SemanticExtension.MonotonicExt`, `SemanticExtension.monotonic` | full | proved for every extension in this sense |
| 4 | IRIs, blank nodes, literals, terms (from RDF Concepts) | `Iri`, `Literal`, `Term` | parameter | IRI syntax, literal syntax and BCP 47 are from RDF Concepts and passed as `Iri`/`Literal`; the recognizer `isLangtag` exists but is not required by `Literal.WF` |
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
| 4 | Isomorphic graphs | `Graph.Iso`, `Graph.iso_symm`, `Graph.iso_refl` | full | a renaming 1:1 on the blank nodes of G mapping G onto H, the bijection of RDF Concepts 3.6 (O1, refuted by the review); symmetry and reflexivity proved |
| 4 | "Isomorphic graphs are mutual instances" | `Graph.iso_instance`, `Graph.iso_mutual_instances` | full | both directions proved |
| 4 | Lean graph | `Graph.Lean` | full | |
| 4 | Lean and non-lean examples | `nonLeanEx_not_lean`, `leanEx_lean` | full | proved |
| 4 | "Ground graphs are lean" | `Graph.ground_lean` | full | proved |
| 4.1 | Union | `Graph.union` | full | |
| 4.1 | Merge | `Graph.merge`, `Graph.IsMerge`, `Graph.merge_isMerge` | full | merge as a relation: union after 1:1 renamings with disjoint ranges; `Graph.merge` is one merge |
| 4.1 | "The union is always an instance of the merge" | `Graph.union_instance_merge` | full | proved |
| 4.1 | "If graphs have no blank nodes in common, then their merge and union are identical" | `Graph.merge_iso_union` | full | proved, up to isomorphism |
| 4.1 | Rules on sharing blank nodes between documents | none | informative | advice to applications on concrete syntaxes; no formal content |
| 5 | Simple interpretation, items 1-5 | `SimpleInterp` | full | ambient carrier type `U` holds IR and IP |
| 5 | I(E) for literals and IRIs | `SimpleInterp.den` | full | |
| 5 | Truth of a ground triple | `SimpleInterp.TrueUnder` | full | |
| 5 | Truth of a ground graph | `SimpleInterp.TrueGround` | full | |
| 5 | "If IL(E) is undefined ... any triple containing it will be false" | `SimpleInterp.false_of_undefined_literal` | full | proved |
| 5 | "the empty graph ... is always true" | `SimpleInterp.sat_empty` | full | proved |
| 5 | Subject and object of a true triple are in IR | `SimpleInterp.true_triple_IR` | full | proved |
| 5 | Change note: IL is partial (total in RDF 1.0) | `partialIL`, `partialIL_example` | full | a simple interpretation leaving a literal undenoted, proved |
| 5.1 | [I+A] | `SimpleInterp.plus` | full | |
| 5.1 | Semantic condition for blank nodes | `SimpleInterp.Sat`, `SimpleInterp.SatRestricted`, `SimpleInterp.sat_iff_restricted` | full | A total on all blank nodes; equivalence with A defined only on the blank nodes of E proved |
| 5.1 | Ground graphs: 5.1 condition agrees with Section 5 | `SimpleInterp.sat_ground_iff` | full | proved |
| 5.1.1 | Shared blank nodes example (Alice, Bob, Monica, Ruth) | `familyInterp`, `shared_bnode_example` | full | proved |
| 5.2 | Satisfies, satisfiable | `SimpleInterp.Satisfies`, `SimplySatisfiable` | full | |
| 5.2 | Simple entailment | `SimpleEntails` | full | |
| 5.2 | Logical equivalence | `SimpleEquivalent` | full | |
| 5.2 | Valid process | `ValidProcess` | full | |
| 5.2 | Entailment by a set of graphs: combine by union or by merge | `unionAll`, `mergeAll`, `SetEntailsUnion`, `SetEntailsMerge` | full | finite sets; merge renames blank node b of graph i to b·n+i |
| 5.2 | "Unions preserve the common meaning of shared blank nodes, while merging effectively ignores any sharing" | `unionAll_instance_mergeAll`, `setEntailsMerge_union`, `union_merge_differ` | full | merge-entailment implies union-entailment (graphs without blank-node predicates); the Alice/Bob graphs show the converse fails |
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
| 5.3 | Lean graph does not entail a proper instance | `LeanProperInstanceClaim`, `lean_proper_instance_finite` | simplified | proved for finite E (pigeonhole on blank nodes); infinite E not proved |
| 5.3 | Monotonicity in the premise | `entails_mono` | full | proved |
| 5.3 | Compactness | `compactness` | full | proved for finite E |
| 5.3 | New IRI in E blocks entailment | `new_iri_not_entailed` | full | proved |
| 6 | Skolemization mapping | `Skolemization`, `Skolemization.map`, `Skolemization.apply` | parameter | "new" IRIs: 1:1 on the blank nodes of G and absent from G; absence from the other graphs existing at creation time is the argument `others` of `Skolemization.FreshFor` |
| 6 | Property 1: sk(G) entails G | `Skolemization.sk_entails` | full | proved for G without blank-node predicates |
| 6 | Property 2: G does not entail sk(G) | `Skolemization.not_entails_sk` | full | proved when G has a blank node |
| 6 | Property 3: sk(G) entails H gives H' with G entails H', H = sk(H') | `Skolemization.entails_skolem_image`, `Skolemization.Property3Claim`, `Skolemization.property3Claim_fails` | full | claim stated as written and proved false for every G with a blank node (O9); proved when H and G share no blank nodes |
| 6 | Property 4: for H without skolem IRIs, sk(G) entails H iff G entails H | `Skolemization.entails_iff` | full | proved |
| 7 | Datatypes identified by IRIs; set D of recognized IRIs | `DatatypeTheory.ident`, parameter `D : Iri → Prop` | parameter | identification is "external to the semantics" |
| 7 | Lexical-to-value map L2V | `DatatypeTheory.L2V` | parameter | |
| 7 | Value space ("range of the lexical-to-value mapping"); rdf:langString value space | `DatatypeTheory.ValueSpace` | full | rdf:langString pairs use lower-case tags (O4) |
| 7 | Language-tagged pair values | `DatatypeTheory.langPair` | parameter | injective |
| 7 | Ill-typed literal | `IllTyped` | full | |
| 7 | IRIs of RDF Concepts Section 5 "MUST be interpreted as described there" | `DatatypeTheory.StringConforms`, `XsdT`, `xsdL2V`, `xsdRecognized` | parameter | 25 XSD datatypes transcribed (rows below); xsd:double, xsd:float, the date/time, Gregorian and duration datatypes, rdf:HTML, rdf:XMLLiteral come from the datatype theory argument |
| 7 | xsd:string, xsd:boolean, xsd:decimal, xsd:integer | `xsdL2V`, `boolL2V`, `decL2V`, `intRangeL2V`, `XsdV` | full | XSD 1.1 grammars; decimals in lowest terms; integer values are decimal values |
| 7 | xsd:long, int, short, byte, nonNegativeInteger, positiveInteger, unsignedLong, unsignedInt, unsignedShort, unsignedByte, nonPositiveInteger, negativeInteger | `intRangeL2V` (bounds in `xsdL2V`) | full | pattern [\-+]?[0-9]+ and the minInclusive / maxInclusive facets |
| 7 | xsd:normalizedString, token, language, NMTOKEN, Name, NCName | `strL2V`, `noCrLfTab`, `tokenSpaces`, `isLanguage`, `isNmtoken`, `isName`, `isNCName`, `nameStartC`, `nameC` | full | XSD 1.1 3.4.1-3.4.7; XML 1.0 Fifth Edition productions [4], [4a], [5], [7] |
| 7 | xsd:hexBinary, xsd:base64Binary | `hexL2V`, `hexOctets`, `b64L2V`, `b64Quads`, `b64V` | full | XSD 1.1 productions [27]-[38]; the two value spaces are disjoint (primitive datatypes) |
| 7 | xsd:anyURI | `xsdL2V` | full | XML Char sequences; values distinct from strings |
| 7 | Semantic condition for every transcribed datatype | `xsd_semantic_condition`, `xsd_illTyped`, `xsd_same_value_entails`, `xsd_same_value_lang`, `XsdT_stringConforms` | full | IL("sss"^^aaa) = L2V(aaa)(sss) in every D-interpretation over `XsdT` |
| 7 | xsd:double, xsd:float | none | parameter | IEEE 754 values and rounding not transcribed |
| 7 | xsd:dateTime, dateTimeStamp, date, time, gYear, gMonth, gDay, gYearMonth, gMonthDay | none | parameter | seven-property date/time values and timezone arithmetic not transcribed |
| 7 | xsd:duration, yearMonthDuration, dayTimeDuration | none | parameter | not transcribed |
| 7 | rdf:HTML, rdf:XMLLiteral (if recognized) | none | parameter | DOM fragment values (RDF Concepts 5.3) not transcribed; recognition is optional |
| 7 | rdf:PlainLiteral "MUST be interpreted" per [RDF-PLAIN-LITERAL] | `plainL2V`, `isLangtag` (BCP 47 langtag, RFC 5646 2.1) | full | split at the last '@'; "abc" is an XML-character string ([RDF-PLAIN-LITERAL] §2; O19, refuted as an ambiguity); tag lower-cased |
| 7 | Other recognized IRIs: mapping "MUST be fixed" | `DatatypeTheory` as a fixed parameter | parameter | |
| 7 | Unknown-datatype literals "SHOULD be treated like IRIs" | `DInterp.UnknownDenote` | full | the property "denote some thing in IR" is `DInterp.UnknownDenote`; a SHOULD, stated as the property |
| 7 | Well-formed literals (a langString literal carries a tag) | `Literal.WF` | full | from RDF Concepts 3.3 |
| 7 | Example "20.0000"^^xsd:decimal entails "20.0"^^xsd:decimal | `sec7_example` | full | proved with the example theory |
| 7 | Change note: "the datatype map corresponding to the set D is the restriction of a D-interpretation to the set D"; "globally unique and externally specified" | `DInterp.datatypeMap`, `DInterp.datatypeMap_fixed` | full | proved the same in every D-interpretation |
| 7.1 | D-interpretation, rdf:langString condition | `DInterp.lang_cond` | full | |
| 7.1 | D-interpretation, other recognized IRIs condition | `DInterp.dt_cond` | full | values and datatypes enter the universe by injections `val`, `dtv` |
| 7.1 | "x is in the value space of I(aaa)" | `DInterp.InVS` | full | |
| 7.1 | Ill-typed literal makes a graph D-unsatisfiable | `illTyped_unsat`, `illTyped_example` | full | proved |
| 7.1 | rdf:langString has no ill-typed literals | `IllTyped` (case `.lang` is `False`), `DInterp.langString_denotes` | full | by definition; every language-tagged literal denotes (proved) |
| 7.1 | Change note: ill-typed literals no longer denote (in RDF 1.0 they denoted a value in IR) | `DInterp.illTyped_none` | full | proved |
| 7.1 | "literals with an unrecognized type IRI are not ill-typed" | `illTyped_recognized` | full | proved |
| 7.1 | Ill-typed xsd:string literals are exactly the non-XML-Char ones | `xmlValid`, `StringConforms`, `XsdT_stringConforms` | full | a hypothesis on a general theory; proved for the transcribed theory `XsdT` |
| 7.2 | D-satisfiable, D-entails | `DSatisfiable`, `DEntails` | full | |
| 7.2 | "A D-unsatisfiable graph D-entails any graph" | `unsat_entails_all` | full | proved |
| 7.2 | "if D ⊂ E and S E-entails G then S must D-entail G" | `Claim72Mono`, `rs5_claim72_false`; correct direction `dEntails_mono` | full | stated claim proved false (RS-5) |
| 7.2 | "Simple entailment is { }-entailment" | `simple_iff_empty_D`, `DInterp.ofSimple` | full | proved |
| 7.2 | "if S D-entails G then S simply entails G" | `Claim72Simple`, `rs5_claim72_false` | full | stated claim proved false (RS-5) |
| 7.2.1 | "25.0"^^xsd:decimal D-entails "25"^^xsd:decimal | `sec721_example1`, `sec721_not_simple` | full | proved |
| 7.2.1 | ... also D-entails "25"^^xsd:integer | `sec721_example2` | full | proved |
| 7.2.1 | General principle: same value, interchangeable literals | `same_value_entails` | full | proved for the example theory |
| 7.2.1 | "Ill-typed literals are the only way in which a graph can be simply D-unsatisfiable" | `DIdentifies`, `satModel`, `dSatisfiable_iff_no_illTyped` | full | proved both ways, under the Section 7.1 precondition that the IRIs of D identify datatypes (O15) |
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
| 9 | "all but one of the RDF axiomatic triples can be derived" | `rdf_axioms_from_rdfs` | full | every RDF axiom except `rdf:nil rdf:type rdf:List` proved from the RDFS axioms and the domain condition; that the exception is not derivable is not proved |
| 9 | "The class extension of rdfs:Class contains the class rdfs:Class" | `class_in_class` | full | proved |
| 9 | "every recognized datatype can be treated as a class ... every literal with that datatype either fails to refer, or refers to a value in that class" | `datatype_class`, `literal_in_class` | full | proved |
| 9 | Different classes can have the same class extension | `two_classes_same_extension` | full | proved in `rdfsModel` (rdfs:Class, rdfs:Datatype) |
| 9 | Table "Some rdfs-valid triples" | `rdfsValidTriples`, `RdfsInterp.rdfsValid_except_xml_html`, `rdfsValid_xml_html_fail`, `xmlLiteral_class_not_entailed` | full | 21 of 23 proved valid; the XMLLiteral and HTML rows proved invalid (O6) |
| 9.1 | `ex:a rdf:type rdfs:Literal` is consistent | `sec91_literal_consistent` | full | proved |
| 9.2 | RDFS entailment, satisfiability | `RdfsEntails`, `RdfsSatisfiable` | full | |
| 9.2 | "if S RDFS entails E then S also RDF entails E" | `Claim92`, `rs5_claim92_false`; correct direction `rdfsEntails_of_rdfEntails` | full | stated claim proved false (RS-5) |
| 9.2 | Empty graph RDFS-entails "aaa rdf:type rdfs:Resource" | `empty_rdfsEntails_type_resource`, `RdfsInterp.type_resource` | full | proved |
| 9.2.1 | rdfs1 ... rdfs13 (14 rows incl. 4a, 4b) | `rdfs1_sound` ... `rdfs13_sound`; constructors of `GClosure`, `RClosure` | full | each pattern proved sound for every RDFS interpretation |
| 9.2.1 | RDFS-unsatisfiable example (domain xsd:boolean) | `sec921_unsat` | full | proved |
| 10 | Dataset: default graph plus named graphs | `Dataset`, `Dataset.WF`, `Dataset.WFGeneralized`, `Dataset.WF.generalized` | full | names are IRIs or blank nodes, distinct; generalized datasets allow any term as name |
| 10 | "The graphs in a single dataset may share blank nodes" | `Dataset.DefaultSharesWithNamed`, `Dataset.allTriples` | full | |
| 10 | "a dataset SHOULD be understood to have at least the same content as its default graph" | `DatasetContentAtLeastDefault`, `Dataset.SatDefault`, `Dataset.SatUnion`, `satDefault_respects`, `satUnion_respects` | full | a property of any dataset semantics (the document defines none); two readings proved to have it |
| 10 | Replacing the default graph by a logically equivalent graph can disrupt shared blank nodes | `dsEx1`, `dsEx2`, `dataset_replace_default` | full | proved on an example |
| 10 | Example modal-like dataset extension | `Dataset.graphOf`, `ModalDatasetEntails`, `Dataset.graphOf_absent`, `modal_missing_name`, `modal_refl`, `modal_trans` | simplified | one reading of an informal example; "adding in empty graphs as required", reflexivity and transitivity proved |
| 10 | Graph names need not denote their graphs | no constraint | full | nothing links names and graphs |
| A | First procedure (axioms, CMP axioms for E, rules, instance check) | `RClosure`, `RProcedureAccepts`, `LegalClosure`, `LegalAccepts`, `legal_sub_rclosure` | simplified | rdfD1's blank node from an injective `bn : Literal → Nat` (O10); `LegalClosure` keeps conclusions legal RDF |
| A | First procedure: "It is not, however, complete" (second example) | `legal_inv2`, `legal_example2_rejected`, `legal_procedure_incomplete` | full | proved for every blank-node allocation; the first example is accepted under the per-literal reading (`legal_example1_accepted`, O16) |
| A | "This process is clearly correct" | `gclosure_rdf_correct`, `gclosure_rdfs_correct`, `rclosure_rdf_sound`, `rclosure_rdfs_sound`, `rclosure_rdf_correct`, `rclosure_rdfs_correct`, `legal_rdf_correct`, `legal_rdfs_correct` | full | proved for both procedures; `RClosure` needs `bn` injective and fresh for S |
| A | Incompleteness examples (string literal; subPropertyOf a blank node) | `appA_example1`, `appA_example1_entailed`, `appA_example2`, `appA_example2_entailed` | full | proved derivable with GrdfD1 / rdfs7, rdfs2, and entailed |
| A | Generalized triples, graphs | `Triple` | full | |
| A | GrdfD1 | `GClosure.grdfD1`, `grdfD1_sound` | full | inclusive reading for language-tagged strings (RS-4) |
| A | Generalized RDF (RDFS) closure of S towards E, steps 1-4 | `GClosure` | full | inductive, "to exhaustion" = least closed set |
| A | Executable closure | `rules1`, `rules2`, `ruleStep`, `closeFuel`, `closureStart`, `gclosureList`, `ruleStep_sound`, `closeFuel_sound` | simplified | fuel bounds the rounds; proved contained in `GClosure`; not proved to reach the fixpoint |
| A | Completeness result | `CompletenessClaimRdf`, `CompletenessClaimRdfs`, `rs1_completeness_fails`, `rs2_completeness_fails`, `rs3_completeness_fails` | full | stated; RDFS version proved false (RS-1); RDF version proved false on both earlier witnesses (RS-2, RS-3) |
| A | "The closures are finite ... decidable and of polynomial complexity" | `ClosureFiniteClaim`, `closureFiniteClaim_holds`, `gclosure_terms`, `closureTerms`, `triplesOver` | simplified | finiteness proved (all terms lie in a list polynomial in S and E); decidability and polynomial complexity not proved |
| A | "Every RDF(S) closure ... will contain all RDF(S) tautologies" | `TautologyClaimRdf`, `tautologyClaim_fails` | full | stated ("contain" read as "simply entails"); proved false on `_:x rdf:type rdf:langString` (O17) |
| B | Pre-interpretation over a vocabulary | `PreInterp` | full | structure with a mapping only from V into the universe |
| B | Finite pre-interpretations give the same entailments, bound N+B+1 (simple entailment) | `FinitePreInterpClaim`, `finitePreInterpClaim_holds`, `FinitePreInterpBoundClaim`, `finitePreInterpBoundClaim_holds`, `herbrandFin` | full | proved for finite G, E without blank-node predicates; the bound used, distinct terms of G and E plus 1, is at most N+B+1 |
| B | D-entailment bound (N+B)×(D+1); finite RDF and RDFS pre-interpretations | none | omitted | the document gives a sketch "without proof"; the weakened RDF and RDFS conditions are not defined precisely enough to state |
| C | Proofs of the 5.3 and Section 6 results | see 5.3 and 6 rows | full | the Lean proofs follow Appendix C (Herbrand model, one-point model, ks inverse); the lean lemma for finite E by counting blank nodes (`surj_bnodes`) |
| D | Reification, container, collection vocabularies | `reificationVocabulary`, `containerVocabulary`, `collectionVocabulary` | full | |
| D.1 | Reification example "does not entail _:yyy ex:property ex:foo" | `reification_example_entailed`, `reification_example_entailed_shared`, `reification_property_not_shared` | full | the entailment holds under both readings (O7); with IRIs for _:xxx, _:yyy it fails, for RDFS, RDF and simple entailment |
| D.1 | "A reification of a triple does not entail the triple, and is not entailed by it" | `reification_not_entails_triple`, `triple_not_entails_reification` | full | proved for RDFS, RDF and simple entailment (blank-node reification for the second) |
| D.2 | Bag permutation not entailed | `bag_example_not_entailed`, `bag_permutation_not_entailed` | full | proved for RDFS, RDF and simple entailment |
| D.2 | "no assumption that a property of a container applies to any of the elements of the container, or vice versa" | `container_property_not_inherited` | full | both directions, RDFS |
| D.2 | "it is consistent to assert that something is both an rdf:Bag and an rdf:Seq" | `bag_and_seq_consistent` | full | RDFS-satisfiable |
| D.2 | "it is always consistent to add a triple ... asserting a membership property of any container" | `seq_add_member_consistent` | simplified | proved on the D.2 example only; the general sentence is informal and not stated in Lean |
| D.2 | Seq gap not entailed | `seq_gap_not_entailed`, `seq_gap_not_rdfsEntailed` | full | proved for RDFS, RDF and simple entailment |
| D.3 | Collection permutation not entailed | `collection_permutation_not_entailed`, `collection_permutation_not_rdfsEntailed` | full | proved for RDFS, RDF and simple entailment |
| D.3 | Peculiar lists (forked tails, several heads) are consistent | `peculiar_list_consistent` | full | RDFS-satisfiable |
| D.3 | Under-specified collection (no rdf:rest) | `underspecified_collection` | full | rdf:rest not RDFS-entailed |
| D.3 | "no special semantic conditions ... other than the type of rdf:nil being rdf:List" | `nil_is_list` | full | the empty graph RDF-entails it |
| D | Explicit RDFS interpretations with free extensions for ordinary properties | `RgG`, `spG`, `iextG`, `rdfsModelG`, `satG_iff` | full | all RDFS conditions and axioms checked for every parameter |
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
- Completion pass (December 2026), each new item with at least one check:
  - Section 4: isomorphism symmetric and reflexive, mutual instances both ways.
  - Section 5.2: union versus merge of a set of graphs on the Alice/Bob graphs
    (`union_merge_differ`); Section 5 change note: an interpretation with partial IL.
  - Section 7: 73 `example`s evaluating the transcribed lexical-to-value maps by `decide`,
    taken by hand from the specifications: boolean "1"/"true"/"TRUE"; decimal "+1.50", "-.5",
    "5.", "-0.0", ".", "1e3"; integer "-0", "1.0", "007"; the bounds of all twelve derived
    integer types (for example byte 127, 128, -128, -129; unsignedLong 18446744073709551615);
    normalizedString with a tab; token with leading and double spaces; language "en-US";
    NMTOKEN, Name, NCName on "1abc", "a:b"; hexBinary "0FB7", "0fb7", "ABC", ""; base64Binary
    "Dw==", "D w = =", "Dx==", "TWFu", " TWFu", "TWE="; anyURI distinct from string; twelve
    BCP 47 tags from RFC 5646 (accepted: "zh-Hant-CN", "de-CH-1901", "sl-rozaj-biske",
    "zh-yue-HK", "en-a-bbb-x-a-ccc", "en-fubar"; rejected: "en-GB-oed", "i-klingon",
    "x-whatever", "en--US", "a"); both tables of [RDF-PLAIN-LITERAL] Section 3. Eight
    D-entailment and D-unsatisfiability theorems over `XsdT` (integer/decimal, byte/unsignedLong,
    token/string, PlainLiteral/string, PlainLiteral/langString, hexBinary case,
    "128"^^xsd:byte, "Family Guy@123"^^rdf:PlainLiteral).
  - Section 7 change notes and 7.1 remarks; 7.2.1 "ill-typed literals are the only way" (both
    directions, with an explicit model `satModel`).
  - Section 9 remarks: RDF axioms from RDFS axioms, rdfs:Class in its own extension, two
    classes with one extension (in `rdfsModel`).
  - Section 10: the default-graph replacement example (`dataset_replace_default`), the modal
    example's empty-graph rule, reflexivity and transitivity.
  - Appendix A: soundness of the legal procedure; the second example rejected by it for every
    blank-node allocation; RS-2 and RS-3 reproduced; the tautology sentence refuted;
    finiteness of the closures.
  - Appendix B: the finite Herbrand interpretation `herbrandFin` and the N+B+1 bound.
  - Appendix C: the lean lemma for finite graphs.
  - Appendix D: a family of explicit RDFS interpretations `rdfsModelG`; every stated
    entailment and non-entailment of D.1-D.3 checked under RDFS (and hence RDF and simple)
    entailment.
- Earlier audit reproduced on the full model: RS-1 (`rs1_completeness_fails`: Appendix A RDFS
  completeness fails on `ex:z rdf:type rdfs:Resource`), RS-5 (`rs5_claim72_false`,
  `rs5_claim92_false`: the monotonicity sentences of 7.2 and 9.2 are reversed).
- No official test-suite cases were run or transcribed (the RDF 1.1 test suite is in
  RDF/Turtle manifests; no parser is part of this module). The XSD and BCP 47 checks above are
  transcribed by hand from the specification texts, not from a test suite.

Axioms check (scratch file `$DATA/semweb-audit-scratch/full/rdf-semantics/scratch/axioms.lean`,
33 headline theorems; completion pass: `$DATA/semweb-audit-scratch/full/rdf-semantics/complete/t/axioms.lean`,
52 headline theorems, old and new): every one depends on a subset of `propext`,
`Classical.choice`, `Quot.sound`.

## Stated claims not proved

- 5.3: "If E is a lean graph and E' is a proper instance of E, then E does not simply entail
  E'" (`LeanProperInstanceClaim`): proved for finite E only (`lean_proper_instance_finite`).
- 5.3: simple entailment is NP-hard / NP-complete (Carroll's encoding of subgraph
  isomorphism).
- 9: that `rdf:nil rdf:type rdf:List` is the one RDF axiom that cannot be derived (the
  derivable part is proved).
- Appendix A: decidability and polynomial complexity of the closures (finiteness is proved).
- Appendix B: the bound (N+B)×(D+1) for D-entailment and the finite RDF and RDFS
  pre-interpretations.
- Appendix D.2: "it is always consistent to add a triple to a graph asserting a membership
  property of any container" as a general sentence (checked on the D.2 example).

Proved false (stated in the document, refuted in Lean): Section 7.2 monotonicity (two
sentences) and Section 9.2 sentence (RS-5); Appendix A RDFS completeness (RS-1); Appendix A
RDF completeness (RS-2, RS-3); the Appendix A "tautologies" sentence (O17); two rows of
"Some rdfs-valid triples" (O6); the Appendix D.1 reification non-entailment (O7).

## Observations

- O1 (Section 4, isomorphism). "Two graphs are isomorphic when each maps into the other by a
  1:1 mapping on blank nodes." Two injective maps "into" each other do not give a bijection
  for infinite graphs, and the next sentence speaks of "an invertible instance mapping".
  Choice: G is mapped onto H by a renaming 1:1 on the blank nodes of G. New; editorial. Review: refuted, Concepts §3.6 defines isomorphism by a bijection.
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
  consequence is accepted. New; no impact. Review: refuted, precondition of the definition.
- O16 (Appendix A, first incompleteness example). "It is not, however, complete: there are
  cases of S entailing E which are not detectable by this process. Examples include:" the
  graph `ex:a ex:p "string"^^xsd:string . ex:b ex:q "string"^^xsd:string .` RDF-entailing
  `ex:a ex:p _:b . ex:b ex:q _:b . _:b rdf:type xsd:string .`. Whether the first procedure
  misses this depends on the reading of rdfD1's "_:nnn" (O10). With one blank node per
  literal, the reading the closing remark suggests ("the introduced blank node can be used as a
  substitute for the literal in subsequent derivations"), the procedure finds it
  (`legal_example1_accepted`); with a fresh blank node per rule application it does not. The
  second example is missed under every reading (`legal_procedure_incomplete`). Choice: keep
  the per-literal reading (O10) and record that the first example then is not a witness. New;
  editorial (informative appendix; the incompleteness claim itself is right). Review (2nd round):
  CONFIRMED-NARROW, XRDF-2 (the 2004 Recommendation's rule lg allocated "a blank node ... to the literal", the
  per-literal reading; the 1.1 text does not say which; same example in the RDF 1.2 CRD); both Lean theorems
  judged faithful.
- O17 (Appendix A, tautologies). "Every RDF(S) closure, even starting with the empty graph,
  will contain all RDF(S) tautologies which can be expressed using the vocabulary of the
  original graph plus the RDF and RDFS vocabularies." `_:x rdf:type rdf:langString .` uses only
  RDF vocabulary and is true in every RDF interpretation (rdf:langString is always recognized
  and its value space is not empty), but the generalized RDF closure of the empty graph does not
  contain it, nor simply entail it (`tautologyClaim_fails`). Choice: "contain" read as "simply
  entails", the most favourable reading. Same witness as the earlier audit's RS-2 against the
  completeness statement; the earlier audit does not mention this sentence. Possible minor
  defect (informative appendix; follows from RS-2). Review (2nd round): KNOWN, XRDF-3 (through RS-2's
  w3c/rdf-semantics#44; RDF 1.2 adds rule rdfD1a, change log G.2); `tautologyClaim_fails` judged faithful.
- O18 (Appendix C, lean lemma). The proof of "if E is lean and E' is a proper instance of E,
  then E does not simply entail E'" does not treat the case where the subgraph of E that is an
  instance of E' is E itself (already in the earlier audit). For finite E the gap closes by
  counting blank nodes (`surj_bnodes`, `lean_proper_instance_finite`); for infinite E it is not
  closed here. Already known; no new defect. Review (2nd round): ALREADY AUDITED, XRDF-4.
- O19 ([RDF-PLAIN-LITERAL] Section 3, cited by Section 7). "An rdf:PlainLiteral lexical form is
  a string of the form "abc@langTag" where "abc" is an arbitrary (possibly empty) string",
  while the string data values are those of xsd:string, which contain only XML characters.
  Choice: "abc" must be an XML character sequence, so that "abc@"^^rdf:PlainLiteral and
  "abc"^^xsd:string have the same value. Also: the lexical form is split at the last '@'
  (the specification's table maps "Family Guy@FOX@en" to < "Family Guy@FOX", "en" >). New; concerns
  the cited specification, not RDF 1.1 Semantics; editorial. Review (2nd round): refuted, XRDF-5:
  [RDF-PLAIN-LITERAL] §2 already defines a string as a sequence of XML characters, so "arbitrary string"
  means an XML-character string; the split at the last '@' is forced (tags contain no '@'). The Lean
  reading (`plainL2V`) is the text's meaning, not a choice; no Lean text calls it a defect.

## Completion pass (December 2026)

New Lean parts: `Complete.lean`, `Appendices.lean`, `Containers.lean`, `Datatypes.lean`
(2,864 lines, 129 theorems, 73 `example`s). No existing declaration was renamed or deleted;
the six earlier parts are unchanged.

Corrections from the review report (`audit/semweb/newdefects/rdf-core.md`, RDF 1.1 Semantics
entries NRDF-1 to NRDF-15):
- O1 (NRDF-6) refuted: RDF Concepts §3.6, which the document cites for "isomorphic", defines
  isomorphism by a bijection. Note added to O1; the Lean reading (a renaming 1:1 on the blank
  nodes of G, onto H) is that bijection, so the two isomorphism rows are now full, with
  symmetry and both mutual-instance directions proved. No Lean text calls it a defect.
- O15 (NRDF-15) refuted: "Let D be a set of IRIs identifying datatypes" is a precondition of
  the definition. Note added; the Lean proof of 7.2.1 takes it as the hypothesis
  `DIdentifies`.
- All other entries were confirmed, already known or already audited; no Lean change needed.

Rows moved:
- To full (11): isomorphic graphs; mutual instances; rdf:PlainLiteral; ill-typed xsd:string
  literals; 7.2.1 "ill-typed literals are the only way"; 9 "all but one of the RDF axiomatic
  triples"; 10 datasets; 10 "at least the same content as its default graph"; A "This process
  is clearly correct" (both procedures); A "all RDF(S) tautologies" (proved false); B finite
  pre-interpretations with the N+B+1 bound.
- Omitted to simplified (2): the lean-graph lemma (finite E); "The closures are finite ..."
  (finiteness proved).
- Parameter to simplified (1): IRIs of RDF Concepts Section 5 (25 transcribed).
- Updated, status unchanged: A completeness (RDF case now refuted, RS-2 and RS-3); D.1 and
  D.2/D.3 rows (now RDFS, RDF and simple entailment); 10 modal example; A first procedure.

Rows added (31): 5 change note on partial IL; 5.2 entailment by sets of graphs (2 rows); 7
change note on datatype maps; 7.1 change note on ill-typed literals; 7.1 unrecognized types
not ill-typed; XSD datatypes (6 rows: core four, twelve integer types, six string types,
binary types, anyURI, semantic condition); not transcribed datatypes (4 parameter rows); 9
remarks (3 rows); 10 shared blank nodes and default-graph replacement (2 rows); A
incompleteness of the legal procedure; B D/RDF/RDFS bounds (omitted); D.1 reification versus
triple; D.2 container properties, Bag and Seq, adding a member (3 rows); D.3 peculiar lists,
under-specified collection, rdf:nil (3 rows); D explicit RDFS model family.

New observations: O16 (Appendix A first incompleteness example depends on the reading of
rdfD1), O17 (Appendix A "tautologies" sentence false; possible minor defect), O18 (lean-lemma
proof gap closed for finite graphs; already known), O19 (rdf:PlainLiteral "arbitrary string";
cited specification, editorial).

Still simplified (14), with reasons:
- 3 semantic extensions: extensions that change truth conditions cannot be expressed.
- 4 IRIs, literals: IRI syntax not modelled; `Literal.WF` does not check BCP 47 (changing it
  would change an existing definition).
- 4.1 merge: one representative (fixed renaming).
- 5.3 lean lemma: infinite E not proved (the injective self-map argument needs finiteness).
- 6 skolemization: absence of skolem IRIs from every other graph cannot be modelled.
- 6 property 3: needs H and G to share no blank nodes (O9).
- 7 IRIs of RDF Concepts Section 5: double, float, date/time, duration, HTML, XMLLiteral not
  transcribed (IEEE 754 and calendar arithmetic, DOM fragments: too large for this pass).
- 7 unknown-datatype literals "SHOULD be treated like IRIs": a SHOULD, kept optional.
- 10 modal example: one reading of an informal example.
- A first procedure: blank-node allocation is a choice (O10, O16).
- A executable closure: not proved to reach the fixpoint.
- A closures: decidability and polynomial complexity not proved.
- B pre-interpretation: structure only (the proofs use finite simple interpretations).
- D.2 adding a membership triple: checked on the example only.

Still omitted (4), with reasons: Section 2 conformance (no formal content); 4.1 sharing blank
nodes between documents (concrete syntaxes); 5.3 NP-hardness (needs a complexity-theory
framework not in core Lean); B bounds for D-, RDF- and RDFS-entailment (the document gives
them "without proof" and leaves the weakened conditions imprecise).

Still parameter (8): datatype identification, L2V and language-tagged pair values of a
general theory, other recognized IRIs fixed, and the four groups of non-transcribed datatypes.

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-rdf.md` (XRDF-n); XRDF-2 to XRDF-5 concern this module.

- Corrections:
  - XRDF-5 (O19, refuted): "Review (2nd round): refuted" added to O19; the coverage-table note on
    rdf:PlainLiteral no longer calls the XML-character reading a choice. The doc comment of `plainL2V`
    already gives it as the meaning of "abc" (string data values are those of xsd:string) and calls nothing a
    defect, so no Lean change.
  - XRDF-2 (O16, CONFIRMED-NARROW), XRDF-3 (O17, KNOWN), XRDF-4 (O18, ALREADY AUDITED): review status added.
    The review found the Lean statements faithful (`legal_example1_accepted`, `legal_procedure_incomplete`,
    `tautologyClaim_fails`, `lean_proper_instance_finite`); no Lean change.
- Reviewer claims not followed: none. (The review's side remark that NRDF-10 quotes "allocated to the
  literal" as 1.1 text concerns the earlier report, not this file: O10 and O16 quote only the 1.1 sentence
  "the introduced blank node can be used as a substitute for the literal".)
- Rows moved to full: none. The 14 simplified and 4 omitted rows keep the reasons listed in the completion
  pass (extensions changing truth conditions, IRI syntax, one merge representative, the lean lemma for
  infinite graphs, Skolem IRIs absent from every graph, double/float/date-time/HTML/XMLLiteral datatypes,
  a SHOULD, an informal example, rdfD1 blank-node allocation, fixpoint and complexity of the closures,
  NP-hardness, the Appendix B bounds given "without proof").
- Counts unchanged: 172 items; 146 full, 14 simplified, 8 parameter, 4 omitted (recounted from the table). No Lean file of this module
  was changed in this pass, so none was recompiled.
