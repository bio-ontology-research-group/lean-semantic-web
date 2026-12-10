# RDF 1.2 Concepts and RDF 1.2 Semantics (new parts only): Lean translation coverage

## Documents

| Document | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.2 Concepts and Abstract Data Model | W3C Candidate Recommendation Draft, 16 November 2026 | https://www.w3.org/TR/rdf12-concepts/ (dated copy: https://www.w3.org/TR/2026/CRD-rdf12-concepts-20261116/) | `$DATA/semweb-audit-scratch/full/rdf12/src/concepts.html` (text: `concepts.txt`) |
| RDF 1.2 Semantics | W3C Candidate Recommendation Draft, 24 September 2026 | https://www.w3.org/TR/rdf12-semantics/ | `$DATA/semweb-audit-scratch/full/rdf12/src/semantics.html` (text: `semantics.txt`) |

Fetched on 10 December 2026 (the dates above are the dates printed in the documents). No errata page
exists for these drafts; the working group's issue tracker was not consulted. Scope: only what is new
relative to RDF 1.1 (triple terms, `rdf:reifies`, base direction and `rdf:dirLangString`, the changed
definitions of term, triple and graph, conformance levels, the triple-term interpretation `IT`, new or
changed semantic conditions and entailment patterns). Unchanged RDF 1.1 material is included only where
the new definitions depend on it (graphs, simple interpretations, D/RDF/RDFS interpretations, the rules).

Lean files (namespace `Owl2Verify.SemWeb.Full.Rdf12`): `Owl2Verify/SemWeb/Full/Rdf12.lean` (imports the
two parts), `Owl2Verify/SemWeb/Full/Rdf12/Concepts.lean`, `Owl2Verify/SemWeb/Full/Rdf12/Semantics.lean`.
The earlier fragment `Owl2Verify/SemWeb/RdfSemantics.lean` is not imported (it has no compiled object file
in the working copy); its headline finding RS-5 is re-proved against this model (`rs5a`).

## Summary

* 95 inventory items: 59 full, 16 simplified, 8 parameter, 12 omitted (omitted items are all non-normative
  prose or an untranslated proof).
* 2,432 lines of Lean (Concepts 805, Semantics 1,625, top file 2); 107 theorems and 26 `example`s,
  all proved; no `sorry`, no `axiom`, no `native_decide`. The only axioms used are `propext`,
  `Classical.choice`, `Quot.sound` (checked with `#print axioms` on 17 main results, scratch file
  `$DATA/semweb-audit-scratch/full/rdf12/scratch/ax.lean`; the sections that use only
  decidable checks need only `propext`).
* Three most important limits: (1) datatypes (XSD, HTML, XML, JSON), BCP47 and the IRI grammar are
  parameters, so no datatype-specific entailment is checked beyond one toy example; (2) the
  interpolation lemma, the completeness conjecture of Appendix A, Skolemization and the lean-graph
  consequences are stated or omitted, not proved; (3) interpretations use one carrier with predicates
  IR and IP and a total `IT` function whose values outside IR x IP x IR are ignored.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Concepts 1.5 | triple term, reifying triple, reifier, triple annotation | `Term.tt`, `Triple.IsReifying`, `Triple.reifier`, `Graph.AnnotatesTriple`, `Graph.annotation` | full | Informative prose turned into definitions; Figure 3 as `figure3`. |
| Concepts 1.5 | triple terms are transparent | `tt_den_components`, `tt_den_injective` | full | Stated as denotation facts in the semantics. |
| Concepts 1.5 | reified triple is not thereby asserted | `reifying_not_asserting` | full | Proved with a countermodel. |
| Concepts 1.8 | entailment, equivalence, inconsistency | `SimpleEntails`, `SimpleEquiv`, `Inconsistent` | full | Defined once, in the semantics (5.2). |
| Concepts 1.10 | version announcement (media-type parameter, in-line, must agree) | `VersionAnnouncement`, `VersionAnnouncement.Consistent`, `Graph.UsesRdf12Features` | simplified | "expected to be the same" modelled as a predicate; HTTP itself not modelled. |
| Concepts 2 | Full and Basic conformance | `ConformanceLevel`, `Graph.MeetsLevel`, `Triple.OnlyBasic` | full | The draft says "Full / Basic", not "classic / full" (Observation 1). |
| Concepts 2.1 | version labels "1.2", "1.2-basic", "1.1"; 1.1 valid as 1.2-basic valid as 1.2 | `VersionLabel`, `Graph.ConformsTo`, `Graph.conforms_v11_v12basic`, `Graph.conforms_v12basic_v12` | simplified | "RDF 1.1 syntax" modelled as: no triple term, no base direction, no rdf:dirLangString. The same-semantics-under-1.1-and-1.2 sentence is not formalised. |
| Concepts 2.2 | RDF string, string identity | `RdfString`, `RdfString.identical` | full | Lean `String` is a sequence of Unicode scalar values. |
| Concepts 3 | RDF graph = set of triples, asserted triple | `Graph`, `Graph.Asserted`, `Graph.IsRdf` | full | |
| Concepts 3.1 | RDF triple, inductive definition with nested triple (new clause) | `Triple`, `Triple.IsRdf` (`basic`, `nested`) | full | Triple term as subject excluded: `Triple.not_isRdf_tripleTerm_subject`. |
| Concepts 3.1 | nodes of a graph | `Graph.Node` | full | |
| Concepts 3.1 | triple equality | `Triple.eqv`, `TripleTerm.eqv_iff_triple_eqv` | full | |
| Concepts 3.1 | "cycles of triples cannot be created" | (structural: `Term` is an inductive type) | full | Not a separate theorem. |
| Concepts 3.2 | RDF terms, basic terms | `Term`, `Term.IsBasic`, `Term.IsRdf` | full | |
| Concepts 3.2 | RDF term equality (four conditions, kinds distinct) | `Term.eqv`, `Term.eqv_iri`, `Term.eqv_bnode`, `Term.eqv_lit`, `Term.eqv_tt`, `Term.eqv_kind_distinct` | full | `eqv` is "equal after ASCII-lowercasing language tags". |
| Concepts 3.2 | terms and triples appearing in a triple / graph | `Triple.Appears`, `Graph.TermAppears`, `Graph.TripleAppears` | full | Recursion only through the object, as the text says (Observation 8). |
| Concepts 3.2 | ground terms, triples, graphs | `Term.Ground`, `Triple.Ground`, `Graph.Ground` | full | |
| Concepts 3.3 | IRI syntax (RFC 3987), resolved, not relative | `IriSyntax`, `Iri.Valid` | parameter | Grammar and resolution are delegated; fields are the two productions. |
| Concepts 3.3 | IRI equality (code-point sequence, no normalisation) | `Iri.eq`, `Iri.eq_iff` | full | |
| Concepts 3.3.1 | RDF reference IRIs | -- | omitted | Section is non-normative advice. |
| Concepts 3.4 | literal components (lexical form, datatype, tag, base direction) | `Literal`, `BaseDir` | full | |
| Concepts 3.4 | tag present iff langString/dirLangString; direction present iff dirLangString; tag non-empty and BCP47 well-formed | `Literal.WellFormed`, `LangSyntax` | parameter | BCP47 well-formedness is a parameter field. |
| Concepts 3.4 | language-tagged string, directional language-tagged string | `Literal.IsLangTagged`, `Literal.IsDirLangTagged` | full | |
| Concepts 3.4 | literal term equality (case-insensitive tag, direction) | `Literal.eqv`, `Literal.eqv_refl/symm/trans` | full | |
| Concepts 3.4.1 | simple literals are xsd:string; tag-only literals have langString / dirLangString | `Literal.simple`, `Literal.langStr`, `Literal.dirLangStr` | full | |
| Concepts 3.4.1 | `"chat"@fr` and `"chat"@FR` are the same term in 1.2 | example after `Literal.eqv_trans` | full | Checked by `decide`. |
| Concepts 3.4.2 | literal value (pair, 3-tuple, L2V, ill-typed, unhandled) | `LitValue`, `ValueStatus`, `Literal.value`, `Literal.IllTyped` | simplified | Tag kept as written (Observation 7). Handled datatypes are a parameter `handled`. |
| Concepts 3.4.2 | `"1"^^xsd:integer` and `"01"^^xsd:integer`: same value, different terms | `natVal?` examples | full | Toy integer datatype. |
| Concepts 3.4.3 | initial text direction | -- | omitted | Non-normative. |
| Concepts 3.5 | blank nodes disjoint from IRIs and literals; equality | `BNode`, `BNode.eq` | full | |
| Concepts 3.6 | triple terms, triple-term equality = triple equality | `Term.tt`, `Triple.toTerm`, `TripleTerm.eqv_iff_triple_eqv` | full | |
| Concepts 3.7 | isomorphic RDF-term mapping | `IsoTermMap` | full | Acts on `Term`, required bijective on RDF terms. |
| Concepts 3.7 | graph isomorphism | `Graph.Isomorphic`, `Graph.isomorphic_refl`, `gBn_iso` | full | Example: `{_:0 p o}` is isomorphic to `{_:1 p o}`. |
| Concepts 4 | RDF dataset (default graph, named graphs, unique names) | `Dataset`, `Dataset.IsRdf` | full | Uniqueness of names by representing named graphs as a partial function. |
| Concepts 4.1 | dataset isomorphism | `Dataset.Isomorphic` | full | |
| Concepts 4.2 | content negotiation of datasets | -- | omitted | Non-normative. |
| Concepts 4.3 | quads | `Quad`, `quadsToDataset` | full | Non-normative but short. |
| Concepts 5 | datatype: lexical space, value space, L2V | `Datatype`, `Datatype.LexicalSpace`, `Datatype.ValueSpace` | full | |
| Concepts 5 | rdf:langString / rdf:dirLangString value spaces | `LitValue.InLangStringSpace`, `LitValue.InDirLangStringSpace`, `DInterp.ValueSpace` | full | |
| Concepts 5 | xsd:boolean worked example | `xsdBooleanDatatype` + examples | full | |
| Concepts 5.1 | XSD types allowed in RDF (table) | `rdfCompatibleXsdNames` | simplified | Names only; the datatypes' lexical-to-value mappings are XSD, not translated. |
| Concepts 5.2 | datatype IRIs, the three additional datatypes | `additionalDatatypeIris`, `DtEnv.identifies` | parameter | "MUST refer to the XSD type" is a property of the environment, not checked. |
| Concepts 6 | fragment identifiers | -- | omitted | Non-normative. |
| Concepts 7.1 | symmetric RDF triples, graphs, datasets | `Triple.IsSymmetric` | simplified | Triples and graphs only; symmetric datasets are not defined separately. |
| Concepts 7.2 | generalized RDF triples, graphs, datasets | `Term`/`Triple` (unrestricted), `Triple.IsGeneralized`, `Dataset.IsGeneralized` | simplified | The base types are the generalized syntax; the dataset notion is the plain `Dataset`. |
| Concepts A.1 | rdf:HTML datatype | `DomDatatype.html` | parameter | DOM, HTML parsing, `normalize` are parameter fields. |
| Concepts A.2 | rdf:XMLLiteral datatype | `DomDatatype.xmlLiteral` | parameter | Same; well-balancedness is a field. |
| Concepts A.3 | rdf:JSON value space and lexical-to-value mapping | `JsonVal`, `JsonDatatype`, `JsonDatatype.toDatatype` | parameter | The JSON parser and xsd:double are parameters; equality of maps modulo member order is not formalised. |
| Concepts B | replacing blank nodes by IRIs (Skolem IRIs) | `Term.skolem`, `Triple.skolem`, `Graph.skolem`, `isWellKnownGenid` | simplified | "Entails the original" not proved here. |
| Concepts C | versions and HTTP content negotiation | -- | omitted | Non-normative. |
| Concepts D, E, F | privacy, security, internationalization | -- | omitted | Non-normative prose. |
| Concepts G | IRI grammar (ABNF of RFC 3987) | `IriSyntax` | parameter | Not transcribed; delegated to RFC 3987. |
| Concepts I | changes between 1.1 and 1.2 | -- | omitted | Non-normative; its items are covered by the rows above. |
| Semantics 3 | entailment regimes must be monotonic extensions of simple entailment | `IsMonotonicRegime`, `dEntails_monotonicRegime`, `rdfEntails_monotonicRegime`, `rdfsEntails_monotonicRegime` | full | |
| Semantics 4 | ground terms/triples/graphs, name, vocabulary, empty graph, subgraph, proper subgraph | `Term.Ground`, `Term.IsName`, `IsVocabulary`, `Graph.empty`, `Graph.Subgraph`, `Graph.ProperSubgraph` | full | |
| Semantics 4 | substitution mapping `t[x/y]` (new in 1.2) | `Term.subst`, `Term.SubstOk`, `Triple.subst`, `Graph.subst` | full | Checked on the rdfD1 and rdfs14 examples. |
| Semantics 4 | instance, proper instance, lean; Examples 1 and 2 | `Term.inst`, `Graph.IsInstance`, `Graph.IsProperInstance`, `Graph.Lean`, `ex1_not_lean`, `ex2_lean` | full | Both examples proved. |
| Semantics 4 | isomorphic graphs | `Graph.Isomorphic` | full | Taken from Concepts 3.7. |
| Semantics 4.1 | union, merge, standardizing apart | `Graph.union`, `Graph.rename`, `Graph.IsMerge` | simplified | Standardizes apart all blank nodes of the second graph, not only the shared ones. |
| Semantics 5 | simple interpretation with injective `IT` (new in 1.2) | `SimpleInterp` | full | Common carrier with predicates IR, IP; `IL_eqv` added (Observation 5). |
| Semantics 5 | semantic conditions for ground graphs (incl. ground triple terms) | `SimpleInterp.GDen`, `GTrue`, `GGraphTrue`, `den_of_gden`, `gden_of_den`, `satisfies_ground` | full | |
| Semantics 5.1 | blank nodes, `[I+A]` including triple terms | `SimpleInterp.Den`, `TrueUnder`, `GraphTrueUnder`, `Satisfies`, `den_unique` | full | |
| Semantics 5.2 | satisfiable, entails, equivalent, inconsistent, valid | `Satisfiable`, `SimpleEntails`, `SimpleEquiv`, `Inconsistent`, `ValidProcess` | full | |
| Semantics 5.3 | propositions `IPR`, facts `F`, asserted facts `FEXT`, satisfaction via facts | `SimpleInterp.IPR`, `F`, `FEXT`, `SatisfiesFacts`, `satisfies_iff_facts`, `F_subset_IPR` | full | Equivalence with 5.1 proved (needs injectivity of `IT`). |
| Semantics 5.3 | every graph simply satisfiable | `every_graph_satisfiable` | full | Proved with a corrected model; the appendix proof fails (Observation 2). |
| Semantics 5.3 | empty graph entailed by all, subgraph entailment, monotonicity | `entails_empty`, `entails_subgraph`, `entails_mono`, `empty_not_entails_triple` | full | |
| Semantics 5.3 | interpolation lemma | `InterpolationLemma` | simplified | Statement only, not proved. |
| Semantics 5.3 | compactness, lean-graph consequences, unknown-IRI property | -- | omitted | Not formalised. |
| Semantics 6 | Skolemization properties (four) | `Graph.skolem` | omitted | The four entailment properties are not stated or proved. |
| Semantics 7 | parameter D, L2V, recognized datatypes, ill-typed | `DtEnv`, `DtEnv.str_lex` | parameter | XML 1.1 `Char`, BCP47 and the datatypes are fields. |
| Semantics 7.1 | D-interpretation (langString, dirLangString, other IRIs) | `DInterp` (`d_lang`, `d_dir`, `d_other`) | full | Values, datatypes, pairs and 3-tuples embedded in the domain by extra fields. |
| Semantics 7.1 | ill-typed literal makes graph D-unsatisfiable | `DEntails`, `DSatisfiable` (definitions) | simplified | Consequence not proved as a theorem. |
| Semantics 7.2 | D-satisfiable, D-entails, ex falso | `DSatisfiable`, `DEntails`, `dEntails_of_unsat` | full | |
| Semantics 7.2 | monotonicity in D; simple entailment is {}-entailment | `DInterp.mono`, `dEntails_mono`, `simple_entails_dEntails` | full | The text states the reverse direction; RS-5 re-proved as `rs5a`. |
| Semantics 7.2.1 | patterns of datatype entailment | `rs5a` (one instance) | simplified | The 25.0 / 25 examples are not checked. |
| Semantics 8 | RDF interpretation (IP condition, value-space condition, axioms incl. `rdf:reifies`) | `RdfInterp`, `rdfAxList`, `rdfAxioms`, `rdfNI`, `rdfD` | full | The infinite family `rdf:_n` is a graph-valued predicate. |
| Semantics 8.1 | RDF entailment, RDF unsatisfiable | `RdfEntails`, `RdfUnsat` | full | |
| Semantics 8.1.1 | pattern rdfD1 (with substitution) | `rdfD1`, `lit_in_valueSpace` | full | Soundness proved. Inclusive reading of `"sss"^^ddd` (Observation 10). |
| Semantics 8.1.1 | pattern rdfD1a (new in 1.2) | `rdfD1a` | full | Soundness proved; "non-empty value space" is the hypothesis. |
| Semantics 8.1.1 | pattern rdfD2 | `rdfD2_sound`, `rdfD2_entails` | full | |
| Semantics 8.1.1 | boolean and integer examples | -- | omitted | Idiosyncratic datatype examples not formalised. |
| Semantics 9 | RDFS interpretation: class extension, all conditions in the table | `RdfsInterp`, `RdfsInterp.ICEXT` | full | Includes the new `rdfs:Proposition` condition `s_prop`. |
| Semantics 9 | RDFS axiomatic triples (incl. `rdf:reifies` domain/range, `rdfs:Proposition`) | `rdfsAxList`, `rdfsAxioms` | full | |
| Semantics 9 | rdfs:Proposition extension is "exactly the set of propositions" | `RdfsInterp.IPR_subset_Proposition` | simplified | Only the inclusion is a condition (Observation 3). |
| Semantics 9 | object of a reifying triple denotes a proposition | `reifies_object_proposition` | full | Proved. |
| Semantics 9 | valid triples listed ("not a complete set") | -- | omitted | Informative list. |
| Semantics 9.2 | RDFS entailment; RDFS entails RDF-entails direction | `RdfsEntails`, `rdfs_entails_of_rdf`, `rdf_entails_of_dEntails` | full | The text's direction is reversed (RS-5b). |
| Semantics 9.2.1 | patterns rdfs1 to rdfs13 | `rdfs1`, `rdfs2`, `rdfs3`, `rdfs4`, `rdfs5`, `rdfs6`, `rdfs7`, `rdfs8`, `rdfs9`, `rdfs10`, `rdfs11`, `rdfs12`, `rdfs13` | full | Soundness of each pattern proved. |
| Semantics 9.2.1 | pattern rdfs14 (triple terms, new) and rdfs14a (new) | `rdfs14`, `rdfs14a`, `rdfs14_example` | full | Soundness proved, including the example of the text (first step). |
| Semantics 10 | RDF datasets: dataset merge | `datasetMerge`, `StandardizedApart`, `Dataset.content` | simplified | Step 1 (standardizing apart) is a hypothesis. |
| Semantics A | generalized closure, GrdfD1, Grdfs14 | `GClosure`, `GClosure.Entails`, `GrdfD1`, `Grdfs14` | full | Rule soundness proved individually; soundness of the whole closure not proved. |
| Semantics A | completeness conjecture, complexity statements | `RdfCompletenessConjecture` | simplified | Statement only; no RDFS variant, no complexity. |
| Semantics B | proofs of the 5.3 properties | `entails_empty`, `entails_subgraph`, `every_graph_satisfiable`, `appB_model_fails` | simplified | Cheap ones proved; the Herbrand-model proofs are not. |
| Semantics C | well-foundedness of `IT` | `SimpleInterp.WellFoundedIT`, `not_wellFoundedIT_of_selfref` | simplified | Non-well-foundedness of the example proved; "entailments do not change" not proved. |
| Semantics D, E, F, G, H, I | privacy, security, acknowledgments, changes, index, references | -- | omitted | Non-normative. |

## Validation

Concepts: Figure 3 reifying triple is an RDF triple and a reifying triple (`figure3`); it meets Full but
not Basic conformance (two examples after `Graph.conforms_v12basic_v12`); nested triple terms are RDF
triples, a literal subject and a triple-term subject are not (`Triple.not_isRdf_tripleTerm_subject` and two
examples); `"chat"@fr` equals `"chat"@FR`, differs from `"Chat"@fr` and from the directional literal with the
same tag (three `Literal.eqv` examples); directional literal well-formedness with and without direction;
`"1"` and `"01"` as `xsd:integer` have the same value and are different terms (`natVal?` examples);
xsd:boolean lexical mapping; literal value of unknown datatype, ill-typed and directional literals;
`{_:0 p o}` isomorphic to `{_:1 p o}` (`gBn_iso`); well-known Skolem IRI example.

Semantics: Examples 1 and 2 of Section 4 (`ex1_not_lean`, `ex2_lean`); substitution `t[x/y]` on the rdfD1
example and on the rdfs14 example (`decide` examples); `satisfies_iff_facts` (Section 5.3 agrees with 5.1);
`every_graph_satisfiable`; the soundness of every pattern of 8.1.1 and 9.2.1 (`rdfD1`, `rdfD1a`, `rdfD2_entails`,
`rdfs1` to `rdfs14a`, `GrdfD1`, `Grdfs14`) and the rdfs14 example (`rdfs14_example`); the claim that the
object of a reifying triple denotes a proposition (`reifies_object_proposition`); a reifying triple does not
entail the reified triple (`reifying_not_asserting`); triple terms are determined by their components
(`tt_den_injective`); monotonic regimes; non-well-foundedness for the Appendix C interpretation
(`not_wellFoundedIT_of_selfref`).
Earlier-audit finding re-stated against this model: RS-5a (`rs5a`: with D = {xsd:decimal}, S D-entails G but does
not simply entail it, contradicting "if S D-entails G then S simply entails G" in 7.2) together with the correct
direction (`dEntails_mono`, `simple_entails_dEntails`). No official test suite was used (the RDF 1.2 semantics
tests are syntax and entailment tests over concrete syntaxes, which this model does not parse).

## Stated claims not proved

* Interpolation lemma (5.3), stated as `InterpolationLemma`; and its consequences (lean graphs, compactness,
  unknown-IRI property, union is an instance of the merge).
* The four Skolemization properties (Section 6) and Appendix B proofs of them.
* Completeness of the generalized closures (Appendix A: "postulated to be complete"), the finiteness and
  polynomial-time claims, NP-completeness of simple entailment (`RdfCompletenessConjecture` is a statement only,
  RDF variant only; soundness of the closure as a whole is not proved, soundness of each rule is).
* Appendix C: "even if we strengthen the semantic condition on IT ... entailments do not change".
* Concepts 2.1: data of version "1.1" has the same semantics under 1.1 and 1.2.
* Semantics 7.1: a graph with an ill-typed literal is D-unsatisfiable (needs a datatype environment).
* Concepts B: Skolemization yields a graph that entails the original.

## Observations

1. Task text versus draft. The brief speaks of "classic vs full" conformance. Concepts 2 says: "Full
   conformance supports graphs and datasets with triples that contain triple terms. Basic conformance only
   supports graphs and/or datasets with triples that only contain basic RDF terms". Semantics has no
   conformance levels. Choice: Full / Basic (`ConformanceLevel`). New (the earlier audit did not model 1.2 syntax).
2. Appendix B proof of "Every graph is simply satisfiable" is wrong for triple-term objects. Quote:
   "universe {x} union all (abstract) triple terms which can be formed from x, IEXT(x)= <x,x>, IS(aaa)=x,
   IL(aaa) = x, IT(yyy,x,zzz) = <yyy,x,zzz> ... This interpretation satisfies every RDF graph." Proved in
   `appB_model_fails`: for `a p <<(a p a)>>` the object denotes `<x,x,x>`, not `x`, so the pair is not in
   `IEXT(x)`. The statement itself is true (`every_graph_satisfiable`, with IEXT(x) = all pairs). Same proof,
   interpolation lemma: the Herbrand model puts "n in IP ... only when the triple <a n b> is in the graph", but a
   predicate that occurs only inside a triple term must also be in IP, or the triple term has no denotation
   (`IT` is defined on IR x IP x IR). New. Possible specification defect (informative appendix, easy repair).
3. rdfs:Proposition. Quote: "RDFS also introduces the class rdfs:Proposition, whose extension is exactly
   the set of propositions". The only condition is "If exist x,y,z such that IT(x,z,y)=r then <r,
   I(rdfs:Proposition)> is in IEXT(I(rdf:type))", an inclusion (`IPR_subset_Proposition`); nothing forces the
   converse. Choice: transcribe the condition (with the domain of IT made explicit). New. The condition also
   writes `IT(x,z,y)` with the roles of the second and third variable swapped relative to `IT(x,y,z)` elsewhere.
4. 5.3 asserted facts. Quote: "FEXT(G, I, A) = { IT( [I+A](s), I(p), [I+A](o) ) | s p o. is in G }" and "satisfies
   G iff FEXT(G,I,A) are a subset of F(I)". If `I(p)` is not in IP, a denotation is undefined or `IT` is undefined,
   and read literally the triple contributes nothing, so the subset test would accept it. Choice: every triple must
   assert a defined fact in F(I) (`SatisfiesFacts`), which then agrees with Section 5.1. New.
5. Literal denotation and equal terms. Simple interpretations map literals to resources, but in 1.2
   `"chat"@fr` and `"chat"@FR` are the same term. Choice: field `IL_eqv` (term-equal literals have equal
   denotation). New; the 1.1 text had no such issue.
6. Value space of rdf:langString. Concepts 5 Note: "the set of all pairs that consist of a string and a language
   tag", but Semantics 7.1 gives `IL(E) = <sss, ttt'>` with the tag lower-cased, and 9 says
   "ICEXT(I(rdf:langString)) is the set {I(E) : E a language-tagged string}". A pair with an upper-case tag is in
   the first set, not in the second. Choice: the value space consists of pairs with lower-cased well-formed tags
   (`DInterp.ValueSpace`). New.
7. Literal value and tag case. Concepts 3.4.2 gives the value as "a pair consisting of its lexical form and its
   language tag"; two term-equal literals then have values that differ in tag case. Choice: `Literal.value` keeps
   the tag as written. New.
8. "Appears" for generalized triples. Concepts 3.2 extends appearance only through the object ("If the object of t
   is an RDF triple t2"). In generalized syntax a triple term can be the subject (Concepts 7.1/7.2; rdfs4 and
   Grdfs14 in the Semantics appendix use this) and its parts then do not "appear". Choice: `Triple.Appears`
   as written; `Term.Occurs` for the substitution lemma. New.
9. IP versus IR. 5: "A mapping IS from IRIs into (IR union IP)", while blank-node mappings go into IR. For
   generalized graphs with a blank node in predicate position the interpolation lemma can fail when the denotation
   of a predicate is in IP but not in IR. Argued, not formalised. For standard RDF graphs no issue arises, and
   `ip_ir` shows IP is inside IR in every RDF interpretation. New.
10. rdfD1 and language-tagged literals. The pattern is written for `"sss"^^ddd`; read literally it does not apply to
    language-tagged strings. Choice: any well-formed literal whose datatype IRI is in D. Already in the earlier
    audit (RS-4).
11. Reversed monotonicity statements. 7.2: "if D ⊂ E and S E-entails G then S must D-entail G" and "if S D-entails
    G then S simply entails G"; 9.2: "if S RDFS entails E then S also RDF entails E". All three are reversed
    (the true directions are `dEntails_mono`, `simple_entails_dEntails`, `rdfs_entails_of_rdf`; the false claim
    is refuted by `rs5a`). Already in the earlier audit (RS-5; RS-5b for RDFS, here only the correct direction).
12. rdf:reifies has no special condition. The only semantic content of `rdf:reifies` is the axioms (a property,
    domain rdfs:Resource, range rdfs:Proposition). Not a defect; recorded because the Concepts prose ("reifier
    may denote a variety of things") suggests more. Proved consequence: `reifies_object_proposition`.
13. Editorial. Semantics 4: "A ground triple term is a triple term term in which no blank nodes appear" (doubled
    word). Concepts 1.5 uses "Triple Terms ... A triple term is an RDF triple used as an RDF term" while 3.1
    defines `triple` and 3.6 `triple term` by the same objects; transcribed as one constructor (`Term.tt`).
