# RDF 1.2 Concepts and RDF 1.2 Semantics (new parts only): Lean translation coverage

## Documents

| Document | Version | URL | Saved file |
|---|---|---|---|
| RDF 1.2 Concepts and Abstract Data Model | W3C Candidate Recommendation Draft, 16 November 2026 | https://www.w3.org/TR/rdf12-concepts/ (dated copy: https://www.w3.org/TR/2026/CRD-rdf12-concepts-20261116/) | `$DATA/semweb-audit-scratch/full/rdf12/src/concepts.html` (fetched 10 December 2026; text `concepts.txt`) and `concepts-2026-12-11.html` (fetched 11 December 2026, byte-identical) |
| RDF 1.2 Semantics | W3C Candidate Recommendation Draft, 10 December 2026 | https://www.w3.org/TR/rdf12-semantics/ (dated copy: https://www.w3.org/TR/2026/CRD-rdf12-semantics-20261210/) | `$DATA/semweb-audit-scratch/full/rdf12/src/semantics-2026-12-11.html` (text `semantics-2026-12-11.txt`); the first translation used the CRD of 24 September 2026, saved as `semantics.html` |
| RDF 1.2 Interoperability | W3C Group Note Draft, 23 July 2026 (non-normative) | https://www.w3.org/TR/rdf12-interop/ | `$DATA/semweb-audit-scratch/full/rdf12/src/interop-2026-12-11.html` (text `interop-2026-12-11.txt`) |

No errata page exists for these drafts. Scope: only what is new relative to RDF 1.1 (triple terms, `rdf:reifies`,
base direction and `rdf:dirLangString`, the changed definitions of term, triple and graph, conformance levels and
version labels, the version announcement, the triple-term interpretation `IT`, new or changed semantic conditions
and entailment patterns), plus the RDF 1.1 material these depend on. The RDF 1.2 Interoperability note is
included because Concepts 2.1 and Appendix C delegate to it "details of encoding "1.2" as "1.2-basic"": its basic
encoding is the successor of the RDF-star "unstar" mapping, which appears in neither specification.

Changes in RDF 1.2 Semantics between the 24 September and the 10 December 2026 drafts (diff of the two saved
texts; diff file `$DATA/semweb-audit-scratch/full/rdf12/complete/sem-diff.txt`): (1) Section 4: "A ground triple
term is a triple term term" became "... a triple term in which no blank nodes appear" (Observation 13); (2)
Section 5.1: "for some mapping A from the set of blank nodes in E to IR" became "... blank nodes appearing in E
..." (same condition, see `SimpleInterp.Satisfies`); (3) Appendix B, satisfiability proof: "IEXT(x)= <x,x>" became
"IEXT(x)= IR x IR" (Observation 2; translated as `appBInterp2`, `appB_model_new_satisfies`); (4) Appendix B,
interpolation proof: the Herbrand model was rewritten ("IP is the set of all n such that some triple <a n b>
appears in G. IR is the smallest set that contains the names and blank nodes which appear in G and that contains
<s,p,o> whenever s and o are in IR and p is in IP ... IT is injective, and the triple terms appearing in G denote
themselves. With A(b)=b for every blank node b appearing in G, I satisfies G; hence I satisfies E"; translated as
`herbInterp`, `herb_satisfies`, `interpolation_only_if`); (5) editorial: "Recommendation" lower-cased in the
status section, a contributor removed, "Zimmerman" corrected, reference dates updated, an index entry for 5.1
added. No normative definition, condition, axiom or pattern changed. RDF 1.2 Concepts is unchanged.

Lean files (namespace `Owl2Verify.SemWeb.Full.Rdf12`): `Owl2Verify/SemWeb/Full/Rdf12.lean` (imports the parts),
`Rdf12/Concepts.lean`, `Rdf12/Semantics.lean`, and, from the completion pass, `Rdf12/Versions.lean` (Concepts
1.10, 2, 2.1, 7, Appendix C), `Rdf12/BasicEncoding.lean` (Interoperability note), `Rdf12/Interpolation.lean`
(Semantics 5.3, 6, Appendix B), `Rdf12/Patterns.lean` (Semantics 7-10 consequences and examples, Appendix A), `Rdf12/Datatypes.lean` (Concepts 5.1, 5.2 as conditions), `Rdf12/Skolem.lean` (Semantics 6, property 3). The
earlier fragment `Owl2Verify/SemWeb/RdfSemantics.lean` is not imported; its headline finding RS-5 is re-proved
against this model (`rs5a`).

## Summary

* 121 inventory items: 97 full, 5 simplified, 10 parameter, 3 omitted, 6 informative. Two of the omitted items are a stated property not reached (lean graphs) and a complexity claim; the third (Skolemization properties 3 and 4) has property 3 refuted as written (Observation 18).
* 4,862 lines of Lean (Concepts 824, Semantics 1,699, Versions 514, BasicEncoding 260, Interpolation 611,
  Patterns 830, Datatypes 64, Skolem 52, top file 8); 248 theorems and 42 `example`s (before the second correction pass: 4,482 lines,
  235 theorems), all proved; no `sorry`, no `axiom`, no
  `native_decide`. The only axioms used are `propext`, `Classical.choice`, `Quot.sound` (checked with
  `#print axioms` on 42 main results, scratch file `$DATA/semweb-audit-scratch/full/rdf12/complete/ax.lean`).
* Three most important limits: (1) datatypes (XSD, HTML, XML, JSON), BCP47, the IRI grammar and the HTTP
  media-type grammar are parameters or simplified, so datatype entailments are checked only with toy lexical
  mappings; (2) the syntactic results of 5.3 (interpolation, compactness, unknown IRIs) are proved for graphs
  written with lower-case language tags, the representation of RDF 1.2 literals used here, and the "if" half and
  Skolemization property 1 only without blank nodes in predicate position (they are false otherwise); (3) the
  lean-graph property, Skolemization properties 3 and 4, the well-foundedness claim of Appendix C, the
  completeness of the Appendix A closures and the general round-trip of basic encoding are not proved.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| Concepts 1.5 | triple term, reifying triple, reifier, triple annotation | `Term.tt`, `Triple.IsReifying`, `Triple.reifier`, `Graph.AnnotatesTriple`, `Graph.annotation` | full | Informative prose turned into definitions; Figure 3 as `figure3`. |
| Concepts 1.5 | triple terms are transparent | `tt_den_components`, `tt_den_injective` | full | Stated as denotation facts in the semantics. |
| Concepts 1.5 | reified triple is not thereby asserted | `reifying_not_asserting` | full | Proved with a countermodel. |
| Concepts 1.8 | entailment, equivalence, inconsistency | `SimpleEntails`, `SimpleEquiv`, `Inconsistent` | full | Defined once, in the semantics (5.2). |
| Concepts 1.10 | version announcement (media-type parameter, in-line, must agree; only 1.2 data encouraged to announce) | `VersionAnnouncement`, `VersionAnnouncement.Consistent`, `Graph.UsesRdf12Features`, `Announced`, `Announced.Mismatch`, `Announced.FollowsAdvice`, `inlineVersion`, `DocItem` | full | Completion pass: was simplified. A document is a sequence of in-line announcements and triples; HTTP itself is not modelled (only the header value). |
| Concepts 1.10, C | the `version` parameter of a media type | `mediaTypeVersion`, `parseMediaType`, `parseParams`, `parseParamValue`, `parseQuoted`, `isTchar`, `isQdtext`, `isQuotedPairChar` | full | The RFC 9110 8.3.1 media-type grammar is transcribed (token characters, OWS, empty parameters, quoted-strings with quoted-pair escapes); the first `version` parameter is read, names case-insensitive. Examples of 1.10 and C checked, also an escaped value and two ill-formed types. |
| Concepts 2 | Full and Basic conformance (graphs) | `ConformanceLevel`, `Graph.MeetsLevel`, `Triple.OnlyBasic` | full | The draft says "Full / Basic" (Observation 1). |
| Concepts 2 | Full and Basic conformance (datasets) | `Dataset.MeetsLevel`, `Dataset.basic_to_full`, `Dataset.meetsLevel_default` | full | New row. |
| Concepts 2.1 | version labels "1.2", "1.2-basic", "1.1" and their syntax column; 1.1 valid as 1.2-basic valid as 1.2 | `VersionLabel`, `VersionLabel.ofText`, `Graph.ConformsTo`, `Graph.ValidAs`, `Literal.WellFormed11`, `Graph.validAs_v12basic_v12`, `Graph.validAs_v11_v12basic`, `v11_not_v12basic` | full | Completion pass: was simplified. Literal well-formedness of each version now included; "1.1 valid as 1.2-basic" holds except for `rdf:dirLangString`-typed 1.1 literals (Observation 14). |
| Concepts 2.1 | "Data conforming to version "1.1" has the same semantics under RDF 1.1 Semantics and under RDF 1.2 Semantics" | `rdf_reifies_from_empty`, `reifies_data_entails_proposition` (1.2 half only) | simplified | New row. Needs RDF 1.1 Semantics in full (another module, not imported). Observation 15. |
| Concepts 2.1 | in-line announcement "SHOULD be made early ... before serializing any feature depending on that version" | `AnnouncedBeforeFeatures`, `Triple.DependsOnVersion` | full | New row; checked on Figure 3 both ways. |
| Concepts 2.1 Note | producers announce the minimum version the data complies with; consumers accept any | `minimumVersion`, `minimumVersion_le`, `minimumVersion_valid` | full | New row. |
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
| Concepts 3.3.1 | RDF reference IRIs | -- | informative | Non-normative advice; its content is RFC 3986 resolution and scheme rules (other specifications). |
| Concepts 3.4 | literal components (lexical form, datatype, tag, base direction) | `Literal`, `BaseDir` | full | |
| Concepts 3.4 | tag present iff langString/dirLangString; direction present iff dirLangString; tag non-empty and BCP47 well-formed | `Literal.WellFormed`, `LangSyntax` | parameter | BCP47 well-formedness is a parameter field; the rest is full. |
| Concepts 3.4 | language-tagged string, directional language-tagged string | `Literal.IsLangTagged`, `Literal.IsDirLangTagged` | full | |
| Concepts 3.4 | literal term equality (case-insensitive tag, direction) | `Literal.eqv`, `Literal.eqv_refl/symm/trans` | full | |
| Concepts 3.4.1 | simple literals are xsd:string; tag-only literals have langString / dirLangString | `Literal.simple`, `Literal.langStr`, `Literal.dirLangStr` | full | |
| Concepts 3.4.1 | `"chat"@fr` and `"chat"@FR` are the same term in 1.2 | example after `Literal.eqv_trans` | full | Checked by `decide`. |
| Concepts 3.4.2 | literal value (pair, 3-tuple, L2V, ill-typed, unhandled) | `LitValue`, `ValueStatus`, `Literal.value`, `Literal.value_eqv`, `Literal.IllTyped` | full | Completion pass: was simplified. Tag in the value is now lower-cased (review NRDF-19), so term-equal literals have equal values. Handled datatypes are the implementation's choice (argument `handled`), as the text says. |
| Concepts 3.4.2 | `"1"^^xsd:integer` and `"01"^^xsd:integer`: same value, different terms | `natVal?` examples | full | Toy integer datatype. |
| Concepts 3.4.3 | initial text direction | -- | informative | Non-normative; its content is the Unicode bidirectional algorithm. |
| Concepts 3.5 | blank nodes disjoint from IRIs and literals; equality | `BNode`, `BNode.eq` | full | |
| Concepts 3.6 | triple terms, triple-term equality = triple equality | `Term.tt`, `Triple.toTerm`, `TripleTerm.eqv_iff_triple_eqv` | full | |
| Concepts 3.7 | isomorphic RDF-term mapping | `IsoTermMap` | full | Acts on `Term`, required bijective on RDF terms. |
| Concepts 3.7 | graph isomorphism | `Graph.Isomorphic`, `Graph.isomorphic_refl`, `gBn_iso` | full | |
| Concepts 4 | RDF dataset (default graph, named graphs, unique names) | `Dataset`, `Dataset.IsRdf` | full | |
| Concepts 4.1 | dataset isomorphism | `Dataset.Isomorphic`, `Dataset.isomorphic_refl` | full | |
| Concepts 4.2 | content negotiation: a consumer expecting a graph uses the default graph | `Dataset.content` | full | Completion pass: was omitted (non-normative, one sentence of content). |
| Concepts 4.3 | quads | `Quad`, `quadsToDataset` | full | Non-normative but short. |
| Concepts 5 | datatype: lexical space, value space, L2V | `Datatype`, `Datatype.LexicalSpace`, `Datatype.ValueSpace` | full | |
| Concepts 5 | rdf:langString / rdf:dirLangString value spaces | `LitValue.InLangStringSpace`, `LitValue.InDirLangStringSpace`, `DInterp.ValueSpace` | full | |
| Concepts 5 | xsd:boolean worked example | `xsdBooleanDatatype` + examples | full | |
| Concepts 5.1 | XSD types allowed in RDF (table) | `rdfCompatibleXsdNames`, `unsuitableXsdNames`, `Graph.UsesCompatibleXsd`, `Graph.AvoidsUnsuitableXsd`, `DtEnv.FloatConsistent`, `compatible_disjoint_unsuitable` | parameter | The table of 39 names, the RECOMMENDED use, the SHOULD NOT list of unsuitable types and the float/double mapping condition are stated; the datatypes themselves and `doubleLexicalMap` (XSD 1.1 Part 2) are arguments (`xsdType`, `doubleLexicalMap`, `floatLexicalMap`). |
| Concepts 5.2 | datatype IRIs, the three additional datatypes | `additionalDatatypeIris`, `DtEnv.identifies`, `DtEnv.Faithful`, `DtEnv.TolerantOfUnknown` | parameter | "MUST refer to the RDF-compatible XSD type" is `DtEnv.Faithful` (with the three Appendix A datatypes), "SHOULD NOT reject a literal with an unknown datatype" is `DtEnv.TolerantOfUnknown`; the XSD types are arguments. |
| Concepts 6 | fragment identifiers | -- | informative | Non-normative, no formal content (RFC 3986 semantics). |
| Concepts 7.1 | symmetric RDF triples, graphs, datasets | `Triple.IsSymmetric`, `Graph.IsSymmetric`, `Dataset.IsSymmetric`, `Triple.IsRdf.isSymmetric`, `Dataset.IsRdf.isSymmetric` | full | Completion pass: was simplified (datasets added). |
| Concepts 7.2 | generalized RDF triples, graphs, datasets | `Term`/`Triple`/`Dataset` (unrestricted), `Triple.IsGeneralized`, `Dataset.IsGeneralized`, `Dataset.isGeneralized` | full | Completion pass: was simplified. The base types are the generalized syntax; graph names are arbitrary terms. |
| Concepts A.1 | rdf:HTML datatype | `DomDatatype.html` | parameter | DOM, HTML parsing, `normalize` are parameter fields. |
| Concepts A.2 | rdf:XMLLiteral datatype | `DomDatatype.xmlLiteral` | parameter | Same; well-balancedness is a field. |
| Concepts A.3 | rdf:JSON value space and lexical-to-value mapping | `JsonVal`, `JsonDatatype`, `JsonDatatype.toDatatype` | parameter | The JSON parser and xsd:double are parameters; equality of maps modulo member order is not formalised. |
| Concepts B | replacing blank nodes by IRIs (Skolem IRIs); "produces a new graph which entails the original one" | `Term.skolem`, `Triple.skolem`, `Graph.skolem`, `isWellKnownGenid`, `skolem_entails` | full | Completion pass: was simplified. Entailment of the original proved for graphs without blank nodes in predicate position, which covers every RDF graph, the only kind the sentence speaks of (second pass, review XRDF-8: `skolem_entails_fails_generalized` concerns Semantics 6 for generalized graphs, Observation 9, not this sentence). |
| Concepts C.1 | downgrading: drop triples with triple terms; drop base directions | `Graph.dropTripleTerms`, `Graph.dropTripleTerms_basic`, `Literal.dropDir`, `Graph.mapLit`, `Graph.mapLit_dropDir_noDirection`, `Triple.IsRdf.mapLit` | full | Completion pass: was omitted (non-normative). |
| Concepts C.1 | rewrite directional strings to i18n-namespace datatypes (JSON-LD 1.1) | `Literal.toI18n` | parameter | New row. The i18n datatype IRI construction belongs to JSON-LD 1.1; it is the argument `i18n`. |
| Concepts C.1 | rewrite triple terms by basic encoding | see RDF 1.2 Interoperability rows | full | |
| Concepts C.2 | no stated version: assume the maximum supported | `assumedVersion` | full | Completion pass: was omitted. |
| Concepts D, E, F | privacy, security, internationalization | -- | informative | Non-normative prose. |
| Concepts G | IRI grammar (ABNF of RFC 3987) | `IriSyntax` | parameter | Not transcribed; delegated to RFC 3987. |
| Concepts I | changes between 1.1 and 1.2 | -- | informative | Non-normative; its items are covered by the rows above. |
| Interop 3 | the two transformations: information preserving, idempotent, universal | `basicEncode_basic`, `basicDecode_noPF`, `interop_example_decode`, `nested_roundtrip` | simplified | New row. Idempotence on Basic input and on graphs without `rdf:PropositionForm` proved; information preservation checked on examples only (no general round-trip proof). |
| Interop 3.1 | basic encoding (the former "unstar" mapping): fresh blank node + four `rdf:PropositionForm` triples per triple term; error on hybrid input | `basicEncode`, `pfTriples`, `rdfPropositionForm`, `rdfPFSubject`, `rdfPFPredicate`, `rdfPFObject`, `encode_rejects_hybrid` | full | New row. Concepts 2.1 points here for encoding "1.2" as "1.2-basic". |
| Interop 3.1.1 | Examples 1-3 | `interopEx2`, `interopEx3`, `interop_example` | full | New row. |
| Interop 3.2 | reverting a basic-encoded graph; errors for missing/duplicated properties and hybrid input | `basicDecode`, `decodeOne`, `decodeAll`, `pfNodes`, `propValues`, `decode_rejects_incomplete` | full | New row. The note's algorithm 3.4.3 is unwritten ("Issue 2"); translated from the prose; cycles are an error (Observation 17). |
| Interop 3.4.1 | basic-encode algorithm (steps 1-5) | `basicEncode`, `encodeLoop`, `InputKind`, `Triple.isPFDecl` | full | New row. Fresh blank nodes numbered above the input's. |
| Interop 3.4.2 | basic-encode-triple-term algorithm (steps 1-5, recursion through the object) | `encodeTT`, `TTMap`, `TTMap.find`, `nested_encode`, `shared_tt_encoded_once` | full | New row. |
| Semantics 3 | entailment regimes must be monotonic extensions of simple entailment | `IsMonotonicRegime`, `dEntails_monotonicRegime`, `rdfEntails_monotonicRegime`, `rdfsEntails_monotonicRegime` | full | |
| Semantics 4 | ground terms/triples/graphs, name, vocabulary, empty graph, subgraph, proper subgraph | `Term.Ground`, `Term.IsName`, `IsVocabulary`, `Graph.empty`, `Graph.Subgraph`, `Graph.ProperSubgraph` | full | "triple term term" is fixed in the 10 December draft (Observation 13). |
| Semantics 4 | substitution mapping `t[x/y]` (new in 1.2) | `Term.subst`, `Term.SubstOk`, `Triple.subst`, `Graph.subst` | full | Checked on the rdfD1 and rdfs14 examples. |
| Semantics 4 | instance, proper instance, lean; Examples 1 and 2 | `Term.inst`, `Graph.IsInstance`, `Graph.IsProperInstance`, `Graph.Lean`, `ex1_not_lean`, `ex2_lean` | full | Both examples proved. |
| Semantics 4 | "Any graph is an instance of itself, an instance of an instance of G is an instance of G, ... every triple in H is an instance of at least one triple in G" | `Graph.instance_refl`, `Graph.IsInstance.trans`, `Graph.IsInstance.triple`, `instComp`, `Term.inst_comp` | full | New row. |
| Semantics 4 | isomorphic graphs | `Graph.Isomorphic` | full | Taken from Concepts 3.7. |
| Semantics 4.1 | union, merge, standardizing apart | `Graph.union`, `Graph.rename`, `Graph.IsMerge` | full | Standardizes apart all blank nodes of both graphs by injective renamings (the merge is defined up to isomorphism, so any such copy is a merge). |
| Semantics 4.1 | "The union is always an instance of the merge. If graphs have no blank nodes in common, then their merge and union are identical." | `Graph.union_instance_merge`, `Graph.union_isMerge`, `Graph.rename_id`, `Triple.IsRdf.appears_of_occurs` | full | Second pass: was part of the simplified 4.1 row. First sentence proved for RDF graphs (there every blank node that occurs also "appears", which `Graph.IsMerge` uses to keep the copies apart); second: the union of graphs without a common blank node is a merge of them. |
| Semantics 5 | simple interpretation with injective `IT` (new in 1.2) | `SimpleInterp` | full | Common carrier with predicates IR, IP; `IL_eqv` is a representation field (Observation 5, refuted as a defect). |
| Semantics 5 | semantic conditions for ground graphs (incl. ground triple terms) | `SimpleInterp.GDen`, `GTrue`, `GGraphTrue`, `den_of_gden`, `gden_of_den`, `satisfies_ground` | full | |
| Semantics 5.1 | blank nodes, `[I+A]` including triple terms | `SimpleInterp.Den`, `TrueUnder`, `GraphTrueUnder`, `Satisfies`, `den_unique` | full | 10 December wording "blank nodes appearing in E": same condition (A is total; values elsewhere unused). |
| Semantics 5.2 | satisfiable, entails, equivalent, inconsistent, valid | `Satisfiable`, `SimpleEntails`, `SimpleEquiv`, `Inconsistent`, `ValidProcess` | full | |
| Semantics 5.3 | propositions `IPR`, facts `F`, asserted facts `FEXT`, satisfaction via facts | `SimpleInterp.IPR`, `F`, `FEXT`, `SatisfiesFacts`, `satisfies_iff_facts`, `F_subset_IPR` | full | Equivalence with 5.1 proved (needs injectivity of `IT`). |
| Semantics 5.3 | every graph simply satisfiable | `every_graph_satisfiable` | full | |
| Semantics 5.3 | empty graph entailed by all and entails only the empty graph; subgraph entailment; monotonicity | `entails_empty`, `empty_entails_iff`, `entails_subgraph`, `entails_mono`, `empty_not_entails_triple` | full | `empty_entails_iff` (completion pass) for graphs with lower-case tags. |
| Semantics 5.3 | interpolation lemma | `InterpolationLemma`, `interpolation`, `interpolation_rdf`, `interpolation_only_if`, `interpolation_if` | full | Completion pass: was statement only. Proved for graphs written with lower-case tags (`Graph.IsNorm`, one representative per RDF 1.2 literal) and E without blank nodes in predicate position (`Graph.PredBnodeFree`, all RDF graphs); the "if" half is false for generalized E (Observation 9). |
| Semantics 5.3 | "A graph is simply entailed by any of its instances" | `instance_entails`, `Graph.IsInstance.entails`, `instance_not_entails_generalized` | full | New row. True for graphs without blank nodes in predicate position; false for generalized graphs. |
| Semantics 5.3 | compactness; unknown-IRI property | `compactness`, `Graph.Finite`, `unknown_iri_not_entailed` | full | Completion pass: was omitted. |
| Semantics 5.3 | "If E is a lean graph and E' is a proper instance of E, then E does not simply entail E'" | -- | omitted | Not reached (needs properness of composed instance mappings and finiteness of E). |
| Semantics 6 | Skolemization properties 1 and 2 | `skolem_entails`, `not_entails_skolem`, `Graph.skolem_eq_image` | full | New split of the old row. Property 1 for graphs without blank nodes in predicate position, property 2 for a blank node whose Skolem IRI is fresh. |
| Semantics 6 | Skolemization properties 3 and 4 | -- | omitted | Not reached (needs the inverse map `ks`). Property 3 as written is false for an H with a blank node (Observation 18, `skolem_property3_fails`). |
| Semantics 7 | parameter D, L2V, recognized datatypes, ill-typed | `DtEnv`, `DtEnv.str_lex` | parameter | XML 1.1 `Char`, BCP47 and the datatypes are fields. |
| Semantics 7.1 | D-interpretation (langString, dirLangString, other IRIs) | `DInterp` (`d_lang`, `d_dir`, `d_other`, `emb_inj`, `emb_ne_lsVal`, `emb_ne_dlsVal`, `lsVal_ne_dlsVal`), `DInterp.IL_other`, `DInterp.valueSpace_other` | full | Values, datatypes, pairs and 3-tuples embedded in the domain by extra fields; completion pass adds that distinct values are distinct elements. |
| Semantics 7.1 | ill-typed literal makes graph D-unsatisfiable | `illTyped_unsat` | full | Completion pass: was simplified. |
| Semantics 7.1 | rdf:langString and rdf:dirLangString have no ill-typed literals | `langString_denotes` | full | New row. |
| Semantics 7.2 | D-satisfiable, D-entails, ex falso | `DSatisfiable`, `DEntails`, `dEntails_of_unsat` | full | |
| Semantics 7.2 | monotonicity in D; simple entailment is {}-entailment | `DInterp.mono`, `dEntails_mono`, `simple_entails_dEntails` | full | The text states the reverse direction; RS-5 re-proved as `rs5a`. |
| Semantics 7.2.1 | patterns of datatype entailment (`"25.0"^^xsd:decimal` / `"25"^^xsd:decimal` / `"25"^^xsd:integer`) | `ex_7_2_1`, `rs5a`, `xEnv` | full | Completion pass: was simplified. Toy lexical mappings restricted to the strings of the example. |
| Semantics 8 | RDF interpretation (IP condition, value-space condition, axioms incl. `rdf:reifies`) | `RdfInterp`, `rdfAxList`, `rdfAxioms`, `rdfNI`, `rdfD` | full | The infinite family `rdf:_n` is a graph-valued predicate. |
| Semantics 8.1 | RDF entailment, RDF unsatisfiable | `RdfEntails`, `RdfUnsat` | full | |
| Semantics 8.1 | RDF axioms are entailed by the empty graph, "contradicting interpolation for RDF entailment" | `rdf_axiom_from_empty`, `rdf_reifies_from_empty` | full | New row. |
| Semantics 8.1.1 | pattern rdfD1 (with substitution) | `rdfD1`, `lit_in_valueSpace`, `ex_rdfD1` | full | Soundness proved and the `"123"^^xsd:integer` example. Inclusive reading of `"sss"^^ddd` (Observation 10). |
| Semantics 8.1.1 | pattern rdfD1a (new in 1.2) | `rdfD1a` | full | Soundness proved; "non-empty value space" is the hypothesis. |
| Semantics 8.1.1 | pattern rdfD2 | `rdfD2_sound`, `rdfD2_entails`, `ex_rdfD2` | full | |
| Semantics 8.1.1 | boolean example; integer/boolean RDF-unsatisfiable example | `ex_boolean`, `ex_unsat_rdf` | full | Completion pass: was omitted. |
| Semantics 9 | RDFS interpretation: class extension, all conditions in the table | `RdfsInterp`, `RdfsInterp.ICEXT` | full | Includes the new `rdfs:Proposition` condition `s_prop`. |
| Semantics 9 | RDFS axiomatic triples (incl. `rdf:reifies` domain/range, `rdfs:Proposition`) | `rdfsAxList`, `rdfsAxioms` | full | |
| Semantics 9 | rdfs:Proposition extension is "exactly the set of propositions" | `RdfsInterp.IPR_subset_Proposition` | simplified | The normative condition gives only the inclusion, which is what is transcribed; the prose "exactly" has no condition to translate (Observation 3, review NRDF-17). |
| Semantics 9 | object of a reifying triple denotes a proposition | `reifies_object_proposition` | full | Proved. |
| Semantics 9 | IP = ICEXT(I(rdf:Property)); datatypes as classes; literals in their class; datatype referents in rdfs:Datatype | `RdfsInterp.IP_eq`, `RdfsInterp.datatype_class`, `RdfsInterp.literal_in_class`, `RdfsInterp.datatype_in_Datatype` | full | New row. |
| Semantics 9 | "Some rdfs-valid triples" (24-row table) | `rdfsValidTable`, `RdfsValid`, `rdfsValidTable_sound` | full | Completion pass: was omitted. All rows proved; the rdf:XMLLiteral and rdf:HTML rows need the datatype IRI to be recognized (Observation 16, review NRDF-1). |
| Semantics 9.2 | RDFS entailment; RDFS entails RDF-entails direction | `RdfsEntails`, `rdfs_entails_of_rdf`, `rdf_entails_of_dEntails` | full | The text's direction is reversed (RS-5b). |
| Semantics 9.2 | every `aaa rdf:type rdfs:Resource` with aaa an IRI is RDFS-valid | `rdfs_resource_valid` | full | New row. |
| Semantics 9.2.1 | patterns rdfs1 to rdfs13 | `rdfs1` ... `rdfs13` | full | Soundness of each pattern proved. |
| Semantics 9.2.1 | pattern rdfs14 (triple terms, new) and rdfs14a (new); the worked example | `rdfs14`, `rdfs14a`, `rdfs14_example`, `ex_rdfs14_full` | full | The whole four-triple conclusion of the example is now proved (`ex_rdfs14_full`). |
| Semantics 9.2.1 | RDFS-unsatisfiable example (`rdfs:domain xsd:boolean`, integer subject) | `ex_unsat_rdfs` | full | New row. |
| Semantics 10 | RDF datasets: dataset merge, all four steps | `IsDatasetMerge`, `datasetMerge`, `StandardizedApart`, `isDatasetMerge_of_apart`, `Dataset.content` | full | Completion pass: was simplified (step 1 now: dataset-isomorphic copies that are standardized apart). |
| Semantics A | generalized closure, GrdfD1, Grdfs14 | `GClosure`, `GClosure.Entails`, `GrdfD1`, `Grdfs14` | full | Rule soundness proved individually; soundness of the whole closure not proved. |
| Semantics A | the three examples the RDF-syntax rules miss, and their derivations | `ex_appA_1`, `ex_appA_2`, `ex_appA_3`, two `example`s with `GClosure` | full | New row. |
| Semantics A | completeness statement (RDF and RDFS) | `RdfCompletenessConjecture`, `RdfsCompletenessConjecture` | full | Statements; the text itself only says "If these rules are complete, they would give rise to". |
| Semantics A | finiteness of closures, polynomial generation, NP-completeness | -- | omitted | Complexity claims need a cost model; not formalised. |
| Semantics B | proofs of the 5.3 properties | `entails_empty`, `entails_subgraph`, `instance_entails`, `every_graph_satisfiable`, `appB_model_fails`, `appBInterp2`, `appB_model_new_satisfies`, `herbInterp`, `herb_satisfies`, `interpolation_only_if`, `unknown_iri_not_entailed` | simplified | Satisfiability model (both drafts), Herbrand model and the interpolation proofs translated and proved; the lean-graph and Skolem 3/4 proofs not reached. |
| Semantics C | well-foundedness of `IT` | `SimpleInterp.WellFoundedIT`, `not_wellFoundedIT_of_selfref` | simplified | Definition and the example are full; claim (b) "entailments do not change" is a metatheorem over all interpretations, not proved. |
| Semantics D-I | privacy, security, acknowledgments, changes, index, references | -- | informative | Non-normative. |

## Validation

Concepts: Figure 3 reifying triple is an RDF triple and a reifying triple (`figure3`); it meets Full but
not Basic conformance (two examples after `Graph.conforms_v12basic_v12`); nested triple terms are RDF
triples, a literal subject and a triple-term subject are not (`Triple.not_isRdf_tripleTerm_subject` and two
examples); `"chat"@fr` equals `"chat"@FR`, differs from `"Chat"@fr` and from the directional literal with the
same tag (three `Literal.eqv` examples); the value of `"chat"@FR` has the tag `fr` (example after `natVal?`);
directional literal well-formedness with and without direction; `"1"` and `"01"` as `xsd:integer` have the same
value and are different terms (`natVal?` examples); xsd:boolean lexical mapping; literal value of unknown
datatype, ill-typed and directional literals; `{_:0 p o}` isomorphic to `{_:1 p o}` (`gBn_iso`); well-known
Skolem IRI example. Completion pass: the 1.10 header `text/turtle; version=1.2`, a quoted upper-case parameter
and the C.2 `Accept: text/turtle` (three `mediaTypeVersion` examples); matching and mismatching media-type and
in-line announcements (two examples); announcement before and after the Figure 3 triple term (two examples);
`"x"^^rdf:dirLangString` as 1.1 but not 1.2-basic data (`v11_not_v12basic`); literal subjects allowed and literal
predicates refused in symmetric triples (two examples); `"x"@ar--rtl` downgraded to `"x"@ar` (example);
assumed version with no announcement (example).

RDF 1.2 Interoperability (completion pass): Example 2 encodes to Example 3 (`interop_example`) and decodes back
(`interop_example_decode`); the nested rdfs14 graph encodes with two minted blank nodes (`nested_encode`) and
round-trips (`nested_roundtrip`); a repeated triple term is minted once (`shared_tt_encoded_once`); hybrid input
is refused (`encode_rejects_hybrid`); a missing `rdf:propositionFormObject` is refused
(`decode_rejects_incomplete`); idempotence on Basic graphs (`basicEncode_basic`, `basicDecode_noPF`). The kernel
evaluation was cross-checked: a wrong expected output is rejected by `decide`.

Semantics: Examples 1 and 2 of Section 4 (`ex1_not_lean`, `ex2_lean`); substitution `t[x/y]` on the rdfD1
example and on the rdfs14 example (`decide` examples); `satisfies_iff_facts` (Section 5.3 agrees with 5.1);
`every_graph_satisfiable`; both Appendix B satisfiability models (`appB_model_fails` for the 24 September text,
`appB_model_new_satisfies` for the 10 December text); the Herbrand model and the interpolation lemma
(`interpolation`, `interpolation_rdf`); the consequences of 5.3 (`empty_entails_iff`, `instance_entails`,
`compactness`, `unknown_iri_not_entailed`) and the generalized counterexample (`instance_not_entails_generalized`);
Skolemization properties 1 and 2 (`skolem_entails`, `not_entails_skolem`) and the generalized counterexample;
the soundness of every pattern of 8.1.1 and 9.2.1 (`rdfD1`, `rdfD1a`, `rdfD2_entails`, `rdfs1` to `rdfs14a`,
`GrdfD1`, `Grdfs14`); every worked example of 7.2.1 (`ex_7_2_1`), 8.1.1 (`ex_rdfD1`, `ex_rdfD2`, `ex_boolean`,
`ex_unsat_rdf`), 9.2.1 (`ex_rdfs14_full`, `ex_unsat_rdfs`) and Appendix A (`ex_appA_1`, `ex_appA_2`,
`ex_appA_3`, two closure derivations); the ill-typed-literal claim (`illTyped_unsat`); the 24-row rdfs-valid
table (`rdfsValidTable_sound`); the claim that the object of a reifying triple denotes a proposition
(`reifies_object_proposition`); a reifying triple does not entail the reified triple (`reifying_not_asserting`);
triple terms are determined by their components (`tt_den_injective`); monotonic regimes; non-well-foundedness for
the Appendix C interpretation (`not_wellFoundedIT_of_selfref`).
Earlier-audit finding re-stated against this model: RS-5a (`rs5a`: with D = {xsd:decimal}, S D-entails G but does
not simply entail it, contradicting "if S D-entails G then S simply entails G" in 7.2) together with the correct
direction (`dEntails_mono`, `simple_entails_dEntails`). No official test suite was sampled: the RDF 1.2 semantics
tests (https://w3c.github.io/rdf-tests/rdf/rdf12/) are entailment tests over Turtle/N-Triples files, which this
model does not parse; the examples above are taken from the specifications themselves.

## Stated claims not proved

* 5.3: "If E is a lean graph and E' is a proper instance of E, then E does not simply entail E'."
* Semantics 6 / Appendix B: Skolemization properties 3 and 4 ("if sk(G) simply entails H then there is a graph H'
  such that G entails H' and H=sk(H')"; "sk(G) simply entails H if and only if G simply entails H" for H without
  the new IRIs).
* Completeness of the generalized closures (Appendix A: "postulated to be complete"), the finiteness and
  polynomial-time claims, NP-completeness of simple entailment (`RdfCompletenessConjecture`,
  `RdfsCompletenessConjecture` are statements only; soundness of the closure as a whole is not proved, soundness
  of each rule is).
* Appendix C: "even if we strengthen the semantic condition on IT ... neither the simple, RDF, nor RDFS
  entailments change".
* Concepts 2.1: data of version "1.1" has the same semantics under 1.1 and 1.2 (see Observation 15).
* RDF 1.2 Interoperability 3: the transformations are information preserving (checked on examples only).
* Proved only under representation or position conditions (see Summary): interpolation, compactness, the
  unknown-IRI property and the empty-graph property need lower-case tags; the instance property, interpolation's
  "if" half and Skolemization property 1 need graphs without blank nodes in predicate position (false otherwise).

## Observations

1. Task text versus draft. The brief speaks of "classic vs full" conformance. Concepts 2 says: "Full
   conformance supports graphs and datasets with triples that contain triple terms. Basic conformance only
   supports graphs and/or datasets with triples that only contain basic RDF terms". Semantics has no
   conformance levels. Choice: Full / Basic (`ConformanceLevel`). New (the earlier audit did not model 1.2 syntax). Review: refuted, a mismatch between the task brief and the draft, not a specification defect (NRDF-24).
2. Appendix B proof of "Every graph is simply satisfiable" is wrong for triple-term objects. Quote:
   "universe {x} union all (abstract) triple terms which can be formed from x, IEXT(x)= <x,x>, IS(aaa)=x,
   IL(aaa) = x, IT(yyy,x,zzz) = <yyy,x,zzz> ... This interpretation satisfies every RDF graph." Proved in
   `appB_model_fails`: for `a p <<(a p a)>>` the object denotes `<x,x,x>`, not `x`, so the pair is not in
   `IEXT(x)`. The statement itself is true (`every_graph_satisfiable`, with IEXT(x) = all pairs). Same proof,
   interpolation lemma: the Herbrand model puts "n in IP ... only when the triple <a n b> is in the graph", but a
   predicate that occurs only inside a triple term must also be in IP, or the triple term has no denotation
   (`IT` is defined on IR x IP x IR). New. Possible specification defect (informative appendix, easy repair). Review: KNOWN, w3c/rdf-semantics issue #205 and PRs #206/#207 (NRDF-16). Fixed in the 10 December 2026 draft: "IEXT(x)= IR x IR" and a new Herbrand model with "IP is the set of all n such that some triple <a n b> appears in G" and IR closed under IT. Both checked here: `appB_model_new_satisfies` (every RDF graph is satisfied by the new model, which is what the proof claims: "This interpretation satisfies every RDF graph") and `herbInterp` / `herb_satisfies` / `interpolation_only_if`. Review (2nd round): refuted, XRDF-7, for the completion-pass remark that the new model "does not cover generalized graphs": the proof claims only RDF graphs, so nothing is missing; the remark is withdrawn (reworded above). The original observation stays KNOWN (NRDF-16).
3. rdfs:Proposition. Quote: "RDFS also introduces the class rdfs:Proposition, whose extension is exactly
   the set of propositions". The only condition is "If exist x,y,z such that IT(x,z,y)=r then <r,
   I(rdfs:Proposition)> is in IEXT(I(rdf:type))", an inclusion (`IPR_subset_Proposition`); nothing forces the
   converse. Choice: transcribe the condition (with the domain of IT made explicit). New. The condition also
   writes `IT(x,z,y)` with the roles of the second and third variable swapped relative to `IT(x,y,z)` elsewhere. Review: confirmed, narrow (NRDF-17); whether the missing converse changes any entailment is open.
4. 5.3 asserted facts. Quote: "FEXT(G, I, A) = { IT( [I+A](s), I(p), [I+A](o) ) | s p o. is in G }" and "satisfies
   G iff FEXT(G,I,A) are a subset of F(I)". If `I(p)` is not in IP, a denotation is undefined or `IT` is undefined,
   and read literally the triple contributes nothing, so the subset test would accept it. Choice: every triple must
   assert a defined fact in F(I) (`SatisfiesFacts`), which then agrees with Section 5.1. New. Review: confirmed, narrow (NRDF-21).
5. Literal denotation and equal terms. Simple interpretations map literals to resources, but in 1.2
   `"chat"@fr` and `"chat"@FR` are the same term. Choice: field `IL_eqv` (term-equal literals have equal
   denotation). New; the 1.1 text had no such issue. Review: refuted, `"chat"@fr` and `"chat"@FR` are one literal in RDF 1.2 and IL is a function on literals (NRDF-23). The field `IL_eqv` is now documented as a representation field (the Lean type keeps the tag as written), not as a reading of the text.
6. Value space of rdf:langString. Concepts 5 Note: "the set of all pairs that consist of a string and a language
   tag", but Semantics 7.1 gives `IL(E) = <sss, ttt'>` with the tag lower-cased, and 9 says
   "ICEXT(I(rdf:langString)) is the set {I(E) : E a language-tagged string}". A pair with an upper-case tag is in
   the first set, not in the second. Choice: the value space consists of pairs with lower-cased well-formed tags
   (`DInterp.ValueSpace`). New. Review: refuted, Concepts 3.4 "Two [BCP47]-complying strings that differ only by case represent the same language tag", so the two sets agree (NRDF-18). `DInterp.ValueSpace` already follows this reading and its comment cites that sentence.
7. Literal value and tag case. Concepts 3.4.2 gives the value as "a pair consisting of its lexical form and its
   language tag"; two term-equal literals then have values that differ in tag case. Choice: `Literal.value` keeps
   the tag as written. New. Review: refuted, by the same sentence of Concepts 3.4 (NRDF-19). Corrected: `Literal.value` now puts the lower-cased tag in the value, and `Literal.value_eqv` proves that term-equal literals have equal values.
8. "Appears" for generalized triples. Concepts 3.2 extends appearance only through the object ("If the object of t
   is an RDF triple t2"). In generalized syntax a triple term can be the subject (Concepts 7.1/7.2; rdfs4 and
   Grdfs14 in the Semantics appendix use this) and its parts then do not "appear". Choice: `Triple.Appears`
   as written; `Term.Occurs` for the substitution lemma. New. Review: confirmed, narrow (NRDF-22). The completion pass uses a deep occurrence relation (`Graph.Occ`) for the Appendix B proofs; for RDF graphs it coincides with "appears".
9. IP versus IR. 5: "A mapping IS from IRIs into (IR union IP)", while blank-node mappings go into IR. For
   generalized graphs with a blank node in predicate position the interpolation lemma can fail when the denotation
   of a predicate is in IP but not in IR. Argued, not formalised. For standard RDF graphs no issue arises, and
   `ip_ir` shows IP is inside IR in every RDF interpretation. New. Review: confirmed, narrow (NRDF-20, same as NRDF-3 for RDF 1.1). Now formalised: `instance_not_entails_generalized` (`ex:a ex:p ex:c` is an instance of `ex:a _:0 ex:c` but does not simply entail it) and `skolem_entails_fails_generalized`; the positive results are proved for graphs without blank nodes in predicate position (`instance_entails`, `skolem_entails`, `interpolation`). Review (2nd round): refuted, XRDF-8, for the completion-pass addition applying `skolem_entails_fails_generalized` to Concepts Appendix B: that sentence ("produces a new graph which entails the original one") is about RDF graphs, where no blank node is a predicate, and `skolem_entails` proves it; the theorem bears only on Semantics 6 read for generalized graphs (NRDF-20). Its doc comment and the Concepts B row now say so.
10. rdfD1 and language-tagged literals. The pattern is written for `"sss"^^ddd`; read literally it does not apply to
    language-tagged strings. Choice: any well-formed literal whose datatype IRI is in D. Already in the earlier
    audit (RS-4). Review: already audited (NRDF-25).
11. Reversed monotonicity statements. 7.2: "if D ⊂ E and S E-entails G then S must D-entail G" and "if S D-entails
    G then S simply entails G"; 9.2: "if S RDFS entails E then S also RDF entails E". All three are reversed
    (the true directions are `dEntails_mono`, `simple_entails_dEntails`, `rdfs_entails_of_rdf`; the false claim
    is refuted by `rs5a`). Already in the earlier audit (RS-5; RS-5b for RDFS, here only the correct direction). Review: already audited (NRDF-26, w3c/rdf-semantics #202).
12. rdf:reifies has no special condition. The only semantic content of `rdf:reifies` is the axioms (a property,
    domain rdfs:Resource, range rdfs:Proposition). Not a defect; recorded because the Concepts prose ("reifier
    may denote a variety of things") suggests more. Proved consequence: `reifies_object_proposition`. Review: refuted, not a defect; the axioms are the intended content (NRDF-27).
13. Editorial. Semantics 4: "A ground triple term is a triple term term in which no blank nodes appear" (doubled
    word). Concepts 1.5 uses "Triple Terms ... A triple term is an RDF triple used as an RDF term" while 3.1
    defines `triple` and 3.6 `triple term` by the same objects; transcribed as one constructor (`Term.tt`). Review: KNOWN for "triple term term" (PR #209, NRDF-28); fixed in the 10 December 2026 draft ("A ground triple term is a triple term in which no blank nodes appear").
14. RDF 1.1 data as "1.2-basic" data. Concepts 2.1: "Data conforming to version "1.1" is valid as data with
    version "1.2-basic"". In RDF 1.1 any IRI may be a datatype IRI, so `ex:s ex:p "x"^^rdf:dirLangString` is valid
    1.1 data (a literal with an unknown datatype); in RDF 1.2, Concepts 3.4 requires a language tag and a base
    direction for exactly that datatype IRI, so the same data is not valid 1.2-basic data. Proved:
    `v11_not_v12basic`. Choice: the sentence holds when `rdf:dirLangString` is not used as a datatype IRI
    (`Graph.validAs_v11_v12basic`). New. Possible specification defect (narrow; the example is unlikely data). Review (2nd round): CONFIRMED-NORMATIVE, XRDF-9 (sentence added by w3c/rdf-concepts PR 261; RDF 1.2-aware parsers reject such data while §2.1 says it is valid; `v11_not_v12basic` judged faithful).
15. "Same semantics" of 1.1 data. Concepts 2.1: "Data conforming to version "1.1" has the same semantics under RDF
    1.1 Semantics and under RDF 1.2 Semantics." RDF 1.2 adds the RDF axiom `rdf:reifies rdf:type rdf:Property .`,
    the RDFS axioms for `rdf:reifies` and `rdfs:Proposition`, pattern rdfs14a, and makes `rdf:dirLangString` a
    recognized datatype IRI. So the empty graph, which is valid 1.1 data, RDF-entails `rdf:reifies rdf:type
    rdf:Property .` under RDF 1.2 (`rdf_reifies_from_empty`) but not under RDF 1.1, where `rdf:reifies` is an
    ordinary IRI (argued; the 1.1 half needs the RDF 1.1 Semantics module, which is not imported). Choice: the row
    stays simplified; the sentence is read as a claim about the truth conditions of the data's own triples. New.
    Possible specification defect (wording). Review (2nd round): CONFIRMED-NARROW, XRDF-10, with a sharper
    witness: `ex:a rdf:reifies ex:b .` RDFS-entails `ex:b rdf:type rdfs:Proposition .` under RDF 1.2 (now
    `reifies_data_entails_proposition`) and not under RDF 1.1 (argued, as before).
16. "Some rdfs-valid triples" in RDF 1.2. The Section 9 table lists `rdf:XMLLiteral rdf:type rdfs:Class .` and
    `rdf:HTML rdf:type rdfs:Class .`, but 8 says these datatypes "MAY fail to [be recognized]", and no axiom names
    them. Proved: every other row is RDFS-valid for every D, and these two rows are when the IRI is in D
    (`rdfsValidTable_sound`, `classRow_recognized`). Already reported by the review (NRDF-1, confirmed as normative
    for RDF 1.1 and the RDF 1.2 drafts); the RDF 1.2 table also omits rdf:JSON, which is consistent with the
    conditions. Review (2nd round): ALREADY AUDITED, XRDF-6 (NRDF-1; the rdf:JSON remark is not a defect, as
    said).
17. RDF 1.2 Interoperability (non-normative Group Note Draft, 23 July 2026), basic decoding. 3.2: "if the input graph
    contains at the same time a triple term and an asserted triple (b, rdf:type, rdf:PropositionForm) where b is
    the same blank node", while 3.3 says "where b is a blank node"; "the same" has no antecedent. The decoding
    algorithm 3.4.3 is "Issue 2: Write this algorithm", and the prose does not say what happens when the
    proposition-form blank nodes form a cycle (`_:b1 rdf:propositionFormObject _:b2 . _:b2
    rdf:propositionFormObject _:b1 .`), which input not produced by basic encoding can contain. Choices: the 3.3
    wording (`basicDecode`); a cycle is an error (`decodeOne`). New; a draft note, not a defect of the two
    specifications. Review (2nd round): KNOWN, XRDF-12 (the note itself says "Issue 2: Write this algorithm").

18. Semantics 6 (non-normative), third property: "For any graph H, if sk(G) simply entails H then there is a graph H' such that G entails H' and H=sk(H')." With the skolemisation of Concepts Appendix B (every blank node replaced by an IRI) a skolemised graph has no blank node, so the property fails for every H that has one: with `G = {_:0 ex:p ex:c}` and `H = {_:1 ex:p ex:c}`, sk(G) entails H and no H' has sk(H') = H. The proof in Appendix B ("and H=sk(ks(H))") also needs H to share no blank node with G, which the statement does not say. Choice: translated as written; the counterexample is proved, the property is not proved under a standardised-apart premise. Lean: `skolem_property3_fails`, `Term.skolem_ne_bnode`. Rating: narrow (non-normative section, missing premise).

## Completion pass (December 2026)

Draft refetched on 11 December 2026: RDF 1.2 Concepts unchanged (16 November 2026 CRD, byte-identical); RDF 1.2
Semantics has a new CRD of 10 December 2026, with the changes listed under Documents (Appendix B proofs repaired,
two wording fixes); the Lean files and this table now follow it.

Corrections from the review (`audit/semweb/newdefects/rdf-core.md`, RDF 1.2 entries NRDF-16 to NRDF-28):
* NRDF-19 (Observation 7, refuted): `Literal.value` put the language tag as written into the value; it now puts the
  lower-cased tag, and `Literal.value_eqv` proves that term-equal literals have equal values. Same declaration
  name.
* NRDF-23 (Observation 5, refuted): the doc comment of `SimpleInterp` now calls `IL_eqv` a representation field
  rather than a gap in the text.
* NRDF-18 (Observation 6, refuted), NRDF-24 (Observation 1), NRDF-27 (Observation 12): "Review: refuted" added; no
  Lean declaration claimed them as defects (the `DInterp.ValueSpace` reading was already the one the review
  supports).
* NRDF-16 (Observation 2) and NRDF-28 (Observation 13): marked KNOWN and fixed in the 10 December draft; the
  repaired Appendix B model and Herbrand model are translated and checked.
* NRDF-20 (Observation 9): formalised as counterexamples, and the positive results carry the matching hypothesis.
* NRDF-17, NRDF-21, NRDF-22: confirmed; noted on Observations 3, 4, 8.
* NRDF-1 (RDF 1.1 entry, said to apply to the RDF 1.2 drafts too): the rdfs-valid table is now translated with the
  condition the review identifies (Observation 16).

Rows moved from simplified to full (11): Concepts 1.10 version announcement; Concepts 2.1 version labels (syntax);
Concepts 3.4.2 literal value; Concepts 7.1 symmetric; Concepts 7.2 generalized; Concepts B Skolem IRIs; Semantics
5.3 interpolation lemma; Semantics 7.1 ill-typed literals; Semantics 7.2.1 datatype patterns; Semantics 10 dataset
merge; Semantics A completeness statement (now RDF and RDFS).
Rows moved from omitted to full (6): Concepts 4.2; Concepts C (split: C.1 downgrades, C.2); Semantics 5.3
compactness and unknown IRIs; Semantics 6 Skolemization properties 1 and 2 (split from the old row); Semantics
8.1.1 boolean and unsatisfiable examples; Semantics 9 rdfs-valid triples.
Rows added (25): media-type `version` parameter; dataset conformance levels; "same semantics" sentence of 2.1;
announcement-before-features rule; minimum-version note; C.1 i18n rewrite; C.1 basic-encoding pointer; six rows
for RDF 1.2 Interoperability (3, 3.1, 3.1.1, 3.2, 3.4.1, 3.4.2); Semantics 4 instance properties; 5.3 instances
entail; 5.3 lean property; 6 Skolemization 3 and 4; 7.1 no ill-typed string literals; 8.1 axioms from the empty
graph; 9 IP/datatype-class consequences; 9.2 rdfs:Resource validity; 9.2.1 RDFS-unsatisfiable example; Appendix A
examples; Appendix A complexity claims.
Other changes: `DInterp` gains four fields saying that distinct values are distinct domain elements and that
datatype values, pairs and 3-tuples never coincide (needed for the unsatisfiable examples; `DInterp.mono` updated);
the lemma `Term.isBasic_of_iriOrBnode` moved from Semantics.lean to Concepts.lean (same name); no declaration was
renamed or deleted; observation numbers kept, Observations 14 to 17 added.

Still simplified (8), with reasons: media-type parameter (RFC 9110 grammar only in simplified form); Concepts 2.1
"same semantics" sentence (needs RDF 1.1 Semantics in full); Concepts 5.1 XSD table (needs XSD 1.1 Part 2);
Interoperability 3 properties (round trip checked on examples, not proved); Semantics 4.1 merge (all blank nodes
of the second graph renamed; two stated properties not reached); Semantics 9 rdfs:Proposition "exactly" (the
normative condition is only an inclusion, Observation 3); Semantics Appendix B (lean and Skolem 3/4 proofs not
reached); Semantics Appendix C (claim (b) is a metatheorem, not proved).
Still omitted (9): Concepts 3.3.1, 3.4.3, 6, D-F, I and Semantics D-I (non-normative prose without formal
content); Semantics 5.3 lean property and Semantics 6 Skolemization 3 and 4 (not reached); Appendix A complexity
claims (need a cost model).
Parameters (9, unchanged except one added): IRI grammar and resolution, BCP47, XSD and other datatype
environments, rdf:HTML, rdf:XMLLiteral, rdf:JSON, the JSON-LD i18n datatype IRI construction (new).

## Second correction pass (December 2026)

Review report `audit/semweb/newdefects/ext-rdf.md` (XRDF-n); XRDF-6 to XRDF-10 and XRDF-12 concern this module.

Corrections:
* XRDF-7 (Observation 2 addition, refuted): the remark that the repaired Appendix B model "does not cover
  generalized graphs" is withdrawn from the observation (the proof claims only RDF graphs). The doc comment of
  `appB_model_new_satisfies` already said only that the claim is about RDF graphs; unchanged.
* XRDF-8 (Observation 9 addition, refuted): `skolem_entails_fails_generalized` was listed against Concepts
  Appendix B. Its doc comment (Interpolation part) now says it concerns Semantics 6 read for generalized graphs
  and that the Concepts sentence, about RDF graphs, is proved by `skolem_entails`; the Concepts B table row no
  longer lists it. Statement and name unchanged (the statement is true and is still what the name says).
* XRDF-10 (Observation 15, CONFIRMED-NARROW): the reviewer's sharper witness added as
  `reifies_data_entails_proposition` (Patterns part): `ex:a rdf:reifies ex:b .` RDFS-entails
  `ex:b rdf:type rdfs:Proposition .` under RDF 1.2.
* Review status added to Observations 2, 9 (refuted additions), 14 (CONFIRMED-NORMATIVE, XRDF-9), 15
  (CONFIRMED-NARROW, XRDF-10), 16 (ALREADY AUDITED, XRDF-6), 17 (KNOWN, XRDF-12).

Reviewer claims not followed: none.

Rows moved to full: Semantics 4.1 (union, merge) was simplified; its two stated properties are now proved in a
new row (`Graph.union_instance_merge` for RDF graphs, `Graph.union_isMerge`), so the row is full and the
sentence leaves "Stated claims not proved". 13 new theorems, all in the Patterns part; no declaration renamed or
deleted.

Counts (recounted from the table): before 120 items, 94 full / 8 simplified / 9 parameter / 9 omitted, 4,482
lines, 235 theorems; after 121 items, 96 / 7 / 9 / 9, 4,675 lines, 248 theorems.

Still simplified (7): media-type parameter (RFC 9110 grammar only in simplified form); Concepts 2.1 "same
semantics" (needs RDF 1.1 Semantics in full, another module); Concepts 5.1 XSD table (XSD 1.1 Part 2);
Interoperability 3 properties (round trip on examples only); Semantics 9 rdfs:Proposition "exactly" (only an
inclusion in the normative condition); Semantics Appendix B (lean and Skolem 3/4 proofs); Appendix C claim (b)
(a metatheorem). Still omitted (9): unchanged (non-normative prose; lean property, Skolem 3 and 4 not reached;
complexity claims).

Compile: all seven files recompiled in dependency order (Concepts, Semantics, Versions, BasicEncoding,
Interpolation, Patterns to `.olean`, then `Rdf12.lean`), zero errors. `#print axioms` on the new and changed
theorems (scratch file `$DATA/semweb-audit-scratch/full/rdf12/wave5/ax.lean`): only `propext`,
`Classical.choice`, `Quot.sound`.
