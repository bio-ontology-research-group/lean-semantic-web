# SPARQL 1.1 Entailment Regimes: Lean translation coverage

## Documents

| Title | Version / date | URL | Saved file |
|---|---|---|---|
| SPARQL 1.1 Entailment Regimes | W3C Recommendation 21 March 2013 | https://www.w3.org/TR/sparql11-entailment/ | `semweb-audit-scratch/full/sparql-entailment/src/sparql11-entailment.html` (text: `.txt`) |
| SPARQL 1.1 errata | errata page (errata-entailment-1 is the only entry for this document) | https://www.w3.org/2013/sparql-errata | `src/sparql11-errata.html` |
| RDF Semantics (for rdfV, rdfsV, axiomatic triples) | W3C Recommendation 10 February 2004 | https://www.w3.org/TR/2004/REC-rdf-mt-20040210/ | `src/rdf-mt-2004.html` |
| OWL 2 RDF-Based Semantics (for owl2V: Tables 3.2–3.4) | W3C Recommendation 11 December 2012 | https://www.w3.org/TR/2012/REC-owl2-rdf-based-semantics-20121211/ | `src/owl2-rdf-based-semantics.html` |
| OWL 2 Mapping to RDF Graphs (Appendix B.1 "follows closely" its §3) | W3C Recommendation 11 December 2012 | https://www.w3.org/TR/2012/REC-owl2-mapping-to-rdf-20121211/ | `src/owl2-mapping-to-rdf.html` (text: `.txt`) |
| OWL 2 Structural Specification (Table 5 built-ins, §7.3) | W3C Recommendation 11 December 2012 | https://www.w3.org/TR/2012/REC-owl2-syntax-20121211/ | `src/owl2-syntax.html` (text: `.txt`) |

The only erratum (errata-entailment-1) concerns an arrow in Figure 1; it has no formal content.

## Summary

- Inventory: 151 normative or formal items (rows of the coverage table).
  Status counts: **full 119**, **simplified 8**, **parameter 18**, **omitted 2**, **informative 4**.
- Lean: `Owl2Verify/SemWeb/Full/SparqlEntailmentFull.lean` (imports all parts) and
  `Owl2Verify/SemWeb/Full/SparqlEntailmentFull/{Basic,Regimes,OwlDirect,OwlParse,Rif,Instances,Examples,Examples2,Examples3,Examples4,Gap}.lean`,
  5,495 lines in total; 185 theorems; no `sorry`, `axiom`, `native_decide`,
  `partial` or `opaque`. All 185 theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.
- The underlying entailment relations (RDF, RDFS, D, OWL 2 RDF-Based, OWL 2 Direct, RIF-Simple)
  are parameters (`EntailmentRelation` and the extensions `RDFEntailment`, `RDFSEntailment`,
  `DEntailment`, `OWLRDFBasedEntailment`, `OwlDirectBackground`, `RifBackground`), each carrying as
  fields exactly the properties the document uses (axiomatic triples, rules rdf1, rdfs2/3/7/9,
  scm-eqc2, same-value literals, inconsistency explodes, monotonicity, cut, invariance under
  graph equivalence). Simple entailment is a concrete instance (`simpleRelation`), with all those
  properties proved.
- Three most important limits:
  1. The semantics of RDF(S), D, OWL 2 and RIF are not re-derived. Positive answers in the
     examples are proved for every relation with the assumed properties; "only answer" claims
     can only be proved for simple entailment.
  2. The OWL 2 Direct regime is formal relative to parameters for Direct-Semantics entailment,
     the OWL 2 DL global restrictions and the imports closure. The RDF-to-ontology mapping O(G)
     and its BGP extension OE (Appendix B) are concrete parsers following the OWL 2 Mapping to
     RDF Graphs, Tables 3–18 (`OwlParse`); axiom annotations are checked but dropped.
  3. XSD datatypes are a toy map (xsd:decimal and integer-derived types, without the value ranges
     of the bounded types); other datatypes, XML literal well-formedness and RIF built-ins are
     not modelled.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 1.1.1 | Graph equivalence up to blank-node renaming | `Graph.Equivalent`, `.refl/.symm/.trans` | full | bijective renaming + set equality |
| 1.1.1 | Turtle abbreviations (`a`, lists) expanded before answering | `TurtlePred.expand`, `expandCollection`, `ex111_list_expansion` | full | the two abbreviations named; Turtle syntax itself is another document |
| 1.1.2 | Prefixes rdf:, rdfs:, owl:, xsd: | `rdfNS`, `rdfsNS`, `owlNS`, `xsdNS` | full | |
| 1.1.2 | Prefix rif: `<www.w3.org/2007/rif#>` | `rifNSTable`, `rifNS`, `rifNS_table_is_relative` | full | see Observation O1 |
| 1.1.2 | ex: prefix | `exNS` | full | |
| 1.1.3 | I, RDF-L, RDF-B, RDF-T | `IRI`, `Literal`, `BNode`, `Term`, `Graph.irisValid`, `Graph.datatypeIrisValid`, `Graph.legal` | parameter | The syntax of IRIs (RFC 3987) is the argument `isIri` of `Graph.legal`; terms and RDF 2004 literals are translated as stated. |
| 1.1.3 | V countable, infinite, disjoint from RDF-T | `Var`, `PTerm` | full | |
| 1.1.3 | Triple pattern (RDF-T∪V)×(I∪V)×(RDF-T∪V) | `TriplePattern`, `TriplePattern.legal` | full | |
| 1.1.3 | BGP = set of triple patterns | `BGP`, `BGP.vars`, `BGP.bnodes` | full | lists read as sets |
| 1.1.3 | Pattern instance mapping, P(x)=μ(σ(x)) | `applyPT`, `applyTP`, `applyP`, `InstGraph` | full | |
| 1.1.3 | Solution mapping, RDF instance mapping, dom | `SolMap`, `InstMap`, `DomEq`, `InstDomEq` | full | from SPARQL Query |
| 1.1.4 | Bindings; variables need not be bound | `SolMap` (partial) | full | tabular display omitted |
| 1.2 | Worked example (simple/RDF/RDFS) | `ex12_*` | full | validation |
| 1.3 | Regime gives well-formed graphs and entailment relation | `EntailmentRegime.legalGraph/.entailment` | full | |
| 1.3 | Inconsistent graph ("no interpretation exists") | `EntailmentRelation.consistent`, `.Inconsistent` | parameter | |
| 1.3 | "inconsistent graphs entail any triple" | field `inconsistent_entails` | parameter | |
| 1.3 | Scoping graph | `IsScopingGraph` | full | dataset blank nodes as a list |
| 1.3 | Condition 1 | `Condition1`; `condition1_holds` | full | proved for every E with `equiv_left`, `subgraph` |
| 1.3 | Condition 2 | `Condition2`; `condition2_holds` | full | proved for RDF-style regimes |
| 1.3 | Condition 3 | `Condition3` | full | statement only; not proved |
| 1.3 | Condition 4 (MUST unique up to equivalence; SHOULD finite) | `Condition4`, `Condition4Unique`, `Condition4Finite`, `SolMap.rename`, `BindingsFinite` | full | both parts stated; uniqueness not proved (statement only, like Condition 3) |
| 1.3 | Overview: same scoping graph, well-formed mappings only, Skolemization, finite vocabulary | definitions of §2 ff. | full | |
| 1.4 | Parts of a regime (Name … Query Answers) | `EntailmentRegime` | full | |
| 1.4 | sd:defaultEntailmentRegime, sd:entailmentRegime | `sdDefaultEntailmentRegime`, `sdEntailmentRegime` | full | sd: namespace taken from Service Description |
| 1.4 | Illegal handling / inconsistency obligations | `Obligation`, `Response`, `Situation`, `HandlingRule`, `Conforms`, `Permitted` | full | checked: `standard_query_syntax_error`, `standard_graph_syntax_error`, `rdfs_inconsistency_may`, `direct_inconsistency_must_error`, `direct_illegal_may_refuse` |
| 2 | Name, IRI | `rdfRegime` | full | |
| 2 | Legal graphs: any legal RDF graph | `anyLegalRdfGraph`, `LegalRdfGraph`, `Term.legalWith`, `langTagOK`, `langTagOK_examples` | full | well-formed triples, RFC 3066 language tags (lower case); IRI syntax (RFC 3987) is the parameter `iriOK`; syntax errors are a flag in `Situation` |
| 2 | Legal queries: any legal SPARQL query | `anyLegalQuery`, `anyLegalQueryWith`, `anyLegalQuery_eq_with` | parameter | The SPARQL 1.1 Query grammar is the argument `sparqlLegal` of `anyLegalQueryWith`; `anyLegalQuery` is the instance with the triple-pattern position condition. |
| 2 | Illegal handling (MalformedQuery / QueryRequestRefused, MUST) | `standardIllegalHandling` | full | |
| 2 | Entailment: RDF entailment | `RDFEntailment` | parameter | fields `axiomatic`, `rdf1`, `always_consistent` |
| 2 | Inconsistency: always consistent | `noInconsistencyHandling`, `always_consistent` | full | |
| 2 | rdfV | `RdfV`, `rdfLocalNames`, `rdfMember`, `IsRdfMember` | full | rdf:_n via own decimal printer (`natDigits`, proved injective) |
| 2 | rdfV-Minus | `rdfVMinus`, `mem_rdfVMinus_iff` | full | |
| 2 | RDF axiomatic triples (used by 1.3, 3.2, 3.4) | `IsRdfAxiomatic` | full | from RDF Semantics §3.1 |
| 2 | sk(SG) Skolemization w.r.t. disjoint vocabulary | `IsSkolemization` | full | |
| 2 | sk(t), sk(BGP) | `Term.sk`, `Triple.sk`, `Graph.sk`, `BGP.sk` | full | |
| 2 | Possible solution | `PossibleWitness`, `PossibleSolution` | full | |
| 2 | (C1) | `C1` | full | |
| 2 | (C2) | `C2Vocab rdfVMinus` | full | |
| 2 | Solution | `Solution`, `SolutionSplit`, `Solution.toSplit`, `RegimeSolution` | full | one σ (reading confirmed by review, O3) |
| 2 | Multiplicity | `IsMaxCount`, `Multiplicity`, `IsMaxCount.unique` | full | |
| 3.1 | Blank nodes example (G, G1, G3, BGP, sk) | `ex31_*` | full | validation |
| 3.1 | Materialization note, `_:lit` example | `solution_bnode_mem`, `ex31_lit_not_returned` | full | for every entailment relation: bound blank nodes come from SG |
| 3.2 | Axiomatic triples example μ1–μ5 | `ex32_*` | full | validation |
| 3.3 | No literal bindings in subject position | `no_literal_subject` | full | for every RDF-style regime |
| 3.4 | Boolean queries | `AskAnswer`, `ex34_*` | full | see O4 ("four") |
| 3.5 | Aggregates example | `ex35_rdfs_five`, `ex35_simple_two`, `ex35_counts` | full | simple: exactly the two solutions; RDFS: the five solutions; COUNT tables; that the five RDFS solutions are the only ones is not derivable from the RDFS parameter |
| 4 | Name, IRI, legal graphs/queries, illegal handling | `rdfsRegime` | full | as §2 |
| 4 | Entailment: RDFS | `RDFSEntailment` | parameter | rules rdfs2/3/7/9, `xml_clash`, `xml_not_literal` |
| 4 | Inconsistency: scoping graph defined even if inconsistent; MAY refuse/warn; SHOULD if determined | `IsScopingGraph`, `mayRefuseInconsistency` | full | |
| 4 | rdfsV, rdfsV-Minus | `RdfsV`, `rdfsVMinus`, `rdfsVMinusStrict` | full | both readings formalised; the regime uses rdfsV ⊇ rdfV; see O5 |
| 4 | (C1), (C2), multiplicity | shared definitions, `C2Vocab rdfsVMinus` | full | |
| 4.1 | Inconsistency from ill-typed XML literal in range of rdf:XMLLiteral | `ex41_inconsistent` | parameter | XML well-typedness of the literal (`illTypedXML`, RDF Concepts / XML) is an explicit field of the RDFS entailment structure; everything else is translated. |
| 4.1 | Chained example (1)–(7) | `g41c`, `ex41_chained` | full | rdfs7, rdfs3, rdfs9 chained with `cut`; the last triple gives inconsistency (`xml_not_literal`) |
| 4.1.1 | (C1)/(C2) guarantee finiteness without consistency check | `bindings_finite_vocab` | full | proved for any entailment relation |
| 4.1.1 | Efficiency/streaming motivation | — | informative | no formal content |
| 5 | Datatype (lexical space, value space, L2V) | `Datatype` | full | common value type per map |
| 5 | Datatype map (no IRI twice) | `DatatypeMap`, `.lookup`, `.valueOf` | full | |
| 5 | Canonical mapping | `CanonicalMapping`, `.Total` | full | "where possible" totality separate |
| 5 | Canonical representation | `CanonicalSetup.canonOf` | full | |
| 5.1 | Canonical datatype mapping | `CanonicalSetup.canonDt`, `canonDt_spec` | full | |
| 5.1 | Canonical literal | `CanonicalSetup.canonicalLiteral` | full | lc taken w.r.t. dc; see O6 |
| 5.1 | Prose: "all literals in solutions must be the canonical representation" | `LiteralsCanonical`, `C2DWithProse` | full | |
| 5.1 | Name, IRI, legal graphs/queries, illegal handling, inconsistency | `dRegime` | full | |
| 5.1 | Entailment: D-entailment | `DEntailment` | parameter | field `same_value` + RDFS fields |
| 5.1 | MUST provide means to determine datatype map / lexical-form limits | `SystemDatatypeInfo`, `SystemDatatypeInfo.Describes`, `describes_unlimited` | full | The means is a record of the assumed datatype map and the accepted lexical forms per datatype; `Describes` states that it matches the setup and only narrows the lexical space. |
| 5.1 | MUST: canonical literal defined for all literals of datatypes in D | `CanonicalLiteralTotalLiteral`, `CanonicalLiteralTotal`, `canonical_literal_requirement_unsatisfiable` | full | see O7 |
| 5.1 | Lit(SG) | `LitSG` | full | |
| 5.1 | dV, dV-Minus | `DV`, `dVMinus` | full | |
| 5.1 | (C2) of the D table | `C2D` | full | literal transcription; see O8 (= earlier SE-1) |
| 5.2 | XSD canonical forms, 5.2 examples | `toyXsd`, `toyXsdInt`, `ex52_*`, `ex51_canonical_long` | parameter | The XSD datatype library is the argument `CanonicalSetup` (datatype map and canonical mappings) of the D regime; the examples use the toy instance `toyXsd` (decimal and integer). |
| 6 | Name, IRI, legal graphs/queries, illegal handling, inconsistency | `owlRdfBasedRegime` | full | |
| 6 | Finite OWL 2 RDF-Based datatype map | `IsOwl2RdfBasedDatatypeMap` | full | corrected: every Table 3.3 datatype IRI must be in the map with its specified datatype (Definition 4.1); finiteness by list |
| 6 | Entailment: OWL 2 RDF-Based w.r.t. owl2V and D | `OWLRDFBasedEntailment` | parameter | fields `scm_eqc2`, `different_value` |
| 6 | owl2V, owl2V-Minus | `Owl2V`, `owl2VMinus`, `owlLocalNames`, `owl2DatatypeNames`, `owl2FacetNames` | full | from OWL 2 RDF-Based Tables 3.2–3.4 |
| 6 | (C2) for RDF-Based | `C2Lit` | full | |
| 6.1 | Union-class example (no entailment under RDF-Based, entailment under Direct) | `bgp61`, `ex61_union_parse`, `ex61_table18` | simplified | the BGP parses to ClassAssertion(ObjectUnionOf(C D) ?x) and the ex:E triple to EquivalentClasses; the RDF-Based non-entailment and Direct entailment are not derivable from the semantic parameters |
| 6.2 | sameAs/differentFrom example | `ex62_answer`, `ex62_int_binding_fails_C2`, `ex62_int_answer` | full | the printed "6"^^xsd:int is an answer with an int canonical datatype (O9) |
| 6.3 | Semidecidability | — | omitted | stated claim, not proved |
| 6.4.1–6.4.3 | Profiles: EL, QL, RL ⊆ DL; complexity statements | `ProfileClasses.el_dl`, `.ql_dl`, `.isRL`, `.rl_dl` | parameter | the profiles are OWL 2 Profiles (another document); complexity claims not proved |
| 6.4.4 | Five kinds of checkers and their allowed inputs | `OwlProfile`, `ProfileClasses.allowed` | full | |
| 6.4.4 | Should not return Unknown (four checkers; RL if derivable by RL/RDF rules) | `CheckerAnswer`, `CheckerShouldBeDecisive` | full | |
| 6.4.4 | Profile IRIs; sd:(default)SupportedEntailmentProfile | `OwlProfile.iri`, `sdSupportedEntailmentProfile`, … | full | |
| 6.4.5 | RL simplified possible solutions via FO(SG) ∪ R | `RLPossibleSolution` | parameter | FO translation and RL rules are a parameter |
| 6.4.5 | Example C ⊑ D ⊑ C, answers subClassOf and equivalentClass | `ex645_answers`, `ex645_owl_ontology_lowercase` | full | see O10 |
| 7 / 7.1 | O(G), defined only for OWL 2 DL graphs | `OwlDirectBackground.O`; concrete `OwlParse.ontologyOf`, `parsedBackground` | simplified | concrete parser for Mapping Tables 3–18; axiom and ontology annotations (Table 17) checked but dropped; shared list tails not checked; the OWL 2 DL global restrictions stay a parameter (`isDL`) |
| 7.1 | Non-logical axioms (annotations, declarations, ontology properties) | `AxiomKind`, `.isLogical` | full | |
| 7.1.1 | Imports closure in O(G) | inside `OwlDirectBackground.O` | parameter | |
| 7.1.2 | Extended grammar (Class, ObjectProperty, DataProperty, Individual, Literal with Var) | `ClassE`, `ObjectPropertyE`, `DataPropertyE`, `IndividualE`, `LiteralE` | full | |
| 7.1.3 | Variable typing, declared types, typing constraint | `typingTypes`, `declaredTypes`, `satisfiesTyping` | full | |
| 7.1.3 | Disambiguation by declarations of O(G) | `parseFragment`, `OwlParse.allDecl`, `OwlParse.parseBGP`, `ex713_data_property` | full | |
| 7.1.3 | Declarations are local to a BGP | `satisfiesTyping` per BGP | full | |
| 7.2 | Name, IRI | `OwlDirectBackground.regime` | full | |
| 7.2 | Legal graphs | `OwlDirectBackground.legalGraph` | full | relative to O |
| 7.2 | Legal BGP / legal query | `legalBGP`, `legalQuery` | full | relative to OE |
| 7.2 | Illegal handling (incl. MAY refuse non-DL / illegal query) | `directIllegalHandling` | full | |
| 7.2 | Entailment: OWL 2 Direct Semantics | `OwlDirectBackground.entails` | parameter | |
| 7.2 | Inconsistency: MUST raise an error | `directInconsistency` | full | |
| 7.2 | sk total on anonymous individuals of O(SG) | `IsSkolemizationO` | full | |
| 7.2 | OE(BGP), Ax, AI(BGP) | `OwlDirectBackground.OE`, `Ax`, `AI`; concrete `OwlParse.parseBGP` in `parsedBackground` | simplified | same limits as O(G) row (annotations dropped, shared list tails) |
| 7.2 | Possible solution (σ over AI(BGP), legal variable-free P(BGP)) | `OwlDirectBackground.PossibleWitness/PossibleSolution` | full | |
| 7.2 | (C1), (C2), (C3), solution, multiplicity | `C1`, `C2`, `C3`, `Qualifies`, `Solution`, `Multiplicity` | full | relative to parameters |
| 7.3 | Built-in entities assumed declared | `builtinDecls`, `builtinAnnotationProperties` | full | Structural Specification Table 5 in full |
| 7.3.1 | owl:topDataProperty restriction; non-simple properties | `OwlDirectBackground.isDL` | parameter | |
| 7.3.2 | Peter/Mary example | `ex732_LitSG`, `ex732_LitSG_int`, `g732Onto`, `ex732_ontology`, `ex732_query`, `ex732_background_O` | full | Turtle → ontology and query → DataPropertyAssertion(ex:dp ?s ?d) by the parser; (C2) part; the two entailments are Direct Semantics (parameter) |
| 7.3.2 | SHOULD document incomplete reasoning | `ReasoningDocumentation`, `ReasoningDocumentation.Complies`, `documented_incomplete_complies` | full | A system that uses incomplete reasoning regarding literals must carry a statement saying so. |
| 7.4 | Higher-order query illegal | `ex74_higher_order_illegal`, `ex74_higher_order_not_parsed`, `ex74_subclass_needs_typing` | full | on both parsers; see O20 |
| 7.5 | Profile IRIs for Direct Semantics | `directProfiles` | full | |
| 8 | RIF-RDF combinations, RIF-Simple entailment | `RifBackground.entails` | parameter | RIF-RDF Compatibility is another document |
| 8 | Horn-rule instance of the RIF parameters (validation) | `hornRifBackground`, `RifFrag.Rule.safe`, `leastModelEntails`, `closure_fix`, `closure_sub_two` | full | positive frame rules without built-ins |
| 9 | Merge of graphs (RDF Semantics §0.3) used by §8.1 and §9 | `IsMerge`, `renameAll`, `mergeTag`, `mergeTagged`, `mergeTagged_isMerge`, `union_isMerge_of_ground` | full | |
| 8.1 | Name, IRI, legal queries, illegal handling, inconsistency | `RifBackground.regime` | full | |
| 8.1 | Legal graphs (usedWithProfile, safe doc, Simple imports only) | `RifBackground.legalGraph` | full | safety and imports are parameters |
| 8.1 | G = merge of queried graph without usedWithProfile and imported graphs | `RifBackground.answerGraph`, `RifBackground.IsAnswerGraph`, `IsMerge` | full | merge as in RDF Semantics; `answerGraph` (union) is a merge for graphs without shared blank nodes |
| 8.1 | Solution (no (C2)), multiplicity | `RifBackground.Qualifies/Solution/Multiplicity` | full | |
| 8.1 | Class_Membership example | `ex81_treatAsRuleset`, `ex81_father`, `classMembershipRule`, `rif81`, `ex81_legal`, `ex81_solution`, `ex81_unique` | full | in the Horn-rule instance `hornRifBackground` (entailment = least model, not proved equal to RIF-Simple entailment) |
| 8.2 | Custom rulesets | — | informative | Section titled Informative; points to RRDFS and OWL 2 RL rules in other documents. |
| 8.3 | Safety, finite answers | `RifBackground.safe` | parameter | |
| 8.3 | Hospital example | `hospitalRule`, `ex83_no_hospitalization`, `ex83_with_stopsNoLaterThan` | simplified | built-ins not evaluated; see O11 |
| 8.4 | rif:usedWithProfile | `rifUsedWithProfile`, `simpleProfile` | full | |
| 8.4.1 | G' and Document(Imports…) construction | `removeUsedWithProfile`, `usedWithProfilePairs`, `treatAsRuleset`, `RifImport` | full | |
| 8.4.1 | Remark: G' treated with the highest profile | — | informative | Remark explaining the semantics rule above it, which is translated. |
| 8.4.2 | Dereferencing Ri to Ri' | `RifBackground.deref` | parameter | |
| 8.4.2.2 | Named-graph example | `knowsRule`, `ex8422_answers`, `r1VarNodes`, `varnameAnswers`, `ex8422_varname` | simplified | the inverse mapping XTr of RIF-in-RDF (another document) is not implemented: only the `:Var` nodes of the encoding are modelled; see O19 |
| 9 | Datasets, active graph, GRAPH ?g, FROM merge | `Dataset`, `GraphVarSolution`, `fromMerge`, `ex9_from_merge`, `ex9_named_graphs_simple`, `ex9_union_is_merge` | simplified | emptiness under RDFS is a non-entailment, not derivable from the RDFS parameter; proved for simple entailment |
| 10 | Property paths with regimes | `PathE`, `evalPath`, `transClosure`, `Graph.nodes`, `ex10_nodes`, `ex10_zeroOrMore`, `ex10_seq_simple_empty`, `ex10_rdfs_tmp1`, `ex10_final_projection`, `ex101_oneOrMore_empty` | full | the four path forms used (link, seq, `*`, `+`) with SPARQL 1.1 Query evaluation; see O12 |
| 11 | Updates | — | informative | no formal content |
| App. B | Typing (repeated, incl. `$x`) | `satisfiesTyping` | full | `$x` and `?x` are the same variable |
| App. B | Structural equivalence with variables | `SObj`, `StructEq` (mutual with `HasMatch`, `IsMatched`, `AllHaveMatch`, `AllMatched`) | full | |
| App. B | CP 1 | `CP1` | full | fresh blank node supplied |
| App. B | CP 2 Decl(BGP), AllDecl | `Decl`, `AllDecl`, `declTypeOf`; `OwlParse.declOf`, `OwlParse.allDecl` | full | Mapping §3.1: Table 7 (also reified declarations) after Table 6, plus built-ins |
| App. B | CP 3 extended UML classes | `AxiomE`, `EntityRef`; `OwlParse.CEx`, `DRx`, `OPEx`, `AxiomX` | full | all class expressions, data ranges, property expressions and axioms of the Structural Specification |
| App. B | CP 4 parse, disambiguation MUST, undeclared variables in one kind of position | `parseTriple`, `undeclaredVarsOK`, `parseFragment`; `OwlParse.parseCore`, `parseBGP`, `cp4VarsOK` | simplified | full parser; annotations dropped and shared list tails not checked (as O(G) row) |
| B.1 | Notation `*:x`, `_:x`, `x`, `lt`, `xlt` | `PTerm`, `EntityRef`, `PTerm.toRef/.toIndividual/.toLiteralE` | full | |
| B.1 | Table: CE/DR/OPE/DPE/AP for declared variables | `VarAssignment`, `tableB1` | full | |
| B.1 / Mapping Table 3 | RDF lists (SEQ) | `OwlParse.listItems`, `seqOf` | full | a list may not revisit a cell |
| B.1 / Mapping Table 4 | Ontology header, exactly one | `OwlParse.isHeader`, `headerNodes`, `ex645_no_ontology` | full | owl:imports / versionIRI triples consumed with the header |
| B.1 / Mapping Tables 5, 6 | OWL 1 DL compatibility: redundant triples removed, extra declarations | `OwlParse.isAux`, `table6ObjectTypes`, `declTypes` | full | |
| B.1 / Mapping Table 7 | Declarations (plain and reified) | `OwlParse.declOf` | full | |
| B.1 / Mapping Table 8 | Reification blank nodes (RIND) | `OwlParse.isRind`, `rindAxiom` | full | |
| B.1 / Mapping Tables 9–11 | OPE, DPE, AP for declared IRIs/variables; ObjectInverseOf | `OwlParse.opeOf`, `dpeOf`, `apOf` | full | |
| B.1 / Mapping Tables 12, 14 | Data ranges (incl. OWL 1 owl:DataRange) | `OwlParse.drOf`, `facetOf` | full | |
| B.1 / Mapping Tables 13, 15 | Class expressions (incl. OWL 1 forms with empty/singleton lists) | `OwlParse.ceOf`, `cardOf`, `nnInt` | full | NN_INT accepts unsigned digit strings of integer-derived types and xsd:decimal |
| B.1 / Mapping Table 16 | Axioms without annotations (incl. Table 10 annotation assertions) | `OwlParse.axiomOf`, `assertionOf`, `rindAxiom` | full | `ex71_*`, `ex713_*`, `ex732_*` |
| B.1 / Mapping Table 17 | Axioms with annotations, annotations of annotations | `OwlParse.rindAxiom` (owl:Axiom, owl:Annotation) | simplified | main triple required; the annotations themselves are dropped (no semantics under Direct Semantics, §7.1) |
| B.1 / Mapping Table 18 | OWL 1 DL compatibility axioms (complementOf, unionOf, intersectionOf, oneOf on class IRIs) | `OwlParse.axiomOf` (`table18`) | full | `ex61_table18` |
| B.1 | No variables in facet restrictions or cardinality n | `NoVarsInFacetsAndCardinalities`; `OwlParse.DRx.restriction`, `CEx.objCard`, `nnInt` | full | by construction in the concrete parser (facets are IRIs, n is a number) |
| App. C | Proof of conditions 1, 2 | `condition1_holds`, `condition2_holds` | full | |
| App. C | Condition 3 argument | — | omitted | the general proof ("blank nodes are treated as Skolem constants") is not given; see O18 for the definitional gap |
| App. C | Condition-3 example (ex:s ex:p _:b1 . _:b2 ex:p ex:o) | `gC3`, `appC_cond3_not_entailed`, `appC_cond3_possible_not_solution` | full | possible solutions with _:1 are never solutions |
| App. C | Condition 4 finiteness | `bindings_finite_vocab`, `bindings_finite_lit`, `D_prose_bindings_finite`, `SE1_D_regime_not_finite` | full | holds for RDF, RDFS, RDF-Based, D with prose; fails for D table (C2) |

## Validation

Spec examples checked (theorem names in `Examples.lean`, `Examples2.lean`):

- §1.2: ex:publishes under RDF (`ex12_rdf_publishes`); ex:book1, book2 (rdfs9), book3 (rdfs3)
  (`ex12_book1`, `ex12_rdfs_book2`, `ex12_rdfs_book3`); simple entailment: book1 is the only answer
  and the rdf:Property query is empty (`ex12_simple_only_book1`, `ex12_simple_prop_empty`).
- §3.1: G ⊨ G1, G ⊭ G3 (`ex31_entails_G1`, `ex31_not_entails_G3`); the Skolemized solution
  (`ex31_solution`); μ1 is a possible solution but not a solution (`ex31_mu1_possible`,
  `ex31_mu1_not_solution`); uniqueness of the solution under simple entailment for every
  Skolemization (`ex31_unique`).
- §3.2: μ1–μ4 are solutions, μ5 (rdf:_2) is not (`ex32_mu1`, `ex32_mu2_mu3_mu4`, `ex32_mu5_not`).
- §3.3: `no_literal_subject`.  §3.4: `ex34_ask_ground`, `ex34_ask_member`, `ex34_seven_solutions`.
- §3.5: the five RDFS solutions (`ex35_rdfs_five`).  §4.1: `ex41_inconsistent`.
- §5.1/5.2: canonical forms (`ex52_canonical_forms`), Lit(SG) contributions (`ex52_lit_contributions`,
  `ex52_LitSG`), the two answers (`ex52_two_answers`), `ex51_canonical_long`.
- §6.2: `ex62_answer`, `ex62_int_binding_fails_C2`.  §6.4.5: `ex645_answers`.
- §7.1.3/App. B: `ex713_typing_violation`, `ex713_disambiguation`, `ex713_spo_illegal`,
  `ex713_class_variable`, `exCP4_mixed_positions`, `exCP1`, `exB_structEq_unordered`,
  `exB_structEq_ordered_not`.  §7.3.2: `ex732_LitSG`.  §7.4: `ex74_higher_order_illegal`.
- §8.1: `ex81_treatAsRuleset`, `ex81_father`.  §8.3: `ex83_no_hospitalization`,
  `ex83_with_stopsNoLaterThan`.  §8.4.2.2: `ex8422_answers`.
- §9: `ex9_from_merge`, `ex9_named_graphs_simple`.  §10: `ex10_nodes`.
- Structural facts: `mem_rdfVMinus_iff`, `rdfMember_injective`, `natDigits_injective`,
  `Graph.Equivalent.symm/.trans`, `simpleEntails_ground_iff`, `Solution.toSplit`,
  `IsMaxCount.unique`, and that `simpleRelation` satisfies every assumed property.
- Earlier audit (`audit/semweb/sparql-entailment.md`) reproduced on the full model:
  SE-1 (`SE1_D_regime_variants`, `SE1_D_regime_not_finite`, `SE1_prose_rejects`,
  `D_prose_bindings_finite`) and SE-2 (`SE2_no_multiplicity`, `sigmaN_qualifies`).
- Completion pass (`Examples3.lean`, `Examples4.lean`): handling rows (`standard_query_syntax_error`,
  `standard_graph_syntax_error`, `rdfs_inconsistency_may`, `direct_inconsistency_must_error`,
  `direct_illegal_may_refuse`); §1.1.1 `ex111_list_expansion`; §3.1 `ex31_lit_not_returned`;
  App. C `appC_cond3_not_entailed`, `appC_cond3_possible_not_solution`; §3.5 `ex35_simple_two`,
  `ex35_counts`; §4.1 `ex41_chained`; §6.2/§7.3.2 with an int canonical datatype `ex62_int_answer`,
  `ex732_LitSG_int`; parser: `ex71_restriction`, `ex71_anonymous`, `ex71_needs_declaration`,
  `ex713_data_property`, `ex713_spo_not_parsed`, `ex713_class_vars`, `ex74_subclass_needs_typing`,
  `ex74_higher_order_not_parsed`, `exCP4_full_parser`, `ex61_union_parse`, `ex61_table18`,
  `ex645_no_ontology`, `ex645_corrected`, `ex732_ontology`, `ex732_query`, `ex732_background_O`;
  §8.1 `ex81_legal`, `ex81_solution`, `ex81_fixpoint`, `ex81_closure_father`, `ex81_unique`;
  §8.4.2.2 `ex8422_varname`; §9 `ex9_union_is_merge`; §10 `ex10_zeroOrMore`, `ex10_seq_simple_empty`,
  `ex10_rdfs_tmp1`, `ex10_final_projection`, `ex101_oneOrMore_empty`; merge `mergeTagged_isMerge`,
  `union_isMerge_of_ground`.
- No official test suite for entailment regimes was run (the SPARQL 1.1 test suite's
  entailment tests need a full RDFS/OWL reasoner).

## Stated claims not proved

- Appendix C, condition 3 ("All the entailment regimes satisfy this restriction since blank nodes
  are treated as Skolem constants"): stated as `Condition3`, not proved.
- Appendix C, condition 4, uniqueness of the instantiated triples up to RDF graph equivalence
  (now stated as `Condition4Unique`, not proved).
- Appendix C: "For the RIF entailment regime finiteness and uniqueness follows from the safety
  conditions" (the earlier audit's SE-3 argues this is false; not re-proved here).
- Independence of the answers from the chosen Skolemization sk (the text fixes "a Skolemization").
- §6.3 semidecidability; §6.4.2/6.4.3 polynomial-time and LOGSPACE statements.
- §6.1 non-entailment of the union-class answer under RDF-Based Semantics.
- §3.5 that the five RDFS solutions are the only ones (the simple-entailment uniqueness and the
  COUNT arithmetic are proved); §9 that the
  named-graph query is empty under RDFS (proved only for simple entailment).
- §6.4.1 "RL is more restrictive than DL": now the field `ProfileClasses.rl_dl` (assumed, not derived).
- That the Horn-rule least model (`leastModelEntails`) coincides with RIF-Simple entailment for
  the fragment.

## Observations

- **O1** (§1.1.2, new, editorial). Table: "rif: | <www.w3.org/2007/rif#>" — a relative IRI;
  §8.4.2.2 uses `http://www.w3.org/2007/rif#`. Choice: `rifNS` (http) is used for
  `rif:usedWithProfile`; `rifNS_table_is_relative` records the difference.
- **O2** (§1.3 vs Appendix C). §1.3 lists the condition "The scoping graph ... corresponding to any
  E-consistent active graph"; App. C writes "consistent". Same reading; no choice needed.
  Review: refuted, same reading.
- **O3** (§2 ff., new, minor). "A possible solution μ is a solution ... if: (C1) The RDF triples
  sk(P(BGP))": P is bound by an existential in the previous sentence, so it is open whether the
  σ of (C1) must be the σ that witnesses the possible solution. Choice: joint reading
  (`Solution`); the split reading is `SolutionSplit`, implied by the joint one. The multiplicity
  clause ("σ ... for which μ is a solution") also reads most naturally per σ (`Qualifies`).
  Review: refuted, P is bound once and (C1) refers to it.
- **O4** (§3.4, informative). "if the queried graph is the empty graph, the query pattern has four
  solution triples from rdfV-Minus" — RDF Semantics lists seven axiomatic triples
  `X rdf:type rdf:Property` with X in rdfV-Minus (type, subject, predicate, object, first, rest,
  value); `ex34_seven_solutions` proves seven distinct solutions for every RDF entailment relation.
  The earlier audit listed this as a rejected candidate ("not pursued"); now confirmed formally.
  Review: confirmed (informative); materialising reasoners return 14 or 16 subjects, none 4.
- **O5** (§4, §5.1, new). "The set rdfsV contains the URI references of the RDFS vocabulary and
  rdfsV-Minus is the set of URI references in rdfsV minus URI references of the form rdf:_n":
  RDF Semantics §4.1 defines rdfsV as the 15 rdfs: IRIs only, so removing rdf:_n would be vacuous
  and rdf:type, rdf:Property would not be admitted by (C2) unless they occur in SG (the RDFS
  regime would then return fewer axiomatic answers than the RDF regime). Choice: rdfsV includes
  rdfV (`rdfsVMinus`); the strict reading is `rdfsVMinusStrict`. Same for dV.
- **O6** (§5.1, minor). "lc is the canonical representation for the data value" does not say
  w.r.t. which datatype; it must be dc's canonical mapping for "lc"^^dc to be a literal of dc.
  Choice: `canonOf dc v`. Review: refuted, the only reading under which "lc"^^dc is a literal.
- **O7** (§5.1, §6, §7.2 tables, new). "A canonical literal MUST be defined for all literals that use
  a datatype from the datatype map" cannot hold for ill-typed literals (e.g. "abc"^^xsd:integer),
  which have no value (`canonical_literal_requirement_unsatisfiable`). Choice: require it for
  well-typed literals (`CanonicalLiteralTotal`).
- **O8** (§5.1 table (C2), already in earlier audit as SE-1). "(C2) ... if μ(x) is a literal with
  "lc"^^dc the canonical literal for μ(x), then "lc"^^dc is in Lit(SG)" constrains only the canonical
  form; every lexical variant passes. Reproduced: `SE1_D_regime_variants`,
  `SE1_D_regime_not_finite`; with the §5.1 prose sentence added, bindings are finite
  (`D_prose_bindings_finite`).
- **O9** (§6.2, §7.3.2, new). §6.2: "returns one answer with binding "6"^^xsd:int"; §7.3.2 answers
  "6"^^xsd:int. (C2) requires "μ(x) is in Lit(SG)", and Lit(SG) holds canonical literals
  "lc"^^dc. With the canonical datatype that §5.1 suggests ("use the primitive type as the
  canonical datatype"), the canonical literal is "6"^^xsd:decimal, so the stated binding
  "6"^^xsd:int fails (C2) (`ex62_int_binding_fails_C2`, `ex732_LitSG`) and the answer is
  "6"^^xsd:decimal (`ex62_answer`). The examples are consistent only with a canonical datatype
  mapping that maps 6 to xsd:int. Not in the earlier audit. Review: confirmed as informative; the
  canonical datatype mapping is system-defined, so the examples fit one admissible choice. Checked:
  with `toyXsdInt` (integers to xsd:int) "6"^^xsd:int is an answer (`ex62_int_answer`,
  `ex732_LitSG_int`). The point is therefore only that §5.1's own suggestion (primitive type) does
  not give the printed answers.
- **O10** (§6.4.5, new, editorial). The example ontology has `_:o1 rdf:type owl:ontology .`;
  the OWL vocabulary term is `owl:Ontology` (`ex645_owl_ontology_lowercase`). With the full
  parser the graph has no ontology header, so O(G) is undefined (`ex645_no_ontology`); with
  `owl:Ontology` it maps to the expected axioms (`ex645_corrected`). Review (2nd round): ALREADY AUDITED (NSUE-20); the new claim that O(G) is then undefined is correct by OWL 2 Mapping 3.1.2 ("exactly one such pattern"), XQS-11.
- **O11** (§8.3, new). The rule body requires `?HOSP [ ex:stopsNoLaterThan -> ?ENCOUNTER_STOP ]`
  but the data (7), (10) use `ex:stopsNoEarlierThan`; the least model has no
  `ex:hasHospitalization` triple even with the built-ins treated as true
  (`ex83_no_hospitalization`), so the stated answer (ex:Operation1, ex:Episode1) does not follow;
  with `stopsNoLaterThan` in the data it does (`ex83_with_stopsNoLaterThan`). Also not formalised but
  noted: the rule is headed "Forall ?x ?y ?z ?u" while it uses ?EVT, ?HOSP, ?ENCOUNTER_START,
  ?ENCOUNTER_STOP, ?EVT_START_MIN (free variables), and data (6) "2000-11-31T12:00:00" is not a valid
  xsd:dateTime (November has 30 days). Informative section. Not in the earlier audit.
- **O12** (§10, informative, new, minor). The table for `Path(?x, ZeroOrMorePath(link(rdfs:subClassOf)), ?type)`
  lists zero-length pairs for ex:a, ex:b, ex:c, ex:C, ex:D, but ex:p2 and ex:p3 are also nodes of
  the data graph (`ex10_nodes`), so under SPARQL 1.1 path semantics (ex:p2, ex:p2) and (ex:p3, ex:p3)
  are also rows. Now checked with path evaluation: `ex10_zeroOrMore` has 8 rows, including
  (ex:p2, ex:p2) and (ex:p3, ex:p3). Review (2nd round): ALREADY AUDITED (NSUE-22); the new claim of 8 rows confirmed, Jena, RDF4J, rdflib, Oxigraph and Comunica all return the 8 rows, XQS-12.
- **O13** (§7.1.2 vs App. B.1, new, minor). §7.1.2 extends exactly five productions (Class,
  ObjectProperty, DataProperty, Individual, Literal) with variables; the B.1 table also introduces
  "a datatype variable" (DR) and, for AnnotationProperty, "an annotation property with name *:x"
  (not called a variable). Choice: `tableB1` follows B.1 literally; the grammar types follow §7.1.2.
  Review: refuted, editorial list mismatch without effect.
- **O14** (§7.2, minor). "P(BGP) are well-formed RDF triples that are ... OWL 2 Direct Semantics
  entailed by O(SG)": entailment is between ontologies; read as "every logical axiom of
  OE(P(BGP)) is entailed by O(SG)" (`OwlDirectBackground.PossibleWitness`).
  Review: refuted, obvious reading.
- **O15** (§2, minor). The Skolem vocabulary must be disjoint from the vocabulary of SG and BGP, but
  not from rdfV-Minus/owl2V-Minus; a Skolem IRI could coincide with an IRI admitted by (C2).
  The possible-solution condition (entailment by the un-Skolemized SG) blocks the cases we
  checked (`ex31_unique` handles every Skolemization), so no choice was needed.
  Review: refuted, no effect found.
- **O16** (multiplicity, already in earlier audit as SE-2). No condition bounds σ; reproduced on
  the full model: `SE2_no_multiplicity`.
- **O17** (§5.1 example, minor). The example lists "1.0"^^xsd:decimal (XSD 1.0 canonical form), while
  §5.2 adopts XSD 1.1 ("100"); under XSD 1.1 the canonical literal of "01"^^xsd:long is
  "1"^^xsd:decimal (`ex51_canonical_long`).
- **O18** (§1.3 condition 3, from SPARQL Query, minor). "where {BGP1 .... BGPn} is a set of basic
  graph patterns all equivalent to BGP, none of which share any blank nodes ... SG E-entails
  (SG ∪ P1(BGP1) ∪ ... ∪ Pn(BGPn))": each Pi = (μi, σi) has σi defined on B(BGP), not on the
  renamed blank nodes of BGPi, so Pi(BGPi) either leaves the renamed blank nodes in place (then the
  renaming matters) or σi must be transported along the renaming (then the renaming is pointless).
  Choice in `Condition3`: no transport (σi is applied to BGPi as is).
- **O19** (§8.4.2.2, new, editorial, informative). The query on variable names is printed with
  "PREFIX rif:  <http://www.example.org/>" and "[ rif:varname ?N ]", but the RIF-in-RDF encoding
  just above uses "@prefix : <http://www.w3.org/2007/rif#>" and ":varname". Read literally the query
  asks for `<http://www.example.org/varname>`, which the named graph does not contain, so the answer
  is empty rather than "S", "O" (`ex8422_varname`; with the RIF namespace the printed table is
  obtained). Choice: none needed; both readings checked. (`GRAPH <r1>` is also a relative IRI.) Review (2nd round): CONFIRMED-NARROW (informative example), XQS-9.
- **O20** (§7.4 vs Appendix B, new, minor, informative). "one can use the BGP ?x rdfs:subClassOf ?y
  to query for pairs of sub and superclasses": under Appendix B.1, CE(?x) is defined only for a
  variable declared as a class (in the BGP, since variables are not declared in O(SG)), and CP 4
  allows undeclared variables only in individual or literal positions. Without the typing triples
  "?x rdf:type owl:Class . ?y rdf:type owl:Class" the BGP is not legal (`ex74_subclass_needs_typing`;
  with them it parses, `ex713_class_vars`). Choice: follow Appendix B (the BGP needs the typing
  triples); §7.4 is read as shorthand. Review (2nd round): CONFIRMED-NARROW (informative shorthand), XQS-10; not tested (no OWL Direct Semantics SPARQL engine).

## Completion pass (December 2026)

Rows moved to full (17): 1.1.1 Turtle abbreviations; 1.3 Condition 4; 2 legal graphs; 3.1
materialisation note; 3.5 aggregates; 4 rdfsV/rdfsV-Minus; 4.1 chained example; 6 OWL 2 RDF-Based
datatype map; 7.1.3 disambiguation; 7.3 built-ins; 7.3.2 Peter/Mary; 8.1 merge; 8.1 Class_Membership;
10 property paths; App. B CP 2, CP 3; B.1 no variables in facets/cardinalities. Rows moved elsewhere: 6.1 union-class omitted → simplified;
7/7.1 O(G) and 7.2 OE parameter → simplified (concrete parser, annotations dropped).

Rows added (14, of which 13 full): Mapping to RDF Tables 3, 4, 5–6, 7, 8, 9–11, 12/14, 13/15, 16,
17 (simplified), 18; Appendix C condition-3 example; Horn-rule RIF instance; merge of graphs.

Lean added: `OwlParse.lean` (Appendix B.1 / OWL 2 Mapping Tables 3–18 parser, CP 1 – CP 4,
`parsedBackground`), `Examples3.lean`, `Examples4.lean`; in `Basic` `Condition4Unique`,
`Condition4`, `SolMap.rename`, `TurtlePred`, `expandCollection`; in `Regimes` `LegalRdfGraph`,
`langTagOK`, the RDFS field `xml_not_literal`, the profile fields `isRL`, `rl_dl`; in `OwlDirect`
the full Table 5 built-ins; in `Rif` `hornRifBackground`, `leastModelEntails`, `IsMerge`,
`mergeTagged`, `RifBackground.IsAnswerGraph`, property-path evaluation (`PathE`, `evalPath`).

Corrections:
- `IsOwl2RdfBasedDatatypeMap` was wrong (it required the map's IRIs to be among Table 3.3, the
  reverse of Definition 4.1 of OWL 2 RDF-Based Semantics). Redefined, same name: every Table 3.3
  datatype IRI is in the map, mapped to its specified datatype (`specified` is a parameter).
- `Condition4Finite` doc: it is the SHOULD part only; the MUST part is now `Condition4Unique`.
- Review verdicts recorded on O2, O3, O6, O13, O14, O15 (refuted), O4, O9 (confirmed, notes).
  No Lean theorem presents a refuted observation as a defect; the `Solution` and
  `canonicalLiteral` docs now state the confirmed readings and `SolutionSplit` is marked as a
  comparison only.
- No declaration was renamed or deleted.

Still simplified (12) or omitted (8), and why:
- 1.1.3 IRIs are strings (IRI syntax is RFC 3987); 2 legal queries (SPARQL grammar, another
  document); 4.1 XML literal well-typedness (XML, another document); 5.2 toy XSD map (the XSD
  datatype library is another document); 6.1 RDF-Based non-entailment / Direct entailment (not
  derivable from semantic parameters); O(G), OE and CP 4 (axiom annotations dropped, shared list
  tails not checked); Mapping Table 17 (annotations dropped); 8.3 hospital example (RIF built-ins
  not evaluated); 8.4.2.2 (RIF-in-RDF inverse mapping XTr, another document); 9 emptiness under
  RDFS (non-entailment not derivable).
- Omitted: 4.1.1 efficiency motivation, 8.2 custom rulesets, 11 updates (no formal content);
  5.1 "MUST provide means", 7.3.2 "SHOULD document" (documentation obligations); 6.3
  semidecidability; 8.4.1 remark (RIF RDF §5.2); App. C general condition-3 proof.
- Parameters (14) stay: the entailment relations, consistency, imports closure, the profiles,
  RL rule set, dereferencing of RIF documents, safety; each belongs to another document.

New observations: O19, O20.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-query-shapes.md`. Its items for this module are XQS-9 (O19) and XQS-10 (O20), both CONFIRMED-NARROW for informative text, and XQS-11, XQS-12, which checked the new claims added to O10 and O12 (already audited as NSUE-20, NSUE-22) and found both correct.

Corrections: none needed; verdicts recorded at the end of O10, O12, O19, O20. No Lean file changed, no declaration renamed or removed.

Reviewer claims not followed: none.

Rows moved to full: none. Counts unchanged (151 items: 117 full, 12 simplified, 14 parameter, 8 omitted); the simplified and omitted rows remain for the reasons in the Completion pass (each needs another document: RFC 3987, XML, the XSD datatype library, RIF-in-RDF, or a non-entailment that the parameters cannot derive).
