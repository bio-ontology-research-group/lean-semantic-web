# RIF Framework for Logic Dialects and RIF RDF and OWL Compatibility (Second Edition): Lean translation coverage

## Documents

- RIF Framework for Logic Dialects (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-fld/ (dated URL http://www.w3.org/TR/2013/REC-rif-fld-20130205/; fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/rif-fld-swc/src/fld.html`, text `fld.txt`). Scope: Sections 2, 3, 5 and Appendix 9; Section 4 and Appendix 8 (XML) are outside the assigned scope.
- RIF RDF and OWL Compatibility (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-rdf-owl/ (saved as `src/swc.html`, text `swc.txt`). Scope: Sections 3-6 and the informative Appendix 9.
- Errata: http://www.w3.org/2001/sw/wiki/RIF_Errata (saved `src/errata2.html`; its one erratum concerns OWL 2 RL in RIF, none concerns FLD or SWC); first-edition pointer page saved as `src/errata.html`.
- Delegated to other specifications (parameters): RIF-DTB (lexical spaces, built-ins), RIF-BLD (which RIF semantic structures exist: `rifOK`, `dlOK`), RDF Semantics (RDF, RDFS, D interpretations), OWL 2 RDF-Based and Direct Semantics (`Regimes.IsOWLRDFBased`, `DirectInterp.modelOf`), OWL 2 Structural Specification (ontologies abstract), RFC 3987, document retrieval.
- Lean: `Owl2Verify/SemWeb/Full/RifFldSwc.lean` importing `Owl2Verify/SemWeb/Full/RifFldSwc/{FldSyntax,FldSemantics,Swc}.lean` (namespaces `Owl2Verify.SemWeb.Full.RifFldSwc.Fld` and `...RifFldSwc.Swc`). Earlier fragment: `Owl2Verify/SemWeb/Rif.lean`, report `audit/semweb/rif.md` (not edited; finding RIF-1's model-theory side restated as `Fld.fld_value_invariant`).

## Summary

- 110 normative items: 81 full, 17 simplified, 7 parameter, 5 omitted.
- 3,404 lines of Lean (FldSyntax 1,184; FldSemantics 1,103; Swc 1,103; top file 14).
- 53 theorems, 0 `example`s; all checked with `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`).
- Three most important limits:
  1. The RIF side of the RDF and OWL combinations is a view (`RifSide`, `DlSide`) with the judgements "is a model of R" and "TVal(φ)=t" as fields; which views come from RIF-BLD multi-structures is a parameter. `RifSide.ofFld` builds the view of an FLD multi-structure but no theorem ties the two.
  2. RDF, RDFS, D, OWL 2 RDF-Based and OWL 2 Direct semantics are parameters, so the RDF/OWL-side entailments are only as strong as the hypotheses supplied (the Direct examples assume IR and LV disjoint etc.).
  3. The appendix embedding theorems are stated claims (two as `Prop`s, the rest only in prose); normalisation of OWL 2 RL and trO are omitted.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| FLD 2.1 | Dialect syntax as specialisation of FLD (fix signatures, connectives, quantifiers, aggregates, symbol spaces, term kinds) | `Fld.DialectSyntax`, `Fld.InLanguage` | simplified | a dialect is a record of choices plus a membership predicate; the prose list of what may be specialised is not checked item by item |
| FLD 2.2 | Alphabet: constants, variables, argument names, connectives, quantifiers, aggregate functions, auxiliary symbols, extension points | `Fld.Alphabet`, `Connective`, `Quantifier`, `AggrFunc`, `AggrSym`, `LogSym` | full | extension points as types `NewConn`, `NewQuant`, `NewAggr`, `NewTermKind` |
| FLD 2.2 | "Const, Var, ArgNames ... countably infinite, pairwise disjoint" | `Alphabet.CountablyInfinite` | simplified | countability stated as injections from `Nat`; disjointness by construction (separate types) |
| FLD 2.2 | Quantifier variables: `Exists ?V1 ... ?Vn`, `Forall ...` and new quantifiers with variables | `Quantifier.WF`, `Quantifier.boundVars`, `newQuantVars` | full | |
| FLD 2.3 | Symbol spaces: identifier, lexical space, constants `"lit"^^space`, `rif:iri`, `rif:local` | `Fld.SymbolSpaces`, `RConst`, `RS` helpers | simplified | lexical spaces and IRI syntax (RFC 3987) are parameters (`lexical`, `isAbsIRI`) |
| FLD 2.3 | Shortcuts for constants, Base and Prefix expansion | `Directive.base`, `Directive.prefix`, `prefix_names` | simplified | directives recorded; the textual expansion of compact IRIs is delegated (RIF-DTB) |
| FLD 2.4 | Term kinds: constants, variables, positional, named-argument, equality, membership, subclass, frame, list, open list, external, formula terms with connectives and quantifiers, aggregates, remote terms, new terms | `Fld.Term` | full | annotations as constructor `annot` |
| FLD 2.4 | Abbreviations `And`, `Or`, `Naf`, `Neg`, `:-` (rule), constraint `:- ψ`, `Exists`, `Forall` | `Term.And` ... `Term.Forall`, `Term.Constraint` | full | |
| FLD 2.4 | Free variables, closed and ground terms, binding of quantified variables | `Term.freeVars`, `Closed`, `Ground`, `Term.bind`, `Term.subst` | full | |
| FLD 2.4 | Aggregate `sym{?V[?X1...?Xn] \| φ}`: grouping variables, bound variables, free-variable condition | `AggrSym`, `ex1_aggr_freeVars`, `ex1_aggr_vars_ok` | full | |
| FLD 2.5 | Schema `(?X1 ... ?Xn; τ; loc)`, well-formed schema conditions | `Fld.Schema`, `Schema.WF`, `isSchemaKind` | full | |
| FLD 2.5 | Instantiation of a schema by substitution | `Instantiates`, `schema_instantiation_example` | full | |
| FLD 2.5 | Equivalent schemas (renaming) and coherent set of schemas | `SchemaEquiv`, `CoherentSchemas`, `schemas_order_incoherent` | full | |
| FLD 2.5 | Locator of an external term (explicit or from the IRI) | `extLoc` | full | |
| FLD 2.6 | Arrow expressions (positional and named), signatures `η{e1 ... en}` | `Arrow`, `Signature` | full | |
| FLD 2.6 | Signature names, partial order `<`, reserved names (individual, atomic, formula, ...) | `SigNames`, `SigNames.le` | full | 13 reserved names |
| FLD 2.6 | Coherent signature set: every bullet (order respects arrows, list/openlist/frame/equality/membership/subclass signatures, ...) | `CoherentSigSet` | full | one field per bullet |
| FLD 2.6 | Signature assignment to constants, variables, connectives, quantifiers, aggregates, new symbols | `SigCtx`, `SigAssignOK` | full | |
| FLD 2.7 | Presentation syntax (abstract form of all term kinds, groups, documents, directives) | `Term`, `Group`, `Directive`, `Document` | full | abstract syntax only; concrete text syntax is 2.10 |
| FLD 2.8 | "A term t is well-formed with signature σ" for each term kind | `HasSig` (constructors per kind), `SigsBelow`, `FrameSlots` | full | |
| FLD 2.8 | Formula terms (reified formulas) and formula signature | `HasSig.fml`, `WFFormulaTerm` | full | |
| FLD 2.8 | Well-formed atomic formulas, well-formed formulas | `WFAtomic`, `WFFormula`, `WFTerm` | full | |
| FLD 2.8 | Remote terms `φ@r` well-formedness | `HasSig.remote`, `Term.isRemoteRef` | full | |
| FLD 2.8 | Groups, documents, directive order, alphanumeric module names | `GroupWF`, `ItemsWF`, `DocumentWF`, `directivesOrderOK`, `isAlphanumericName`, `ex4_directive_order`, `directive_order_rejects` | full | |
| FLD 2.8 | Example 2 (signatures `p{...}`, `closure`, `flight`) | `Example2.*`, `p_wf`, `q_a_not_wf`, `closure_flight_atomic` | full | |
| FLD 2.9 | Annotations `(* id φ *)` on formulas, groups, documents | `Annot`, `Term.annot`, `HasSig.annot0/annot1` | full | |
| FLD 2.10 | EBNF grammar of the presentation syntax | (none) | omitted | concrete text syntax; abstract syntax covers it |
| FLD 3.1 | Semantics of a dialect as specialisation (choice of truth values, datatypes, intended models) | `SemLang`, `DialectSem` | full | |
| FLD 3.2 | Truth values: set TV, truth order ≤t (partial order with lub/glb, complete lattice of finite sets), f and t extremes, negation anti-monotone and involutive | `TruthValues` | full | |
| FLD 3.2 | Two-valued and three-valued examples | `TwoValued`, `ThreeValued`, `TV3.rank_inj` | full | |
| FLD 3.3 | Datatype: identifier, lexical space, value space, lexical-to-value map | `Fld.Datatype` | full | |
| FLD 3.3 | Examples `1.2 = 1.20`, `"abc" ≠ "abcd"` | `decimal_tautology`, `string_inequality` (toy datatypes) | full | |
| FLD 3.4 | Semantic structure components IC, IV, IF, INF, Ilist, Itail, Iframe, Isub, Iisa, I=, Iexternal, Iconnective, Itruth, new-term mappings | `Interp` | full | |
| FLD 3.4 | Ilist injective, disjoint from other values; Itail conditions | `StructConds.ilist_inj`, `ilist_disj`, `itail` | full | |
| FLD 3.4 | INF and Iframe defined on bags (order of arguments irrelevant) | `StructConds.INF_bag`, `Iframe_bag`, `named_order_tautology`, `frame_duplicate` | simplified | bags as lists closed under permutation |
| FLD 3.4 | Signature-respecting interpretation (all bullets for constants, variables, positional, named, frames, isa, sub, eq) | `StructConds.sig_*` | full | |
| FLD 3.4 | Datatype constants denote their values | `StructConds.datatype`, `fld_value_invariant` | full | |
| FLD 3.4 | Built-in externals interpreted as prescribed (RIF-DTB) | `StructConds.builtins` | parameter | |
| FLD 3.4 | Term-interpreting mapping `I(t)` for each term kind, external terms via schemas | `evF`, `ev`, `matchSchema` | full | fuel = term size (modelling device) |
| FLD 3.4 | Aggregates: Sset of bindings, bag, min/max/count/sum/prod/avg, set/bag functions | `AggrS`, `AggrSset`, `AggrOps`, `AggrConds`, `aggrS_first_determines` | simplified | arithmetic of the aggregate functions is a parameter (`AggrOps`) |
| FLD 3.5 | Annotations do not affect semantics | `evF` (annot case), `Term.strip` | full | |
| FLD 3.6 | TVal of atomic formulas and equality (t/f, two-valued) | `TValConds.eq_t`, `eq_f`, `eq_two_valued` | full | |
| FLD 3.6 | Subclass transitivity, membership-subclass | `TValConds.sub_trans`, `isa_sub` | full | |
| FLD 3.6 | Frames: conjunction of single-slot frames | `TValConds.frame` | full | |
| FLD 3.6 | And = glb, Or = lub, empty And/Or | `TValConds.and_`, `or_`, `and_nil_true`, `or_nil_false` | full | |
| FLD 3.6 | Neg (classical), Naf (parameter of dialect: "TVal(Naf φ) = ~TVal(φ)") | `TValConds.negneg`, `naf` | full | |
| FLD 3.6 | Quantifiers: glb/lub over variants of the assignment | `TValConds.exists_`, `forall_`, `updV`, `AgreeOff` | full | |
| FLD 3.6 | Rules `φ :- ψ`: t iff body ≤ head; constraints | `TValConds.rule_t`, `rule_lt`, `constraint_t`, `constraint_lt` | full | |
| FLD 3.6 | New connectives/quantifiers via Iconnective | `Interp.Iconnective` | parameter | meaning fixed by the dialect |
| FLD 3.6 | Model of a formula | `Interp.Models`, `IsSemStruct` | full | |
| FLD 3.7 | Imports closure, linked documents, local constants | `DocUniverse`, `Imported`, `Linked`, `isLocalConst` | full | retrieval of documents is a parameter |
| FLD 3.7 | Renaming of local constants (`Îren`) | `IsRenaming`, `MultiStruct.ren_ok` | simplified | injectivity and apartness not required by the text (see Observations) |
| FLD 3.7 | Semantic multi-structure (Îset, adorned structures, common IC except locals) | `MultiStruct`, `MultiStruct.OK` | full | |
| FLD 3.7 | Remote term value `IÎ(φ@r)` | `evF` (remote case), `remote_ignores_outer_vars` | full | indeterminate value parameter `Iindet` |
| FLD 3.7 | TVal of groups and documents (import closure) | `tvGroup`, `tvItems`, `tvDoc`, `MultiStruct.Models` | full | |
| FLD 3.8 | Intended semantic multi-structures (dialect-defined) | `DialectSem.Intended`, `classicalIntended` | parameter | as the brief requires |
| FLD 3.9 | Logical entailment φ \|= ψ relative to intended structures (documents, terms) | `EntailsDocDoc`, `EntailsTermTerm`, `EntailsDocTerm` | full | |
| FLD 4 | XML serialisation framework and mapping | (none) | omitted | outside the assigned scope |
| FLD 5 | Dialect-to-dialect semantics preservation, conformant consumer and producer | `IsDTEFormula`, `SemanticsPreserving`, `ConformantConsumer`, `ConformantProducer` | simplified | translation and entailments abstract |
| FLD 8 | XML Schema | (none) | omitted | outside scope |
| FLD 9 | Herbrand universe and Herbrand semantic structures | `InHU`, `HerbrandE`, `IsHerbrand`, `herbrandE_iff_same_value` | full | |
| FLD 9 | Minimal, least and empty Herbrand models | `MinimalModel`, `IsLeastHerbrand`, `IsEmptyHerbrand`, `minimal_fails_with_twin` | full | as written (non-strict order) |
| FLD 9 | Universal formulas, ground instances, consistency | `Term.Universal`, `Document.Universal`, `GroundInstance`, `IsConsistent` | full | |
| SWC 3.1.1 | RDF vocabulary (VU, VPL, VTL), plain and typed literals, blank nodes | `Swc.Vocab`, `PlainLit`, `TypedLit`, `RName`, `RNode` | full | |
| SWC 3.1.1 | Generalised RDF triple and graph of V | `GTriple`, `Graph`, `Graph.ofV` | full | |
| SWC 3.1.2 | RIF-RDF combination `<R, S>` | `Combination` | full | |
| SWC 3.1.3 | Datatype map, conforming with DTS | `DatatypeMap`, `Conforming` | full | |
| SWC 3.1.3 | Well-typed literal (D or RIF-required symbol space) | `WellTyped`, `RifSpaces` | full | lexical spaces of RIF spaces are parameters |
| SWC 3.1.3 | Considered datatypes | `consideredFor` | simplified | datatypes referenced by a document are a parameter |
| SWC 3.2.1.1 | Simple interpretation `<IR, IP, IEXT, IS, IL, LV>` and its domain conditions | `SimpleInterp` | full | |
| SWC 3.2.1.1 | Satisfaction of a graph (blank nodes existential) | `SimpleInterp.den`, `satTriple`, `Satisfies` | full | from RDF Semantics 1.4-1.5 |
| SWC 3.2.1.1 | RDF-, RDFS-, D-interpretations | `Regimes` | parameter | RDF Semantics is another specification |
| SWC 3.2.1.1 | RIF semantic structure parts used (DTS, D, IC, IV, Ilist, Itail, Iframe, Isub, Iisa, Itruth) | `RifSide`, `RifSide.ofFld` | simplified | which views come from RIF-BLD multi-structures is the parameter `rifOK` |
| SWC 3.2.1.2 | "l1 refers to an RDF list (y1 ... yn)" | `RefersTo` | full | |
| SWC 3.2.1.3 | Common-RIF-RDF-interpretation, conditions 1-10 | `CommonRifRdf.c1` ... `c10` | full | one field per condition |
| SWC 3.2.2 | RIF-Simple-model, satisfaction of a condition formula | `IsSimpleModel`, `SatCond` | full | |
| SWC 3.2.2 | RIF-RDF-, RIF-RDFS-, RIF-D-models and satisfiability | `Regime`, `RegimeOK`, `IsRegimeModel`, `Satisfiable` | full | relative to the regime parameters |
| SWC 3.2.3 | Entailment of graphs and of condition formulas for Simple, RDF, RDFS, D | `EntailsGraph`, `EntailsCond` | full | |
| SWC 4.1 | DL-frame, DL-class membership, DL-subclass formulas | `isDLFrame`, `isDLMem`, `isDLSub`, `dl_frame_example`, `dl_frame_negative` | full | |
| SWC 4.1 | DL-condition, DL-document formula | `isDLCondition`, `isDLDocument` | full | RIF-BLD syntax of R assumed |
| SWC 4.1 | RIF-OWL DL-combination `<R, O>` | `DLCombination`, `OWLOntology` | simplified | ontologies abstract |
| SWC 4.1.1 | DL-safe variable, DL-safe and weakly DL-safe rules and combinations | `varDLSafe`, `ruleDLSafe`, `ruleWeaklyDLSafe`, `combDLSafe`, `combWeaklyDLSafe`, `dl_safe_example` | full | occurrence in O is a parameter `inO` |
| SWC 4.1.2 | OWL 2 datatype with facets; OWL 2 datatype map without rdfs:Literal | `OWLDatatype`, `IsOWL2DatatypeMap` | simplified | the OWL 2 datatype list is a parameter |
| SWC 4.2.1 | OWL 2 RDF-Based interpretation | `Regimes.IsOWLRDFBased` | parameter | |
| SWC 4.2.1 | RIF-OWL RDF-Based model, satisfiability and entailment | `Regime.owlRDFBased`, `EntailsOWLRDFBasedGraph` | full | |
| SWC 4.2.2.1 | dl-semantic structure (IC', modified Iframe, Isub, Iisa) | `DlSide` | simplified | bag sets as lists; other parts "as in RIF" summarised by `models`/`holds` |
| SWC 4.2.2.1 | Modified term mapping for frames, subclass, membership | `dlEval` | full | other term kinds via parameter `evOther` |
| SWC 4.2.2.1 | dl-semantic multi-structure model of a DL-document | `DlSide.models` | parameter | |
| SWC 4.2.2.2 | OWL 2 Direct interpretation and model of an ontology | `DirectInterp` | parameter | OWL 2 Direct Semantics is another specification |
| SWC 4.2.2.2 | Common-RIF-OWL Direct-interpretation, conditions 1-10 | `CommonRifOwlDirect.c1` ... `c10` | full | |
| SWC 4.2.2.2 | RIF-OWL Direct-model, satisfiability, entailment of DL-conditions and ontologies | `IsDirectModel`, `DirectSatisfiable`, `DirectEntailsCond`, `DirectEntailsOnt` | full | |
| SWC 4.2.2.2 | Examples of unsatisfiable combinations | `direct_example1`, `direct_example2`, `direct_example3` | full | OWL Direct facts as hypotheses |
| SWC 5 | Import directives with profiles; which semantics a profile selects | `Profile`, `Profile.regime` | full | |
| SWC 5.1.1 | Specific profiles, their IRIs, DL profiles | `Profile.iri`, `Profile.ofIRI`, `Profile.isSpecific`, `Profile.isDL` | full | |
| SWC 5.1.1 | Profile order (Simple < RDF < RDFS < D < OWL RDF-Based; OWL Direct < OWL RDF-Based) | `Profile.lower`, `highest`, `profile_order` | full | |
| SWC 5.1.2 | Generic profile | `Profile.generic`, `ImportOutcome.mayInterpret` | full | |
| SWC 5.2 | Interpretation of profiles (reject rules, highest profile, DL profiles) | `interpretImports`, `ImportFacts`, `interpret_examples` | full | the graph facts tested are inputs |
| SWC 6 | Standard RDF graphs and combinations | `StandardGraph`, `StandardComb` | full | |
| SWC 6 | List-safe graphs and documents | `ListSafeGraph`, `ListSafeDoc` | full | safeness of RIF-Core is a parameter |
| SWC 6 | Conformant consumers (entailment preserved through μ) | `ConformantPConsumer` | simplified | generic over the input sets |
| SWC 9 | merge of documents and formulas | `merge` | full | |
| SWC 9.1.1 | Mapping RDF symbols to RIF (table) | `trSym`, `trTriple_example` | full | new constants for ill-typed literals are a parameter |
| SWC 9.1.2 | tr of triples, sk, trR, trQ | `trTriple`, `sk`, `trR`, `trQ` | full | |
| SWC 9.1.3 | RSimple and the Simple embedding theorem | `RSimple`, `ClaimSimpleGraph`, `ClaimSimpleCond` | full | theorem stated, not proved |
| SWC 9.1.4 | RRDF and the RDF embedding theorem | `RRDFrules`, `RRDF` | simplified | axiomatic triples as input list; theorem not stated as a Prop |
| SWC 9.1.5 | RRDFS and the RDFS embedding theorem | `RRDFSrules`, `RRDFS` | simplified | same |
| SWC 9.2.1 | Embedding DL-documents into BLD (`tr`) and its lemma | `trDL`, `trDL_type_mem` | simplified | lemma not stated as a Prop |
| SWC 9.2.2.1 | Normalisation of OWL 2 RL (trN) | (none) | omitted | needs the OWL 2 structural syntax |
| SWC 9.2.2.2 | ROWL-Direct(V,R) rules (i)-(xi) | `ROWLDirect` | full | vocabulary lists as input |
| SWC 9.2.2.2 | trO of normalised OWL 2 RL axioms, embedding lemma and theorems | (none) | omitted | needs the OWL 2 structural syntax |

## Validation

- FLD syntax: Example 1 terms (positional, open list, aggregate with its free-variable condition, `rfl`); schema instantiation, well-formedness and an incoherent schema pair; Example 2 signatures (`p_wf`, `q_a_not_wf`, `closure_flight_atomic`); directive order of Example 4 accepted and a wrong order rejected (`decide`).
- FLD semantics: Boolean and three-valued truth lattices; empty And is t, empty Or is f; named arguments in any order are equal (`named_order_tautology`); duplicate frame slots; the 3.3 datatype tautologies (`decimal_tautology`, `string_inequality`); Herbrand equality iff same value; RIF-1 model side (`fld_value_invariant`).
- SWC: the uncle example through conditions 4 and 5 (`uncle_example`); the three unsatisfiable RIF-OWL Direct examples of 4.2.2.2; DL-frame and DL-safety tests (`decide`); profile order and 5.2 outcomes (`decide`); the triple embedding of 9.1.2 (`rfl`); DL embedding maps frames with rdf:type and memberships alike.
- Compile: each part with `lake env lean -j 1` to `.olean`, then the top file; zero errors.

## Stated claims not proved

- SWC 9.1.3 Simple embedding theorem, both halves (`ClaimSimpleGraph`, `ClaimSimpleCond`), stated with RIF-BLD entailment as parameter.
- SWC 9.1.4 RDF and 9.1.5 RDFS embedding theorems; 9.2.1 lemma that tr preserves dl-entailment; 9.2.2.2 Normalized Combination Embedding Lemma and the two OWL 2 RL theorems: in prose only (they need trN/trO, omitted).
- FLD 3.9 remark that entailment with classical intended structures is first-order entailment: `classicalIntended` defined, no theorem.

## Observations

Each: quote, choice made, earlier audit or new.

1. FLD 2.4 "a constraint ... `:- ψ`" vs. the rule signature requiring two arguments: with the coherent signature set as written, `:- ψ` (one argument) is not well-formed (`constraint_not_wf`). Choice: kept as written. New.
2. FLD 2.4/3.4: `f()` is both a positional and a named-argument term, interpreted by IF and INF respectively, which may differ (`empty_args_two_readings`). Choice: two constructors. New.
3. FLD 3.4 aggregates: "I*(τ) = t" mixes D and TV, and Sbag has no multiplicity, so duplicate values (the salaries/avg example) count once (`aggrS_first_determines`). Choice: values as list from Sset. Possible new defect.
4. FLD 3.7 remote terms: "IÎ(φ) to be JÎ(ψ)" evaluates ψ with J's own assignment, so a quantifier around `ψ@r` (Example 4 style) does not reach ψ's variables (`remote_ignores_outer_vars`). Choice: as written. Possible new defect.
5. FLD 3.7 "ground terms ... have the same meaning in all structures" fails: only IC is common, IF/Iframe etc. may differ (`ground_terms_not_common`). Choice: as written. New.
6. FLD 3.7 renaming Îren is not required injective or apart from other documents' locals, and is applied to groups though typed on documents. Choice: no extra conditions. New.
7. FLD 3.9: the entailment definition does not say intended for which formula, and writes "J ∈ Î" for "J ∈ Îset"; 3.7 Models has typo "I'". Choice: intended for the premise. New (editorial).
8. FLD 9: "minimal" uses ≤ without strictness, so with two equal-fact Herbrand twins no model is minimal (`minimal_fails_with_twin`). Choice: as written. New.
9. FLD editorial: "Itrue" for Itruth; "mysig1 < mysig1"; "http:cde"; Example 3 prefix "http://http://"; Herbrand domain definition circular; 2.8 gives no well-formedness clause for list terms (handled by list signatures). New (editorial).
10. FLD 3.6: "rule implications are always two-valued" does not follow; only t or <t are fixed. Choice: as written. New.
11. SWC 5 vs 5.2: 5 says OWL Direct imports "must" use the Direct notions, 5.2 takes the highest profile, and OWL Direct < OWL RDF-Based (`direct_vs_highest`). Choice: 5.2 algorithm. Possible new defect.
12. SWC 3.2.1.3 condition 10 with Ilist injective forces rdf:first to be functional on list nodes, so `_:l rdf:first 1, 2; rdf:rest rdf:nil` has no common interpretation though RDF-satisfiable (`first_functional`); condition 9 is implied by 10. Choice: as written. New.
13. SWC 9.1.1 plain literals map to xs:string while Table 1 uses rdf:PlainLiteral, and no condition links IL/plain literals to IC, so `"abc"` vs `"abc"^^xs:string` relies on meta-level identification. Choice: `PL` component free. New.
14. SWC 9.1.3 first half omits RSimple; "C=<R, RSimple,{S}>" typo. Choice: printed form. Already in earlier audit (rejected candidate in `audit/semweb/rif.md`).
15. SWC 9.2.2.2 proof cites conditions 9 and 15 that do not exist; ROWL-Direct(V) vs ROWL-Direct(V,R); 4.2.2.2 "DP mapping from object properties"; conditions 3 and 8 both define C(c); dl-semantic Iframe on sets of bags garbled. Choice: follow the definitions. New (editorial).
