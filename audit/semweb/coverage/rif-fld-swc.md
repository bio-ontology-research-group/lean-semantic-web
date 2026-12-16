# RIF Framework for Logic Dialects and RIF RDF and OWL Compatibility (Second Edition): Lean translation coverage

## Documents

- RIF Framework for Logic Dialects (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-fld/ (dated URL http://www.w3.org/TR/2013/REC-rif-fld-20130205/; fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/rif-fld-swc/src/fld.html`, text `fld.txt`). Scope: Sections 2-5 and Appendices 8 (XML Schema) and 9 (Herbrand). (The first pass left Section 4 and Appendix 8 out; the completion pass added them.)
- RIF RDF and OWL Compatibility (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-rdf-owl/ (saved as `src/swc.html`, text `swc.txt`). Scope: Sections 3-6 and the informative Appendix 9.
- Sources fetched in the completion pass for transcription: RDF Semantics, W3C Recommendation 10 February 2004, https://www.w3.org/TR/2004/REC-rdf-mt-20040210/ (saved `src/rdf-mt.html`, text `rdf-mt.txt`; §3.1 and §4.1 axiomatic triples); OWL 2 Web Ontology Language Structural Specification and Functional-Style Syntax (Second Edition), W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-syntax/ (saved `src/owl2-syntax.html`, text `owl2-syntax.txt`; §4 datatype map, functional syntax of the constructs used in SWC 9.2.2).
- Errata: http://www.w3.org/2001/sw/wiki/RIF_Errata (saved `src/errata2.html`; its one erratum concerns OWL 2 RL in RIF, none concerns FLD or SWC); first-edition pointer page saved as `src/errata.html`.
- Delegated to other specifications (parameters): RIF-DTB (lexical spaces, built-ins), RIF-BLD (which RIF semantic structures exist: `rifOK`, `dlOK`), RDF Semantics (RDF, RDFS, D interpretations), OWL 2 RDF-Based and Direct Semantics (`Regimes.IsOWLRDFBased`, `DirectInterp.modelOf`), OWL 2 Structural Specification (ontologies abstract), RFC 3987, document retrieval.
- Lean: `Owl2Verify/SemWeb/Full/RifFldSwc.lean` importing `Owl2Verify/SemWeb/Full/RifFldSwc/{FldSyntax,FldEbnf,FldXml,FldSemantics,Swc,SwcEmbed}.lean` (namespaces `Owl2Verify.SemWeb.Full.RifFldSwc.Fld`, `...Fld.Ebnf`, `...Fld.Xml` and `...RifFldSwc.Swc`). Earlier fragment: `Owl2Verify/SemWeb/Rif.lean`, report `audit/semweb/rif.md` (not edited; finding RIF-1's model-theory side restated as `Fld.fld_value_invariant`).

## Summary

- 124 rows: 107 full, 9 simplified, 8 parameter, 0 omitted, 0 informative.
- 6,148 lines of Lean (FldSyntax 1,184; FldEbnf 1,240; FldXml 650; FldSemantics 1,103; Swc 1,103; SwcEmbed 801; Gaps 48; top file 19).
- 104 theorems, 0 `example`s; all checked with `#print axioms` (only `propext`, `Classical.choice`, `Quot.sound`).
- Three most important limits:
  1. The RIF side of the RDF and OWL combinations is a view (`RifSide`, `DlSide`) with the judgements "is a model of R" and "TVal(φ)=t" as fields; which views come from RIF-BLD multi-structures is a parameter. `RifSide.ofFld` builds the view of an FLD multi-structure but no theorem ties the two.
  2. RDF, RDFS, D, OWL 2 RDF-Based and OWL 2 Direct semantics are parameters, so the RDF/OWL-side entailments are only as strong as the hypotheses supplied (the Direct examples assume IR and LV disjoint etc.).
  3. The appendix embedding theorems are stated as `Prop`s and not proved. The OWL 2 side of 9.2.2 is a functional-syntax fragment with the constructs the two tables mention, linked to the abstract ontologies of the Direct Semantics by a parameter `ontOf`.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| FLD 2.1 | Dialect syntax as specialisation of FLD (fix signatures, connectives, quantifiers, aggregates, symbol spaces, term kinds) | `Fld.DialectSyntax`, `Fld.InLanguage` | simplified | a dialect is a record of choices plus a membership predicate; the prose list of what may be specialised is not checked item by item |
| FLD 2.2 | Alphabet: constants, variables, argument names, connectives, quantifiers, aggregate functions, auxiliary symbols, extension points | `Fld.Alphabet`, `Connective`, `Quantifier`, `AggrFunc`, `AggrSym`, `LogSym` | full | extension points as types `NewConn`, `NewQuant`, `NewAggr`, `NewTermKind` |
| FLD 2.2 | "Const, Var, ArgNames ... countably infinite, pairwise disjoint" | `Alphabet.CountablyInfinite`, `Fld.Symbol`, `symbols_pairwise_disjoint` (Gaps) | full | Countably infinite is an injection from `Nat` and one into `Nat` for each of the three sets (equivalent to a bijection by Cantor-Schröder-Bernstein); pairwise disjointness is stated for the kind-tagged symbols. |
| FLD 2.2 | Quantifier variables: `Exists ?V1 ... ?Vn`, `Forall ...` and new quantifiers with variables | `Quantifier.WF`, `Quantifier.boundVars`, `newQuantVars` | full | |
| FLD 2.3 | Symbol spaces: identifier, lexical space, constants `"lit"^^space`, `rif:iri`, `rif:local` | `Fld.SymbolSpaces`, `RConst`, `RS` helpers | simplified | lexical spaces and IRI syntax (RFC 3987) are parameters (`lexical`, `isAbsIRI`) |
| FLD 2.3 | Shortcuts for constants, Base and Prefix expansion | `Directive.base`, `Directive.prefix`, `prefix_names`, `Ebnf.Const.expand`, `Ebnf.Env`, `ex3_shortcuts` | full | completion pass: shortcuts (`<iri>`, `pfx:local`, `_local`, numerals, strings) expanded to `"lit"^^space`; resolution of a relative IRI against Base (RFC 3986) is the parameter `resolve` |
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
| FLD 2.10 | EBNF grammar of the presentation syntax (conditions, annotations, rules/groups, documents with Dialect, Base, Prefix, Import, Module) | `Fld.Ebnf` (`Tok`, derivation types `Formula`, `Termula`, `Uniterm`, `Aggregate`, `ModRef`, `Document`, ...; parser `pTermula`, `parseDocument`; `recognisesDocument_sound`, ...) | full | completion pass; text tokenised by hand; the recogniser is proved sound (a `true` gives a derivation with the input as yield), its completeness is only tested |
| FLD 2.10 | Derivations denote abstract terms and documents | `Termula.toTerm`, `Document.toFld`, `ex1_pos_abstract`, `ex3_abstract`, `ex4_abstract` | full | completion pass (new row) |
| FLD 3.1 | Semantics of a dialect as specialisation (choice of truth values, datatypes, intended models) | `SemLang`, `DialectSem` | full | |
| FLD 3.2 | Truth values: set TV, truth order ≤t (partial order with lub/glb, complete lattice of finite sets), f and t extremes, negation anti-monotone and involutive | `TruthValues` | full | |
| FLD 3.2 | Two-valued and three-valued examples | `TwoValued`, `ThreeValued`, `TV3.rank_inj` | full | |
| FLD 3.3 | Datatype: identifier, lexical space, value space, lexical-to-value map | `Fld.Datatype` | full | |
| FLD 3.3 | Examples `1.2 = 1.20`, `"abc" ≠ "abcd"` | `decimal_tautology`, `string_inequality` (toy datatypes) | full | |
| FLD 3.4 | Semantic structure components IC, IV, IF, INF, Ilist, Itail, Iframe, Isub, Iisa, I=, Iexternal, Iconnective, Itruth, new-term mappings | `Interp` | full | |
| FLD 3.4 | Ilist injective, disjoint from other values; Itail conditions | `StructConds.ilist_inj`, `ilist_disj`, `itail` | full | |
| FLD 3.4 | INF and Iframe defined on bags (order of arguments irrelevant) | `StructConds.INF_bag`, `Iframe_bag`, `named_order_tautology`, `frame_duplicate` | full | Bags are lists with the condition that INF and Iframe give the same value on permutations of their argument (a bag is a list up to permutation). |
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
| FLD 3.7 | Renaming of local constants (`Îren`) | `IsRenaming`, `MultiStruct.ren_ok` | full | Translated as written: a function on documents that renames some rif:local constants consistently into rif:local constants (`Document.mapConst`); injectivity and apartness are not in the text (Observation 6). |
| FLD 3.7 | Semantic multi-structure (Îset, adorned structures, common IC except locals) | `MultiStruct`, `MultiStruct.OK` | full | |
| FLD 3.7 | Remote term value `IÎ(φ@r)` | `evF` (remote case), `remote_ignores_outer_vars` | full | indeterminate value parameter `Iindet` |
| FLD 3.7 | TVal of groups and documents (import closure) | `tvGroup`, `tvItems`, `tvDoc`, `MultiStruct.Models` | full | |
| FLD 3.8 | Intended semantic multi-structures (dialect-defined) | `DialectSem.Intended`, `classicalIntended` | parameter | as the brief requires |
| FLD 3.9 | Logical entailment φ \|= ψ relative to intended structures (documents, terms) | `EntailsDocDoc`, `EntailsTermTerm`, `EntailsDocTerm` | full | |
| FLD 4 | XML serialisation framework: element trees, tags of 4.1 | `Fld.Xml.XNode` | full | completion pass; namespaces and entities outside the model (entities taken as expanded) |
| FLD 4 | Definition: specialisation of the FLD schema to a dialect schema | `SpecialisesSchema` | full | completion pass (new row) |
| FLD 4 | Definition: valid XML document in RIF-FLD | `ValidDoc` | full | completion pass (new row) |
| FLD 4 | Definitions: admissible XML document in RIF-FLD and in a dialect | `Admissible`, `AdmissibleIn` | full | completion pass (new row) |
| FLD 4 | Dialect mappings must restrict χfld | `RestrictsChi` | full | completion pass (new row) |
| FLD 4.2.1 | χfld for terms and formulas (table, every row incl. aggregates, lists, External, Remote, named arguments) | `chiFormula`, `chiTermula`, `chiAtomic`, `chiExpric`, `chiUniterm`, `chiFrame`, `chiList`, `chiAggregate`, `chiVar`, `chiVarAsPrinted` | full | completion pass (new row); variable row follows 4.2.2 (`<Var>`), printed row kept as `chiVarAsPrinted` (Obs. 17) |
| FLD 4.2.2 | χfld for annotations, groups, documents, Import and Module directives | `chiMeta`, `chiGroup`, `chiDocument` | full | completion pass (new row) |
| FLD 5 | Dialect-to-dialect semantics preservation, conformant consumer and producer | `IsDTEFormula`, `SemanticsPreserving`, `ConformantConsumer`, `ConformantProducer` | simplified | translation and entailments abstract |
| FLD 8 | XML Schema, Baseline module (FORMULA, TERMULA, ATOMIC, TERM, EXPRIC, IRIMETA groups, every element and attribute) | `XT`, `G.members`, `XT.content`, `XT.attrs`, `valid` | full | completion pass; content models as regular particles; types per (element, context) pair; xs:anyURI taken as any string |
| FLD 8 | XML Schema, Skyline module (Document, directive, Import, Module, payload, Group, sentence, Implies, redefined FORMULA/TERMULA) | `XT.content` (Skyline part) | full | completion pass (new row) |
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
| SWC 4.1 | RIF-OWL DL-combination `<R, O>` | `DLCombination`, `DLCombinationP`, `OWLOntology` | parameter | The OWL 2 ontologies and the OWL 2 DL restrictions on them (OWL 2 Structural Specification) are the arguments `Ont` and `isDLOntology` of `DLCombinationP`; `DLCombination` is the instance with placeholder ontologies. |
| SWC 4.1.1 | DL-safe variable, DL-safe and weakly DL-safe rules and combinations | `varDLSafe`, `ruleDLSafe`, `ruleWeaklyDLSafe`, `combDLSafe`, `combWeaklyDLSafe`, `dl_safe_example` | full | occurrence in O is a parameter `inO` |
| SWC 4.1.2 | OWL 2 datatype with facets; OWL 2 datatype map without rdfs:Literal | `OWLDatatype`, `IsOWL2DatatypeMap`, `owl2DatatypeIRIs`, `IsOWL2DatatypeMapStd`, `owl2Datatypes_count` | full | completion pass: the 33 datatype IRIs of OWL 2 Structural Specification §4 transcribed; value spaces and facets belong to the cited specifications |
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
| SWC 9.1.3 | Simple satisfiability theorem | `ClaimSimpleSat` | full | completion pass (new row); stated, not proved |
| SWC 9.1.4 | RRDF and the RDF embedding theorem | `RRDFrules`, `RRDF`, `RRDFfin`, `ClaimRDF`, `ClaimRDFSat`, `RRDFfin_has_type_fact` | full | completion pass: built from the transcribed finite-axiomatic triples; theorems stated, not proved; XML literals of VTL and the DTB guard list (elided in the text) are inputs |
| SWC 9.1.4 | RDF axiomatic triples (RDF Semantics §3.1) and RDF finite-axiomatic triples | `rdfAxiomaticBase`, `rdfAxiomaticMem`, `IsRDFAxiomatic`, `rdfFiniteAxiomatic`, `FreshIndex`, `rdfFiniteAxiomatic_sub` | full | completion pass (new row) |
| SWC 9.1.5 | RRDFS and the RDFS embedding theorem | `RRDFSrules`, `RRDFS`, `RRDFSfin`, `ClaimRDFS`, `ClaimRDFSSat`, `rule_counts` | full | completion pass; theorems stated, not proved |
| SWC 9.1.5 | RDFS axiomatic triples (RDF Semantics §4.1) and RDFS finite-axiomatic triples | `rdfsAxiomaticBase`, `rdfsAxiomaticMem`, `IsRDFSAxiomatic`, `rdfsFiniteAxiomatic` | full | completion pass (new row) |
| SWC 9.2.1 | Embedding DL-documents into BLD (`tr`) and its lemma | `trDL`, `trDLGroup`, `trDLDoc`, `trDL_type_mem`, `trDLDoc_directives` | full | completion pass: groups and documents added |
| SWC 9.2.1 | dl-entailment and the DL-document formula lemma | `DlEntails`, `ClaimDLDocLemma` | full | completion pass (new row); stated, not proved |
| SWC 9.2.2 | Simplified OWL 2 RL ontologies in functional syntax | `CE`, `PE`, `Ind`, `Axiom`, `Ontology` | simplified | completion pass (new row): only the constructs the two tables use; the OWL 2 RL syntactic restrictions are not checked |
| SWC 9.2.2.1 | Normalisation of OWL 2 RL (trN), rows 1-34 | `trN`, `trNAx`, `Reading`, `trN_row2`, `trN_rows5_6`, `trN_row29`, `trN_row15_printed` | full | completion pass; `Reading.printed` / `.repaired` for the rows with typos (Obs. 21) |
| SWC 9.2.2.1 | Normalization Lemma | `ClaimNormalizationLemma` | full | completion pass (new row); stated, not proved |
| SWC 9.2.2.2 | ROWL-Direct(V,R) rules (i)-(xi) | `ROWLDirect` | full | vocabulary lists as input |
| SWC 9.2.2.2 | trO of normalised OWL 2 RL axioms, rows 1-27 with 3a, 4a, 5a | `trO`, `trOAx`, `trOSub`, `trOC`, `trOP`, `trO_row3a_repaired`, `trO_row3a_printed`, `trO_row3_printed_tautology`, `trO_row18`, `trO_trN_pipeline` | full | completion pass; printed and repaired readings (Obs. 22) |
| SWC 9.2.2.2 | Normalized ontology; R' (memberships as rdf:type frames) | `Normalized`, `memToFrameT`, `memToFrameDoc` | full | completion pass (new row) |
| SWC 9.2.2.2 | Normalized Combination Embedding Lemma and the two OWL 2 RL theorems (entailment, satisfiability) | `ClaimNormalizedEmbedding`, `ClaimOWLRLEntailment`, `ClaimOWLRLSatisfiable`, `combOf`, `ROWLDirectDoc` | full | completion pass (new row); stated, not proved |

## Validation

- FLD syntax: Example 1 terms (positional, open list, aggregate with its free-variable condition, `rfl`); schema instantiation, well-formedness and an incoherent schema pair; Example 2 signatures (`p_wf`, `q_a_not_wf`, `closure_flight_atomic`); directive order of Example 4 accepted and a wrong order rejected (`decide`).
- FLD semantics: Boolean and three-valued truth lattices; empty And is t, empty Or is f; named arguments in any order are equal (`named_order_tautology`); duplicate frame slots; the 3.3 datatype tautologies (`decimal_tautology`, `string_inequality`); Herbrand equality iff same value; RIF-1 model side (`fld_value_invariant`).
- SWC: the uncle example through conditions 4 and 5 (`uncle_example`); the three unsatisfiable RIF-OWL Direct examples of 4.2.2.2; DL-frame and DL-safety tests (`decide`); profile order and 5.2 outcomes (`decide`); the triple embedding of 9.1.2 (`rfl`); DL embedding maps frames with rdf:type and memberships alike.
- Completion pass, EBNF (by hand-tokenised text, `decide`): every term form of Example 1 recognised (positional, named, frames, lists, classification, External, formula terms, aggregates, remote terms) and three of them shown to denote the abstract terms of §2.4 (`rfl`); Examples 3 and 4 recognised as documents, with their directives and shortcut expansion; wrong directive order and lists in formula position rejected.
- Completion pass, XML: Example 5 transcribed; valid against the schema once `xml:base` is removed (`example5_valid_without_base`); χfld of Example 3 equals Example 5 except for the two annotation differences of Obs. 20 (`chi_example3_is_example5_up_to_ids`, `chi_example3_not_example5_as_printed`); χfld(Example 3) valid; χfld(Example 4) invalid and valid without its directives; aggregate without grouping variables and `List()` invalid; printed variable row invalid.
- Completion pass, SWC appendix: trN rows 2, 5, 6, 15, 29, 32 on small ontologies; trO rows 3, 3a (both readings), 18 (`rfl`); the trN-then-trO pipeline on a three-axiom ontology; the finite-axiomatic triples are axiomatic (proof); RRDF contains `rdf:type rdf:type rdf:Property`; 33 distinct OWL 2 datatype IRIs.
- Compile: each part with `lake env lean -j 1` to `.olean` in the order FldSyntax, FldEbnf, FldXml, FldSemantics, Swc, SwcEmbed, then the top file; zero errors.

## Stated claims not proved

- SWC 9.1.3 Simple embedding theorem, both halves (`ClaimSimpleGraph`, `ClaimSimpleCond`), stated with RIF-BLD entailment as parameter.
- SWC 9.1.3 satisfiability theorem (`ClaimSimpleSat`); 9.1.4 RDF and 9.1.5 RDFS embedding and satisfiability theorems (`ClaimRDF`, `ClaimRDFSat`, `ClaimRDFS`, `ClaimRDFSSat`); 9.2.1 DL-document formula lemma (`ClaimDLDocLemma`); 9.2.2.1 Normalization Lemma (`ClaimNormalizationLemma`); 9.2.2.2 Normalized Combination Embedding Lemma and the two OWL 2 RL theorems (`ClaimNormalizedEmbedding`, `ClaimOWLRLEntailment`, `ClaimOWLRLSatisfiable`). All stated as `Prop`s in the completion pass, none proved.
- FLD 3.9 remark that entailment with classical intended structures is first-order entailment: `classicalIntended` defined, no theorem.

## Observations

Each: quote, choice made, earlier audit or new.

1. FLD 2.4 "a constraint ... `:- ψ`" vs. the rule signature requiring two arguments: with the coherent signature set as written, `:- ψ` (one argument) is not well-formed (`constraint_not_wf`). Choice: kept as written. New. Review (NRULE-26): W.
2. FLD 2.4/3.4: `f()` is both a positional and a named-argument term, interpreted by IF and INF respectively, which may differ (`empty_args_two_readings`). Choice: two constructors. New. Review (NRULE-27): W.
3. FLD 3.4 aggregates: "I*(τ) = t" mixes D and TV, and Sbag has no multiplicity, so duplicate values (the salaries/avg example) count once (`aggrS_first_determines`). Choice: values as list from Sset. Possible new defect. Review (NRULE-28): N, confirmed normative.
4. FLD 3.7 remote terms: "IÎ(φ) to be JÎ(ψ)" evaluates ψ with J's own assignment, so a quantifier around `ψ@r` (Example 4 style) does not reach ψ's variables (`remote_ignores_outer_vars`). Choice: as written. Possible new defect. Review (NRULE-29): N, confirmed normative.
5. FLD 3.7 "ground terms ... have the same meaning in all structures" fails: only IC is common, IF/Iframe etc. may differ (`ground_terms_not_common`). Choice: as written. New. Review (NRULE-30): W.
6. FLD 3.7 renaming Îren is not required injective or apart from other documents' locals, and is applied to groups though typed on documents. Choice: no extra conditions. New. Review (NRULE-31): W.
7. FLD 3.9: the entailment definition does not say intended for which formula, and writes "J ∈ Î" for "J ∈ Îset"; 3.7 Models has typo "I'". Choice: intended for the premise. New (editorial). Review (NRULE-32): W editorial.
8. FLD 9: "minimal" uses ≤ without strictness, so with two equal-fact Herbrand twins no model is minimal (`minimal_fails_with_twin`). Choice: as written. New. Review (NRULE-33): W.
9. FLD editorial: "Itrue" for Itruth; "mysig1 < mysig1"; "http:cde"; Example 3 prefix "http://http://"; Herbrand domain definition circular; 2.8 gives no well-formedness clause for list terms (handled by list signatures). New (editorial). Review (NRULE-34): W typo.
10. FLD 3.6: "rule implications are always two-valued" does not follow; only t or <t are fixed. Choice: as written. New. Review (NRULE-35): W.
11. SWC 5 vs 5.2: 5 says OWL Direct imports "must" use the Direct notions, 5.2 takes the highest profile, and OWL Direct < OWL RDF-Based (`direct_vs_highest`). Choice: 5.2 algorithm. Possible new defect. Review (NRULE-36): W, not tested.
12. SWC 3.2.1.3 condition 10 with Ilist injective forces rdf:first to be functional on list nodes, so `_:l rdf:first 1, 2; rdf:rest rdf:nil` has no common interpretation though RDF-satisfiable (`first_functional`); condition 9 is implied by 10. Choice: as written. New. Review (NRULE-37): W, not tested.
13. SWC 9.1.1 plain literals map to xs:string while Table 1 uses rdf:PlainLiteral, and no condition links IL/plain literals to IC, so `"abc"` vs `"abc"^^xs:string` relies on meta-level identification. Choice: `PL` component free. New. Review (NRULE-38): W.
14. SWC 9.1.3 first half omits RSimple; "C=<R, RSimple,{S}>" typo. Choice: printed form. Already in earlier audit (rejected candidate in `audit/semweb/rif.md`). Review (NRULE-39): A, already audited.
15. SWC 9.2.2.2 proof cites conditions 9 and 15 that do not exist; ROWL-Direct(V) vs ROWL-Direct(V,R); 4.2.2.2 "DP mapping from object properties"; conditions 3 and 8 both define C(c); dl-semantic Iframe on sets of bags garbled. Choice: follow the definitions. New (editorial). Review (NRULE-40): W editorial.
16. FLD 2.10 vs Example 1: named arguments are `Name '->' TERMULA` with `Name ::= NCName | '"' UNICODESTRING '"'`, but Example 1 writes argument names as constants (`"http://example.com/age"^^rif:iri->?X`), so the printed term is not derivable (`ex1_named_first_arg`, `ex1_named_as_printed_not_recognised`); the External example `External(pred:numeric-greater-than(?diffdays 10)))` has one `)` too many (`ex1_external_recognised`); the aggregate examples write `avg`, `count` while the terminals are `'Avg'`, `'Count'`. Choice: grammar as written, examples tokenised with names as NCNames and capitalised aggregate keywords. New (editorial; the EBNF section is normative for the presentation syntax). Review (2nd round): CONFIRMED-NARROW, XRULE-16 (examples; the semantics section also writes `avg`, `count`).
17. FLD 4.2.1 variable row: "?name1 ... `<Name>χbld(name1)</Name>`" while 4.2.2, Example 5 and the schema use `<Var>`; "χbld" is used for χfld throughout the rows with names. Choice: `<Var>` (`chiVar`), printed row kept as `chiVarAsPrinted`, which the schema rejects (`chi_var_row`). New (editorial). Review (2nd round): CONFIRMED-NARROW, XRULE-17 (typo; libxml2, Xerces-J and the JDK validator reject the printed row).
18. FLD 4.2.2 directive rows vs Appendix 8 Skyline: the table maps `Import(...)` to `<directive><Import>...</Import></directive>` and `Module(name loc)` to `<Module><internal>χfld(name)</internal><location>..</location></Module>`, while the schema requires `<directive><DIRECTIVE-IMPORT><Import>` / `<DIRECTIVE-MODULE><Module>` and a `Const` or `Expr` directly in `Module` (no `internal`). So the χfld image of Example 4 is not valid and by the §4 definition not admissible (`chi_example4_not_valid`, `chi_example4_group_valid`). Choice: table and schema both as printed. Possible new defect. Review (2nd round): CONFIRMED-NORMATIVE, XRULE-18 (three validators reject the table form and accept the schema form).
19. FLD 4.2.1 and Appendix 8: the aggregate row allows m ≥ 0 grouping variables ("`AGGRFUNC{?V[?X1 ... ?Xm] | φ}`", EBNF `('[' Var+ ']')?`), but the schema declares `<xs:element ref="declare" minOccurs="2" maxOccurs="unbounded"/>`, so an aggregate without grouping variables maps to an invalid document; likewise `List()` maps to an empty `<items>` while `items` requires at least one TERM (`chi_aggregate_list_not_valid`). Choice: both as printed. Possible new defect. Review (2nd round): CONFIRMED-NORMATIVE for the aggregate part, CONFIRMED-NARROW for the list part, XRULE-19 (the schema accepts `<List/>`, so only the table's printed image of `List()` is invalid, not the construct).
20. FLD 4 Example 5: the start tag `<Document xml:base="..."> dialect="FOL">` closes after `xml:base`; the printed text is well-formed XML (corrected after review XRULE-20; the first version called it malformed), but ` dialect="FOL">` is then character content of `Document`, which has element-only content, and there is no `dialect` attribute (`example5Literal`, `example5_literal_text_invalid`); the example also declares no `xmlns` for the RIF namespace (not represented: the Lean element trees have local names only); `xml:base` is not declared on `Document`, so the example is not schema-valid even with the start tag read as intended (`example5_xmlbase_not_declared`, `example5_valid_without_base`); two `<args>` lack `ordered="yes"`; the outer annotation `(* <assertions> ... *)` loses its `<id>` and the inner `(* <facts> *)` becomes `<meta><Frame><object>facts</object></Frame></meta>` instead of `<id>` as the 4.2.2 table gives (`chi_example3_is_example5_up_to_ids`, `chi_example3_not_example5_as_printed`). Choice: for the comparisons the start tag is read as intended, `xml:base` plus a `dialect` attribute (`example5`); comparison modulo `ordered`/`xml:base`. New (editorial). Review (2nd round): CONFIRMED-NARROW, XRULE-20 (example; the "malformed" claim corrected as above; the published `Hamlet.rif` is a corrected, valid copy).
21. SWC 9.2.2.1 normalisation table: row 3 prints `SubClassOf(subClassExpression1 ObjectComplementOf(subClassExpression1))` (second should be 2); row 10 writes `PropertyExpression1`, `PropertyExpressionm-1`, `PropertyExpressionm` where `DataPropertyExpression1`, `DataPropertyExpressionm-1`, `DataPropertyExpressionm` are meant; row 15 maps `DataPropertyDomain(DataProperty C)` to `SubClassOf(ObjectSomeValuesFrom(DataProperty owl:Thing) C)`, whose embedding needs the data value to be in `owl:Thing`, which ROWL-Direct makes an error together with `rdfs:Literal`, so the domain axiom never fires (`trN_row15_printed`); row 29 maps `DifferentIndividuals(I1 ... Im)` to "`DifferentIndividuals(Individual1 Individual2) ... SameIndividual(Individual1 Individualm) ... SameIndividual(Individualm-1 Individualm)`" (`trN_row29`); rows 32 and 34 do not apply trN to their result, leaving `ObjectComplementOf(ObjectHasValue(...))`, for which trO has no row (`trN_row32`); row 2's "`...ObjectIntersectionOf(...)...`" context is unspecified. Choice: `Reading.printed` follows the text, `Reading.repaired` uses DataSomeValuesFrom(dp rdfs:Literal), DifferentIndividuals pairs and trN on rows 32/34; row 2 context = nesting through `AllValuesFrom`. Possible new defect (rows 15, 29, 32/34); editorial otherwise. Review (2nd round): CONFIRMED-NARROW, XRULE-21 (informative appendix; the reviewer re-read rows 15 and 29 only; rows 2, 3, 10, 32 and 34 re-read against the saved text in the second correction pass and confirmed as stated, including that the trO table has no row for `ObjectComplementOf`).
22. SWC 9.2.2.2 trO table: row 3 ends its body with `trO(X, ?yn)`, the head itself, so the rule is a tautology and the axiom has no effect (`trO_row3_printed_tautology`); the change log says "The expression trO(X, ?yn) has been added to the third row, second column; omitting this expression had been an oversight"; row 3a has head `trO(X, ?yn)` with `?yn` unbound and body `trO(subClassExpression1, ?x)` and `trO(X, ?x)` (`trO_row3a_printed`); rows 14 and 25 use `PropertyExpression1` where `PropertyExpression0` (row 14 head) and `PropertyExpressioni` (row 25) are meant; row 10 has a stray `]`. Choice: both readings; repaired drops the head from the body and uses ?x in 3a. Possible new defect (rows 3, 3a). Review (2nd round): CONFIRMED-NARROW, XRULE-22 (informative appendix). The review adds that this is a regression: the Proposed Recommendation of 11 May 2010 had head `trO(X, ?yn)` and a body without it, and the change made for the June 2010 Recommendation added the head atom to the body; the PR also said "If n = 0, ?yn is ?x", which is the repaired reading of 3a.

## Completion pass (December 2026)

Rows moved:
- omitted to full: FLD 2.10 EBNF; FLD 4 (now split into element trees, the three definitions, the dialect restriction, and the two χfld tables); FLD 8 XML Schema (Baseline; Skyline added as a row); SWC 9.2.2.1 trN; SWC 9.2.2.2 trO.
- simplified to full: FLD 2.3 shortcuts and Base/Prefix expansion; SWC 4.1.2 OWL 2 datatype map (33 IRIs transcribed); SWC 9.1.4 RRDF and 9.1.5 RRDFS (axiomatic triples transcribed from RDF Semantics, theorems stated); SWC 9.2.1 (document level and lemma).

Rows added (16): FLD 2.10 derivations to abstract syntax; FLD 4 specialised schema, valid document, admissible documents (FLD and dialect), restriction of χ, χfld table 4.2.1, χfld table 4.2.2; FLD 8 Skyline module; SWC 9.1.3 satisfiability theorem; SWC 9.1.4 and 9.1.5 axiomatic and finite-axiomatic triples (2 rows); SWC 9.2.1 dl-entailment and lemma; SWC 9.2.2 OWL 2 RL functional-syntax fragment; SWC 9.2.2.1 Normalization Lemma; SWC 9.2.2.2 normalized ontology and R'; SWC 9.2.2.2 embedding lemma and theorems. The 9.1.4 and 9.1.5 theorems were added to the existing RRDF and RRDFS rows.

Corrections from review: none of NRULE-26 to NRULE-40 was refuted, so no Lean theorem or row needed changing; each of Observations 1-15 now carries its review verdict. No declaration was renamed or removed. Observations 16-22 are new.

Still simplified (13), and why:
- FLD 2.1 dialect specialisation, FLD 5 conformance: the text lists what a dialect may fix in prose; the records keep those choices but no item-by-item check exists to transcribe.
- FLD 2.2 countability (injections from `Nat`), FLD 2.3 symbol spaces (lexical spaces and IRI syntax belong to RIF-DTB and RFC 3987), FLD 3.4 bags (lists closed under permutation), FLD 3.4 aggregate arithmetic (parameter), FLD 3.7 renaming (the text gives no conditions to add).
- SWC 3.1.3 considered datatypes, 3.2.1.1 RIF side as a view, 4.1 ontologies abstract, 4.2.2.1 dl-semantic structure as a view, 6 consumers: each needs RIF-BLD's or OWL 2 Direct Semantics' model theory, which are other specifications (parameters `rifOK`, `dlOK`, `DirectInterp.modelOf`).
- SWC 9.2.2 functional-syntax fragment: only the constructs the tables use; OWL 2 RL's grammar restrictions are not checked.
Still omitted: none. Parameter rows (7) unchanged: they name other specifications (RIF-DTB built-ins, RDF/RDFS/D and OWL semantics, intended models, new connectives).

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-rules.md` (XRULE-16 to XRULE-22 concern Observations 16 to 22).

Corrections:
- XRULE-20 (Observation 20): the observation called the start tag of Example 5 malformed. It is well-formed: the tag closes after `xml:base` and ` dialect="FOL">` becomes character content. Observation rewritten; the doc comment of `example5Gen` now says the transcription reads the start tag as intended, not literally, and that the missing `xmlns` is not represented. New `example5Literal` (the literal reading) and theorem `example5_literal_text_invalid` (not valid even without `xml:base`, because `Document` has element-only content). `example5`, `example5_valid_without_base`, `example5_xmlbase_not_declared` keep their names and statements.
- XRULE-21 (Observation 21): the reviewer re-read rows 15 and 29 only. Rows 2, 3, 10, 32 and 34 were re-read here against the saved SWC text and confirmed; the wording for row 10 was made precise (`PropertyExpression1` etc. where `DataPropertyExpression1` etc. are meant).
- XRULE-22 (Observation 22): the review's evidence that row 3 is a regression from the May 2010 Proposed Recommendation added to the observation.
- XRULE-19 (Observation 19): verdict split recorded (normative for aggregates, narrow for `List()`).
- Review notes added to Observations 16 to 22 (CONFIRMED-NORMATIVE 18, 19 aggregate part; CONFIRMED-NARROW 16, 17, 19 list part, 20, 21, 22).

Reviewer claims not followed: none. No observation of this module was refuted.

Rows moved to full: none. The 13 simplified rows stay for the reasons in the completion pass (dialect choices in prose, countability and bags, aggregate arithmetic, RIF-BLD and OWL 2 Direct model theory as parameters, OWL 2 RL grammar restrictions). Counts: 126 items, full 104, simplified 13, parameter 7, omitted 0 (unchanged); 6,099 lines, 102 theorems.
