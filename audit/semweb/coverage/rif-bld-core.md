# RIF Basic Logic Dialect and RIF Core Dialect (Second Edition): Lean translation coverage

## Documents

- RIF Basic Logic Dialect (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-bld/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/rif-bld-core/src/rif-bld.html`, text `rif-bld.txt`). Whole document: Sections 1-6, Appendix 9 (XML Schema).
- RIF Core Dialect (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-core/ (saved as `src/rif-core.html`, text `rif-core.txt`). Whole document: Sections 1-7, Appendices 10-11.
- Errata: second-edition errata page http://www.w3.org/2001/sw/wiki/RIF_Errata (saved `src/rif-errata2.txt`; one erratum, on OWL 2 RL in RIF, not on BLD or Core); first-edition errata https://www.w3.org/2005/rules/wiki/Errata_First_Edition (saved `src/rif-errata-first.txt`; all addressed in the second edition).
- Transcribed from other documents (completion pass): RFC 3986 §5.2-5.3 and Appendix B (reference resolution, which RIF-DTB §2.2.3 delegates to; text from the RIF-DTB scratch copy `full/rif-dtb/src/rfc3986.txt`).
- Delegated to other documents (parameters): RIF-DTB (datatypes, lexical/value spaces, built-in functions and predicates, the external schemas, constant shortcuts and Base/Prefix expansion), RFC 3987 (IRI syntax), retrieval of imported documents, the lexical spaces of xs:anyURI and xs:language, RIF-FLD (Section 6 of BLD), RIF-PRD (Sections 3 and 4 second half of Core).
- Lean: `Owl2Verify/SemWeb/Full/RifBldCore.lean` importing `Owl2Verify/SemWeb/Full/RifBldCore/{Syntax,Semantics,Ebnf,Xml,Core,Examples,SemExamples,Fld,XmlSchema,XmlTreatment,Transform}.lean` (namespace `Owl2Verify.SemWeb.Full.RifBldCore`). Earlier fragment: `Owl2Verify/SemWeb/Rif.lean`, report `audit/semweb/rif.md`; not imported, not edited (its findings RIF-1 and RIF-2 are re-stated against the full model in `SemExamples.lean`).

## Summary

- Normative items: 110. full 100, simplified 0, parameter 10, omitted 0, informative 0.
- Lean: 4,520 lines in 12 files; 58 theorems and 56 examples (all checked, no `sorry`).
- Three most important limits:
  1. RIF-FLD (BLD §6.1-6.4) and RIF-PRD (Core §3 and the PRD half of §4) are not transcribed; their side of the specialisation statements is an explicit argument (`FldEntailmentIsBLD`, `FldXmlCoincides`, `FldConformanceIsBLD`, `CoreSubsetOfPrd`, `CoreSemanticsIsPrd`), so the claims "BLD = FLD specialisation" and "Core = PRD subset" are stated, not checked.
  2. RIF-DTB is a parameter: built-in functions, predicates, binding patterns, datatypes and the constant shortcuts are assumed, not defined (only RFC 3986 resolution, which DTB delegates, is transcribed for the XML side).
  3. XML is modelled as element trees: character-level parsing, namespaces and white space are not modelled, and the lexical spaces of xs:anyURI and xs:language are parameters. The XML Schemas themselves are transcribed.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| BLD 2.1 | Const: symbols "literal"^^symspace, symbol spaces as IRIs | `Const` | full | lexical space membership is the DTB parameter `LS` |
| BLD 2.1 | Var: ?name variables; ArgNames: Unicode strings not starting with ? | `Var`, `ArgName`, `argNameOK` | full |  |
| BLD 2.1 | Connectives And, Or, External, Exists, Forall, :-, Group, Document, Import, Prefix, Base, (* *) | constructors of `Expr`, `Directive`, `Document` | full |  |
| BLD 2.1 | Shortcuts for constants (<IRI>, _local, numbers, strings, prefixed names) | `Expr.iri`, `Expr.int`, `Expr.str`, `iriC` | parameter | shortcut grammar and prefix expansion are in RIF-DTB; constants are stored expanded |
| BLD 2.2 | Base terms (constants, variables, positional, named, External) | `isBase`, `Reading.listsAreBase` | full | literal text excludes lists; reading flag adds them (see Observations) |
| BLD 2.2 | Item 1: constants and variables are terms | `isTerm` | full |  |
| BLD 2.2 | Item 2: positional terms t(s1 ... sn) | `Expr.pos`, `isTerm` | full |  |
| BLD 2.2 | Item 3: terms with named arguments, argument names pairwise distinct | `Expr.named`, `distinct` | full |  |
| BLD 2.2 | Item 4: closed and open lists, list items are terms | `Expr.list`, `Expr.openList` | full |  |
| BLD 2.2 | Item 5: equality terms t = s over base terms | `Expr.equal`, `isTerm` | full |  |
| BLD 2.2 | Item 6: class membership t#s | `Expr.member` | full |  |
| BLD 2.2 | Item 7: subclass t##s | `Expr.subclass` | full |  |
| BLD 2.2 | Item 8: frame terms t[p1->v1 ... pn->vn] | `Expr.frame` | full |  |
| BLD 2.2 | Item 9: externally defined terms External(t) | `Expr.external`, `isTerm` | full |  |
| BLD 2.2 | Example 2 (terms a-f) | `Examples.ex2a`..`ex2f`, `ex2d_equality_literal_vs_intended` | full | checked under both readings |
| BLD 2.3 | Atomic formulas (terms of kinds 2-9 except bare constants/variables/lists) | `isAtomic` | full |  |
| BLD 2.3 | Formula item 1: atomic formulas and External atomic formulas are condition formulas | `isCondition`, `isExternalAtom` | full |  |
| BLD 2.3 | Formula items 2-3: And, Or, Exists conditions | `isCondition` | full |  |
| BLD 2.3 | Formula item 4: rule implications φ :- ψ (φ conclusion: atomic or And of atomic, no External) | `isConclusion`, `isRuleImpl` | full |  |
| BLD 2.3 | Formula item 5: universal rules Forall ?V1..?Vn (φ), variables distinct | `isUniversalRule` | full |  |
| BLD 2.3 | Formula item 6: universal facts | `isUniversalFact` | full |  |
| BLD 2.3 | Formula item 7: groups Group(φ1..φn) of rules, facts, variable-free implications, groups | `isGroup`, `allGroupMember` | full | variable-free read as closed (Observations) |
| BLD 2.3 | Document(directive* group?) with Base, Prefix, Import(<loc> <profile>?) in this order | `Document`, `Directive`, `directiveOrderOK`, `isDocument` | full |  |
| BLD 2.3 | Prefix names alphanumeric | `isAlnumName` | full |  |
| BLD 2.3 | Example 3 (condition formulas), Example 4 (rules) | `Examples.ex3`, `ex4a`, `ex4b` | full |  |
| BLD 2.4 | Annotations (* id? meta? *), id a constant, meta a frame or And of frames | `Expr.annot`, `isMetaOK`, `annotsOK`, `docAnnotsOK` | full |  |
| BLD 2.4 | Example 5 (annotated group) | `Examples.ex5` | full |  |
| BLD 2.5 | Symbol-space partition: individual / plain function / external function / plain predicate / external predicate | `Ctx`, `Partition` | full |  |
| BLD 2.5 | Datatype constants (and rif:iri) only individual | `Partition.dt_individual` | full | rif:iri constants not forced individual-only (spec says they may be used as symbols) |
| BLD 2.5 | Context bullets 1-5 (occurrence of a symbol as individual, function, predicate, external, plain) | `occ`, `occL`, `occDoc` | full | annotation ids counted as individual (choice) |
| BLD 2.5 | Each symbol occurs in one context only | `uniqueCtx` | full |  |
| BLD 2.5 | Directly and indirectly imported documents | `DirectlyImported`, `Imported`, `importsUpTo`, `importsUpTo_sound` | full | retrieval by `Resolver` parameter |
| BLD 2.5 | External schemas (?X1..?Xn; τ), instantiation, coherent sets (from RIF-DTB) | `Schema`, `Schema.wf`, `substE`, `Instantiation`, `Coherent`, `findInst` | full | the schema set itself is a parameter |
| BLD 2.5 | WF bullet 1: External(t) only if t instantiates a schema | `externalsOK` | full |  |
| BLD 2.5 | WF bullet 2: no symbol both external and plain | `uniqueCtx` via `Ctx` | full |  |
| BLD 2.5 | WF bullet 3: contexts unique across document and all imports | `WFDocument`, `wfDocumentB` | full |  |
| BLD 2.5 | WF bullet 4: annotation and IRI conditions on Import locations | `WFDocument`, `IriSyntax` | parameter | IRI syntax (RFC 3987) is a parameter |
| BLD 2.5 | Language of RIF-BLD (well-formed formulas over the alphabet) | `Language`, `Lang` | full |  |
| BLD 2.6 | EBNF: Document, Base, Prefix, Import, Group | `Ebnf.Document`, `Ebnf.Group` | full |  |
| BLD 2.6 | EBNF: FORMULA, IRIMETA, ATOMIC, Atom, UNITERM, Equal, Member, Subclass, Frame | `Ebnf.FORMULA`, `Ebnf.ATOMIC` | full |  |
| BLD 2.6 | EBNF: TERM, Expr, List, External, Const, Var, Name | `Ebnf.TERM` | full | lexical productions (ANGLEBRACKIRI, STRING, CURIE, NCName) are parameters |
| BLD 2.6 | EBNF: RULE, CLAUSE, Implies, ACTION-free conclusions | `Ebnf.RULE`, `Ebnf.CLAUSE`, `Ebnf.Implies` | full |  |
| BLD 3.1 | Truth values {t, f}, order f < t | `TV`, `TV.lt` | full |  |
| BLD 3.2 | Domain D, D_ind, D_func nonempty | `SemStruct.D`, `Dind`, `Dfunc`, `ind_ne`, `func_ne` | full |  |
| BLD 3.2 | Datatypes DTS with value spaces, required datatypes | `DTB`, `DTS`, `DTS_required`, `DTS_known` | parameter | datatypes from RIF-DTB |
| BLD 3.2 | I_C with individual/function constants in D_ind/D_func | `IC`, `IC_ind`, `IC_func` | full | IC_func on plain function symbols (choice) |
| BLD 3.2 | I_V: variables to D_ind | `IV`, `IV_ind` | full |  |
| BLD 3.2 | I_F positional, I_NF named (set-valued argument bags) | `IF`, `INF`, `IF_func`, `INF_set`, `INF_func` | full |  |
| BLD 3.2 | I_list, I_tail: injective, disjoint list constructors | `Ilist`, `Itail`, `Ilist_inj`, `Ilist_disj`, `Itail_list` | full |  |
| BLD 3.2 | I_frame on finite bags of pairs | `Iframe`, `Iframe_bag` | full | bags as lists up to permutation |
| BLD 3.2 | I_sub, I_isa, I_=, conditions on ## transitivity and # / ## interaction | `Isub`, `Iisa`, `Ieq`, `sub_trans`, `isa_sub` | full |  |
| BLD 3.2 | I_= is t exactly on identical elements | `eq_cond` | full | imposed over all of D (Observations) |
| BLD 3.2 | I_external from schemas, agreeing with RIF-DTB built-ins | `Iext`, `ext_fn`, `ext_pred` | parameter | built-in functions/predicates are DTB parameters |
| BLD 3.2 | I_truth on D_ind | `Itruth` | full |  |
| BLD 3.2 | Frame conjunction condition (frame with several slots = And of single-slot frames) | `frame_conj` | full |  |
| BLD 3.2 | Datatype constants: I_C("lit"^^dt) = L_dt(lit); VS_dt ⊆ D_ind | `IC_dt`, `VS_ind` | full |  |
| BLD 3.3 | Term mapping I for constants, variables, positional, named, lists, frames, External | `ev`, `evL`, `evPat` | full |  |
| BLD 3.4 | Interpretation of condition formulas (atomic, equality, #, ##, frame, External, And, Or, Exists) | `TVal`, `TValAll`, `TValAny` | full |  |
| BLD 3.4 | Rule implications, Forall, groups | `TVal`, `groupTrue` | full |  |
| BLD 3.4 | Annotations are ignored | `TValS`, `Expr.strip` | full |  |
| BLD 3.5 | Renaming of local constants (ρ) per document | `Renaming`, `renameE`, `Renaming.app` | full | applied to all formulas (Observations) |
| BLD 3.5 | Semantic multi-structures, interpretation of documents with imports | `MultiStruct`, `TValM`, `Models` | full |  |
| BLD 3.6 | Models and logical entailment (documents and formulas) | `Models`, `Entails`, `AnyFormula` | full |  |
| BLD 3.6 | Example: local constants not entailed across imports, IRI constants entailed | `local_not_entailed`, `iri_entailed` | full | countermodel for every DTB/partition |
| BLD 3 (examples) | Example 1 entailment (buy/sell) | `ex1_entails` | full |  |
| BLD 3 (claims) | Named-argument order irrelevant; duplicate frame slots; two-slot frames | `named_order_tautology`, `frame_duplicate`, `frame_two` | full |  |
| BLD 4.1 | Valid RIF-BLD XML (XML Schema) | `ValidXML`, `XmlSchema.ValidBLD`, `XmlSchema.valid` | full | schema of Appendix 9 transcribed (`XmlSchema.lean`); lexical spaces of xs:anyURI and xs:language are the parameter `Lex` |
| BLD 4.1 | xml:lang allowed only on rdf:plainLiteral constants; consumers MUST ignore it elsewhere | `XmlTreatment.xmlLangOK`, `ignoreXmlLang` | full | read as rdf:PlainLiteral (Observations) |
| BLD 4.2 | Admissible XML documents (χ-image of a well-formed document) | `AdmissibleXML`, `XmlSchema.AdmissibleBLD` | full | now with the transcribed schema |
| BLD 4.2 | Base becomes xml:base; it applies to rif:iri Const content, symbol spaces, location, profile (resolution per RIF-DTB 2.2.3 = RFC 3986 §5.2) | `XmlTreatment.resolve`, `absolutize`, `readXDoc` | full | RFC 3986 §5.2.1-5.2.4, §5.3 and Appendix B transcribed; IRI-specific character handling (RFC 3987 §6.5) not needed for the examples and not modelled |
| BLD 4.3.1 | χ for terms (Const, Var, Expr, Atom, List, Equal, Member, Subclass, Frame, External) | `chi`, `chiL`, `chiConst` | full |  |
| BLD 4.3.2 | χ for formulas and rules | `chi` | full |  |
| BLD 4.3.3 | χ for groups, documents, annotations, directives | `chi`, `chiDoc` | full | Import location mapped to text as the schema requires (Observations); χ never emits xml:lang (it is presentation-only) |
| BLD 4.3.2 | Alternative Prefix/Base treatment: ENTITY declarations, xml:base, &prefix;suffix | `XmlTreatment.XDoc`, `chiDocEnt`, `expandTree`, `compactTree`, `chiDocEnt_example8` | full | XML parsing itself (DOCTYPE syntax, character escaping) is not modelled: documents are trees plus an entity list |
| BLD 4 (examples) | Examples 6-8 XML serialisations | `chi_example6`, `chi_example7_frame`, `chi_example8_shape`, `XmlTreatment.chi_example8`, `example8_read` | full | Example 8 now checked in full, as printed (entities, xml:base) and against χ |
| BLD 5 | BLD-tolerable entailments, admissible conformance | `IsBLDTE`, `IsBLDTEAny`, `AdmissibleTE` | full |  |
| BLD 5 | Conformant consumer and producer | `ConformantConsumer`, `ConformantProducer`, `ConformantConsumerBLD` | full |  |
| BLD 5 | Strict consumers reject unsupported features; strict producers | `RejectsUnsupported`, `StrictProducer` | full | partial translation as Option |
| BLD 5 | Transformation: p :- Or(q r) replaced by p :- q, p :- r | `Transform.or_elimination` | full | proved for every semantic structure |
| BLD 5 | Transformation: named arguments to positional, p(bb->1 aa->2) as p_aa_bb(2 1) | `Transform.namedToPositional` | full | syntax only; the document's example checked |
| BLD 6.1 | FLD signatures for BLD (individual, atomic, list, openlist, f, p, =, ->, #, ##) | `Fld.Sig`, `Fld.hasArrow`, `Fld.sigOfCtx`, `Fld.sigOfVar` | full | The signature set of §6.1 item 3 (individual, atomic, list, openlist, f, p, =, ->, #, ##) with its arrow expressions as a decidable predicate; named arguments pairwise distinct. RIF-FLD itself is not needed for what the section lists. |
| BLD 6.1 | Excluded symbols Dialect, Neg, Naf; signature of constants and variables | `Fld.excludedSymbols`, `Fld.sigOfCtx`, `Fld.sigOfVar` | full |  |
| BLD 6.1 | External only on schema instantiations; no symbol both external and plain | `Fld.fldWellSigned`, `contexts_vs_signatures` | full | Translated as written (`Fld.fldWellSigned`); the §6.1 claim that no symbol is both external and plain does not follow from the signatures, proved by `contexts_vs_signatures` (Observation 3). |
| BLD 6.2 | Truth values t < f order inherited from FLD | `TV.lt` | full |  |
| BLD 6.2 | FLD semantic structures specialised to BLD (no negation, TV, DTB datatypes, entailment over all models, one-structure multi-structures, Import) | `Fld.tv_two_values`, `Fld.multistructure_single`, `Fld.FldEntailmentIsBLD`, `TV`, `MultiStruct`, `Entails` | simplified | Two truth values, one semantic structure per multi-structure, and entailment over all models are BLD-side facts; that RIF-FLD's entailment (an argument) is this one is `FldEntailmentIsBLD`. Datatypes (RIF-DTB), negation (excluded in the syntax) and the semantics of the two-argument Import (RIF-RDF+OWL) are delegated. Status simplified: the correspondence with RIF-FLD is assumed, not proved. |
| BLD 6.3 | χ[fld] restricted to well-formed BLD formulas coincides with χ[bld] | `Fld.FldXmlCoincides`, `chi` | simplified | On well-formed BLD formulas FLD's mapping χ[fld] (an argument) equals χ[bld] (`chi`). Status simplified: a stated claim taken as a hypothesis, not proved. |
| BLD 6.4 | BLD[T,E] conformance obtained from FLD's general conformance; strictness (T, E exactly those of RIF-DTB) | `Fld.FldConformanceIsBLD`, `Fld.StrictTE`, `Fld.strict_producer_is_conformant`, `ConformantConsumer`, `StrictProducer` | parameter | FLD's general producer and consumer conformance (arguments) instantiates to the §5 notions for BLD[T,E] formulas; strictness is `StrictTE` (T and E exactly those of RIF-DTB), and a strict producer is a conformant BLD[T,E] producer for them. |
| BLD 9 | XML Schema for BLD (BLDCond.xsd, BLDRule.xsd) | `XmlSchema.decl`, `XmlSchema.globals`, `XmlSchema.valid` (`Dialect.bld`) | full | every declaration transcribed; xs:anyURI/xs:language lexical spaces are the parameter `Lex` |
| Core 1-2.1 | Core alphabet: BLD without named arguments, subclass, plain function symbols, equality in conclusions | `coreTerm`, `coreAtomic`, `coreConcl` | full |  |
| Core 2.2 | Core terms: no named args, no plain functions, lists only ground in conclusions | `coreTerm`, `coreGround` | full |  |
| Core 2.3 | Core formulas: conclusions without equality/subclass/External, conditions without ## | `coreFormula`, `coreConclAtom` | full |  |
| Core 2.4 | Core annotations | `coreMeta`, `coreFrames` | full |  |
| Core 2.5 | Core well-formedness (BLD well-formedness plus restrictions) | `wfCore`, `coreDocument` | full |  |
| Core 2.6 | Core EBNF | `Core.Ebnf.*` | full | unbalanced UNITERM production repaired (Observations) |
| Core 3 | Core as PRD subset (PRD syntax) | `Fld.CoreSubsetOfPrd`, `coreFormula`, `wfCore` | parameter | Every well-formed Core formula is a formula of RIF-PRD, whose syntax (`prdFormula`) is an argument; the Core restrictions are the rows of Core 1-2. |
| Core 4 | Core semantics = BLD semantics | `Core.Entails` | full | by definition |
| Core 4 | Core semantics = PRD semantics | `Fld.CoreSemanticsIsPrd`, `Core.Entails` | simplified | Core entailment agrees with PRD's (an argument, `prdEntails`) on well-formed Core formulas; stated as the document states it. The earlier audit RIF-1/RIF-2 show it fails for PRD's operational semantics. Status simplified: a stated claim, not proved; RIF-1/RIF-2 show it fails. |
| Core 5 | XML serialization (BLD χ restricted, Core schema restricts contexts, no Subclass/sub/super) | `chi`, `XmlSchema.ValidCore`, `XmlSchema.AdmissibleCore` | full |  |
| Core 6.1 | Binding patterns of DTB built-ins (b/u) | `BP`, `dtbPatterns`, `SafetyParams` | parameter | pattern list per built-in is a parameter (only arities transcribed) |
| Core 6.1 | Normalisation: rename apart, pull Exists, DNF | `renameApart`, `pullEx`, `dnf`, `normalize` | full |  |
| Core 6.1 | Bound variables in a conjunction (5 clauses incl. equality and External patterns) | `boundConj`, `boundTerm`, `boundIn` | full | constants/ground terms bound only under reading flag |
| Core 6.1 | Safe variables in disjunctions / Exists | `safeConj`, `safeIn` | full |  |
| Core 6.1 | Safe rules, safe groups, safe documents (with imports) | `safeRule`, `safeGroup`, `SafeDocument`, `safeDocumentB` | full |  |
| Core 6.1 | Safeness example | `safeness_example` | full |  |
| Core 6.2 | Variable dependency graph, L(ψ), B_ψ | `vdgEdges`, `funSyms`, `bfs` | full |  |
| Core 6.2 | Predicate dependency graph, strongly safe rule sets | `depEdges`, `reach`, `stronglySafeR`, `stronglySafeDoc` | full | index slip p[i]=b repaired by reading flag |
| Core 6.2 | Safe but not strongly safe example | `rif2_safe_not_strongly_safe` | full |  |
| Core 7 | Core conformance (consumer/producer, safeness requirement, admissible documents) | `IsCoreTE`, `ConformantCoreConsumer`, `ConformantCoreProducer`, `XmlSchema.AdmissibleCore` | full | safeness required of the premise only; admissible Core XML added in the completion pass |
| Core 10 | Core XML Schemas (CoreCond.xsd, CoreRule.xsd) | `XmlSchema.decl`, `XmlSchema.valid` (`Dialect.core`) | full | transcribed; see Observations on `GROUNDUNITERM` (row label corrected from "10-11") |
| Core 11 | RIF media type registration (application/rif+xml, charset, .rif, magic namespace) | `XmlTreatment.rifMediaType`, `magic_is_prefix_only` | full | registration data only |

## Validation

Compile command (each part to olean in dependency order, then the top module), with output empty and exit code 0:

```
cd $DATA/owl2verify-semweb; export PATH=$HOME/.elan/bin:$PATH
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake env lean -j 1 --tstack=65536 -o .lake/build/lib/lean/Owl2Verify/SemWeb/Full/RifBldCore.olean -i .lake/build/lib/lean/Owl2Verify/SemWeb/Full/RifBldCore.ilean Owl2Verify/SemWeb/Full/RifBldCore.lean
rc=0
```

- `#print axioms` (scratch file outside the repo) for 29 main theorems: all use only `propext`, `Classical.choice`, `Quot.sound` (some fewer, e.g. `importsUpTo_sound`: propext, Quot.sound).
- Completion pass: `#print axioms` (scratch file `semweb-audit-scratch/full/rif-bld-core/complete/axioms.lean`) for 24 theorems, including all 16 new ones: only `propext`, `Classical.choice`, `Quot.sound` (`importsUpTo_sound`: propext, Quot.sound).
- No `sorry`, `axiom`, `native_decide`, `partial`, `unsafe`, `opaque`, `implemented_by` or `extern`.
- Examples 1-8 of BLD and the Core safeness examples are checked by `decide` or proved; the §3.6 import example is proved in both directions (non-entailment by an explicit countermodel).
- XML (completion pass): Examples 5-8 validated against both transcribed schemas (`XmlSchema.example6_valid`, `example7_frame_valid`, examples in `XmlSchema.lean`); Example 8 checked in full against χ and as printed (`XmlTreatment.chi_example8`, `example8_read`, `chiDocEnt_example8`, `example8_xml_base_invalid`); RFC 3986 §5.4.1 (all 23) and §5.4.2 (a sample of 12) resolution examples (`rfc3986_normal_examples`, `rfc3986_abnormal_examples`); BLD §5 transformations (`Transform.or_elimination`, the p_aa_bb example).
- Reading flags (`Reading.literal` / `Reading.intended`) are exercised on both sides where the text is ambiguous: lists as base terms, ground terms as bound, the strong-safeness index.

## Stated claims not proved

- BLD §6.4: RIF-BLD entailment coincides with RIF-FLD entailment for the specialisation (needs FLD).
- BLD §2.6: the EBNF "defines a superset" of well-formed BLD; not proved (and `external_fact_english_vs_ebnf` shows the EBNF also rejects something the text allows).
- Core §4: "the semantics of RIF-Core ... is the same as given by RIF-PRD"; not proved (earlier audit RIF-1/RIF-2 refute it).
- Core §6.1: safeness ensures that a forward-chaining or grounding evaluation can bind all variables; not proved.
- Core §6.2: strong safeness guarantees a finite grounding; not proved (informative).

## Observations

1. Lists are not base terms. "A base term can be a simple term, a positional term, a term with named arguments, or an External term" (BLD §2.2) excludes lists, yet Example 2d, Example 3, the EBNF and the DTB list built-ins put lists in equality and as arguments. Choice: flag `listsAreBase` (literal false, intended true). Not in the earlier audit or errata: possible new spec defect. Review (NRULE-1): confirmed, normative; the BLD XML Schema also accepts lists as arguments and in equalities, restated in Lean as `XmlSchema.lists_schema_vs_literal`.
2. Variable-free External facts. Formula item 7 admits variable-free implications/facts in groups including External atoms; the EBNF forbids External in conclusions. Choice: English. Possible new defect (minor). `external_fact_english_vs_ebnf`. Review (NRULE-2): confirmed narrow; the EBNF is informative, so the English text governs.
3. §6.1 claims the signatures ensure no symbol is both external and plain; the signatures alone do not (`contexts_vs_signatures`). Possible new defect (minor; §2.5 does the work). Review (NRULE-3): confirmed narrow (not checked in depth).
4. Core EBNF `UNITERM ::= Const '(' (TERM* ')'` has an unbalanced parenthesis. New, editorial. Review (NRULE-4): confirmed typo in the informative Core EBNF; the BLD copy is balanced.
5. "?X[n]/s[1]" in the External semantics and the k/n index in the frame mapping are typos. New, editorial.
6. Renaming ρ is typed on documents but applied to groups and non-document formulas. Choice: all formulas. New, editorial.
7. I_external may return values outside D_ind while I_= and I_F are typed on D_ind. Choice: conditions over all of D. New, minor.
8. §3.6 example rule is written without Forall, so it is not well-formed as printed. New, editorial.
9. Core safeness: constants and ground terms are never "bound" (literal). Choice: flag `groundBound`. Already in earlier audit (rejected as editorial). Review (NRULE-9): already audited.
10. Core §6.2 index slip "p[i]=b". Choice: flag `strongSafeIndexFix`. Already in earlier audit (rejected candidate). Review (NRULE-10): already audited.
11. Core conformance requires safeness but safeness is undefined for condition queries; choice: required of the premise document only. New, minor.
12. Annotation ids: whether they count for §2.5 contexts is unstated; choice: yes (individual). New, editorial.
13. Import location. The χ table maps `Import(loc prfl?)` to `<location>χ[bld](loc)</location>`, but `loc` is an `<iri>` and χ of a rif:iri constant is a `<Const>` element, while BLDRule.xsd declares `<xs:element name="location" type="xs:anyURI"/>` (text only). Choice: the bare IRI text (`location_is_text`). Known: first-edition errata, Proposed Erratum 5 ("XML Schema VS presentation syntax mismatch ... In BLD, the mapping of the rule language must be corrected as well", marked "No action"); the second edition's table still writes χ[bld](loc). Editorial. Review (2nd round): KNOWN, XRULE-1 (first-edition Proposed Erratum 5; libxml2, Xerces-J and the JDK validator reject the `<Const>` form and accept text).
14. Base IRIs ending in `#`. BLD §1: "The Base directive expands these relative IRIs to "http://example.com/people#Mary"^^rif:iri and "http://example.com/people#John"^^rif:iri". RIF-DTB §2.2.3 (normative, referenced by BLD) resolves relative IRIs "as per [RFC-3986] using only the basic algorithm in Section 5.2", which gives `http://example.com/John` for `<John>` against `http://example.com/people#` (`XmlTreatment.base_people_hash`, `example8_read`). Examples 1, 4, 5 and 8 all rely on the concatenation reading. Choice: the examples are transcribed with the expansion §1 states. New; the stated expansion contradicts the normative resolution. The examples are not marked informative, but they are illustrations, while the resolution rule is a normative definition (corrected wording, XRULE-2). Review (2nd round): CONFIRMED-NARROW, XRULE-2 (java.net.URI, Python, node and rdflib all give `http://example.com/John`).
15. `xml:base` not in the schemas. §4.2: "A Base directive in the presentation syntax becomes an xml:base attribute [XML-Base] in the XML Document tag", and Example 8 has `<Document xml:base="http://example.com/people#" ...>`. Neither BLDRule.xsd nor CoreRule.xsd declares an attribute (or attribute wildcard) on `Document`, and xml:base is not one of the XML Schema exemptions, so Example 8 as printed is not a valid BLD or Core document (`XmlTreatment.example8_xml_base_invalid`; valid once xml:base is removed). Choice: validate as the schemas say. New; possible specification defect (normative text and normative schema disagree). Not checked with an XML Schema validator (none installed here). Review (2nd round): CONFIRMED-NORMATIVE, XRULE-3 (libxml2, Xerces-J and the JDK validator reject Example 8 and the WG's published `ex8.rif`; all accept it without xml:base).
16. Core schema `GROUNDUNITERM`. In CoreCond.xsd, `content-GROUNDUNITERM.type` contains `<xs:element name="Expr" type="content-GROUNDEXPR.type"/>` and `content-GROUNDEXPR.type` contains `<xs:element name="GROUNDUNITERM"/>`, an element (of any type) literally named GROUNDUNITERM, where the group `GROUNDUNITERM` (op, args) was evidently meant. So the χ image of a RIF-Core formula with an external function call inside a ground list, e.g. `p(List(External(func:numeric-add(1 2))))` (allowed by Core §2.2-2.3 and the Core EBNF), is not Core-schema valid, while it is BLD-schema valid; the Core schema instead accepts `<Expr><GROUNDUNITERM>anything</GROUNDUNITERM></Expr>` (`XmlSchema.core_ground_external_schema_gap`, `core_ground_external_document`). Choice: transcribe the schema as written. New; possible specification defect (normative schema). Not checked with an XML Schema validator. Review (2nd round): CONFIRMED-NORMATIVE, XRULE-4 (all three validators reject the Core fact and accept the junk element, as stated).
17. Annotated conjunctions in rule heads. §2.4 lets every formula be annotated and §4.3.3 puts `<id>`/`<meta>` first in the element of the annotated construct, but `And-then.type` (the `And` inside `<then>`) has no IRIMETA in either schema, so `(* id *) And(p q) :- r` has a schema-invalid χ image (`XmlSchema.annotated_head_conjunction`; the same holds for `And-meta.type`). Choice: schema as written. New, minor. Review (2nd round): CONFIRMED-NARROW, XRULE-5 (the informative EBNF agrees with the schema; only §2.4's general wording differs).
18. `rdf:plainLiteral`. §4.1 allows xml:lang "only in association with constants of the type rdf:plainLiteral"; the datatype is rdf:PlainLiteral (capital P) in RIF-DTB and RDF-PLAINLITERAL, and the schema accepts xml:lang on every Const. Choice: `http://www.w3.org/1999/02/22-rdf-syntax-ns#PlainLiteral`; the restriction is a separate check (`xmlLangOK`). New, editorial (related to NRULE-41 on the rdf:PlainLiteral identifier in DTB). Review (2nd round): CONFIRMED-NARROW, XRULE-6 (typo).
19. Media-type magic number. Core Appendix 11: "For utf-8, the hex is: 68 74 74 70 3a 2f 2f 77 77 77 2e 77 33 2e 6f 72", which spells only "http://www.w3.or", the first 16 of the 27 bytes of `http://www.w3.org/2007/rif#`, shared by every W3C namespace (`magic_is_prefix_only`). New, editorial. Review (2nd round): CONFIRMED-NARROW, XRULE-7 (editorial; the IANA page was not checked).

## Completion pass (December 2026)

Counts before: 103 items, full 88, simplified 3, parameter 7, omitted 5; 3,399 lines in 9 files; 38 theorems, 47 examples. After: 110 items, full 98, simplified 2, parameter 5, omitted 5; 4,454 lines in 12 files; 54 theorems, 56 examples.

Corrections from the review (`audit/semweb/newdefects/rules.md`, NRULE-1 to NRULE-12). No observation of this module was refuted and the review found no mis-transcription. Review verdicts were appended to observations 1-4, 9 and 10; the review's schema evidence for NRULE-1 is restated in Lean (`XmlSchema.lists_schema_vs_literal`). Two row labels were wrong and are corrected: the old "BLD 6.3 FLD semantic structures" row is §6.2, the old "BLD 6.4 entailment equals FLD" row is §6.4 conformance; the old "Core 10-11 XML Schemas" row is split into Core 10 (schemas) and Core 11 (media type).

Rows moved to full:
- BLD 4.1 valid XML and BLD 9 XML Schema (were parameter): the four schema documents (BLDCond, BLDRule, CoreCond, CoreRule) transcribed declaration by declaration as a validator (`XmlSchema.lean`); only the lexical spaces of xs:anyURI and xs:language stay parameters.
- BLD 4.3.3 χ for documents and annotations (was simplified): the Import location is text as the schema requires (Observation 13), the entity/xml:base treatment is transcribed (new row), xml:lang is not produced by χ.
- Core 10 XML Schemas (was omitted): transcribed with the BLD ones (`Dialect.core`).

Rows added (7): BLD 4.1 xml:lang rule; BLD 4.2 xml:base and relative-IRI resolution (RFC 3986 §5.2, which RIF-DTB §2.2.3 names; transcribed here because the RIF-DTB module may not be imported); BLD 4.3.2 alternative Prefix/Base treatment; BLD 5 Or-elimination (proved sound); BLD 5 named-to-positional (example checked); BLD 6.3 χ[fld] coincidence (omitted, needs RIF-FLD); Core 11 media type.

New validation: Example 8 in full (as printed and as χ image, `chi_example8`, `example8_read`, `chiDocEnt_example8`); schema validity of Examples 5-8 under both schemas; all 23 normal and 12 of the abnormal RFC 3986 §5.4 resolution examples; negative schema checks (empty args, fixed `ordered`, required `type`, `id` typed rif:iri, Exists without declare, Subclass not in Core, args/slot choice, list rest only after items, Core heads without Equal).

New observations: 13 (Import location; known, first-edition errata), 14 (Base IRIs ending in `#` resolve differently from what §1 states), 15 (xml:base not declared in the schemas; Example 8 invalid), 16 (Core schema `GROUNDUNITERM` element), 17 (annotated head conjunctions), 18 (rdf:plainLiteral spelling), 19 (media-type magic number). 15 and 16 concern normative schemas and are rated possible specification defects; neither was run through an XML Schema validator (none installed).

Still simplified, omitted or parameter, with reasons:
- BLD 6.1 FLD signatures and the External/plain claim (simplified), BLD 6.2, 6.3, 6.4 (omitted): need RIF-FLD in full; it is a separate module that this module must not import.
- Core 3 (Core as PRD subset) and Core 4 "= PRD semantics" (omitted): need RIF-PRD in full (separate module).
- BLD 2.1 constant shortcuts, BLD 3.2 datatypes and I_external, Core 6.1 binding patterns per built-in (parameter): RIF-DTB content, transcribed in the RIF-DTB module, which this module must not import.
- BLD 2.5 WF bullet 4 IRI syntax (parameter): RFC 3987 grammar.
- XML parsing proper (character syntax, DOCTYPE syntax, namespaces, white space) is not modelled: documents are element trees with local names plus an entity list.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-rules.md` (XRULE-1 to XRULE-7 concern Observations 13 to 19 of this module).

Corrections:
- XRULE-2 (Observation 14): the observation said the expansion of §1 contradicts the resolution rule "in informative examples only"; the examples are not marked informative. Wording corrected in the coverage file. The Lean (`XmlTreatment.base_people_hash`, `example8_read`) was found faithful by the review and is unchanged.
- Review notes added to Observations 13 to 19 (KNOWN 13; CONFIRMED-NORMATIVE 15, 16; CONFIRMED-NARROW 14, 17, 18, 19). Observations 15 and 16 said they were not run through an XML Schema validator; the review ran libxml2, Xerces-J and the JDK validator, which agree with the Lean.
- No Lean file changed, so none was recompiled.

Reviewer claims not followed: none. No observation of this module was refuted.

Rows moved to full: none. The remaining simplified and omitted rows (BLD 6.1 to 6.4, Core 3 and 4) need RIF-FLD or RIF-PRD in full, which this module may not import; counts unchanged (110 items: full 98, simplified 2, parameter 5, omitted 5).
