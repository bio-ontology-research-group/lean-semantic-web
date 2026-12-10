# RIF Basic Logic Dialect and RIF Core Dialect (Second Edition): Lean translation coverage

## Documents

- RIF Basic Logic Dialect (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-bld/ (fetched 10 Dec 2026; saved as `$DATA/semweb-audit-scratch/full/rif-bld-core/src/rif-bld.html`, text `rif-bld.txt`). Whole document: Sections 1-6, Appendix 9 (XML Schema).
- RIF Core Dialect (Second Edition), W3C Recommendation 5 February 2013, https://www.w3.org/TR/rif-core/ (saved as `src/rif-core.html`, text `rif-core.txt`). Whole document: Sections 1-7, Appendices 10-11.
- Errata: second-edition errata page http://www.w3.org/2001/sw/wiki/RIF_Errata (saved `src/rif-errata2.txt`; one erratum, on OWL 2 RL in RIF, not on BLD or Core); first-edition errata https://www.w3.org/2005/rules/wiki/Errata_First_Edition (saved `src/rif-errata-first.txt`; all addressed in the second edition).
- Delegated to other documents (parameters): RIF-DTB (datatypes, lexical/value spaces, built-in functions and predicates, the external schemas, constant shortcuts and Base/Prefix expansion), RFC 3987 (IRI syntax), retrieval of imported documents, RIF-FLD (Section 6 of BLD), RIF-PRD (Sections 3 and 4 second half of Core), the XML Schemas.
- Lean: `Owl2Verify/SemWeb/Full/RifBldCore.lean` importing `Owl2Verify/SemWeb/Full/RifBldCore/{Syntax,Semantics,Ebnf,Xml,Core,Examples,SemExamples,Fld}.lean` (namespace `Owl2Verify.SemWeb.Full.RifBldCore`). Earlier fragment: `Owl2Verify/SemWeb/Rif.lean`, report `audit/semweb/rif.md`; not imported, not edited (its findings RIF-1 and RIF-2 are re-stated against the full model in `SemExamples.lean`).

## Summary

- Normative items: 103. full 88, simplified 3, parameter 7, omitted 5.
- Lean: 3,399 lines in 9 files; 38 theorems and 47 examples (all checked, no `sorry`).
- Three most important limits:
  1. RIF-FLD (BLD §6.3-6.4) and RIF-PRD (Core §3 and the PRD half of §4) are not transcribed, so the claims "BLD = FLD specialisation" and "Core = PRD subset" are not checked here.
  2. RIF-DTB is a parameter: built-in functions, predicates, binding patterns, datatypes, the constant shortcuts and prefix expansion are assumed, not defined.
  3. The XML side is simplified: the XML Schemas are a parameter, and xml:lang, entities and xml:base handling are not transcribed.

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
| BLD 4.1 | Valid RIF-BLD XML (XML Schema) | `ValidXML` | parameter | schema validity is a parameter |
| BLD 4.2 | Admissible XML documents (χ-image of a well-formed document) | `AdmissibleXML` | full |  |
| BLD 4.3.1 | χ for terms (Const, Var, Expr, Atom, List, Equal, Member, Subclass, Frame, External) | `chi`, `chiL`, `chiConst` | full |  |
| BLD 4.3.2 | χ for formulas and rules | `chi` | full |  |
| BLD 4.3.3 | χ for groups, documents, annotations, directives | `chi`, `chiDoc` | simplified | xml:lang, entity and xml:base treatment not transcribed; Import <iri> location mapped to text |
| BLD 4 (examples) | Examples 6-8 XML serialisations | `chi_example6`, `chi_example7_frame`, `chi_example8_shape` | full | Example 8 checked on annotation and sentence count |
| BLD 5 | BLD-tolerable entailments, admissible conformance | `IsBLDTE`, `IsBLDTEAny`, `AdmissibleTE` | full |  |
| BLD 5 | Conformant consumer and producer | `ConformantConsumer`, `ConformantProducer`, `ConformantConsumerBLD` | full |  |
| BLD 5 | Strict consumers reject unsupported features; strict producers | `RejectsUnsupported`, `StrictProducer` | full | partial translation as Option |
| BLD 6.1 | FLD signatures for BLD (individual, atomic, list, openlist, f, p, =, ->, #, ##) | `Fld.Sig`, `Fld.hasArrow` | simplified | RIF-FLD itself not transcribed |
| BLD 6.1 | Excluded symbols Dialect, Neg, Naf; signature of constants and variables | `Fld.excludedSymbols`, `Fld.sigOfCtx`, `Fld.sigOfVar` | full |  |
| BLD 6.1 | External only on schema instantiations; no symbol both external and plain | `Fld.fldWellSigned`, `contexts_vs_signatures` | simplified | shows the §6.1 claim does not follow from the signatures alone |
| BLD 6.2 | Truth values t < f order inherited from FLD | `TV.lt` | full |  |
| BLD 6.3 | FLD semantic structures specialised to BLD | none | omitted | needs RIF-FLD |
| BLD 6.4 | BLD entailment equals FLD entailment | none | omitted | needs RIF-FLD; stated claim, not proved |
| BLD 9 | XML Schema for BLD | `ValidXML` | parameter | schema not transcribed |
| Core 1-2.1 | Core alphabet: BLD without named arguments, subclass, plain function symbols, equality in conclusions | `coreTerm`, `coreAtomic`, `coreConcl` | full |  |
| Core 2.2 | Core terms: no named args, no plain functions, lists only ground in conclusions | `coreTerm`, `coreGround` | full |  |
| Core 2.3 | Core formulas: conclusions without equality/subclass/External, conditions without ## | `coreFormula`, `coreConclAtom` | full |  |
| Core 2.4 | Core annotations | `coreMeta`, `coreFrames` | full |  |
| Core 2.5 | Core well-formedness (BLD well-formedness plus restrictions) | `wfCore`, `coreDocument` | full |  |
| Core 2.6 | Core EBNF | `Core.Ebnf.*` | full | unbalanced UNITERM production repaired (Observations) |
| Core 3 | Core as PRD subset (PRD syntax) | none | omitted | RIF-PRD not transcribed |
| Core 4 | Core semantics = BLD semantics | `Core.Entails` | full | by definition |
| Core 4 | Core semantics = PRD semantics | none | omitted | earlier audit RIF-1/RIF-2 show it fails |
| Core 5 | XML serialization (BLD χ restricted) | `chi` | full |  |
| Core 6.1 | Binding patterns of DTB built-ins (b/u) | `BP`, `dtbPatterns`, `SafetyParams` | parameter | pattern list per built-in is a parameter (only arities transcribed) |
| Core 6.1 | Normalisation: rename apart, pull Exists, DNF | `renameApart`, `pullEx`, `dnf`, `normalize` | full |  |
| Core 6.1 | Bound variables in a conjunction (5 clauses incl. equality and External patterns) | `boundConj`, `boundTerm`, `boundIn` | full | constants/ground terms bound only under reading flag |
| Core 6.1 | Safe variables in disjunctions / Exists | `safeConj`, `safeIn` | full |  |
| Core 6.1 | Safe rules, safe groups, safe documents (with imports) | `safeRule`, `safeGroup`, `SafeDocument`, `safeDocumentB` | full |  |
| Core 6.1 | Safeness example | `safeness_example` | full |  |
| Core 6.2 | Variable dependency graph, L(ψ), B_ψ | `vdgEdges`, `funSyms`, `bfs` | full |  |
| Core 6.2 | Predicate dependency graph, strongly safe rule sets | `depEdges`, `reach`, `stronglySafeR`, `stronglySafeDoc` | full | index slip p[i]=b repaired by reading flag |
| Core 6.2 | Safe but not strongly safe example | `rif2_safe_not_strongly_safe` | full |  |
| Core 7 | Core conformance (consumer/producer, safeness requirement) | `IsCoreTE`, `ConformantCoreConsumer`, `ConformantCoreProducer` | full | safeness required of the premise only |
| Core 10-11 | Core XML Schemas | none | omitted | same parameter as BLD 9 |

## Validation

Compile command (each part to olean in dependency order, then the top module), with output empty and exit code 0:

```
cd $DATA/owl2verify-semweb; export PATH=$HOME/.elan/bin:$PATH
LEAN_NUM_THREADS=1 MALLOC_ARENA_MAX=2 lake env lean -j 1 --tstack=65536 -o .lake/build/lib/lean/Owl2Verify/SemWeb/Full/RifBldCore.olean -i .lake/build/lib/lean/Owl2Verify/SemWeb/Full/RifBldCore.ilean Owl2Verify/SemWeb/Full/RifBldCore.lean
rc=0
```

- `#print axioms` (scratch file outside the repo) for 29 main theorems: all use only `propext`, `Classical.choice`, `Quot.sound` (some fewer, e.g. `importsUpTo_sound`: propext, Quot.sound).
- No `sorry`, `axiom`, `native_decide`, `partial`, `unsafe`, `opaque`, `implemented_by` or `extern`.
- Examples 1-8 of BLD and the Core safeness examples are checked by `decide` or proved; the §3.6 import example is proved in both directions (non-entailment by an explicit countermodel).
- Reading flags (`Reading.literal` / `Reading.intended`) are exercised on both sides where the text is ambiguous: lists as base terms, ground terms as bound, the strong-safeness index.

## Stated claims not proved

- BLD §6.4: RIF-BLD entailment coincides with RIF-FLD entailment for the specialisation (needs FLD).
- BLD §2.6: the EBNF "defines a superset" of well-formed BLD; not proved (and `external_fact_english_vs_ebnf` shows the EBNF also rejects something the text allows).
- Core §4: "the semantics of RIF-Core ... is the same as given by RIF-PRD"; not proved (earlier audit RIF-1/RIF-2 refute it).
- Core §6.1: safeness ensures that a forward-chaining or grounding evaluation can bind all variables; not proved.
- Core §6.2: strong safeness guarantees a finite grounding; not proved (informative).

## Observations

1. Lists are not base terms. "A base term can be a simple term, a positional term, a term with named arguments, or an External term" (BLD §2.2) excludes lists, yet Example 2d, Example 3, the EBNF and the DTB list built-ins put lists in equality and as arguments. Choice: flag `listsAreBase` (literal false, intended true). Not in the earlier audit or errata: possible new spec defect.
2. Variable-free External facts. Formula item 7 admits variable-free implications/facts in groups including External atoms; the EBNF forbids External in conclusions. Choice: English. Possible new defect (minor). `external_fact_english_vs_ebnf`.
3. §6.1 claims the signatures ensure no symbol is both external and plain; the signatures alone do not (`contexts_vs_signatures`). Possible new defect (minor; §2.5 does the work).
4. Core EBNF `UNITERM ::= Const '(' (TERM* ')'` has an unbalanced parenthesis. New, editorial.
5. "?X[n]/s[1]" in the External semantics and the k/n index in the frame mapping are typos. New, editorial.
6. Renaming ρ is typed on documents but applied to groups and non-document formulas. Choice: all formulas. New, editorial.
7. I_external may return values outside D_ind while I_= and I_F are typed on D_ind. Choice: conditions over all of D. New, minor.
8. §3.6 example rule is written without Forall, so it is not well-formed as printed. New, editorial.
9. Core safeness: constants and ground terms are never "bound" (literal). Choice: flag `groundBound`. Already in earlier audit (rejected as editorial).
10. Core §6.2 index slip "p[i]=b". Choice: flag `strongSafeIndexFix`. Already in earlier audit (rejected candidate).
11. Core conformance requires safeness but safeness is undefined for condition queries; choice: required of the premise document only. New, minor.
12. Annotation ids: whether they count for §2.5 contexts is unstated; choice: yes (individual). New, editorial.
