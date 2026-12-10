# Shape Expressions Language 2.1: Lean translation coverage

## Documents

- Shape Expressions Language 2.1, Final Community Group Report 8 October 2019 (Shape
  Expressions Community Group; editors Prud'hommeaux, Boneva, Labra Gayo, Kellogg).
  Latest version https://shex.io/shex-semantics/ ; dated version
  http://shex.io/shex-semantics-20191008/ (byte-identical download).
  Saved: `semweb-audit-scratch/full/shex/src/shex-semantics.html`,
  `shex-semantics-20191008.html`, text dump `shex-semantics.txt`.
- No errata page exists; issues live in the GitHub tracker shexSpec/spec (not consulted).
- Lean: `Owl2Verify/SemWeb/Full/Shex.lean` importing `Owl2Verify/SemWeb/Full/Shex/{Syntax,
  Semantics, Validation, Examples, SchemaExamples}.lean`, namespace
  `Owl2Verify.SemWeb.Full.Shex`.

## Summary

- Inventory: 282 items (174 outside the ShExC grammar, 108 ShExC productions).
- Status: 147 full, 5 simplified, 9 parameter, 121 omitted (108 of them the ShExC grammar
  of Sec. 6; the other 13 are JSON/JSON-LD/RDF serialisation, conformance of documents,
  two stated claims, one unused terminal component and the non-normative appendices).
- Lean: 2,681 lines in six files; 32 theorems (8 of them the mutual reflexivity lemma of
  structural Shape equality) and 91 `example`s, all closed by `decide +kernel`, `simp`, `rfl`
  or short proofs. Axioms of the theorems: `propext`, `Classical.choice`, `Quot.sound` only.
- The executable validator: `isValidB` / `validate` (Validation.lean) computes
  completeTyping stratum by stratum as a greatest fixed point and uses `matchesShapeB`, a
  search over all splits of the neighbourhood and all partitions of the matched triples.
  Reference following uses fuel.
- Three most important limits, in plain words:
  1. The executable matcher and the declarative definitions (`matchesP`, `matchesShapeP`,
     `completeTypingOn`) are only shown to agree on the document's examples (and, for
     completeTyping, by brute force over all candidate typings on two examples); there is
     no general proof that the search is sound and complete, nor that the
     greatest-fixed-point algorithm computes "the union of all correct typings".
  2. Regular expressions, XSD lexical spaces other than integers/strings/booleans, decimal and
     floating-point values, canonical forms, numeric type promotion, ShapeExternal,
     semantic action evaluation, and fetching/parsing imported schemas are parameters.
     The example instances supply only an xsd:date check and one hand-written matcher for
     the pattern of String Facets example 2.
  3. The ShExC compact syntax (Sec. 6) is not translated, and ShExJ is modelled as an
     abstract syntax tree, not as JSON / JSON-LD text.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | "RDF terms are represented as JSON-LD nodes": IRI, blank node, literal (xsd:string / language-tagged / datatyped) | `Term`, `Term.str`, `Term.langStr`, `Term.typed` | simplified | abstract terms; the JSON string/object encoding is not modelled |
| 2.1 | JSON grammar meta-notation (typeName { member* }, arrays, choice, `? + * {m,}`) | inductive types of Syntax.lean | simplified | realised by Lean types; `+`/`{2,}` arities checked by `ShapeExpr.arityOk` |
| 2.2 | shapeExprLabel = IRIREF \| BNODE; tripleExprLabel = IRI \| BNODE | `Label` | full | |
| 2.2 | shapeExprRef / tripleExprRef alternatives | `ShapeExpr.ref`, `TripleExpr.ref` | full | |
| 2.2 | "An object with a circular reference must be referenced by an id" | inductive (finite) trees | full | cycles only through labels |
| 2.2 | "every shapeExpr nested in a schema's shapes must have an id and no other shapeExpr may have an id" | `Schema.idsOk` (in `Schema.wf`) | full | `start` read as "other": no ids |
| 2.4 | graph access by single triple patterns / SPARQL BGP matching | `arcsOut`, `arcsIn`, `neigh` (list filters) | simplified | direct filtering, equivalent for one-pattern BGPs; SPARQL not modelled |
| 2.5 | isValid takes schema, graph, fixed ShapeMap | `isValid`, `isValidB` | full | |
| 2.5 | fixed ShapeMap (node, shapeLabel) | `FixedShapeMap`, `ShapeLabelSel` | full | START label from the ShapeMap spec included |
| 2.5 | result ShapeMap: node, shape, result pass/fail, reason | `ResultRow`, `Status`, `ResultShapeMap`, `validate` | full | reason left `none` by the validator |
| 3 | Node: IRI, blank node, Literal | `Term` | full | |
| 3 | Graph: set of triples | `Triple`, `Graph` | full | list, intended duplicate-free |
| 3 | arcsOut(G, n) | `arcsOut` | full | |
| 3 | predicatesOut(G, n) | `predicatesOut` | full | |
| 3 | arcsIn(G, n) | `arcsIn` | full | |
| 3 | predicatesIn(G, n) | `predicatesIn` | full | |
| 3 | neigh(G, n) = arcsOut ∪ arcsIn | `neigh` | full | set union (self-loop counted once) |
| 3 | predicates(G, n) | `predicates` | full | |
| 3 | namespaces foaf, rdf, rdfs, shex, xsd | `xsdNs`, `rdf_type`, `rdf_langString`, ... | simplified | only the IRIs used are defined |
| 4 | ShExC document conformance (grammar of Sec. 6 yielding valid ShExJ) | — | omitted | ShExC not translated |
| 4 | ShExJ document conformance (valid JSON-LD, conforms to Appendix A) | — | omitted | JSON/JSON-LD text not modelled; abstract-syntax conformance is `Schema.wf` |
| 4 | interpreting JSON as JSON-LD (JSON-LD 4.8) | — | omitted | delegated to JSON-LD |
| 4 | other RDF documents graph-isomorphic to a ShExJ document | — | omitted | RDF serialisation of schemas not modelled |
| 5.1 | Schema { startActs, start, imports, shapes } | `Schema` | full | `[X+]?` as `List X` (empty = absent) |
| 5.1 | "shapes is a mapping from shape label to shape expression" | `Schema.labelsUnique`, `shapeExprWithId` | full | |
| 5.2 | isValid(G, Sch, ism): every (n, sl) in ism satisfies the expression identified by sl with completeTyping | `isValid` (declarative), `isValidB` | full | declarative typing given by any list with the members of completeTyping |
| 5.2 | typing: set of pairs (n, s), n a node in G, s a Shape in Sch's shapes | `Typing`, `IsTyping`, `nodesOf`, `Schema.allShapes` | full | Shapes compared structurally (Observation 21) |
| 5.2 | correct typing: matchesShape(n, s, G, Sch, typing) for every pair | `CorrectTyping`, `correctTypingB` | full | |
| 5.2 | "completeTyping(G, Sch) is a unique correct typing that exists for every graph and every ShEx schema that satisfies the schema requirements" | — | omitted | stated claim, not proved (see below) |
| 5.2 | number of strata = number of maximal SCCs of the dependency graph | `numStrata`, `sameSCC`, `depReach` | full | reachability by |V| closure steps |
| 5.2 | stratification (two conditions, values 1..k) | `isStratification` | full | decidable check; `computeStratification` constructs one |
| 5.2 | "The existence of a stratification for every schema is guaranteed by the negation requirement" | `Sec574.stratification_exists_without_negation_requirement` | full | claim checked to be misattributed (Observation 11) |
| 5.2 | completeTypingOn(1, G, Sch) | `completeTypingOn` (case 1) | full | also `completeTypingOnBrute`, `completeTypingOnGfp` |
| 5.2 | completeTypingOn(i, G, Sch), 2 ≤ i ≤ k | `completeTypingOn` (case i+2) | full | |
| 5.2 | completeTyping(G, Sch) = completeTypingOn(k, G, Sch) | `completeTyping`, `completeTypingB` | full | |
| 5.2 | Note: completeTyping independent of the stratification | example in `Sec5106` | full | checked on one example only; general claim not proved |
| 5.2 | "it is sufficient to compute only a portion of completeTyping" | — | omitted | algorithmic remark; the validator computes the whole typing |
| 5.3 | four kinds of objects combined with And, Or, Not | `ShapeExpr` | full | |
| 5.3.1 | shapeExpr alternatives | `ShapeExpr` | full | |
| 5.3.1 | ShapeOr { id? shapeExprs:[shapeExpr{2,}] } | `ShapeExpr.shapeOr`, `arityOk` | full | |
| 5.3.1 | ShapeAnd { id? shapeExprs:[shapeExpr{2,}] } | `ShapeExpr.shapeAnd`, `arityOk` | full | |
| 5.3.1 | ShapeNot { id? shapeExpr } | `ShapeExpr.shapeNot` | full | |
| 5.3.1 | ShapeExternal { id? } | `ShapeExpr.shapeExternal` | full | |
| 5.3.2 | satisfies: NodeConstraint → satisfies2 | `satStep` | full | |
| 5.3.2 | satisfies: Shape → (n, se) ∈ t | `satStep`, `inTyping`, `satisfies_shape` | full | |
| 5.3.2 | satisfies: ShapeOr | `satStepOr`, `satisfies_or` | full | |
| 5.3.2 | satisfies: ShapeAnd | `satStepAnd`, `satisfies_and` | full | |
| 5.3.2 | satisfies: ShapeNot → notSatisfies | `satStep`, `satisfies_not` | full | |
| 5.3.2 | satisfies: ShapeExternal → implementation-specific | `Params.external` | parameter | |
| 5.3.2 | satisfies: shapeExprRef → definition | `satStep`, `satisfies_ref` | full | fuel per reference |
| 5.3.2 | notSatisfies | `notSatisfies` | full | |
| 5.4 | NodeConstraint { id? nodeKind? datatype? xsFacet* values? } | `NodeConstraint` | full | |
| 5.4 | xsFacet = stringFacet \| numericFacet | `XsFacet` | full | |
| 5.4 | stringFacet (length, minlength, maxlength, pattern + flags) | `XsFacet` | full | |
| 5.4 | numericFacet (min/max inclusive/exclusive, totaldigits, fractiondigits) | `XsFacet` | full | |
| 5.4 | numericLiteral = INTEGER \| DECIMAL \| DOUBLE | `NumericLiteral` | full | DECIMAL/DOUBLE kept lexically |
| 5.4 | valueSetValue alternatives | `ValueSetValue` | full | |
| 5.4 | objectValue = IRIREF \| ObjectLiteral; ObjectLiteral { value language? type? } | `ObjectValue`, `ObjectLiteral`, `ObjectValue.toTerm` | full | |
| 5.4 | IriStem, IriStemRange (stem IRIREF\|Wildcard, exclusions IRIREF\|IriStem) | `ValueSetValue.iriStem/iriStemRange`, `StemOrWildcard`, `Exclusion` | full | |
| 5.4 | LiteralStem, LiteralStemRange | `ValueSetValue.literalStem/literalStemRange` | full | |
| 5.4 | Language, LanguageStem, LanguageStemRange | `ValueSetValue.language/languageStem/languageStemRange` | full | |
| 5.4 | Wildcard { } | `StemOrWildcard.wildcard` | full | |
| 5.4.1 | satisfies2(n, nc): every constraint value v present has nodeSatisfies(n, v) | `satisfies2` | full | |
| 5.4.2 | nodeKind iri / bnode / literal / nonliteral (4 bullets) | `nodeKindSatisfies` | full | |
| 5.4.3 | datatype: n is a literal with datatype v | `datatypeSatisfies` | full | |
| 5.4.3 | lexical form castable to v for SPARQL operand types; constructor-function types MUST be tested; extensions MAY add | `Params.testedDatatype`, `Params.validLexical`, `Params.Assumptions`, `sparqlOperandDatatypes` | parameter | integer-derived, string, boolean checked in `baseParams`; xsd:date only in the example oracle (Observation 17) |
| 5.4.4 | lex of a literal / IRI / blank node (3 bullets) | `lexOf` | full | |
| 5.4.4 | len = number of code points | `lenOf` | full | |
| 5.4.4 | length: v = len | `stringFacetSatisfies` | full | |
| 5.4.4 | minlength | `stringFacetSatisfies`, `stringFacetLiteral` | full | text's inequality reversed; both readings given (Observation 1) |
| 5.4.4 | maxlength | `stringFacetSatisfies`, `stringFacetLiteral` | full | as above |
| 5.4.4 | pattern: unescape, fn:matches(lex, re, flags) | `Params.regexMatches` | parameter | XPath regular expressions and \u/\U unescaping not modelled |
| 5.4.5 | numeric facets apply to the numeric value of SPARQL numeric literals; "Numeric constraints on non-numeric values fail" | `Params.numValue`, `numericFacetSatisfies` | parameter | value function is a parameter; failure on `none` is built in; integers built in (`intValue`) |
| 5.4.5 | totaldigits / fractiondigits on values not derived from xsd:decimal fail | `Params.totalDigits/fractionDigits` returning `none` | full | given the parameter |
| 5.4.5 | mininclusive: v <= num | `numericFacetSatisfies` | full | over parameter order |
| 5.4.5 | minexclusive: v < num | `numericFacetSatisfies` | full | |
| 5.4.5 | maxinclusive: v >= num | `numericFacetSatisfies` | full | |
| 5.4.5 | maxexclusive: v > num | `numericFacetSatisfies` | full | |
| 5.4.5 | totaldigits (canonical form digit count) | `numericFacetSatisfies`, `numericFacetLiteral`, `Params.totalDigits` | parameter | canonical form is a parameter; text's comparison reversed (Observation 2) |
| 5.4.5 | fractiondigits (digits right of the point, trailing zeros ignored) | as above with `Params.fractionDigits` | parameter | same |
| 5.4.5 | comparisons after XPath numeric type promotion | `Params.le`, `Params.lt`, `Params.litValue` | parameter | Int instance in `baseParams` |
| 5.4.6 | values: n matches some valueSetValue | `valuesSatisfies` | full | |
| 5.4.6 | match objectValue: n = vsv | `valueSetValueMatches` | full | |
| 5.4.6 | match Language: language tag l = lt | `valueSetValueMatches` | full | exact string equality, as written |
| 5.4.6 | match IriStem / LiteralStem / LanguageStem: nodeIn(n, st) | `valueSetValueMatches`, `nodeInStem` | full | |
| 5.4.6 | match ...StemRange: nodeIn(n, st) and no exclusion applies | `stemRangeMatches`, `valueSetValueMatchesLiteral` | full | stem read as a stem (Observation 3); literal reading kept |
| 5.4.6 | match Wildcard with exclusions | `stemRangeMatches` (wildcard) | full | no node-kind test, as written (Values example 3) |
| 5.4.6 | nodeIn: n = s | `nodeInExclusion` (value) | full | plain exclusion compared by IRI / lexical form / tag (Observation 4) |
| 5.4.6 | nodeIn: IriStem, fn:starts-with | `nodeInStem` | full | |
| 5.4.6 | nodeIn: LiteralStem, starts-with on lexical value | `nodeInStem` | full | |
| 5.4.6 | nodeIn: LanguageStem, RFC 4647 basic filtering | `nodeInStem`, `basicFilter` | full | ASCII case-insensitive, `*` matches all |
| 5.5 | triple expressions with grouping and choice; shapes with flags | `TripleExpr`, `Shape` | full | |
| 5.5.1 | Shape { id? closed? extra? expression? semActs? annotations? } | `Shape.mk` + accessors | full | |
| 5.5.1 | tripleExpr = EachOf \| OneOf \| TripleConstraint \| tripleExprRef | `TripleExpr` | full | |
| 5.5.1 | EachOf { id? expressions{2,} min? max? semActs? annotations? } | `TripleExpr.eachOf`, `arityOk` | full | |
| 5.5.1 | OneOf { ... } | `TripleExpr.oneOf`, `arityOk` | full | |
| 5.5.1 | TripleConstraint { id? inverse? predicate valueExpr? min? max? semActs? annotations? } | `TripleExpr.tripleConstraint` | full | |
| 5.5.1 | tripleExprLabel = IRIREF \| BNODE | `Label` | full | |
| 5.5.2 | matchesShape: neigh partitioned into matched / remainder with matches(matched, expression) | `matchesShapeP`, `matchesShapeB` | full | |
| 5.5.2 | expression absent: remainder = neigh | `matchesShapeP`, `matchesShapeB` | full | |
| 5.5.2 | outs = remainder ∩ arcsOut | `outsOf` | full | |
| 5.5.2 | matchables: outs whose predicate appears in a TripleConstraint of expression; Ø if absent | `matchablesOf` | full | read through tripleExprRefs (Observation 8) |
| 5.5.2 | no matchable matches a TripleConstraint | `remainderOk`, `tcMatches` | full | single-triple rule, cardinality ignored |
| 5.5.2 | unmatchables = outs \ matchables | `unmatchablesOf` | full | |
| 5.5.2 | no matchable whose predicate is not in extra | `remainderOk` | full | |
| 5.5.2 | closed is false or unmatchables is empty | `remainderOk` | full | |
| 5.5.2 | matches: semActs rule (semActsSatisfied) | `matchesStepP`, `matchesStepB` | full | evaluated once per match of expr (Observation 24) |
| 5.5.2 | matches: cardinality rule, max -1 unbounded, k subsets | `cardP`, `cardB` | full | blocks may be empty (Observation 6) |
| 5.5.2 | matches: OneOf | `matchesSomeP`, `matchesSomeB` | full | |
| 5.5.2 | matches: EachOf (partition over subexpressions) | `matchesEachP`, `matchesEachB` | full | |
| 5.5.2 | matches: TripleConstraint (one triple, predicate, value, inverse ⇒ arcsIn else arcsOut, valueExpr) | `tcMatchesTriple` | full | focus node made explicit (Observation 16) |
| 5.5.2 | matches: tripleExprRef | `matchesStepP` / `matchesStepB` (ref) | full | text garbled; read as matches of the referenced expression (Observation 7) |
| 5.6 | each import IRI resolved; representation interpreted as ShEx | `Resolver` | parameter | |
| 5.6 | imported shapeExprs in scope for shape references | `Schema.withImports` | full | |
| 5.6 | imported labelled tripleExprs in scope | `Schema.withImports` (via `Schema.allTripleExprs`) | full | |
| 5.6 | transitive imports in scope | `importClosure` | full | fuel |
| 5.6 | redundant and circular imports treated as one | `importClosure` (dedup, own IRI excluded) | full | importing schema's own IRI is an argument (Observation 27) |
| 5.6 | imported schema's start ignored | `Schema.withImports` | full | |
| 5.6 | error: shared labels | `importError` | full | |
| 5.6 | error: imported schema has startActs | `importError` | full | |
| 5.6 | error: reference unresolvable after imports (Import example 4) | `importError` | full | |
| 5.7 | three structural requirements | `schemaRequirements` | full | |
| 5.7.1 | startActs evaluate successfully | `conformsLiteral`, `conforms` | full | |
| 5.7.1 | each se[i] references a ShapeExpr in shapes | `conformsLiteral`, `conforms` | full | |
| 5.7.1 | satisfies(n, se[i], G, Sch, m) with the ShapeMap m as typing | `conformsLiteral`, `typingOfMap`; intended `conforms` | full | literal reading is vacuous (Observation 13) |
| 5.7.2 | shapeExprRef MUST appear in shapes (or imported) | `shapeRefsResolve` | full | |
| 5.7.2 | corresponding expression MUST be a Shape | `shapeRefsTargetShapes` | full | kept apart: contradicts examples (Observation 9) |
| 5.7.2 | shapeExprWithId | `shapeExprWithId` | full | |
| 5.7.2 | shapeExprRefClosure (2 bullets) | `ShapeExpr.directRefs`, `shapeExprRefClosure` | full | does not enter Shapes (Observation 22); fuel |
| 5.7.2 | MUST NOT define sl in the closure of its definition | `noShapeSelfRef` | full | |
| 5.7.3 | tripleExprRef MUST identify a triple expression | `tripleRefsResolve` | full | |
| 5.7.3 | tripleExprWithId | `tripleExprWithId` | full | |
| 5.7.3 | tripleExprRefClosure (2 bullets) | `TripleExpr.directRefs`, `tripleExprRefClosure` | full | fuel |
| 5.7.3 | MUST NOT define tl in the closure of its definition | `noTripleSelfRef` | full | |
| 5.7.4 | no cycle of the dependency graph traversing a negated reference | `negationRequirement` | full | |
| 5.7.4 | atomicShapes(se) (3 bullets) | `atomicShapesPol`, `atomicShapes`, `ShapeExpr.directShapesPol/directRefsPol` | full | fuel |
| 5.7.4 | atomicTripleConstraints(te) (2 bullets) | `atomicTripleConstraints`, `TripleExpr.directTCs` | full | second bullet's "te" read as "tc" (Observation 28) |
| 5.7.4 | reference from s1 to s2 (4 conditions) | `referencesOf`, `hasReference` | full | |
| 5.7.4 | negated reference: odd number of ShapeNot in the closure of tc.valueExpr | `atomicShapesPol` (parity) | full | parity counted along each reference chain (Observation 23) |
| 5.7.4 | negated reference: tc has predicate p and s1 has extra p | `referencesOf` | full | |
| 5.7.4 | dependency graph: vertices all Shapes in shapes of Sch | `Schema.allShapes` | full | |
| 5.7.4 | negative edge / positive edge | `depEdges` | full | |
| 5.8 | semantic actions appear in startActs and Shape/OneOf/EachOf/TripleConstraint semActs | `Schema.startActs`, `Shape.semActs`, `TripleExpr.semActs` | full | Shape semActs never evaluated by the text (Observation 15) |
| 5.8 | SemAct { name code? } | `SemAct` | full | |
| 5.8.1 | semActsSatisfied returns success or failure; individual evaluation implementation-dependent | `Params.semActsSatisfied` | parameter | no access to context (s, p, o) as the text's signature has none |
| 5.8.2 | use, informative | `Sec58` examples | full | example checked; printing not modelled |
| 5.9 | Annotation { predicate object } | `Annotation` | full | |
| 5.9 | annotations appear in Shape, OneOf, EachOf, TripleConstraint | `Shape.annotations`, `TripleExpr.annotations` | full | |
| 5.9.1 | informative: annotations do not affect conformance | `Sec59` example | full | holds by construction (no rule reads annotations); general invariance theorem not stated |
| 5.10 | validation examples 5.10.1–5.10.7 | `Sec5101` … `Sec5107` | full | all verdicts reproduced; trace errors noted (Observation 18) |
| 6 | ShExC prose: semantic actions before the first declaration are startActs, after it belong to the previous declaration | — | omitted | ShExC not translated |
| A | ShExJ @context http://www.w3.org/ns/shex.jsonld (MAY include; MUST act as if present) | — | omitted | JSON-LD |
| A | ShExJ as serialisation of an RDF graph in the ShEx vocabulary; processors MAY interpret it so | — | omitted | RDF form not modelled |
| A | "In ShExJ, the unbounded cardinality constraint is -1" | `TripleExpr.maxC`, `cardP`, `cardB` | full | |
| A | complete ShExJ grammar (repeats Sec. 5) | Syntax.lean types | full | differences in `+` marks noted (Observation 19) |
| A | terminal IRIREF | `Terminal.isIRIREF` | full | Observation 14 |
| A | terminal BNODE | `Terminal.isBNODE` | full | |
| A | terminal BOOL | `Terminal.isBOOL` | full | |
| A | terminal INTEGER | `Terminal.isINTEGER` | full | |
| A | terminal DECIMAL | `Terminal.isDECIMAL` | full | |
| A | terminal DOUBLE | `Terminal.isDOUBLE` | full | |
| A | terminal LANGTAG | `Terminal.isLANGTAG` | full | |
| A | terminal STRING ("any JSON string") | `String` | full | |
| A | component PN_PREFIX | — | omitted | not referenced by any ShExJ terminal |
| A | component PN_CHARS_BASE | `Terminal.isPN_CHARS_BASE` | full | |
| A | component PN_CHARS | `Terminal.isPN_CHARS` | full | |
| A | component PN_CHARS_U | `Terminal.isPN_CHARS_U` | full | |
| A | component UCHAR | `Terminal.isUCHAR` | full | |
| A | component HEX | `Terminal.isHEX` | full | |
| A | component EXPONENT | `Terminal.isEXPONENT` | full | |
| A | terminals used in the abstract syntax are not enforced by `Schema.wf` | — | simplified | recognizers exist but are not wired into `Schema.wf` |
| B | ShEx Shape (ShEx schema of ShEx schemas) | — | omitted | non-normative |
| C | IANA Considerations (media type registration) | — | omitted | no formal content |
| D | Security Considerations | — | omitted | informative, no formal content |
| 6 | ShExC [1] shexDoc and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [2] directive and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [3] baseDecl and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [4] prefixDecl and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [4½] importDecl and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [5] notStartAction and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [6] start and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [7] startActions and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [8] statement and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [9] shapeExprDecl and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [10] shapeExpression and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [11] inlineShapeExpression and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [12] shapeOr and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [13] inlineShapeOr and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [14] shapeAnd and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [15] inlineShapeAnd and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [16] shapeNot and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [17] inlineShapeNot and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [18] shapeAtom and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [19] shapeAtomNoRef and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [20] inlineShapeAtom and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [21] shapeOrRef and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [22] inlineShapeOrRef and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [23] shapeRef and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [24] litNodeConstraint and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [25] nonLitNodeConstraint and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [26] nonLiteralKind and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [27] xsFacet and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [28] stringFacet and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [29] stringLength and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [30] numericFacet and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [31] numericRange and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [32] numericLength and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [33] shapeDefinition and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [34] inlineShapeDefinition and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [35] extraPropertySet and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [36] tripleExpression and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [37] oneOfTripleExpr and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [38] multiElementOneOf and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [40] groupTripleExpr and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [41] singleElementGroup and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [42] multiElementGroup and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [43] unaryTripleExpr and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [44] bracketedTripleExpr and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [45] tripleConstraint and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [46] cardinality and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [47] senseFlags and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [48] valueSet and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [49] valueSetValue and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [50] exclusion and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [51] iriRange and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [52] iriExclusion and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [53] literalRange and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [54] literalExclusion and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [55] languageRange and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [56] languageExclusion and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [57] include and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [58] annotation and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [59] semanticActions and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [60] codeDecl and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [13t] literal and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [61] predicate and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [62] datatype and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [63] shapeExprLabel and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [64] tripleExprLabel and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [16t] numericLiteral and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [65] rdfLiteral and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [134s] booleanLiteral and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [135s] string and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [66] langString and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [136s] iri and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [137s] prefixedName and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [138s] blankNode and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [67] <CODE> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [68] <REPEAT_RANGE> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [69] <RDF_TYPE> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [18t] <IRIREF> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [140s] <PNAME_NS> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [141s] <PNAME_LN> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [70] <ATPNAME_NS> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [71] <ATPNAME_LN> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [72] <REGEXP> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [142s] <BLANK_NODE_LABEL> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [145s] <LANGTAG> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [19t] <INTEGER> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [20t] <DECIMAL> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [21t] <DOUBLE> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [155s] <EXPONENT> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [156s] <STRING_LITERAL1> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [157s] <STRING_LITERAL2> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [158s] <STRING_LITERAL_LONG1> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [159s] <STRING_LITERAL_LONG2> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [73] <LANG_STRING_LITERAL1> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [74] <LANG_STRING_LITERAL2> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [75] <LANG_STRING_LITERAL_LONG1> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [76] <LANG_STRING_LITERAL_LONG2> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [26t] <UCHAR> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [160s] <ECHAR> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [164s] <PN_CHARS_BASE> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [165s] <PN_CHARS_U> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [167s] <PN_CHARS> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [168s] <PN_PREFIX> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [77] <PN_LOCAL> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [170s] <PLX> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [171s] <PERCENT> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [172s] <HEX> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [173s] <PN_LOCAL_ESC> and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |
| 6 | ShExC [98] PASSED TOKENS and its ShExJ mapping | — | omitted | concrete syntax; not in the scope set for this translation (no ShExC parser) |

## Validation

All checks are `example`s or theorems in `Examples.lean` and `SchemaExamples.lean`, closed by
`decide +kernel` (kernel evaluation of the executable definitions; no `native_decide`) or
short proofs. The parameters are `exParams` (built-in integers, strings, booleans; example
oracles for xsd:date and for the one regular expression of String Facets example 2).

| Spec example | Lean | Result |
|---|---|---|
| Sec. 3 arcsOut / arcsIn / neigh of _:User2 | `Sec3` examples | as stated |
| Sec. 5.3.2 SE1/SE2/SE3 consequences, and the reference example | `sec532_example`, `satisfies_ref` (general theorems) | proved for all inputs |
| 5.4.2 Node Kind example 1 | `Sec54` (`nkSch`) | pass, fail, fail |
| 5.4.3 Datatype examples 1 and 2 | `Sec54` (`dt1Sch`, `dt2Sch`) | as stated (example 1 needs the xsd:date extension) |
| 5.4.4 String Facets examples 1 and 2 | `Sec54` (`sf1Sch`, `sf2Sch`) | as stated (example 2 with the example regex oracle) |
| 5.4.4 String Facets example 3 (escapes in patterns) | — | not checked: needs a regular-expression engine (parameter) |
| 5.4.5 Numeric Facets example 1 | `Sec54` (`nf1Sch`) | pass, pass, fail, fail |
| 5.4.6 Values examples 1–3 | `Sec54` (`v1Sch`, `v2Sch`, `v3Sch`) | as stated; extra language-stem and literal-range checks |
| 5.5.2 cardinality {2,3}, EachOf, inverse ^dc:author, tripleExprRef | `Sec552` | as stated |
| 5.6 Import examples 1–4 | `Sec56` | as stated, each of the three errors of example 4 separately |
| 5.7.2 two valid and three invalid references | `Sec57` | as stated |
| 5.7.3 one valid and two invalid references (+ a cycle) | `Sec57` | as stated |
| 5.7.4 nine negation-requirement examples | `Sec574.negation_examples` | 8 of 9 verdicts as stated; the US/UT example disagrees (Observation 5) |
| 5.8.2 Semantic Actions example 1 | `Sec58` | pass, pass, fail |
| 5.9.1 Annotations example 1 | `Sec59` | annotations change nothing |
| 5.10.1 Simple examples (IntConstraint; UserShape; EXTRA a) | `Sec5101`, `userShape_declarative` | pass; declarative matchesShape proved with the trace's partition |
| 5.10.2 Disjunction (three graphs, EXTRA, CLOSED) | `Sec5102` | pass, pass, fail, closed fail; the EXTRA claim fails (Observation 12) |
| 5.10.3 Dependent shape | `Sec5103` | pass; brute force over all 64 typings = greatest fixed point; typing correct |
| 5.10.4 Recursion | `Sec5104` | pass ×3; brute force (8 typings) = greatest fixed point |
| 5.10.5 Repeated property (two graphs + a failing one) | `Sec5105` | pass, pass, fail |
| 5.10.6 Repeated property with dependent shapes | `Sec5106` | pass; two stratifications give the same typing |
| 5.10.7 Negation via max 0 | `Sec5107`, `eachOf_declarative` | pass, fail; declarative matches proved with partition [[t1], []] |
| Appendix A terminals | `AppA` | LANGTAG, INTEGER, DECIMAL, DOUBLE, BNODE, IRIREF samples |
| Sec. 2.2 well-formedness | `WF` | ids, nested ids, `{2,}` |

Earlier audit: `audit/semweb/shacl.md` read ShEx 2.1 without formalising it and concluded that
the negation requirement counts both odd ShapeNot nesting and EXTRA predicates as negative
edges. Reproduced on the full model: `Sec574.extra_gives_negative_edge` (EXTRA self-reference
is a negative self-loop) and `Sec574.negation_examples` (ShapeNot parity through references).
The official test suite (shexSpec/shexTest) was not sampled: its cases are written in ShExC
and Turtle, for which no parser exists here.

## Stated claims not proved

- Sec. 5.2: "completeTyping(G, Sch) is a unique correct typing that exists for every graph and
  every ShEx schema that satisfies the schema requirements" — in particular that the union of
  all correct typings of a stratum is itself correct (needs monotonicity of matchesShape in the
  typing within a stratum; the negation requirement is what should provide it).
- Sec. 5.2 Note: completeTyping is the same for all stratifications (checked on 5.10.6 only).
- Sec. 5.2: "The existence of a stratification for every schema is guaranteed by the negation
  requirement" (shown misattributed, Observation 11; existence for every schema is true for
  any directed graph and is not proved in general here).
- Sec. 5.2: "it is sufficient to compute only a portion of completeTyping".
- Sec. 5.9.1: annotations never affect conformance (true by construction, no general
  invariance theorem stated).
- Our own modelling claims, not proved in general: `matchesB` agrees with `matchesP`
  (including the padding of empty blocks in `cardB`); `matchesShapeB` with `matchesShapeP`;
  `completeTypingOnGfp` and `completeTypingOnBrute` with `completeTypingOn`; fuel larger than
  the number of labels plus one is enough for schemas meeting 5.7.2 and 5.7.3;
  `computeStratification` always yields a stratification.

## Observations

Numbered as in the Lean doc comments. "New" means not in the earlier audit
(`audit/semweb/shacl.md`, which read ShEx 5.2 and 5.7.4 and found no defect).

1. **5.4.4 minlength/maxlength reversed.** "for "minlength" constraints, v >= len, for
   "maxlength" constraints, v <= len". Read literally MINLENGTH 10 rejects the 20-character
   IRI and accepts "Bob", the opposite of String Facets example 1
   (`Obs54.minlength_text_contradicts_example`, `maxlength_text_reversed`). Choice: the
   examples' reading (len ≥ v, len ≤ v); the literal one is `stringFacetLiteral`. New;
   possible specification defect (normative text contradicts its example).
2. **5.4.5 totaldigits/fractiondigits reversed.** "v is less than or equals the number of
   digits in the XML Schema canonical form". Literally TOTALDIGITS 3 accepts 12345 and
   rejects 12 (`Obs54.totaldigits_text_reversed`), the reverse of XML Schema. Choice: digits
   ≤ v; literal reading `numericFacetLiteral`. New; possible defect.
3. **5.4.6 stem ranges.** "vsv is a IriStemRange ... with stem st and exclusions excls and
   nodeIn(n, st) and there is no x in excls such that nodeIn(n, excl)". st is the stem
   string, so by nodeIn's first bullet ("n = s") the range would only admit the stem itself;
   Values example 2's issue5 would fail (`Obs54.stemRange_text_contradicts_example`); the
   bound variable x / excl mismatch is editorial. Choice: membership in the stem. New.
4. **5.4.6 plain exclusions.** For `exclusions:[LANGTAG|LanguageStem +]` and
   `[STRING|LiteralStem +]`, nodeIn(n, s) with "n = s" cannot hold (a node is never a
   language tag; a STRING could mean the xsd:string literal or any literal with that lexical
   form). Choice: compare the language tag, resp. the lexical form. New.
5. **5.7.4 contradictory examples.** "This indirect self-reference does not violate the
   negation requirement" (US {Up NOT @UT}, UT {Uq @US}) and "This negated, indirect
   self-reference violates the negation requirement" (S {p NOT @T}, T {q @S}) are the same
   schema up to renaming; the definition gives a cycle through a negative edge in both and
   rejects both (`Sec574.indirect_examples_same_verdict`). Choice: the definition. New;
   possible defect in the example.
6. **5.5.2 empty blocks.** "T can be partitioned into k subsets T[1], T[2],…T[k] such that
   min ≤ k ≤ max": whether subsets may be empty is not said. The 5.10.7 trace ("matches
   cardinality ([], tc2, m)") and EachOf with optional members need empty parts. Choice:
   empty blocks allowed (`cardP`; `cardB` pads). New (ambiguity).
7. **5.5.2 tripleExprRef rule garbled.** "expr is a tripleExprRef and satisfies(value,
   tripleExprWithId(tripleExprRef), G, Sch, Sch, m)" applies satisfies (for shape
   expressions) to a triple expression, uses an unbound `value` and passes Sch twice; its
   example speaks of a shape "with the id ... #PersonShape" where the reference is
   #nameExpr. Choice: matches(T, tripleExprWithId(ref), m). New (editorial).
8. **5.5.2 matchables.** "the triples in outs whose predicate appears in a TripleConstraint
   in expression": (a) whether through tripleExprRefs is unsaid — choice: yes
   (atomicTripleConstraints); (b) inverse constraints count too, so a node that has an
   outgoing dc:author arc fails `{ ^dc:author @<IssueShape> }` unless EXTRA dc:author
   (`Sec552.inverse_predicate_makes_outgoing_matchable`). Kept literal. New.
9. **5.7.2 "MUST be a Shape".** "the corresponding shape expression MUST be a Shape with a
   shapeExpr". The document's own schemas reference a ShapeAnd and a ShapeNot (5.7.4
   examples presented as valid: `Sec574.shapeRef_must_be_shape_contradicts_examples`) and a
   NodeConstraint label is validated in 5.10.1. Choice: the reference must resolve to some
   shape expression; the literal check is `shapeRefsTargetShapes`. New; possible defect.
10. **5.7.2 example misplaced.** "This shapeExprRef is invalid because there is no
    corresponding shape expression" shows `"expression": "#MissingShapeExpr"` / `&ex:...`,
    which is a tripleExprRef. Modelled as a triple reference (`Sec57.invalidMissing`). New
    (editorial).
11. **5.2 stratification.** "The existence of a stratification for every schema is guaranteed
    by the negation requirement." The definition of stratification does not mention negative
    edges; one exists for any schema (order the SCC condensation), e.g. for the schema
    S {p NOT @S} that violates the requirement
    (`Sec574.stratification_exists_without_negation_requirement`). What the negation
    requirement guarantees is that negative edges cross strata, which completeTypingOn needs.
    New (editorial; the earlier audit judged 5.7.4 sound, which this does not contradict).
12. **5.10.2 EXTRA claim false.** "Adding a foaf:familyName to S1's extra would allow this
    graph to satisfy the schema." The leftover familyName triple matches the triple
    constraint on foaf:familyName, which the second condition of matchesShape ("There is no
    triple in matchables which matches a TripleConstraint") forbids regardless of EXTRA
    (`Sec5102.extra_familyName_still_fails`). New; the example contradicts the definition.
13. **5.7.1 uses the ShapeMap as typing.** "satisfies(n, se[i], G, Sch, m)" passes the input
    map m where 5.3.2 expects a typing; a Shape is then satisfied just by being listed, so
    every graph conforms (`conformsLiteral_vacuous`; on an example
    `Sec571.conformsLiteral_accepts_empty_graph`, where isValid says fail). The 5.10 traces
    also write m in the typing position. Choice: `conforms` = startActs ∧ labels resolve ∧
    isValid. New; possible defect (two incompatible definitions of validation).
14. **Appendix A IRIREF.** "IRIREF : (PN_CHARS | '.' | ':' | '/' | '\\' | '#' | '@' | '%' |
    '&' | UCHAR)*" excludes '?', '=', '+', '~', ',', ';', so `http://a.example/s?x=1` is not
    a ShExJ IRIREF (`AppA.iriref_excludes_query`). Recognizer kept literal, not enforced by
    `Schema.wf`. New (minor).
15. **Shape semActs inert.** 5.8 lists Shape among the places semantic actions appear, but
    matchesShape never evaluates them (`WF.shape_semActs_inert`). Kept as written. New.
16. **5.5.2 hidden arguments.** matches(T, expr, m) refers to "arcsIn"/"arcsOut" and to
    satisfies(value, valueExpr, G, Sch, m) without n, G, Sch among its arguments. Choice: a
    matching context `MCtx` with the focus node. New (editorial).
17. **5.4.3 which datatypes are checked.** The text says lexical forms are checked "if v is in
    the set of SPARQL operand data types" and that those "required by SPARQL XPath
    Constructor Functions MUST be tested" (two different lists); Datatype example 1 rejects
    "2016-07"^^xsd:date, a type in neither, so the example presupposes an extension.
    Parameter `testedDatatype` with the operand list as assumption. Related to SHACL-3 of
    the earlier audit (same phrase in SHACL); the ShEx instance is new.
18. **Example traces.** 5.10.1 omits t4 from the remainder; 5.10.1 says the extra list is
    ["...#Teacher"] (it is rdf:type); 5.10.2 gives "outs = [t4] ... unmatchables = [t5]"
    although t5 is an arc in; 5.10.4 gives neigh(Issue1) = [t1] (t3 is an arc in); 5.10.5
    validates t3 against "d"; 5.10.7's failing trace has G = [t1] and t2 matched. Verdicts
    are unaffected; checked where cheap (`Sec5101`, `Sec5102`, `Sec5104`). New (editorial).
19. **Grammar drift between Sec. 5 and Appendix A.** `values:[valueSetValue+]?` vs
    `[valueSetValue]?`, `extra:[IRIREF+]?` vs `[IRIREF]?`, `imports:[IRI+]?` vs
    `[IRIREF]?`; ObjectLiteral's member "type" collides with the JSON "type" tag; "langague";
    5.5.2 examples write "shapeExprs" for OneOf/EachOf and "TripleExpression" for
    TripleConstraint. Choice: empty lists allowed. New (editorial).
20. **Nodes outside the graph.** "a typing is a set of pairs of the form (n, s) where n is a
    node in G", so a focus node absent from G fails every Shape, even `{ }`
    (`Sec571` last example). Kept literal. New (ambiguity; implementations differ).
21. **Shape identity.** Typings pair nodes with Shapes; two structurally equal Shapes in
    different places cannot be told apart. Choice: structural equality. New (modelling).
22. **Closure does not enter Shapes.** "sl appears as an atomic shapeExprRef in se" must not
    look inside a Shape's triple constraints, or the recursion example (5.10.4) would break
    5.7.2. Choice made accordingly. New (ambiguity).
23. **Parity through references.** "s2 appears under an odd number of ShapeNot in the
    shapeExprRef closure of tc.valueExpr": counted along each chain of references; any odd
    chain makes the reference negated. Consistent with all nine examples except
    Observation 5. New (ambiguity).
24. **semActs and cardinality.** The semActs rule precedes the cardinality rule, so the
    actions of a repeated expression run once per match of the whole, not per repetition.
    Kept as written. New (minor).
25. **completeTypingOn(1) uses "stratum(s) = 1", later strata "≤ i".** Equivalent because
    strata start at 1; modelled literally. No issue.
26. **Cardinality bounds.** No requirement min ≥ 0 or min ≤ max (or max ≥ -1) is stated.
    Not added to `Schema.wf`. New (gap).
27. **Circular imports.** Treating "circular imports" as one import needs the importing
    schema's own IRI, which the text never gives it. Parameter `self`. New (minor).
28. **atomicTripleConstraints typo.** Second bullet: "te is an atomic TripleConstraint in
    tripleExprWithId(tl)"; read as "tc". New (editorial).
29. **Language tags compared exactly.** Language value-set entries use "l = lt" while
    LanguageStem uses RFC 4647 matching (case-insensitive); so `[@en]` rejects "x"@EN but
    `[@en~]` accepts it. Kept as written. New (minor).
