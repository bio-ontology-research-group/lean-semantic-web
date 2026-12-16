# Shape Expressions Language 2.1: Lean translation coverage

## Documents

- Shape Expressions Language 2.1, Final Community Group Report 8 October 2019 (Shape
  Expressions Community Group; editors Prud'hommeaux, Boneva, Labra Gayo, Kellogg).
  Latest version https://shex.io/shex-semantics/ ; dated version
  http://shex.io/shex-semantics-20191008/ (byte-identical download).
  Saved: `semweb-audit-scratch/full/shex/src/shex-semantics.html`,
  `shex-semantics-20191008.html`, text dump `shex-semantics.txt`.
- No errata page exists; issues live in the GitHub tracker shexSpec/spec (not consulted).
- Lean: `Owl2Verify/SemWeb/Full/Shex.lean` importing the 36 parts under
  `Owl2Verify/SemWeb/Full/Shex/`: Syntax, Semantics, Validation, Examples, SchemaExamples,
  ShExCLex, ShExC, ShExJ, ShExCExamples, ShExCExamplesB, ShExCExamplesC, C2-C5,
  ShExCExamplesD, D2, D3, ShExCExamplesE, ShExCChecks, ShExCChecks2, ShExCChecks3, ShExR,
  ShExRPieces1-13; namespace `Owl2Verify.SemWeb.Full.Shex`.

## Summary

- Inventory: 282 items (174 outside the ShExC grammar, 108 ShExC productions and terminals).
- Status: 261 full, 2 simplified, 13 parameter, 1 omitted, 5 informative. The omitted row is a stated
  claim of 5.2 (existence and uniqueness of completeTyping, not proved); the JSON-LD
  interpretation and RDF forms of ShExJ documents are parameters (`ShExJ.JsonLdProcessor`).
- Lean: 8,071 lines in 37 files (the aggregator and 36 parts); 203 theorems and 92 `example`s,
  all closed by `decide +kernel`, `simp`, `rfl` or short proofs. Axioms of the theorems:
  `propext`, `Classical.choice`, `Quot.sound` only (checked with `#print axioms`).
- The executable validator: `isValidB` / `validate` (Validation.lean) computes
  completeTyping stratum by stratum as a greatest fixed point and uses `matchesShapeB`, a
  search over all splits of the neighbourhood and all partitions of the matched triples.
  Reference following uses fuel. The ShExC compact syntax (Sec. 6) is a tokenizer
  (`ShExCLex.lean`) and a parser with the document's ShExJ mapping rules (`ShExC.lean`);
  ShExJ is read and printed as JSON text (`ShExJ.lean`).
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
  3. Kernel evaluation of the ShExC and ShExJ parsers costs one to six gigabytes of memory per
     check, so the parsers are checked on the document's examples one by one (and Appendix B
     declaration by declaration), not on the official test suite; ShExJ's JSON-LD reading
     (the @context, the RDF form) is the parameter `ShExJ.JsonLdProcessor`, not modelled.

## Coverage table

| Section | Item | Lean declaration | Status | Note |
|---|---|---|---|---|
| 2 | "RDF terms are represented as JSON-LD nodes": IRI, blank node, literal (xsd:string / language-tagged / datatyped) | `Term`, `Term.str`, `Term.langStr`, `Term.typed`, `ObjectValue.toTerm`; JSON form `ShExJ.decObjectValue`, `ShExJ.encObjectValue`, `ShExJ.decLabel` | full | abstract terms, and their JSON string / `{"value": ...}` object encoding in the ShExJ reader and printer (checked by the `ex_L*` agreement theorems, e.g. `ex_L1690`, `ex_L3195`) |
| 2.1 | JSON grammar meta-notation (typeName { member* }, arrays, choice, `? + * {m,}`) | inductive types of Syntax.lean | informative | Notation convention for the grammar (how `typeName { member* }`, arrays and `? + *` are read); no requirement. The grammar itself is translated (Appendix A rows). |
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
| 3 | namespaces foaf, rdf, rdfs, shex, xsd | `ShExCChecks.docNamespaces`, `xsdNs`, `rdf_type`, `rdf_langString`; `docNamespaces_consistent` | full | the five bindings of the table, checked against the built-in IRIs |
| 4 | ShExC document conformance (grammar of Sec. 6 yielding valid ShExJ) | `ShExC.parseShExC`, `ShExC.parseShExCWith`, `ShExJ.Schema.toShExJ`; `ShExCExamples*`, `ShExCChecks` | full | text to abstract syntax; the ShExJ text of the result is printed by `toShExJ` |
| 4 | ShExJ document conformance (valid JSON-LD, conforms to Appendix A) | `ShExJ.ShExJDocument`, `ShExJ.JsonLdProcessor`, `ShExJ.decodeSchema`, `ShExJ.withShexContext`, `ShExJ.context_absent_as_present`, `ShExJ.other_context_rejected` | parameter | Valid JSON-LD is the explicit argument `JsonLdProcessor.valid` (JSON-LD 1.0); conformance to Appendix A is `decodeSchema` (strict). |
| 4 | interpreting JSON as JSON-LD (JSON-LD 4.8) | `ShExJ.interpretedAsShExJ`, `ShExJ.JsonLdProcessor.interpret` | parameter | JSON-LD 4.8 is the explicit argument `JsonLdProcessor.interpret`; the result must be a ShExJ document. |
| 4 | other RDF documents graph-isomorphic to a ShExJ document | `ShExJ.RdfDocumentComplies`, `ShExJ.GraphIso`, `ShExJ.GraphIso.refl`, `ShExJ.JsonLdProcessor.toRdf`, `ShExJ.rdfDocumentComplies_example` | parameter | Graph isomorphism (RDF 1.1 Concepts 3.6) by a blank-node bijection is defined; the RDF interpretation of a ShExJ document is the explicit argument `JsonLdProcessor.toRdf` (JSON-LD expansion and conversion). |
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
| 5.2 | "it is sufficient to compute only a portion of completeTyping" | - | informative | A remark about algorithms ("it is sufficient"); no requirement. The validator computes the whole typing. |
| 5.3 | four kinds of objects combined with And, Or, Not | `ShapeExpr` | full | |
| 5.3.1 | shapeExpr alternatives | `ShapeExpr` | full | |
| 5.3.1 | ShapeOr { id? shapeExprs:[shapeExpr{2,}] } | `ShapeExpr.shapeOr`, `ShapeExpr.arityOk` | full | |
| 5.3.1 | ShapeAnd { id? shapeExprs:[shapeExpr{2,}] } | `ShapeExpr.shapeAnd`, `ShapeExpr.arityOk` | full | |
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
| 5.5.1 | EachOf { id? expressions{2,} min? max? semActs? annotations? } | `TripleExpr.eachOf`, `TripleExpr.arityOk` | full | |
| 5.5.1 | OneOf { ... } | `TripleExpr.oneOf`, `TripleExpr.arityOk` | full | |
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
| 6 | ShExC prose: semantic actions before the first declaration are startActs, after it belong to the previous declaration | `ShExC.startActions`, `statement`, `buildSchema`; `p1_startActs` | full | |
| A | ShExJ @context http://www.w3.org/ns/shex.jsonld (MAY include; MUST act as if present) | `ShExJ.shexContext`, `ShExJ.withShexContext`, `ShExJ.decodeSchema`, `ShExJ.context_absent_as_present`, `ShExJ.other_context_rejected` | parameter | A missing top-level @context is read as present (`withShexContext`); any other context value is rejected by the strict decoder. JSON-LD expansion with the context is the explicit argument `JsonLdProcessor.toRdf`. |
| A | ShExJ as serialisation of an RDF graph in the ShEx vocabulary; processors MAY interpret it so | `ShExJ.RdfDocumentComplies` | informative | Processors MAY interpret a ShExJ document as an RDF graph (a permission); the graph reading is `JsonLdProcessor.toRdf`, used in the 4 row on RDF documents. |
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
| A | component PN_PREFIX | `ShExC.scanPnPrefix`; `t140_173` | full | used by the ShExC terminals PNAME_NS and PNAME_LN |
| A | component PN_CHARS_BASE | `Terminal.isPN_CHARS_BASE` | full | |
| A | component PN_CHARS | `Terminal.isPN_CHARS` | full | |
| A | component PN_CHARS_U | `Terminal.isPN_CHARS_U` | full | |
| A | component UCHAR | `Terminal.isUCHAR` | full | |
| A | component HEX | `Terminal.isHEX` | full | |
| A | component EXPONENT | `Terminal.isEXPONENT` | full | |
| A | terminals used in the abstract syntax are not enforced by `Schema.wf` | — | simplified | recognizers exist but are not wired into `Schema.wf` |
| B | ShEx Shape (ShEx schema of ShEx schemas) | `ShExR.shexrText`, `shexrPieces`, `shexrShapes`, `shexrSchemaT`, `shexrSchema`; `shexr_header`, `shexr_piece1` … `shexr_piece37`, `shexr_parses`, `shexr_requirements`, `shexr_start`, `g1_typing_correct`, `g1_closed`, `g_badtype`, `g2_typing_correct`, `g2_badkind` | full | transcribed verbatim (38 pieces); each declaration parsed by the ShExC parser in the kernel; the parse of the whole text in one piece is too large for the kernel and was confirmed only by evaluation; validation by exhibited correct typings, not by `isValidB` (memory); see Observation 51 |
| C | IANA Considerations (media type registration) | — | informative | no formal content |
| D | Security Considerations | — | informative | informative, no formal content |
| 6 | ShExC [1] shexDoc and its ShExJ mapping | `ShExC.shexDoc`, `buildSchema`; `p1_empty`, `p1_startActs` | full | see Observations 30-51 |
| 6 | ShExC [2] directive and its ShExJ mapping | `ShExC.directive` | full | transcribed, with its mapping |
| 6 | ShExC [3] baseDecl and its ShExJ mapping | `ShExC.baseDecl`; `p3_base` | full | transcribed, with its mapping |
| 6 | ShExC [4] prefixDecl and its ShExJ mapping | `ShExC.prefixDecl`; `p4_prefix` | full | transcribed, with its mapping |
| 6 | ShExC [4½] importDecl and its ShExJ mapping | `ShExC.importDecl`; `p4h_import` | full | transcribed, with its mapping |
| 6 | ShExC [5] notStartAction and its ShExJ mapping | `ShExC.notStartAction` | full | transcribed, with its mapping |
| 6 | ShExC [6] start and its ShExJ mapping | `ShExC.startP`; `p6_start`, `p6_two_starts` | full | transcribed, with its mapping |
| 6 | ShExC [7] startActions and its ShExJ mapping | `ShExC.startActions`; `p1_startActs` | full | transcribed, with its mapping |
| 6 | ShExC [8] statement and its ShExJ mapping | `ShExC.statement`; `p6_start` | full | transcribed, with its mapping |
| 6 | ShExC [9] shapeExprDecl and its ShExJ mapping | `ShExC.shapeExprDecl`, `ShapeExpr.setId`; `p9_decl`, `p9_ref_decl` | full | see Observations 30-51 |
| 6 | ShExC [10] shapeExpression and its ShExJ mapping | `ShExC.shapeExpression` | full | transcribed, with its mapping |
| 6 | ShExC [11] inlineShapeExpression and its ShExJ mapping | `ShExC.inlineShapeExpression` | full | transcribed, with its mapping |
| 6 | ShExC [12] shapeOr and its ShExJ mapping | `ShExC.shapeOr`, `mkOr`; `p12_or` | full | transcribed, with its mapping |
| 6 | ShExC [13] inlineShapeOr and its ShExJ mapping | `ShExC.inlineShapeOr`; `p13_inline` | full | transcribed, with its mapping |
| 6 | ShExC [14] shapeAnd and its ShExJ mapping | `ShExC.shapeAnd`, `mkAnd`; `p14_and_not` | full | transcribed, with its mapping |
| 6 | ShExC [15] inlineShapeAnd and its ShExJ mapping | `ShExC.inlineShapeAnd`; `p13_inline` | full | transcribed, with its mapping |
| 6 | ShExC [16] shapeNot and its ShExJ mapping | `ShExC.shapeNot`; `p14_and_not` | full | transcribed, with its mapping |
| 6 | ShExC [17] inlineShapeNot and its ShExJ mapping | `ShExC.inlineShapeNot`; `p13_inline` | full | transcribed, with its mapping |
| 6 | ShExC [18] shapeAtom and its ShExJ mapping | `ShExC.shapeAtom`, `andNC`; `p18_atoms`, `p18_paren_dot` | full | see Observations 30-51 |
| 6 | ShExC [19] shapeAtomNoRef and its ShExJ mapping | `ShExC.shapeAtomNoRef`; `p19_noref` | full | see Observations 30-51 |
| 6 | ShExC [20] inlineShapeAtom and its ShExJ mapping | `ShExC.inlineShapeAtom`; `p18_atoms` | full | see Observations 30-51 |
| 6 | ShExC [21] shapeOrRef and its ShExJ mapping | `ShExC.shapeOrRef`; `p23_refs` | full | transcribed, with its mapping |
| 6 | ShExC [22] inlineShapeOrRef and its ShExJ mapping | `ShExC.inlineShapeOrRef` | full | transcribed, with its mapping |
| 6 | ShExC [23] shapeRef and its ShExJ mapping | `ShExC.shapeRef`; `p23_refs` | full | transcribed, with its mapping |
| 6 | ShExC [24] litNodeConstraint and its ShExJ mapping | `ShExC.litNodeConstraint`; `p24_lit` | full | transcribed, with its mapping |
| 6 | ShExC [25] nonLitNodeConstraint and its ShExJ mapping | `ShExC.nonLitNodeConstraint`; `p25_nonlit` | full | transcribed, with its mapping |
| 6 | ShExC [26] nonLiteralKind and its ShExJ mapping | `ShExC.nonLiteralKind`; `p25_nonlit` | full | transcribed, with its mapping |
| 6 | ShExC [27] xsFacet and its ShExJ mapping | `ShExC.xsFacet`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [28] stringFacet and its ShExJ mapping | `ShExC.stringFacet`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [29] stringLength and its ShExJ mapping | `ShExC.stringLength`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [30] numericFacet and its ShExJ mapping | `ShExC.numericFacet`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [31] numericRange and its ShExJ mapping | `ShExC.numericRange`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [32] numericLength and its ShExJ mapping | `ShExC.numericLength`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [33] shapeDefinition and its ShExJ mapping | `ShExC.shapeDefinition`, `mkShape`; `p33_shape`, `p33_open` | full | transcribed, with its mapping |
| 6 | ShExC [34] inlineShapeDefinition and its ShExJ mapping | `ShExC.inlineShapeDefinition`; `p34_inline` | full | transcribed, with its mapping |
| 6 | ShExC [35] extraPropertySet and its ShExJ mapping | `ShExC.extraPropertySet`; `p33_shape` | full | transcribed, with its mapping |
| 6 | ShExC [36] tripleExpression and its ShExJ mapping | `ShExC.tripleExpression` | full | transcribed, with its mapping |
| 6 | ShExC [37] oneOfTripleExpr and its ShExJ mapping | `ShExC.oneOfTripleExpr`; `p38_oneof` | full | transcribed, with its mapping |
| 6 | ShExC [38] multiElementOneOf and its ShExJ mapping | `ShExC.multiElementOneOf`, `mkOneOf`; `p38_oneof` | full | transcribed, with its mapping |
| 6 | ShExC [40] groupTripleExpr and its ShExJ mapping | `ShExC.groupTripleExpr`; `p42_eachof` | full | transcribed, with its mapping |
| 6 | ShExC [41] singleElementGroup and its ShExJ mapping | `ShExC.singleElementGroup`; `ex_L1993` | full | transcribed, with its mapping |
| 6 | ShExC [42] multiElementGroup and its ShExJ mapping | `ShExC.multiElementGroup`, `mkEachOf`; `p42_eachof` | full | transcribed, with its mapping |
| 6 | ShExC [43] unaryTripleExpr and its ShExJ mapping | `ShExC.unaryTripleExpr`, `TripleExpr.setId`; `p43_labels` | full | transcribed, with its mapping |
| 6 | ShExC [44] bracketedTripleExpr and its ShExJ mapping | `ShExC.bracketedTripleExpr`, `applyPostfix`; `p44_bracketed`, `p44_nested_wrap` | full | see Observations 30-51 |
| 6 | ShExC [45] tripleConstraint and its ShExJ mapping | `ShExC.tripleConstraint`; `p45_tc` | full | transcribed, with its mapping |
| 6 | ShExC [46] cardinality and its ShExJ mapping | `ShExC.cardinality`; `p46_cardinality` | full | transcribed, with its mapping |
| 6 | ShExC [47] senseFlags and its ShExJ mapping | `ShExC.senseFlags`; `p45_tc` | full | transcribed, with its mapping |
| 6 | ShExC [48] valueSet and its ShExJ mapping | `ShExC.valueSet`; `p48_values`, `p48_empty` | full | transcribed, with its mapping |
| 6 | ShExC [49] valueSetValue and its ShExJ mapping | `ShExC.valueSetValue`, `wildcardRange`; `p49_wildcard`, `p49_mixed`, `p49_printed_rejects_example3` | full | see Observations 30-51 |
| 6 | ShExC [50] exclusion and its ShExJ mapping | `ShExC.exclusion`; `p49_wildcard` | full | see Observations 30-51 |
| 6 | ShExC [51] iriRange and its ShExJ mapping | `ShExC.iriRange`; `p51_iri`, `p51_printed_rejects_example2` | full | see Observations 30-51 |
| 6 | ShExC [52] iriExclusion and its ShExJ mapping | `ShExC.iriExclusion`; `p51_iri` | full | transcribed, with its mapping |
| 6 | ShExC [53] literalRange and its ShExJ mapping | `ShExC.literalRange`; `p53_literal` | full | transcribed, with its mapping |
| 6 | ShExC [54] literalExclusion and its ShExJ mapping | `ShExC.literalExclusion`; `p53_literal` | full | transcribed, with its mapping |
| 6 | ShExC [55] languageRange and its ShExJ mapping | `ShExC.languageRange`; `p55_language`, `p55_at_tilde` | full | see Observations 30-51 |
| 6 | ShExC [56] languageExclusion and its ShExJ mapping | `ShExC.languageExclusion`; `p55_language` | full | transcribed, with its mapping |
| 6 | ShExC [57] include and its ShExJ mapping | `ShExC.includeP`; `p57_include` | full | transcribed, with its mapping |
| 6 | ShExC [58] annotation and its ShExJ mapping | `ShExC.annotation`; `p58_annotation` | full | transcribed, with its mapping |
| 6 | ShExC [59] semanticActions and its ShExJ mapping | `ShExC.semanticActions`; `p1_startActs` | full | transcribed, with its mapping |
| 6 | ShExC [60] codeDecl and its ShExJ mapping | `ShExC.codeDecl`; `p60_code` | full | transcribed, with its mapping |
| 6 | ShExC [13t] literal and its ShExJ mapping | `ShExC.literal`; `p48_values` | full | transcribed, with its mapping |
| 6 | ShExC [61] predicate and its ShExJ mapping | `ShExC.predicate`; `p33_shape` | full | transcribed, with its mapping |
| 6 | ShExC [62] datatype and its ShExJ mapping | `ShExC.datatype`; `p24_lit` | full | transcribed, with its mapping |
| 6 | ShExC [63] shapeExprLabel and its ShExJ mapping | `ShExC.shapeExprLabel`; `p9_decl` | full | transcribed, with its mapping |
| 6 | ShExC [64] tripleExprLabel and its ShExJ mapping | `ShExC.tripleExprLabel`; `p43_labels` | full | transcribed, with its mapping |
| 6 | ShExC [16t] numericLiteral and its ShExJ mapping | `ShExC.numericLiteral`; `p27_facets` | full | transcribed, with its mapping |
| 6 | ShExC [65] rdfLiteral and its ShExJ mapping | `ShExC.rdfLiteral`; `p48_values` | full | transcribed, with its mapping |
| 6 | ShExC [134s] booleanLiteral and its ShExJ mapping | `ShExC.booleanLiteral`; `p48_values` | full | transcribed, with its mapping |
| 6 | ShExC [135s] string and its ShExJ mapping | `ShExC.string`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [66] langString and its ShExJ mapping | `ShExC.langString`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [136s] iri and its ShExJ mapping | `ShExC.iri`; `p3_base` | full | transcribed, with its mapping |
| 6 | ShExC [137s] prefixedName and its ShExJ mapping | `ShExC.prefixedName`; `p4_prefix` | full | transcribed, with its mapping |
| 6 | ShExC [138s] blankNode and its ShExJ mapping | `ShExC.blankNode`; `p9_decl` | full | transcribed, with its mapping |
| 6 | ShExC [67] <CODE> and its ShExJ mapping | `scanCode`; `t67_68` | full | see Observations 30-51 |
| 6 | ShExC [68] <REPEAT_RANGE> and its ShExJ mapping | `scanRepeat`; `t67_68` | full | transcribed, with its mapping |
| 6 | ShExC [69] <RDF_TYPE> and its ShExJ mapping | `classifyWord`; `t69` | full | transcribed, with its mapping |
| 6 | ShExC [18t] <IRIREF> and its ShExJ mapping | `scanIriref`, `resolveIRI`; `t18t`, `resolve_*` | full | transcribed, with its mapping |
| 6 | ShExC [140s] <PNAME_NS> and its ShExJ mapping | `scanName`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [141s] <PNAME_LN> and its ShExJ mapping | `scanName`, `scanPnLocal`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [70] <ATPNAME_NS> and its ShExJ mapping | `scanAt`; `t70_145` | full | transcribed, with its mapping |
| 6 | ShExC [71] <ATPNAME_LN> and its ShExJ mapping | `scanAt`; `t70_145` | full | transcribed, with its mapping |
| 6 | ShExC [72] <REGEXP> and its ShExJ mapping | `scanRegexp`; `t72`, `ex_L1543` | full | see Observations 30-51 |
| 6 | ShExC [142s] <BLANK_NODE_LABEL> and its ShExJ mapping | `scanBlank`; `t142` | full | transcribed, with its mapping |
| 6 | ShExC [145s] <LANGTAG> and its ShExJ mapping | `scanLangtag`; `t70_145` | full | transcribed, with its mapping |
| 6 | ShExC [19t] <INTEGER> and its ShExJ mapping | `scanNumber`; `t19_21` | full | transcribed, with its mapping |
| 6 | ShExC [20t] <DECIMAL> and its ShExJ mapping | `scanNumber`; `t19_21` | full | see Observations 30-51 |
| 6 | ShExC [21t] <DOUBLE> and its ShExJ mapping | `scanNumber`; `t19_21` | full | transcribed, with its mapping |
| 6 | ShExC [155s] <EXPONENT> and its ShExJ mapping | `scanExponent`; `t19_21` | full | transcribed, with its mapping |
| 6 | ShExC [156s] <STRING_LITERAL1> and its ShExJ mapping | `scanShortStr`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [157s] <STRING_LITERAL2> and its ShExJ mapping | `scanShortStr`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [158s] <STRING_LITERAL_LONG1> and its ShExJ mapping | `scanLongStr`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [159s] <STRING_LITERAL_LONG2> and its ShExJ mapping | `scanLongStr`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [73] <LANG_STRING_LITERAL1> and its ShExJ mapping | `scanString`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [74] <LANG_STRING_LITERAL2> and its ShExJ mapping | `scanString`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [75] <LANG_STRING_LITERAL_LONG1> and its ShExJ mapping | `scanString`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [76] <LANG_STRING_LITERAL_LONG2> and its ShExJ mapping | `scanString`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [26t] <UCHAR> and its ShExJ mapping | `scanUchar`; `t18t`, `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [160s] <ECHAR> and its ShExJ mapping | `scanEchar`; `t156_76` | full | transcribed, with its mapping |
| 6 | ShExC [164s] <PN_CHARS_BASE> and its ShExJ mapping | `Terminal.isPN_CHARS_BASE` (reused); `t164_167` | full | transcribed, with its mapping |
| 6 | ShExC [165s] <PN_CHARS_U> and its ShExJ mapping | `Terminal.isPN_CHARS_U`; `t164_167` | full | transcribed, with its mapping |
| 6 | ShExC [167s] <PN_CHARS> and its ShExJ mapping | `Terminal.isPN_CHARS`; `t164_167` | full | transcribed, with its mapping |
| 6 | ShExC [168s] <PN_PREFIX> and its ShExJ mapping | `scanPnPrefix`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [77] <PN_LOCAL> and its ShExJ mapping | `scanPnLocal`, `scanLocalRest`; `t140_173` | full | see Observations 30-51 |
| 6 | ShExC [170s] <PLX> and its ShExJ mapping | `scanPlx`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [171s] <PERCENT> and its ShExJ mapping | `scanPlx`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [172s] <HEX> and its ShExJ mapping | `Terminal.isHEX`, `hexVal`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [173s] <PN_LOCAL_ESC> and its ShExJ mapping | `localEscChars`, `scanPlx`; `t140_173` | full | transcribed, with its mapping |
| 6 | ShExC [98] PASSED TOKENS and its ShExJ mapping | `skipWs`, `skipBlockComment`; `t98` | full | see Observations 30-51 |

## Validation

All checks are `example`s or theorems in `Examples.lean`, `SchemaExamples.lean`,
`ShExCExamples*.lean`, `ShExCChecks*.lean` and `ShExR.lean`, closed by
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
| 5.4.4 String Facets example 3 (escapes in patterns) | `ex_L1543` | ShExC pattern unescaped to the printed ShExJ pattern; the matching verdicts are not checked (needs a regular-expression engine, parameter) |
| 5.4.5 Numeric Facets example 1 | `Sec54` (`nf1Sch`) | pass, pass, fail, fail |
| 5.4.6 Values examples 1–3 | `Sec54` (`v1Sch`, `v2Sch`, `v3Sch`) | as stated; extra language-stem and literal-range checks |
| 5.5.2 cardinality {2,3}, EachOf, inverse ^dc:author, tripleExprRef | `Sec552` | as stated |
| 5.6 Import examples 1–4 | `Sec56` | as stated, each of the three errors of example 4 separately |
| 5.7.2 two valid and three invalid references | `Sec57` | as stated |
| 5.7.3 one valid and two invalid references (+ a cycle) | `Sec57` | as stated |
| 5.7.4 nine negation-requirement examples | `Sec574.negation_examples` | 8 of 9 verdicts as stated; the US/UT example disagrees (Observation 5) |
| 5.8.2 Semantic Actions example 1 | `Sec58` | pass, pass, fail |
| 5.9.1 Annotations example 1 | `Sec59` | annotations change nothing |
| 5.10.1 Simple examples (IntConstraint; UserShape; EXTRA a) | `Sec5101`, `Sec5101.userShape_declarative` | pass; declarative matchesShape proved with the trace's partition |
| 5.10.2 Disjunction (three graphs, EXTRA, CLOSED) | `Sec5102` | pass, pass, fail, closed fail; the EXTRA claim fails (Observation 12) |
| 5.10.3 Dependent shape | `Sec5103` | pass; brute force over all 64 typings = greatest fixed point; typing correct |
| 5.10.4 Recursion | `Sec5104` | pass ×3; brute force (8 typings) = greatest fixed point |
| 5.10.5 Repeated property (two graphs + a failing one) | `Sec5105` | pass, pass, fail |
| 5.10.6 Repeated property with dependent shapes | `Sec5106` | pass; two stratifications give the same typing |
| 5.10.7 Negation via max 0 | `Sec5107`, `Sec5107.eachOf_declarative` | pass, fail; declarative matches proved with partition [[t1], []] |
| Appendix A terminals | `AppA` | LANGTAG, INTEGER, DECIMAL, DOUBLE, BNODE, IRIREF samples |
| Sec. 2.2 well-formedness | `WF` | ids, nested ids, `{2,}` |
| Sec. 3 namespace table | `docNamespaces_consistent` | agrees with the built-in IRIs |
| Every example printed in both ShExC and ShExJ (5.4.2-5.4.6, 5.5.2, 5.7.2-5.7.4, 5.8.2, 5.9.1, 5.10.1-5.10.7) | `ex_L<line>` in `ShExCExamples`, `ShExCExamplesB`, `C`-`C5`, `E` (e.g. `ex_L1341`, `ex_L1690`, `ex_L3411`, `ex_L4005`) | the ShExC text parses to the same abstract syntax as the ShExJ text |
| ShExJ-only examples of 2.2 and 5.5.2 given a ShExC counterpart | `ex_L861`, `ex_L873`, `ex_L1843`, `ex_L1895`, `ex_L1919`, `ex_L1933`, `ex_L1993`, `ex_L2012` | agree (5.5.2 fragments read with Appendix A member names, Observation 48) |
| 5.6 Import examples 1-4 in ShExC and ShExJ | `ex_L2105_*`, `ex_L2152_*`, `ex_L2214_*`, `ex_L2259_*` (`ShExCExamplesC2`, `D`, `D2`, `D3`) | printed forms fail where Observations 45 and 46 say; corrected forms agree |
| 5.10.7 ShExJ with duplicate members | `ex_L4166_json_printed_invalid`, `ex_L4166` | printed ShExJ rejected (Observation 47); corrected form agrees |
| Sec. 6 productions and terminals, one mapping check each | `p1_empty` … `p60_code` (`ShExCChecks`, `ShExCChecks2`), `t67_68` … `t98`, `p_rejects` (`ShExCChecks3`) | as the mapping rules state |
| Sec. 6 printed grammar [49]-[51] against Values examples 2 and 3 | `p49_printed_rejects_example3`, `p51_printed_rejects_example2`, `p51_printed_accepts_dot_form` | the printed grammar rejects both examples (Observation 39) |
| Turtle 6.3 / RFC 3986 Sec. 5.4 examples (relative IRI resolution of [18t]) | `resolve_rfc3986` | 18 of the 23 normal examples (5.4.1) and 3 abnormal ones (5.4.2) as in RFC 3986, and the BASE of Appendix B |
| Appendix B ShExR schema | `ShExR.shexr_header`, `shexr_piece1` … `shexr_piece37`, `shexr_parses`, `shexr_requirements`, `shexr_start`, `shexr_named_shapes`, `g1_typing_correct`, `g1_closed`, `g_badtype`, `g2_typing_correct`, `g2_badkind` | 37 shape expressions, each declaration parsed; meets 5.7; correct typings for the RDF form of two small schemas, three ill-formed variants rejected under the universal typing |

Earlier audit: `audit/semweb/shacl.md` read ShEx 2.1 without formalising it and concluded that
the negation requirement counts both odd ShapeNot nesting and EXTRA predicates as negative
edges. Reproduced on the full model: `Sec574.extra_gives_negative_edge` (EXTRA self-reference
is a negative self-loop) and `Sec574.negation_examples` (ShapeNot parity through references).
The official test suite (shexSpec/shexTest) was not sampled. Its schemas are ShExC/ShExJ pairs
that the parsers here could now check, but each ShExC-against-ShExJ check costs one to six
gigabytes of memory and up to a minute and a half of kernel evaluation on the shared machine,
and its validation cases need a Turtle parser, which this module does not have.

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
- Modelling claims of the completion pass, not proved in general: the PEG-style ShExC parser
  accepts exactly the language of the grammar of Sec. 6 (checked on every example and one
  case per production); the fuel `16 * (n + 1)` suffices; `encodeSchema` followed by
  `decodeSchema` is the identity on well-formed schemas; parsing Appendix B in one piece gives
  the same schema as parsing its 38 pieces (confirmed by evaluation with `#eval`, too large
  for the kernel); matchesShape is monotone in the typing for schemas without negative
  dependency edges (used to read the Appendix B rejection checks under the universal typing).

## Observations

Numbered as in the Lean doc comments. "New" means not in the earlier audit
(`audit/semweb/shacl.md`, which read ShEx 5.2 and 5.7.4 and found no defect).

1. **5.4.4 minlength/maxlength reversed.** "for "minlength" constraints, v >= len, for
   "maxlength" constraints, v <= len". Read literally MINLENGTH 10 rejects the 20-character
   IRI and accepts "Bob", the opposite of String Facets example 1
   (`Obs54.minlength_text_contradicts_example`, `Obs54.maxlength_text_reversed`). Choice: the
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
    Parameter `Params.testedDatatype` with the operand list as assumption. Related to SHACL-3 of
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
    different places cannot be told apart. Choice: structural equality. New (modelling). Review: refuted, matchesShape depends only on the Shape's structure, so equal Shapes always get the same verdict.
22. **Closure does not enter Shapes.** "sl appears as an atomic shapeExprRef in se" must not
    look inside a Shape's triple constraints, or the recursion example (5.10.4) would break
    5.7.2. Choice made accordingly. New (ambiguity).
23. **Parity through references.** "s2 appears under an odd number of ShapeNot in the
    shapeExprRef closure of tc.valueExpr": counted along each chain of references; any odd
    chain makes the reference negated. Consistent with all nine examples except
    Observation 5. New (ambiguity).
24. **semActs and cardinality.** The semActs rule precedes the cardinality rule, so the
    actions of a repeated expression run once per match of the whole, not per repetition.
    Kept as written. New (minor). Review: refuted, the rule order states the design choice and nothing contradicts it.
25. **completeTypingOn(1) uses "stratum(s) = 1", later strata "≤ i".** Equivalent because
    strata start at 1; modelled literally. No issue. Review: refuted, equivalent since strata start at 1.
26. **Cardinality bounds.** No requirement min ≥ 0 or min ≤ max (or max ≥ -1) is stated.
    Not added to `Schema.wf`. New (gap).
27. **Circular imports.** Treating "circular imports" as one import needs the importing
    schema's own IRI, which the text never gives it. Parameter `self`. New (minor).
28. **atomicTripleConstraints typo.** Second bullet: "te is an atomic TripleConstraint in
    tripleExprWithId(tl)"; read as "tc". New (editorial).
29. **Language tags compared exactly.** Language value-set entries use "l = lt" while
    LanguageStem uses RFC 4647 matching (case-insensitive); so `[@en]` rejects "x"@EN but
    `[@en~]` accepts it. Kept as written. New (minor).
30. **No tokenization rule for ShExC (Sec. 6, Terminals).** The grammar gives terminals as
    regular productions but no rule for choosing between overlapping ones: `{` starts a CODE
    ([67]), a REPEAT_RANGE ([68]) or a shape; `@` starts ATPNAME, LANGTAG or is `@`; `+`, `-`
    and `.` may start a number. Choice: longest match with the order CODE, REPEAT_RANGE, `{`;
    ATPNAME, LANGTAG, `@`; number before punctuation; `//` before `/*` before REGEXP.
    New (gap). Possible specification defect (underspecified lexing). Review (2nd round): CONFIRMED-NARROW, XQS-16; no effect on the overlap probed (`.5`, uniform across four parsers).
31. **Keyword case.** Keywords are printed in capitals ("BASE", "MINLENGTH") and as
    `"start"`; nothing says whether they are case-insensitive. Choice: case-insensitive for all
    keywords except `a`, `true`, `false`. New (gap). Review (2nd round): CONFIRMED-NARROW, XQS-17; shexTest writes lower-case keywords and has the negative test `capitol-A`; no effect.
32. **Block comments.** [98]: `"/*" ([^*] | '*' ([^/] | '\\/'))* "*/"`. A `*` directly followed
    by `*` is consumed as a pair, so `/* a **/` never closes (`t98`). Kept as written. New
    (editorial slip). Review (2nd round): CONFIRMED-NARROW (terminal slip), XQS-18; shex.js, PyShExC and shex-s follow the printed terminal and reject `/* a **/`, rudof accepts it.
33. **PN_LOCAL may end in ".".** [77] `(PN_CHARS_U | ":" | [0-9] | PLX) (PN_CHARS | "." | ":" |
    PLX)*`; Turtle and SPARQL forbid a final ".". Kept as written (`ex:a.` is one name). The
    returns clause also says "unescaping the reserved characters [rfc7159]" (the JSON RFC;
    [173s] lists the Turtle escapes). New (editorial; possible defect). Review (2nd round): CONFIRMED-NARROW, XQS-19; PN_LOCAL is corrected in the 2.2 draft, the RFC 7159 citation is kept; rudof follows the printed terminal, three parsers reject `ex:a.`.
34. **REGEXP escape class.** [72] `'\\' [nrt\\|.?*+(){}$-\[\]^/]`: read as a character class,
    `$-\[` is the range from `$` to `[`, which would make `\A`..`\Z` and `\0`..`\9` legal
    escapes. Choice: `$` and `-` as separate members, the list `n r t \ | . ? * + ( ) { } $ -
    [ ] ^ /`. New (editorial). Review (2nd round): CONFIRMED-NARROW, XQS-20; the shexTest negative test `/\1/` supports the list reading used here; all four parsers agree with it.
35. **Escapes inside CODE.** [67] allows `"\\" [%\\]` and UCHAR, but the returns clause says
    only that "the numeric escape sequences" are unescaped. Choice: `\%` and `\\` are
    unescaped as well (otherwise `\%` could not be written). New (gap). Review (2nd round): CONFIRMED-NARROW, XQS-21; shexSpec/spec#27 (open); shexTest `1dotCodeWithEscapes1` expects `\%` and `\\` unescaped, as here.
36. **Label of a bare reference.** [9] shapeExprDecl `shapeExprLabel shapeExpression` with
    `shapeExpression` a shapeRef (`ex:S @ex:T`) is grammatical, but a shapeExprRef is a bare
    label with no `id` member. The mapping says "shapeExprDecl returns shapeExpression"
    without saying what happens to the label. Choice: no ShExJ result (the parse fails)
    (`p9_ref_decl`). New (gap). Possible specification defect. Review (2nd round): CONFIRMED-NORMATIVE, XQS-22; resolved in the 2.2 draft by ShapeDecl; PyShEx loses `ex:S`, shex.js and rudof keep it as a ShapeDecl.
37. **Order of nc and shapeOrRef.** [18]-[20]: "a ShapeAnd object with shapeExprs containing
    the list of nc and a shapeOrRef" for both `nc shapeOrRef` and `shapeOrRef nc`. Choice:
    always [nc, shapeOrRef] (`p18_atoms`). New (ambiguity). Review (2nd round): CONFIRMED-NARROW, XQS-23; parsers differ (shex.js rejects `shapeOrRef nc`, PyShExC gives [nc, ref] as here, rudof [ref, nc]).
38. **No mapping for [44] bracketedTripleExpr.** The cardinality, annotations and semantic
    actions after `( ... )` have no stated destination, nor does `$label` on it. Choice: merge
    into an EachOf/OneOf/TripleConstraint that has none of them yet, else wrap in a
    one-element EachOf (which violates the `{2,}` arity of Appendix A, `p44_nested_wrap`).
    New (gap). Possible specification defect. Review (2nd round): CONFIRMED-NORMATIVE, XQS-24; on `(ex:p . {2})?` shex.js keeps both cardinalities (as `p44_nested_wrap` does) while PyShEx, rudof and shex-s keep only `?`, so validation results differ.
39. **[49]-[51] contradict the examples and the prose.** [50] is `exclusion ::= '.' '-' (iri |
    literal | LANGTAG) '~'?`, so `[ . - <a>~ - <b>~ ]` (Values Constraint example 3) and
    `<mailto:sales->~ - <mailto:sales-contacts>~` (example 2) are not derivable
    (`p49_printed_rejects_example3`, `p51_printed_rejects_example2`); [51] iriRange uses
    `exclusion*` while the text under it says iriExclusion, and [52] iriExclusion is otherwise
    unused; the prose "If "~" matches with no exclusion, valueSetValue returns a Wildcard
    object" has no production. Choice: [49] `'.' exclusion+`, [50] without the dot, [51] with
    iriExclusion; the printed reading is available as `parseShExCPrinted`. New. Possible
    specification defect (printed grammar rejects the document's own examples). Review (2nd round): KNOWN, XQS-25 (shexSpec/spec#42, open; the printed [50] came from #35); all four parsers accept the example forms.
40. **DECIMAL returns xsd:double.** [20t] "returns: literal The literal has a lexical form of
    the input string, and a datatype of xsd:double." (DOUBLE says the same.) Choice:
    xsd:decimal for DECIMAL, as in Turtle (`p48_values`). New (editorial; possible defect). Review (2nd round): CONFIRMED-NARROW (typo), XQS-26; shexTest `1val1DECIMAL` and all parsers give xsd:decimal, as here.
41. **Cardinality to min/max.** Only "In ShExJ, "*" is represented as -1" is stated. Choice:
    `*` (0,-1), `+` (1,-1), `?` (0, no max), `{m}` (m,m), `{m,}` and `{m,*}` (m,-1), `{m,n}`
    (m,n), as in the document's ShExJ examples. `?` yields only `min: 0`. New (gap). Review (2nd round): CONFIRMED-NARROW, XQS-27; no effect: all parsers give `?` as min 0, max 1, which the `min: 0` emitted here means, since an absent max stands for 1 (5.5.2 treats "min and/or max not equal to 1" as the non-default case).
42. **Stems and exclusions of literals.** ShExJ stems and exclusions are STRINGs, but [53],
    [54] and [50] accept any `literal`. Choice: only plain string literals are accepted,
    others fail. New (gap). Review (2nd round): CONFIRMED-NARROW, XQS-28; all four parsers accept a typed or numeric literal stem and keep its lexical form, where this model rejects it; the text gives no mapping, so both are readings.
43. **`@~` gives a LanguageStemRange with an empty stem and no exclusions.** [55] "LanguageStemRange
    { stem: "" }" violates Appendix A (`exclusions:[... +]`, stem a LANGTAG or Wildcard);
    `p55_at_tilde` shows the printer giving the document's `{"type":"LanguageStemRange","stem":""}` and the ShExJ reader rejecting it. Kept as stated. New (possible
    defect). Review (2nd round): CONFIRMED-NARROW, XQS-29; shexTest v2.1.0 and all four parsers give `LanguageStem { stem: "" }`; `p55_at_tilde` follows the text, so the model differs from practice here.
44. **[19] shapeAtomNoRef is unreferenced.** No other production uses it. Transcribed. New
    (editorial). Review (2nd round): KNOWN, XQS-30 (shexSpec/spec#30, open since 2019).
45. **Import example 1 (5.6).** The printed ShExC of schema1 lacks the IMPORT of its ShExJ, and
    schema2's `foaf:name ;` has no value expression although [45] requires one. New
    (editorial). Review (2nd round): CONFIRMED-NARROW (example), XQS-31.
46. **Import examples 2 and 4 (5.6).** In example 2, `IMPORT <s2> <s3>` is one keyword with
    two IRIs (importDecl has one), the three ShExC shapes lack their closing braces and
    schema3's ShExJ has a trailing comma. In example 4, the start action is `%@<...>%` (no `@`
    in [60]), its ShExJ type is `"semAct"`, and the explanation says the import fails because
    "an included schema has a start directive" where schema2 has a startActs member (and no
    start). Checked in corrected form beside the failure of the printed form
    (`ex_L2152_*`, `ex_L2259_*`). New (editorial). Review (2nd round): CONFIRMED-NARROW (examples), XQS-32; the IMPORT line was reported as shexSpec/spec#41 (closed).
47. **Duplicate members (5.10.7).** The ShExJ of the last example has `min` and `max` twice in
    one TripleConstraint. New (editorial). Review (2nd round): CONFIRMED-NARROW (example), XQS-33.
48. **Stale ShExJ in the fragments of 5.5.2.** `"type": "TripleExpression"`, `"shapeExprs"`
    for EachOf/OneOf: not in Appendix A. New (editorial). Review (2nd round): ALREADY AUDITED (NSHEX-19), XQS-34.
49. **Two `start`s.** [1] allows `start` in every statement but Schema has one `start`.
    Choice: reject. New (gap). Review (2nd round): CONFIRMED-NARROW, XQS-35; shex.js also rejects, PyShExC and rudof keep the last `start`.
50. **`type` in ObjectLiteral.** Appendix A `ObjectLiteral { value language? type? }` uses
    `type` for the datatype while every other object uses `type` as its tag; the ShExJ reader
    decides by the presence of `value`. New (ambiguity). Review (2nd round): ALREADY AUDITED (NSHEX-19), XQS-36; also shexSpec/spec#54 (closed, note in the draft).
51. **BASE in Appendix B.** `BASE <http://www.w3.org/ns/shex#>` with `<Schema>` resolves, by
    RFC 3986, to `http://www.w3.org/ns/Schema` (`shexr_start`), not `.../shex#Schema`; the
    schema is consistent in itself, but its shape labels are not in the vocabulary namespace.
    New (editorial; non-normative appendix). Review (2nd round): CONFIRMED-NARROW (informative), XQS-37; shex.js and rudof resolve as here (`.../ns/Schema`), PyShExC concatenates; shexTest later changed the source to `BASE <http://www.w3.org/ns/shex>` and `<#Schema>`.
52. **RDF_TYPE returns the namespace.** [69] `<RDF_TYPE> ::= "a"`, "returns: IRI The iri
    http://www.w3.org/1999/02/22-rdf-syntax-ns# is returned." Read literally, `a` is the rdf
    namespace IRI, not rdf:type; the document's own examples (5.10.1 `EXTRA a { a
    [ex:Teacher] }` with ShExJ `".../22-rdf-syntax-ns#type"`, `ex_L3329`) need rdf:type.
    Choice: rdf:type (`ShExC.predicate`). New (editorial slip). Review (2nd round): CONFIRMED-NARROW (typo), XQS-38; all parsers give rdf:type, as here.
53. **REGEXP illustration keeps a UCHAR.** [72] says pattern is formed "by unescaping matches
    of '\\' '/' in the terminal pattern as well as the numeric escape sequences matched by
    UCHAR. The remaining escape sequences are included verbatim in pattern, e.g.
    ^\/\t\\\U0001D4B8$ would become ^/\t\\\U0001D4B8$", where `\U0001D4B8` (a UCHAR after
    the escape `\\`) is kept, contradicting the rule and String Facets example 3, whose ShExJ
    has the character itself (`"^/\\t\\\\𝒸\\?$"`, checked by `ex_L1543`).
    Choice: the rule and example 3 (`scanRegexp`). New (editorial). Review (2nd round): CONFIRMED-NARROW (illustration), XQS-39; parsers unescape the UCHAR, as here.

## Completion pass (December 2026)

Counts: before 147 full / 5 simplified / 9 parameter / 121 omitted (282 rows); after 261 full /
5 simplified / 9 parameter / 7 omitted (282 rows). Lean: before 2,681 lines in 6 files, 32
theorems, 91 examples; after 7,987 lines in 37 files, 197 theorems, 92 examples.

Rows moved to full:
- The whole ShExC grammar of Sec. 6 (108 rows: productions [1]-[64], [13t], [16t], [65],
  [66], [134s]-[138s] with their ShExJ mapping rules, and the terminals [67]-[77],
  [18t]-[26t], [140s]-[173s], [98]): `ShExCLex.lean` (tokenizer, RFC 3986 resolution),
  `ShExC.lean` (parser and mapping), one check per production and terminal in
  `ShExCChecks.lean`, `ShExCChecks2.lean`, `ShExCChecks3.lean`.
- Sec. 4 ShExC document conformance; Sec. 6 prose on start actions; Appendix A component
  PN_PREFIX; Appendix B (the ShExR schema, `ShExR.lean`, `ShExRPieces1..13.lean`); Sec. 3
  namespace table (`docNamespaces`); Sec. 2 JSON encoding of RDF terms (`ShExJ.lean`).
- ShExJ as JSON text: `ShExJ.lean` (JSON parser, strict decoder to the abstract syntax,
  printer); Sec. 4 ShExJ document conformance and the Appendix A @context stay simplified
  because their JSON-LD part is another specification.

Checks added: 61 example theorems (`ex_L*`) comparing ShExC with ShExJ for every example the document
prints in both forms, plus the ShExJ-only fragments of 2.2 and 5.5.2 (`ShExCExamples*.lean`);
the printed Import examples of 5.6 and the 5.10.7 ShExJ, which are not valid as printed, are
checked both as printed (failure) and corrected (agreement); 56 production and terminal
checks; 21 RFC 3986 resolution cases; Appendix B parsed declaration by declaration (37
theorems), its structural requirements, and correct typings for the RDF forms of two small
schemas with three rejected variants.

Corrections made in this pass (to the previous agent's unfinished work, which had never been
compiled):
- Every new file now compiles. The example files were split (`ShExCExamplesC2..C5`, `D2`,
  `D3`, `ShExCChecks2`, `ShExCChecks3`) because kernel evaluation of the parsers needs one to
  six gigabytes of memory per check and memory accumulates within a file; no theorem
  statement was changed by the split.
- `ShExR.lean` as left behind did not compile (kernel "deep recursion" on the 5,000-character
  appendix text, and the validator on the whole schema exhausts memory). The appendix is now
  stored as 38 verbatim pieces whose concatenation is the appendix; each declaration is
  parsed in the kernel (`shexr_piece1` … `shexr_piece37`); `shexrSchemaT` is the assembled
  schema. The unfinished theorems `g1_conforms` and `g2_conforms` (which claimed validation by
  `isValidB`) were replaced by `g1_typing_correct` and `g2_typing_correct` (a correct typing
  is exhibited); `g1_closed`, `g_badtype`, `g2_badkind` now state failure of matchesShape
  under the universal typing; `shexr_header` and `shexr_named_shapes` are new. These names
  were never compiled before, so no published reference is affected.
- `p55_at_tilde` expected an `"exclusions":[]` member that the document's mapping rule does not
  print; the ShExJ printer now omits `exclusions` for an empty LanguageStemRange exclusion
  list (`ShExJ.encValueSetValue`), as [55] prints `LanguageStemRange { stem: "" }`, and the
  reader check uses that form. No other expected value was changed; no check failed.
- Coverage: `ex_L1543` and `ex_L1993` are real theorems (`ShExCExamples.lean`,
  `ShExCExamplesE.lean`); `ShExCLex.scanPnPrefix` corrected to `ShExC.scanPnPrefix`; every
  backticked Lean name in this file was checked with `#check` against the compiled module
  (names of namespaces such as `Sec54`, and of declarations inside them, resolve there).
- Observations 30-51 were checked against the saved specification text. Corrected: 43 (what
  the printer gives), 46 (which slip belongs to which Import example; added the "start
  directive" explanation of example 4, where schema2 has startActs). The others are accurate
  as written. New: 52 (RDF_TYPE returns the rdf namespace IRI) and 53 (the REGEXP
  illustration keeps a UCHAR escape the rule says to unescape).
- Observations 21, 24 and 25 (refuted by review): no Lean comment or theorem presents them as
  defects; they remain only as modelling notes in the table.

Still simplified (5): Sec. 2.1 JSON meta-notation (realised by Lean types, not by a grammar of
the notation itself); Sec. 2.4 SPARQL BGP access (direct filtering, SPARQL not modelled);
Sec. 4 ShExJ conformance and Appendix A @context (the JSON-LD expansion is another
specification); Appendix A terminals not wired into `Schema.wf` (enforcing the literal IRIREF
terminal would reject ordinary IRIs with `?`, Observation 14, and would change the base
definition every file depends on).

Still omitted (7): interpreting ShExJ as JSON-LD and RDF documents isomorphic to it (Sec. 4,
Appendix A: needs JSON-LD to RDF in full); the claim that completeTyping exists and is unique,
and the remark that a portion of it suffices (5.2: stated claims, not definitions); Appendices
C and D (no formal content).

Parameters unchanged (9): ShapeExternal, the XSD lexical and value spaces, regular
expressions, canonical digit counts, numeric promotion, import resolution, semantic action
evaluation.

Not done: the shexTest suite was not sampled (memory cost per check, no Turtle parser);
Appendix B validation does not run `isValidB` on the whole appendix schema.

## Second correction pass (December 2026)

Review report: `audit/semweb/newdefects/ext-query-shapes.md`. Its items for this module are XQS-16 to XQS-39 (Observations 30 to 53): 2 CONFIRMED-NORMATIVE (36, 38), 18 CONFIRMED-NARROW, 2 KNOWN (39, 44), 2 ALREADY AUDITED (48, 50). None is refuted.

Corrections: none to the Lean. The review read `p9_ref_decl`, `p18_atoms`, `p44_nested_wrap`, `p49_printed_rejects_example3`, `p55_at_tilde` and `t98` and found each a faithful statement of the parser's behaviour. Verdicts are recorded at the end of Observations 30 to 53; for Observation 41 the note now says that the `min: 0` emitted for `?` means min 0, max 1, because an absent max stands for 1.

Reviewer claims not followed (the review records them as differences from practice, not as mis-transcriptions):
- XQS-28 (Observation 42): all four parsers keep the lexical form of a typed or numeric literal stem, where this model rejects it. The text gives such a stem no mapping (ShExJ stems are STRING), so rejecting is one reading; kept.
- XQS-29 (Observation 43): practice and shexTest give `LanguageStem` for `@~`; `p55_at_tilde` follows the printed mapping rule, which is the job of this translation; kept.
- XQS-24 (Observation 38): the wrapping choice is the one shex.js makes; kept.

Rows moved to full: none. Counts unchanged (282 items: 261 full, 5 simplified, 9 parameter, 7 omitted); the simplified and omitted rows remain for the reasons in the Completion pass (JSON-LD, SPARQL, stated claims of 5.2, appendices without formal content, and Appendix A terminals that would reject ordinary IRIs).
