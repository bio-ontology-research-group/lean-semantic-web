# ShEx 2.1 (Shape Expressions Language 2.1): audit of translation observations

## Summary

ShEx 2.1 is a **W3C Community Group Final Report** (Shape Expressions Community Group,
8 October 2019), not a W3C Recommendation: it carries no W3C consensus and has no errata
process. Its successor is the editor's draft "Shape Expressions Language 2.next" (ShEx 2.2) in
GitHub shexSpec/spec (checked at commit d93cf41, 27 Oct 2026; served at
https://shexspec.github.io/spec/ and https://shex.io/shex-next/), whose source is also being
balloted as an IEEE standard (open PRs "Address comment #N IEEE balloting").

29 observations (coverage file `audit/semweb/coverage/shex.md`, Observations 1-29; ids
NSHEX-1 .. NSHEX-29 follow the observation numbers).

- Verdicts: CONFIRMED-NORMATIVE 5 (NSHEX-1, 2, 4, 6, 20); CONFIRMED-NARROW 18; KNOWN 3
  (NSHEX-5, 9, 29); ALREADY AUDITED 0; REFUTED 3 (NSHEX-21, 24, 25).
- Impact: WRONG-OR-DIVERGENT-REAL 1 (NSHEX-12); DIVERGENT-CONSTRUCTED 5 (NSHEX-4, 6, 17, 20,
  29); UNIFORM-REPAIR 7 (NSHEX-1, 2, 3, 8, 9, 13, 14); NO-EFFECT 2 (NSHEX-5, 26); NOT-TESTED 2
  (NSHEX-15, 27); no Part B (editorial or refuted) 12.

What matters most, in plain words:

1. **The length and digit facets are written backwards in the normative text** (MINLENGTH,
   MAXLENGTH, TOTALDIGITS, FRACTIONDIGITS; NSHEX-1, 2). Read literally, `MINLENGTH 10`
   accepts "Bob" and rejects a 20-character IRI. Nobody had reported it; 2017 PR #15, which
   meant to make totalDigits "less than or equal", wrote the inequality the wrong way round.
   Still wrong in the 2.2 editor's draft. All five tested implementations silently do the
   intended thing, and the shexTest suite tests the intended thing.
2. **The EXTRA example of 5.10.2 contradicts the definition, and one implementation behaved
   like the example on real data** (NSHEX-12). The example says that listing foaf:familyName in
   EXTRA lets a surplus familyName triple through; the definition (and the approved test
   `1dotExtra1_fail-iri2`) says it does not. PyShEx 0.9.0, the current PyPI release, follows
   the example; shex.js, rudof and shex-s follow the definition. PyShEx's own fix (git
   995f943, Sept 2026, unreleased) records that a biolink association with two rdf:type arcs
   validated under the old behaviour and fails under the corrected one.
3. **Three normative gaps produce real disagreement between implementations** on small inputs:
   whether repetitions of a group may be empty (`(ex:p .?){2}` on zero or one triple: shex.js
   passes, PyShEx, rudof and shex-s fail; NSHEX-6); whether a focus node absent from the
   graph can satisfy `{ }` (PyShEx fails, the other three pass; NSHEX-20); and plain language
   exclusions in a stem range, which under the literal "n = s" never apply, which is exactly
   what PyShEx 0.9.0 implements (NSHEX-4).

The validation entry point of 5.7.1 (passes the shape map where a typing belongs, NSHEX-13)
is real but no reader or tool takes it literally; the contradictory negation examples of 5.7.4
(NSHEX-5) are already reported (shexSpec/spec#29, open since Feb 2019); "MUST be a Shape"
(NSHEX-9) was removed in the editor's draft in Aug 2025.

## Table

| Id | Specification, section | One-line statement | Verdict | Prior knowledge | Impact |
|---|---|---|---|---|---|
| NSHEX-1 | ShEx 2.1, 5.4.4 | minlength "v >= len", maxlength "v <= len" are reversed | CONFIRMED-NORMATIVE | none found; unchanged in 2.2 ED | UNIFORM-REPAIR |
| NSHEX-2 | 5.4.5 | totaldigits/fractiondigits "v is less than or equals the number of digits" reversed | CONFIRMED-NORMATIVE | PR #15 (2017) introduced the wording while meaning XSD's; unchanged in ED | UNIFORM-REPAIR |
| NSHEX-3 | 5.4.6 | stem and stem-range rules test nodeIn(n, st) on the stem string, not the stem; x/excl mismatch | CONFIRMED-NARROW | x/excl part: spec#66 (open); stem part not reported; unchanged in ED | UNIFORM-REPAIR |
| NSHEX-4 | 5.4.6 | plain LANGTAG/STRING exclusions use "n = s", so language exclusions never apply | CONFIRMED-NORMATIVE | PyShEx commit 944f0e1 (fixed in git, unreleased) | DIVERGENT-CONSTRUCTED |
| NSHEX-5 | 5.7.4 | US/UT "does not violate" and S/T "violates" are the same schema | KNOWN | spec#29 (open, Feb 2019); unchanged in ED | NO-EFFECT |
| NSHEX-6 | 5.5.2 | "partitioned into k subsets": empty repetitions allowed or not | CONFIRMED-NORMATIVE | none found; no shexTest entry | DIVERGENT-CONSTRUCTED |
| NSHEX-7 | 5.5.2 | tripleExprRef rule applies satisfies, unbound `value`, Sch twice | CONFIRMED-NARROW (editorial) | unchanged in ED | - |
| NSHEX-8 | 5.5.2 | matchables count predicates of inverse constraints, so outgoing arcs become matchable | CONFIRMED-NARROW | none; unchanged in ED | UNIFORM-REPAIR |
| NSHEX-9 | 5.7.2 | "MUST be a Shape with a shapeExpr" contradicts the document's own schemas | KNOWN | clause commented out in ED, commit 638be2c (Aug 2025) | UNIFORM-REPAIR |
| NSHEX-10 | 5.7.2 | "invalid shapeExprRef" example shows a tripleExprRef | CONFIRMED-NARROW (editorial) | none | - |
| NSHEX-11 | 5.2 | existence of a stratification attributed to the negation requirement | CONFIRMED-NARROW | unchanged in ED | - |
| NSHEX-12 | 5.10.2 | "Adding foaf:familyName to S1's extra would allow this graph to satisfy" is false under the definition | CONFIRMED-NARROW | shexTest 1dotExtra1_fail-iri2 pins the definition; PyShEx 995f943; rudof#678 | WRONG-OR-DIVERGENT-REAL |
| NSHEX-13 | 5.7.1 | conformance passes ShapeMap m as the typing; literally every graph conforms | CONFIRMED-NARROW | none; unchanged in ED | UNIFORM-REPAIR |
| NSHEX-14 | App. A | ShExJ IRIREF terminal excludes ? = + ~ , ; | CONFIRMED-NARROW | unchanged in ED | UNIFORM-REPAIR |
| NSHEX-15 | 5.8 / 5.5.2 | Shape semActs never evaluated by matchesShape | CONFIRMED-NARROW | shexTest 1dotShapeCode1fail_abort expects evaluation | NOT-TESTED |
| NSHEX-16 | 5.5.2 | matches() uses n, G, Sch not among its arguments | CONFIRMED-NARROW (editorial) | - | - |
| NSHEX-17 | 5.4.3 | Datatype example 1 rejects "2016-07"^^xsd:date, which the text does not require | CONFIRMED-NARROW | related to SHACL-3 (same phrase); rudof#873 | DIVERGENT-CONSTRUCTED |
| NSHEX-18 | 5.10 | slips in example traces | CONFIRMED-NARROW (editorial) | - | - |
| NSHEX-19 | 5 vs App. A | grammar drift, "langague", shapeExprs/TripleExpression slips | CONFIRMED-NARROW (editorial) | "langague" still in ED | - |
| NSHEX-20 | 5.2 | typing pairs need "n a node in G": absent focus fails even `{ }` | CONFIRMED-NORMATIVE | shexTest 0_empty contradicts the literal text for empty graphs | DIVERGENT-CONSTRUCTED |
| NSHEX-21 | 5.2 | typings pair nodes with Shapes, equal Shapes indistinguishable | REFUTED | (2.2 uses labels) | - |
| NSHEX-22 | 5.7.2 | shapeExprRef closure must not look inside Shapes | CONFIRMED-NARROW | - | - |
| NSHEX-23 | 5.7.4 | odd-ShapeNot parity counted per reference chain | CONFIRMED-NARROW | - | - |
| NSHEX-24 | 5.5.2 | semActs of a repeated expression run once per whole match | REFUTED | - | - |
| NSHEX-25 | 5.2 | "stratum = 1" vs "≤ i" | REFUTED | - | - |
| NSHEX-26 | 5.5 | no requirement min ≤ max | CONFIRMED-NARROW | - | NO-EFFECT |
| NSHEX-27 | 5.6 | circular imports need the importing schema's own IRI | CONFIRMED-NARROW | - | NOT-TESTED |
| NSHEX-28 | 5.7.4 | atomicTripleConstraints: "te" for "tc" | CONFIRMED-NARROW (typo) | - | - |
| NSHEX-29 | 5.4.6 | Language values compared exactly, stems case-insensitively | KNOWN | shexSpec/shex#71 (2017); shexTest PR #88 and shex.js PR #497 (open) | DIVERGENT-CONSTRUCTED |

## Details

Sources used throughout: saved text `semweb-audit-scratch/full/shex/src/shex-semantics.txt`
(= https://shex.io/shex-semantics/, 20191008); editor's draft = shexSpec/spec `index.html` at
d93cf41 (https://github.com/shexSpec/spec); issue lists of shexSpec/spec, shexSpec/shexTest,
shexSpec/shex (one issue), shexjs/shex.js, hsolbrig/PyShEx (now linkml/PyShEx),
rudof-project/rudof and weso/shex-s were downloaded through the GitHub API and searched by
keyword. Section 5.10 and all examples are non-normative ("all authoring guidelines, diagrams,
examples, and notes in this specification are non-normative", Conformance).

### NSHEX-1: minlength and maxlength inequalities reversed
- Source observation: coverage shex.md, Observation 1.
- Spec text: "For a node n and constraint value v, nodeSatisfies(n, v): ... for "minlength"
  constraints, v >= len, for "maxlength" constraints, v <= len" (5.4.4,
  https://shex.io/shex-semantics/#nodeSatisfies-minlength).
- Review: Normative text. With v the facet value (10) and len the length of the node's lexical
  form, "v >= len" means "length at most 10", the meaning of MAXLENGTH. String Facets example 1
  (non-normative) says the 20-character IRI passes and "Bob" fails "expected to be >= 10
  characters"; XML Schema, which the facet names come from, and shexTest's
  `1literalMinlength_*` entries agree with the example. The neighbouring numeric facets are
  written the right way ("mininclusive: v <= num"), so this is a slip, not a convention. No
  other sentence fixes it. Verdict CONFIRMED-NORMATIVE (a normative statement is false; a
  literal implementation gives the opposite verdict on every node of different length).
- Lean: `Obs54.minlength_text_contradicts_example`, `Obs54.maxlength_text_reversed` evaluate a
  literal-reading function `stringFacetLiteral` that encodes the quoted inequalities verbatim;
  faithful.
- Prior knowledge: no issue, PR or mailing-list message found; the editor's draft has the same
  wording (index.html line 1123-1124).
- Minimal input: `semweb_ext/newdefects/shex/01-length-facets/`.
- Implementations (literal / intended / observed):

  | Tool | long@Min (lit fail) | short@Min (lit pass) | long@Max (lit pass) | short@Max (lit fail) |
  |---|---|---|---|---|
  | shex.js 1.0.0-alpha.33 | pass | fail | fail | pass |
  | PyShEx 0.9.0 and git head | pass | fail | fail | pass |
  | rudof 0.3.45 | pass | fail | fail | pass |
  | shex-s 0.2.33 | pass | fail | fail | pass |

- Field evidence: none; no user reports.
- Impact: UNIFORM-REPAIR. Only a new implementer reading the normative text affects anyone.

### NSHEX-2: totaldigits and fractiondigits reversed
- Source observation: Observation 2.
- Spec text: "for "totaldigits" constraints, v is less than or equals the number of digits in
  the XML Schema canonical form of the value of n, for "fractiondigits" constraints, v is less
  than or equals the number of digits to the right of the decimal place ..." (5.4.5).
- Review: Normative. XML Schema 1.1 Part 2 totalDigits/fractionDigits bound the number of digits
  from above. Literally `TOTALDIGITS 3` accepts 12345 and rejects 12. History: shexSpec/spec
  PR #15 (https://github.com/shexSpec/spec/pull/15, merged 20 Jun 2017) was titled "Fix the
  definition of totalDigits to be less than or equals" and explained that XML Schema says the
  number of digits "must be less than or equals"; its diff wrote "v is less than or equals the
  number of digits", i.e. the reverse, copying the equally reversed fractiondigits line. The
  shexTest entries (`1literalTotaldigits_fail-*`, `1literalFractiondigits_fail-decimal-long`)
  test the XSD meaning. Verdict CONFIRMED-NORMATIVE.
- Lean: `Obs54.totaldigits_text_reversed` on `numericFacetLiteral`; faithful.
- Prior knowledge: PR #15 shows the intent; the reversal itself was never reported. Unchanged in
  the editor's draft (lines 1262-1263).
- Minimal input: `02-digit-facets/`.
- Implementations: all five (shex.js, PyShEx 0.9.0 and head, rudof, shex-s) reject 12345 and
  1.12345 and accept 12 and 1.5, the XSD meaning. Raw outputs in `02-digit-facets/raw/`.
- Field evidence: none.
- Impact: UNIFORM-REPAIR.

### NSHEX-3: stem rules test nodeIn on the stem string
- Source observation: Observation 3.
- Spec text: "vsv is a IriStem, LiteralStem or LanguageStem with stem st and nodeIn(n, st)."
  and "vsv is a IriStemRange, LiteralStemRange or LanguageStemRange with stem st and exclusions
  excls and nodeIn(n, st) and there is no x in excls such that nodeIn(n, excl)." (5.4.6)
- Review: nodeIn(n, s) holds if "n = s" or if "s is a IriStem, LiteralStem or LanguageStem with
  stem st and ...". Passing st (the stem's IRI or string), not vsv, only the first bullet
  applies, so every stem would admit only the stem value itself. The defect also affects the
  plain-stem bullet, not only ranges as the observation says. The intended reading
  (nodeIn(n, vsv)) is evident from the definition of nodeIn and from Values example 2. Verdict
  CONFIRMED-NARROW (clearly intended reading); the x/excl variable mismatch is a typo.
- Lean: `Obs54.stemRange_text_contradicts_example`; faithful for ranges.
- Prior knowledge: x/excl reported as shexSpec/spec#66 (https://github.com/shexSpec/spec/issues/66,
  open since May 2025). The st/vsv problem is not reported. Unchanged in ED (lines 1313-1315).
- Minimal input: `03-stems/` (cases n1-n4).
- Implementations: all five accept `<http://a.example/y>` for `[<http://a.example/>~]` and its
  range, reject the excluded `<http://a.example/x>`, accept "abd" and reject "abc" for
  `["ab"~ - "abc"]`.
- Impact: UNIFORM-REPAIR.

### NSHEX-4: plain exclusions in stem ranges never apply
- Source observation: Observation 4.
- Spec text: as NSHEX-3, with the ShExJ forms
  `LanguageStemRange { stem:(LANGTAG | Wildcard) exclusions:[LANGTAG|LanguageStem +] }` and
  `LiteralStemRange { ... exclusions:[STRING|LiteralStem +] }`, and nodeIn's first bullet
  "n = s".
- Review: Normative. For a plain LANGTAG exclusion s = "en-us" and a language-tagged literal n,
  "n = s" can never hold, so `[@en~ - @en-us]` admits "colour"@en-us. For STRING exclusions
  "n = s" could mean "the xsd:string literal" or "any literal with that lexical form". The
  intended reading (compare language tag, resp. lexical form) follows from the purpose of
  exclusions and from approved shexTest entries such as
  `1val1languageStemMinuslanguage3_failLAtfr-be`. Not a mere slip: a real implementation
  (PyShEx 0.9.0) implemented the literal comparison. Verdict CONFIRMED-NORMATIVE (a
  conformant-looking reading gives a different result on a concrete input, and was adopted).
- Lean: modelled by choice (compare tag / lexical form); no theorem.
- Prior knowledge: PyShEx commit 944f0e1 (24 Sep 2026, linkml/PyShEx, unreleased) says the
  stem-range exclusions "were compared as plain strings and so never excluded anything". No
  spec issue. Unchanged in ED.
- Minimal input: `03-stems/` cases n5 ("colour"@en-us against `[@en~ - @en-us]`, intended
  fail) and n6 (control).
- Implementations:

  | Tool | n5 (intended fail) | n6 (pass) |
  |---|---|---|
  | shex.js 1.0.0-alpha.33 | fail | pass |
  | PyShEx 0.9.0 (PyPI) | **pass** | pass |
  | PyShEx git 1a28604 | fail | pass |
  | rudof 0.3.45 | fail | pass |
  | shex-s 0.2.33 | fail | pass |

  PyShEx 0.9.0 also passes the approved shexTest failure test
  `1val1languageStemMinuslanguage3_failLAtfr-be` (`commands.txt`).
- Field evidence: only the PyShEx commit message; no user report, no real data found.
- Impact: DIVERGENT-CONSTRUCTED. Users of the current PyShEx release get language exclusions
  silently ignored.

### NSHEX-5: two negation-requirement examples with opposite verdicts
- Source observation: Observation 5.
- Spec text: "This indirect self-reference does not violate the negation requirement."
  (ex:US {ex:Up NOT @ex:UT} ex:UT {ex:Uq @ex:US}) and "This negated, indirect self-reference
  violates the negation requirement." (ex:S {ex:p NOT @ex:T} ex:T {ex:q @ex:S}) (5.7.4).
- Review: the two schemas are identical up to renaming; the definition ("MUST NOT have a cycle
  that traverses some negated reference") rejects both. The examples are non-normative; the
  definition is clear. CONFIRMED-NARROW in substance, and KNOWN.
- Lean: `Sec574.indirect_examples_same_verdict` computes the dependency edges of both
  (positive and negative edge forming a cycle) and the requirement false for both; faithful.
- Prior knowledge: shexSpec/spec#29 "Negation requirement example incorrect"
  (https://github.com/shexSpec/spec/issues/29), opened 17 Feb 2019, before the 2.1 report was
  published, still open, no comments. The ED still has both examples with the same verdicts.
- Minimal input: `05a-neg-indirect-US-UT/`, `05b-neg-indirect-S-T/`, control
  `05c-neg-direct/` (S {p NOT @S}).
- Implementations: shex.js ("Structural error: circular negative dependencies") and rudof
  ("Schema contains negative cycles") reject all three schemas, i.e. follow the definition,
  not the example. PyShEx (0.9.0 and head) and shex-s accept all three, including the direct
  self-negation, so they do not check the negation requirement at all.
- Impact: NO-EFFECT from the example itself; the tools that check the requirement agree with the
  definition. (Not checking 5.7.4 at all in PyShEx and shex-s is a separate conformance gap.)

### NSHEX-6: may repetitions of a group be empty?
- Source observation: Observation 6.
- Spec text: "expr has a cardinality of min and/or max not equal to 1 ... and T can be
  partitioned into k subsets T[1], T[2],…T[k] such that min ≤ k ≤ max and for each T[n],
  matches(T[n], expr, m)" (5.5.2).
- Review: Normative. "Partition" in mathematics excludes empty blocks; the same spec uses
  "partition" for EachOf, where an optional member must be able to take the empty set. With
  empty blocks allowed `(ex:p .?){2}` matches zero or one p triple (regular-expression
  reading: e{2} = e;e); without, it needs two triples. The observation's appeal to the 5.10.7
  trace is weak: there "matches cardinality ([], tc2, m)" has max 0, so k = 0 and no block is
  needed. No other sentence decides it, and shexTest has no entry that does
  (`open1dot1cardOptclosecard12*` never needs an empty repetition). Verdict CONFIRMED-NORMATIVE
  (genuinely open normative text, implementations split).
- Lean: `cardP` allows empty blocks by choice; `cardB` pads. No theorem expresses the split.
- Prior knowledge: none found in any of the issue trackers.
- Minimal input: `09-empty-blocks/` (`ex:S { (ex:p .?){2} }` on one p triple and on none;
  control T).
- Implementations:

  | Tool | one p triple | no p triple |
  |---|---|---|
  | shex.js 1.0.0-alpha.33 | pass | pass |
  | PyShEx 0.9.0 and head | fail ("1 triples less than {2,2}") | fail |
  | rudof 0.3.45 | fail ("expected exactly 2 values, found 1") | fail |
  | shex-s 0.2.33 | fail ("# of values for ex:p=1 doesn't match {2,2}") | fail |

  The messages of rudof and shex-s suggest they multiply the cardinalities through the group,
  which coincides with the no-empty-blocks reading.
- Field evidence: none found.
- Impact: DIVERGENT-CONSTRUCTED. Schemas that repeat a group with optional content get
  different verdicts from shex.js and the other three.

### NSHEX-7: tripleExprRef rule garbled
Editorial: "expr is a tripleExprRef and satisfies(value, tripleExprWithId(tripleExprRef), G,
Sch, Sch, m)" (5.5.2) is real and still in the ED (line 1814). CONFIRMED-NARROW, not reported.

### NSHEX-8: inverse constraints make outgoing arcs matchable
- Source observation: Observation 8.
- Spec text: "Let matchables be the triples in outs whose predicate appears in a
  TripleConstraint in expression." (5.5.2)
- Review: Normative. The rule ignores direction, so for `{ ^dc:author @<IssueShape> }` a node
  that also has an outgoing dc:author arc has a matchable that matches nothing and is not in
  EXTRA, so it fails. Nothing in the text excludes this, but the result is evidently not
  intended (an author who is also authored-by-something fails a shape that says nothing about
  outgoing arcs). Verdict CONFIRMED-NARROW. Part (a), following tripleExprRefs, is an obvious
  reading.
- Lean: `Sec552.inverse_predicate_makes_outgoing_matchable`; faithful to the literal rule.
- Prior knowledge: none; ED line 1534 has the same wording.
- Minimal input: `08-inverse-matchable/`.
- Implementations: all five pass ex:u (direction respected).
- Impact: UNIFORM-REPAIR.

### NSHEX-9: "MUST be a Shape with a shapeExpr"
- Source observation: Observation 9.
- Spec text: "A shapeExprRef MUST appear in the schema's shapes map (or an imported schema's map)
  and the corresponding shape expression MUST be a Shape with a shapeExpr." (5.7.2)
- Review: Normative MUST, contradicted by the document's own schemas (references to ShapeAnd,
  ShapeNot, NodeConstraint labels) and by the test suite; "a Shape with a shapeExpr" does not
  even type-check in 2.1 (Shapes have an expression, not a shapeExpr; it reads like a leftover
  of the 2.2 ShapeDecl). CONFIRMED-NARROW in substance.
- Lean: `Sec574.shapeRef_must_be_shape_contradicts_examples`; faithful.
- Prior knowledge: KNOWN. In the editor's draft the clause is commented out
  ("<!-- and the corresponding shape expression MUST be a Shape with a shapeExpr -->"),
  commit 638be2c, 14 Aug 2025, "fix old refs to schema.shapes being a map"
  (https://github.com/shexSpec/spec/commit/638be2c2418a16018a1a6a6e3a42aa0efbf96f4d). No issue.
- Minimal input: `07-ref-to-nonshape/`.
- Implementations: all five accept references to a NodeConstraint and to a ShapeAnd and validate.
- Impact: UNIFORM-REPAIR.

### NSHEX-10: misplaced invalid-reference example
Editorial: the "shapeExprRef is invalid" example uses `"expression": "...#MissingShapeExpr"` /
`&ex:MissingShapeExpr`, a tripleExprRef. CONFIRMED-NARROW, not reported.

### NSHEX-11: what guarantees a stratification
- Spec text: "The existence of a stratification for every schema is guaranteed by the negation
  requirement." (5.2)
- Review: as defined, a stratification exists for every schema (order the strongly connected
  components); the negation requirement is what makes negative edges cross strata, which the
  construction of completeTyping needs. The sentence gives the wrong reason; nothing observable
  depends on it. CONFIRMED-NARROW. Lean
  `Sec574.stratification_exists_without_negation_requirement` is faithful. Still in the ED
  (line 575). Not reported.

### NSHEX-12: the EXTRA claim in 5.10.2
- Source observation: Observation 12.
- Spec text: "Adding a foaf:familyName to S1's extra would allow this graph to satisfy the
  schema." (5.10.2, non-normative), against the definition of matchesShape: "There is no triple
  in matchables which matches a TripleConstraint in expression." and "There is no triple in
  matchables whose predicate does not appear in extra." (5.5.2).
- Review: The graph has foaf:name and foaf:familyName "Walker"; the schema is
  `( foaf:name LITERAL | ( foaf:givenName LITERAL+ ; foaf:familyName LITERAL ) )`. The
  familyName triple is left over, and it matches the familyName constraint, so the second
  condition fails whatever EXTRA lists. EXTRA admits only surplus triples that do *not* match a
  constraint; the approved shexTest entry `1dotExtra1_fail-iri2`
  (`<S1> EXTRA <p1> { <p1> . }` on two p1 values must fail) fixes the same reading. The example
  is informative and wrong. CONFIRMED-NARROW; behaviour of an implementation that followed the
  example differs.
- Lean: `Sec5102.extra_familyName_still_fails`; faithful.
- Prior knowledge: not reported against the spec; the sentence is still in the ED
  (line 3769). Implementation history: rudof-project/rudof#678 (EXTRA ignored, closed,
  https://github.com/rudof-project/rudof/issues/678); PyShEx commit 995f943 (linkml/PyShEx,
  Sept 2026, unreleased; https://github.com/linkml/PyShEx/commit/995f9436c6c929014baa191852636f28e7a63064):
  "Two absorption paths let a triple hide in EXTRA even though it matched a TripleConstraint
  ... Fixes 1dotExtra1_fail-iri2 and 1val2IRIREFExtra1_fail-iri2."
- Minimal input: `06-extra-matching/` (the example graph with EXTRA; control without EXTRA;
  `EXTRA foaf:familyName { foaf:familyName LITERAL }` on one non-literal surplus value (Carol,
  pass) and on two literal values (Dave, fail)).
- Implementations:

  | Tool | Alice, EXTRA (example says pass) | Alice, no EXTRA | Carol | Dave (definition: fail) |
  |---|---|---|---|---|
  | shex.js 1.0.0-alpha.33 | fail | fail | pass | fail |
  | PyShEx 0.9.0 (PyPI) | **pass** | fail | pass | **pass** |
  | PyShEx git 1a28604 | fail | fail | pass | fail |
  | rudof 0.3.45 | fail | fail | pass | fail |
  | shex-s 0.2.33 | fail | fail | pass | fail |

  PyShEx 0.9.0 also passes the approved failure test `1dotExtra1_fail-iri2`.
- Field evidence: the PyShEx commit regenerated its biolink CLI goldens: "a biolink
  association carrying two rdf:type arcs that both satisfy the type constraint's
  @<OntologyClass>? now honestly fails" (focus
  `http://data2services/model/association/carrier/08a1b683d4c1c1d97545fbfae62adc1b` against
  `biolink:GeneToGeneProductRelationship`, file
  `tests/test_cli/output/evaluate/type-samples`). So the released PyShEx gave the example's
  verdict on Biolink data and the other implementations give the definition's. I found no
  evidence that the spec example caused PyShEx's behaviour.
- Impact: WRONG-OR-DIVERGENT-REAL (released PyShEx vs shex.js/rudof/shex-s, on Biolink sample
  data). Affects anyone validating `EXTRA rdf:type`-style schemas (common in Biolink and
  Wikidata ShEx) with PyShEx 0.9.0.

### NSHEX-13: 5.7.1 passes the shape map as the typing
- Source observation: Observation 13.
- Spec text: "A graph G is said to conform with a schema S with a ShapeMap m when: ... 2.
  satisfies(n, se[i], G, Sch, m) for each shape se[i] in se[n]." (5.7.1) against
  "satisfies(n, s, G, Sch, completeTyping(G, Sch))" (5.2) and "se is a Shape and (n, se)
  belongs to t" (5.3.2).
- Review: The only definition of "conform" puts a ShapeMap (node/label pairs) where a typing
  (node/Shape pairs) belongs. Read as a typing, a node satisfies a Shape just by being listed,
  so every graph conforms. But this is a type mismatch, not a reading a careful reader would
  adopt: 5.2 defines validation (isValid) properly, and the 5.10 traces that also write m
  compute the real answer. Verdict CONFIRMED-NARROW (two definitions, clearly intended one).
- Lean: `conformsLiteral_vacuous`, `Sec571.conformsLiteral_accepts_empty_graph`. Faithful only
  up to a modelling choice: to type-check at all, the Lean model converts m into a typing by
  resolving each label to its Shape (`typingOfMap`); the vacuity follows from that conversion.
- Prior knowledge: none; identical in the ED (5.7.1, lines 2135ff.). shexSpec/spec#21
  ("ShEx semantics ill-founded", 2016) is about recursion, not this.
- Minimal input: `04-conform-vacuous/` (empty-neighbourhood nodes against `{ ex:p . }`).
- Implementations: all five fail both nodes (none uses the map as a typing).
- Impact: UNIFORM-REPAIR.

### NSHEX-14: ShExJ IRIREF excludes query characters
- Spec text: "IRIREF : (PN_CHARS | '.' | ':' | '/' | '\\' | '#' | '@' | '%' | '&' | UCHAR)*"
  (Appendix A, ShExJ terminals; same in ED line 5951).
- Review: real (`http://a.example/p?x=1` is not an IRIREF by this terminal); clearly an
  oversight. CONFIRMED-NARROW. Lean `AppA.iriref_excludes_query` faithful.
- Minimal input: `14-iriref-query/` (ShExJ predicate with `?` and `=`; 2.2 form `schema22.json`
  for rudof).
- Implementations: shex.js, PyShEx 0.9.0 and head, rudof, shex-s all accept the schema and pass
  the node. Impact UNIFORM-REPAIR.

### NSHEX-15: Shape-level semantic actions are inert in matchesShape
- Spec text: "They appear in lists in Schema's startActs and Shape, OneOf, EachOf and
  TripleConstraint's semActs." (5.8) while the matchesShape conditions (5.5.2) never mention
  semActs.
- Review: real omission. Since "The evaluation of an individual SemAct is
  implementation-dependent" (5.8.1), the text pins no result, so CONFIRMED-NARROW. The approved
  shexTest entry `1dotShapeCode1fail_abort` (`<S1> { <p1> . } %<Test>{ fail(s) %}`, a
  ValidationFailure) shows the intended behaviour: Shape semActs are evaluated.
- Implementations: NOT-TESTED. All five CLIs pass the test case, but none of them enables the
  Test extension from the command line, so the run says nothing about Shape semActs.

### NSHEX-16: hidden arguments of matches
Editorial: matches(T, expr, m) uses arcsIn/arcsOut and satisfies(value, ..., G, Sch, m)
without n, G, Sch in its arguments. CONFIRMED-NARROW.

### NSHEX-17: which datatypes have their lexical forms checked
- Spec text: "nodeSatisfies(n, v) if n is an Literal with the datatype v and, if v is in the set
  of SPARQL operand data types, an XML schema string with a value of the lexical form of n can
  be cast to the target type v ... The lexical form and numeric value (where applicable) of all
  datatypes required by SPARQL XPath Constructor Functions MUST be tested ... ShEx extensions
  MAY add support for other datatypes." (5.4.3); Datatype example 1: "<issue3> ... fail 2016-07
  is not a valid xsd:date."
- Review: xsd:date is neither a SPARQL 1.1 operand data type nor among the XPath constructor
  functions SPARQL requires, so the text makes the check optional, yet the (non-normative)
  example states a definite failure. CONFIRMED-NARROW. Related to the earlier audit's SHACL-3
  (`audit/semweb/shacl.md`, same phrase in SHACL), but the ShEx instance (an example that
  presupposes the optional check) is separate, so not ALREADY AUDITED.
- Minimal input: `12-datatype-lexical/` ("2016-07"^^xsd:date as in the example; valid control;
  "2016-07"^^xsd:dateTime, which must be checked).
- Implementations:

  | Tool | "2016-07"^^xsd:date (example: fail) | "2016-07"^^xsd:dateTime (required: fail) |
  |---|---|---|
  | shex.js 1.0.0-alpha.33 | pass | fail |
  | PyShEx 0.9.0 | pass | **pass** |
  | PyShEx git 1a28604 | pass | fail |
  | rudof 0.3.45 | pass | fail |
  | shex-s 0.2.33 (Jena) | fail | fail |

- Field evidence: rudof-project/rudof#873 (open, https://github.com/rudof-project/rudof/issues/873):
  a user reports that `"invalid"^^xsd:date` passes `sh:datatype xsd:date` in rudof (the SHACL
  side of the same engine) while pySHACL rejects it. PyShEx commit 944f0e1 adds lexical checks
  (the dateTime failure of 0.9.0 is an implementation bug, not this observation).
- Impact: DIVERGENT-CONSTRUCTED: on the specification's own example, only shex-s gives the
  stated result.

### NSHEX-18: slips in example traces
Editorial (t4 missing, wrong extra list, "unmatchables = [t5]" for an incoming arc, etc.).
CONFIRMED-NARROW; verdicts unaffected.

### NSHEX-19: grammar drift between Section 5 and Appendix A
Editorial (`[valueSetValue+]?` vs `[valueSetValue]?`, "langague", "shapeExprs" for
OneOf/EachOf). CONFIRMED-NARROW; "langague" is still in the ED (line 330).

### NSHEX-20: focus nodes absent from the graph
- Source observation: Observation 20.
- Spec text: "a typing is a set of pairs of the form (n, s) where n is a node in G" (5.2).
- Review: Normative. Literally, a focus node that occurs in no triple of G can never be typed
  with a Shape, so it fails even `{ }` and `{ ex:p .? }`, while it can satisfy a pure node
  constraint. The approved shexTest entries `0_empty` (`<S1> { }` on an empty graph, focus
  `<dummy>`, must pass) and `1cardOpt_pass0` contradict the literal text, but only for the
  empty graph; no entry covers an absent focus in a non-empty graph. PyShEx's code comment
  ("the spec asserts that completely empty graphs pass in certain circumstances") shows the
  literal text was read and adopted, with an exception added for the test suite. Verdict
  CONFIRMED-NORMATIVE (two readings, both implemented). Still in the ED ("where n is a node in
  G", Validation Definition).
- Lean: modelled literally (`Sec571`, last example).
- Minimal input: `10-node-not-in-graph/`.
- Implementations:

  | Tool | absent@{ } | absent@{ ex:p .? } |
  |---|---|---|
  | shex.js 1.0.0-alpha.33 | pass | pass |
  | PyShEx 0.9.0 and git head | fail ("Focus: ... not in graph") | fail |
  | rudof 0.3.45 | pass | pass |
  | shex-s 0.2.33 | pass | pass |

- Field evidence: none beyond the PyShEx source
  (`pyshex/shape_expressions_language/p5_2_validation_definition.py`).
- Impact: DIVERGENT-CONSTRUCTED. Matters for shape maps that name nodes expected to have no
  data, e.g. checking that a resource has no forbidden properties.

### NSHEX-21: typings pair nodes with Shapes
REFUTED: matchesShape depends only on the Shape's structure, so two equal Shapes always get the
same verdict; there is no observable consequence (2.2 pairs nodes with labels anyway).

### NSHEX-22: the shapeExprRef closure must not enter Shapes
Ambiguity with a clearly intended reading (otherwise the 5.10.4 recursion example would be
illegal); every tested implementation accepts recursive shapes. CONFIRMED-NARROW.

### NSHEX-23: parity of ShapeNot through references
The counting rule is unstated but the per-chain reading agrees with all examples except the one
of NSHEX-5. CONFIRMED-NARROW (ambiguity); no Part B.

### NSHEX-24: semantic actions and cardinality
REFUTED: the rule order states the design choice (actions run on the whole match of a repeated
expression); nothing contradicts it.

### NSHEX-25: "stratum(s) = 1" vs "≤ i"
REFUTED (the translator found no issue; equivalent since strata start at 1).

### NSHEX-26: no constraint min ≤ max
Real gap (CONFIRMED-NARROW). `13-card-bounds/` (`ex:p . {3,1}`): all five accept the schema
and fail the node; NO-EFFECT (every tool treats the constraint as unsatisfiable).

### NSHEX-27: circular imports and the importing schema's IRI
CONFIRMED-NARROW (minor; the text never names a schema's own IRI). NOT-TESTED: needs
dereferenceable schemas.

### NSHEX-28: atomicTripleConstraints typo
Typo ("te" for "tc"). CONFIRMED-NARROW.

### NSHEX-29: language tags compared exactly in values, case-insensitively in stems
- Spec text: "vsv is a Language with languageTag lt and n is a language-tagged string with a
  language tag l and l = lt." vs LanguageStem "l matches st per the basic filtering scheme
  defined in [rfc4647] section 3.3.1" (5.4.6).
- Review: Under RDF 1.1 Concepts the value space of language tags is lower case, so "l = lt"
  arguably already compares case-insensitively; still, the two rules are worded differently.
- Prior knowledge: KNOWN. shexSpec/shex#71 (https://github.com/shexSpec/shex/issues/71, 2017)
  led to RFC 4647 matching for stems; case-insensitive matching for plain Language values is in
  open shexSpec/shexTest PR #88 (https://github.com/shexSpec/shexTest/pull/88) and shexjs/shex.js
  PR #497 (https://github.com/shexjs/shex.js/pull/497).
- Minimal input: `11-lang-case/` ("x"@EN against `[@en]` and `[@en~]`).
- Implementations: shex.js, rudof, shex-s pass both (shex.js because its Turtle parser lowercases
  tags); PyShEx 0.9.0 fails both, including the RFC 4647 stem (an implementation bug); PyShEx
  head fails `[@en]` and passes `[@en~]`.
- Impact: DIVERGENT-CONSTRUCTED.

## Tools and versions

- shex.js: @shexjs/cli and @shexjs/validator 1.0.0-alpha.33 (npm, local prefix), node v20.19.2.
- PyShEx 0.9.0 (PyPI, released 7 May 2026) with PyShExC 0.10.3.post1, ShExJSG 0.9.0,
  rdflib 7.6.0, Python 3.12.
- PyShEx git head 1a28604 (20 Nov 2026; version 0.9.0.post65.dev0, unreleased), from
  https://github.com/hsolbrig/PyShEx (now linkml/PyShEx).
- rudof 0.3.45 (Linux binary from the GitHub release of 9 Dec 2026).
- shex-s: es.weso:shexs_3:0.2.33 from Maven Central via coursier, main class
  `es.weso.shexs.Main`, OpenJDK 21.0.11, `-Xmx1g` (default validator "2.2").
- shexTest at fb80b65 (18 Nov 2026); shexSpec/spec at d93cf41 (27 Oct 2026).
- Commands: `semweb_ext/newdefects/shex/run.sh` (matrix, results in `results.tsv`, raw outputs
  in each case's `raw/`) and `semweb_ext/newdefects/shex/commands.txt` (hand runs).

## Not done

- shex-java was not installed (shex-s was used as the JVM implementation).
- The full shexTest suite was not run on any tool; only the entries named above.
- Shape-level semantic actions (NSHEX-15) could not be tested: no CLI enables the Test extension.
- Imports (NSHEX-27) not tested.
- Mailing list public-shex was searched only through a web search, which found nothing
  relevant; the GitHub trackers were searched in full by keyword.
- No Lean file was compiled; theorem statements were read only.
