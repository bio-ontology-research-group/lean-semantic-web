# Shacl: specification audit

Repairs and Lean coverage: see `audit/semweb/repairs/shacl.md`.

## Documents audited

- Shapes Constraint Language (SHACL), W3C Recommendation 20 July 2017,
  https://www.w3.org/TR/shacl/ . Read line by line: 1.1 Terminology, 2 (shapes, targets,
  severity, deactivation, node and property shapes, 2.3.1 property paths), 3 (validation,
  failures, ill-formed shapes graphs, 3.4.3 recursion, 3.5 conformance, 3.6 report, 3.7 value
  nodes), 4 (all Core components, textual definitions and "potential" SPARQL definitions),
  5 and 6 (SPARQL-based constraints and components), Appendix A (pre-binding), B (syntax rules),
  C (SHACL-SHACL), D (validator summary).
- SHACL 1.2 Core, W3C Working Draft 4 December 2026, https://www.w3.org/TR/shacl12-core/
  (6.7.3 recursion, sibling shapes, value nodes, sequence paths, sh:datatype) and SHACL 1.2
  SPARQL-Related Features, Working Draft 19 November 2026, https://www.w3.org/TR/shacl12-sparql/
  (Appendix A pre-binding).
- Shape Expressions Language 2.1, https://shex.io/shex-semantics/ (5.2 validation definition,
  completeTyping, 5.7.4 negation requirement).
- SPARQL 1.1 Query Language, https://www.w3.org/TR/sparql11-query/ (17.1 operand data types,
  18.4 property path evaluation); RDF 1.1 Concepts (language tags).
- Errata: https://www.w3.org/2017/shacl/errata only points to the GitHub tracker. Tracker
  consulted: w3c/data-shapes issues #47, #92, #142, #389, #565, #875, #999, #1199, #1261, #1264,
  #1298 ("SHACL Core AI review") and searches for sibling, recursion, zero-length, path
  mapping, ill-typed, uniqueLang. Mailing list public-rdf-shapes Feb/Mar 2017 (threads on
  sh:qualifiedValueShapesDisjoint and the formal objection on ISSUE-92). Literature: Corman,
  Reutter, Savkovic, "Semantics and validation of recursive SHACL" (ISWC 2018; tech report
  KRDB18-01).
- Implementation used for evidence: pySHACL 0.40.2 (rdflib 7) in a scratch virtualenv.
  Test files: `semweb_ext/cases/shacl/`.

All sources saved under `/mnt/data2/leechuck/semweb-audit-scratch/shacl/` (`src/`, `issues/`,
`ml/`, `lit/`).

## Findings

### SHACL-1: the definition of "recursive shape" omits the sibling-shape dependency, so a shapes graph with no recursive shape can make a shape depend on its own negation

- Claim (referee's wording): The definition of recursive shapes omits the dependency created
  by sh:qualifiedValueShapesDisjoint, so a shapes graph with no recursive shape can make a
  shape's conformance depend on its own negation (or on itself); the spec's definitions then
  fix no result, and its fixpoint readings number zero or two.
- Kind: 1 purpose-not-achieved. The spec never says in so many words that non-recursive graphs
  have a defined result; that half is implied by the informative rationale in 3.4.3 (leaving
  recursion undefined lets implementations "issue a static set of SPARQL queries"), and that
  purpose fails here.
- Normative status: 3.4.3 definitions of "refers" and "recursive shape" and 4.7.3 textual
  definitions are normative; the rationale paragraph of 3.4.3 is informative.
- Review: CONFIRMED, the referee found no text making sibling shapes a "reference" and no rule
  forbidding the witness; wording adjusted to "fix no result / zero or two fixpoint readings".
- Spec text:
  - "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as value for some
    non-list-taking, shape-expecting parameter of some constraint component or s2 as a member
    of the value for some list-taking, shape-expecting parameter of some constraint component.
    A shape in an RDF graph G is a recursive shape in G if it is related to itself by the
    transitive closure of the refers relationship in G. The validation with recursive shapes is
    not defined in SHACL and is left to SHACL processor implementations." (SHACL 2017, 3.4.3,
    https://www.w3.org/TR/shacl/#shapes-recursion)
  - "Let ps be the set of shapes in G that have Q as a value of sh:property. If Q has true as a
    value for sh:qualifiedValueShapesDisjoint then the set of sibling shapes for Q is defined as
    the set of all values of the SPARQL property path sh:property/sh:qualifiedValueShape for any
    shape in ps minus the value of sh:qualifiedValueShape of Q itself." and "Let C be the number
    of value nodes v where v conforms to $qualifiedValueShape and where v does not conform to
    any of the sibling shapes for the current shape" (4.7.3,
    https://www.w3.org/TR/shacl/#QualifiedValueShapeConstraintComponent)
  - Same text in SHACL 1.2 Core WD 4 Dec 2026, 6.7.3 (which only adds sh:memberShape,
    sh:reifierShape, sh:someValue, sh:targetWhere, sh:condition to "refers").
- Defect: The validator of sh:qualifiedMinCount/MaxCount with sh:qualifiedValueShapesDisjoint
  checks conformance against the sibling shapes, which are reached *backwards* through the
  parents of the shape (sh:property inverse) and then forwards. "Refers" only follows
  shape-expecting parameters forwards, so this dependency is invisible to the recursion test.
  A shape can therefore depend on its own conformance, under negation, while no shape is
  recursive by the spec's definition. For such graphs the mutually referring definitions of
  validation and conformance do not unfold in finitely many steps and fix no result; read as
  fixpoint equations they have no solution (liar) or two (truth-teller) with different
  `sh:conforms`. Processors may still report a failure (3.4.1, resource exhaustion), but that
  does not define a result.
- Witness (`semweb_ext/cases/shacl/sibling-*.ttl`):

      ex:S a sh:NodeShape ; sh:targetNode ex:x ; sh:property ex:P , ex:R .
      ex:P a sh:PropertyShape ; sh:path ex:p ; sh:qualifiedValueShape ex:Q ;
           sh:qualifiedValueShapesDisjoint true ; sh:qualifiedMinCount 1 .
      ex:R a sh:PropertyShape ; sh:path ex:r ; sh:qualifiedValueShape ex:P ; sh:qualifiedMinCount 0 .
      ex:Q a sh:NodeShape .
      # data:  ex:x ex:p ex:x .

  refers = {S→P, S→R, R→P, P→Q} is acyclic. Siblings of P = {P} (the qualified value shape of
  R, the other property shape of S). Hence "x conforms to P iff x conforms to Q and x does not
  conform to P": no consistent reading. With `sh:qualifiedMaxCount 0` instead of
  `sh:qualifiedMinCount 1`: "x conforms to P iff x conforms to P": two readings, `sh:conforms`
  true and false.

  Second witness, where no shape is its own sibling
  (`semweb_ext/cases/shacl/sibling-variant-*.ttl`, suggested by the referee): R's qualified
  value shape is a node shape `ex:N sh:property ex:P`. refers = {S→P, S→R, R→N, N→P, P→Q} is
  acyclic; parents of P = {S, N}; siblings of P = {N}; x conforms to N iff x conforms to P.
  So the gap is not tied to a shape being its own sibling.
- Lean (`Owl2Verify/SemWeb/Shacl.lean`):
  - `liar_not_recursive`, `truth_not_recursive`: no shape is recursive per the spec definition
    (transcribed as `Recursive` = transitive closure of `refers`).
  - `liar_P_depends_on_itself`, `truth_P_depends_on_itself`: P is among its own dependencies
    once siblings are counted.
  - `liar_no_reading`: no assignment satisfies the one-step equations for (Q,x) and (P,x);
    `liar_not_consistent`: hence no consistent reading at all.
  - `truth_closedOn`, `truth_two_readings`: on the closed universe {S,P,R,Q}×{x} there are two
    consistent readings, with `sh:conforms` true and false.
  - Second witness: `var_liar_not_recursive`, `var_truth_not_recursive`, `var_siblings`
    (siblings of P = [Q, N] as dependencies, N refers to P), `var_liar_no_reading`,
    `var_liar_not_consistent`, `var_truth_closedOn`, `var_truth_two_readings`.
  - Positive counterpart `unique_reading`, `exists_reading`, `conforms_determined`: if a rank
    decreases along the *full* dependency relation (refers plus siblings), there is exactly one
    consistent reading and `sh:conforms` is determined. Repair theorems for the amended
    definition (`repair_unique`, `repair_exists`, `repair_conforms_determined`,
    `acc_of_nonrec`, `repair_*_recursive`) are listed in `audit/semweb/repairs/shacl.md`.
- Modelling gaps: conformance level only (validation results, sh:detail, messages, failures
  not modelled); one qualified constraint per shape; paths without sh:oneOrMorePath and
  sh:zeroOrOnePath; nodes and shape IDs are natural numbers; the truth-teller readings are
  checked on the closed finite universe (`consistentOn`), which `closedOn` shows contains every
  pair the validation of the target consults. "Consistent reading" is the fixpoint notion used
  by Corman et al. and by issue #1199; the spec's own circular text admits no other reading.
- Prior knowledge: PARTLY KNOWN for the non-locality of sibling shapes; NOT FOUND for the
  recursion gap itself. Patel-Schneider (public-rdf-shapes, 20 Mar 2017,
  "strangeness of sh:qualifiedValueShapesDisjoint"; ISSUE-92 formal objection) objected that
  sibling shapes make a shape's meaning depend on the shapes that refer to it (non-locality),
  but did not connect it to recursion. Corman et al. (KRDB18-01, App. A.2.4.8-9) translate
  siblings into negated conjuncts ¬s, so their formal language would treat this graph as
  non-stratified recursion, but they claim agreement with the spec only for "non-recursive"
  graphs and do not note that the spec's definition misses this case. Issue #1199 (Aug 2026,
  open) proposes recursion semantics while keeping "the definitions of refers and recursive
  shape just above it" and asserts that a shape in no cycle "is evaluated exactly as it is
  today: its answer is determinate"; this witness refutes that. Issue #1298 found the analogous
  gap for sh:targetWhere in 1.2 (since fixed), not for siblings. Not found elsewhere (searched
  tracker for sibling/recursive, mailing list, KRDB18-01).
- Confidence: high. The only doubt is whether the WG would call sibling conformance a
  "reference"; the normative text does not.
- Practical impact: pySHACL 0.40.2 aborts both variants of the first witness with
  "Validation path too deep!" (P → QualifiedValueShape → P → ...). On the second witness it
  prints "ShapeRecursionWarning: A Recursive Shape was detected" and then reports
  `Conforms: True` for both the liar and the truth-teller variant, although the liar has no
  consistent reading; static recursion checks (SHACL profile proposals #875/#978) built on
  "refers" would accept it. Directly relevant to the open SHACL 1.2 recursion work (#565, #1199).

### SHACL-2: zero-length paths at a target node absent from the data graph: the spec gives no value nodes or no defined validation, implementations give the focus node

- Claim (referee's wording): For a target node absent from the data graph, the normative text
  either gives an empty value-node set for zero-or-more / zero-or-one paths (1.1 + 3.7) or does
  not define the validation at all (3.4 speaks of focus nodes in the data graph), while
  implementations return the focus node; the W3C tests do not cover the case.
- Kind: 2 underspecified (with 4 spec-vs-practice evidence).
- Normative status: 1.1 and 3.7 normative; 3.4 normative ("Given a focus node in the data
  graph and a shape ..."); the 2.1.3 sentence about targets not in the data graph is
  informative; the Sec. 4 SPARQL definitions are informative.
- Review: CONFIRMED-NARROWER, 3.4's "focus node in the data graph" offers a second reading in
  which the validation is undefined; reworded as underspecification.
- Spec text: "An RDF term n has value v for SPARQL property path expression p in an RDF graph G
  if there is a solution mapping in the result of the SPARQL query SELECT ?s ?o WHERE { ?s p'
  ?o } on G that binds ?s to n and ?o to v" (1.1) and "For property shapes with a value for
  sh:path p the value nodes are the set of nodes in the data graph that can be reached from the
  focus node with the path mapping of p." (3.7, https://www.w3.org/TR/shacl/#value-nodes).
  SPARQL 1.1 18.4: with both ends variables, zero-or-more paths start from `t in nodes(G)`; with
  a constant start X, `ALP(X, path)` contains X. Informative 2.1.3: "RDF terms produced by
  targets are not required to exist as nodes in the data graph." (informative). 3.4:
  "Validation of a focus node against a shape: Given a focus node in the data graph and a
  shape in the shapes graph, ..." (normative).
- Defect: Under the 3.4 wording, validation of a target that is not in the data graph is not
  defined at all; under 1.1 + 3.7 it is defined and gives the result below. Either way the text
  does not give the implementations' answer. For a target such as `sh:targetNode ex:a` with `ex:a` absent from the data graph, the
  normative definitions give the empty value-node set for `[ sh:zeroOrMorePath ex:p ]` (and
  sh:zeroOrOnePath), because the query is evaluated with ?s unbound and "nodes in the data
  graph" excludes ex:a. Any engine that evaluates the path from the focus node (as the Sec. 4
  "potential definitions" with `$this` suggest) returns {ex:a}. `sh:minCount 1` then gives a
  violation by the spec and none in practice. SHACL-SPARQL's own pre-binding (Appendix A,
  join of the BGP/path with the binding table) agrees with the spec reading, so SHACL-SPARQL
  constraints and Core components can also disagree within one implementation.
- Witness: `semweb_ext/cases/shacl/zero-length-*.ttl`: shape with `sh:targetNode ex:a`,
  property `[ sh:path [ sh:zeroOrMorePath ex:p ] ; sh:minCount 1 ]`, data `ex:b ex:p ex:c`.
- Lean: models only the 1.1 + 3.7 reading against the substitution reading; the
  "undefined" reading from 3.4 is not modelled. `zeroLength_spec` (1.1 + 3.7 reading: no value nodes), `zeroLength_substitute` (substitution
  reading: [ex:a]), `zeroLength_minCount_differs` (minCount 1 fails vs holds).
- Modelling gaps: path evaluation by bounded iteration (enough for finite graphs); only the
  zero-length question is modelled for the two readings.
- Prior knowledge: NOT FOUND in the SHACL tracker (searches "zero-length", zeroOrMorePath,
  zeroOrOnePath, "not in the data graph"; #1264 adds literal-value tests but not this case;
  W3C tests path-zeroOrMore-001 / path-zeroOrOne-001 use shapes graph = data graph so all
  targets occur). The underlying variable/constant asymmetry of zero-length paths is well
  known in SPARQL. Same text in 1.2 WD (6.x value
  nodes, step 1).
- Confidence: medium-high that the text does not fix the implementations' answer; low
  importance (edge case).
- Practical impact: pySHACL 0.40.2 reports `Conforms: True`; the spec requires a violation.

### SHACL-3: whether sh:datatype rejects ill-typed literals outside SPARQL 1.1's operand list (e.g. xsd:date) depends on an undefined phrase

- Claim (referee's wording): Whether sh:datatype rejects ill-typed literals of datatypes
  outside SPARQL 1.1's operand list (e.g. xsd:date) depends on the undefined phrase
  'datatypes supported by SPARQL 1.1', so conformant processors can disagree.
- Kind: 2 underspecified (close to an implicit implementation-defined choice).
- Normative status: 4.1.2 textual definition (normative, repeated in Appendix D).
- Review: CONFIRMED-NARROWER, SPARQL 1.1 17.1 allows extensions ("SPARQL language extensions
  may treat additional types ..."), so the natural reading is implementation-dependent rather
  than "only the 17.1 list"; reworded.
- Spec text: "A literal matches a datatype if the literal's datatype has the same IRI and, for
  the datatypes supported by SPARQL 1.1, is not an ill-typed literal." (4.1.2,
  https://www.w3.org/TR/shacl/#DatatypeConstraintComponent; 1.2 WD: "supported by SPARQL 1.2").
- Defect: SHACL does not define "datatypes supported by SPARQL 1.1". SPARQL 1.1 17.1 lists
  xsd:integer, decimal, float, double, string, boolean, dateTime and the derived integer types,
  but also allows extensions. Under the 17.1-list reading `"2017-02-30"^^xsd:date` matches
  `sh:datatype xsd:date`; under an extended reading it does not. `"300"^^xsd:byte` is rejected
  under both (W3C test datatype-ill-formed). So two conformant processors can disagree on
  whether a common data graph conforms.
- Witness: `semweb_ext/cases/shacl/datatype-date-*.ttl`.
- Lean: `matchesDatatype` now takes the list of supported datatypes as a parameter.
  `datatype_date_matches` (17.1-list reading: ill-typed xsd:date matches),
  `datatype_byte_rejected` (every reading that lists xsd:byte rejects the byte case),
  `datatype_readings_differ` (the 17.1-list reading and the reading with xsd:date added give
  different answers for the ill-typed xsd:date literal).
- Modelling gaps: well-typedness is an abstract oracle; language tags omitted.
- Prior knowledge: NOT FOUND for non-listed types; #142 and #1298 touch only integer types.
- Confidence: medium (the WG may regard the dependence on SPARQL support as intended).
- Practical impact: pySHACL 0.40.2 reports two violations for the xsd:date witness (the
  literal reading says none).

### SHACL-4: the path mapping of sequence paths has no base case (editorial)

- Claim (referee's wording): Read literally, 2.3.1.2 maps the tail of a sequence through a
  one-member list, which is no SHACL property path, so path(p,G) is undefined for every
  sequence path; an editorial defect with no practical effect.
- Kind: 3 ill-defined definition, editorial. Not a headline finding.
- Normative status: 2.3.1.2 normative.
- Review: CONFIRMED-NARROWER, editorial slip every reader repairs; also broader than first
  stated (all sequence paths, not only two-step ones).
- Spec text: "A sequence path is a blank node that is a SHACL list with at least two members
  and each member is a well-formed SHACL property path. If p is a sequence path in G with list
  members v[1], v[2], ..., v[n] then path(p,G) is a SPARQL SequencePath of path(v[1],G) as
  elt1, and the results of the path mapping of the list node of v[2] as elt2." (2.3.1.2,
  https://www.w3.org/TR/shacl/#property-path-sequence; identical in 1.2 WD).
- Defect: path(·,G) is defined only for SHACL property paths. For n = 2 the list node of v[2]
  is a one-member list, which satisfies none of the path syntax rules, so path(p,G) is
  undefined for two-step sequences such as `( ex:parent ex:firstName )` (the spec's own
  example); for n ≥ 3 the recursion reaches a two-member tail and then the same one-member
  list, so the mapping is undefined for every sequence path. Likewise if a rest node is an
  IRI. The alternative-path rule ("an AlternativePath for v[2] as elt2") is similarly loose.
  Repair: map the list members directly (elt2 = path(v[2],G) when n = 2).
- Witness: `( ex:a ex:b )`.
- Lean: `seqPath_is_sequence` (it is a sequence path by the syntax rule),
  `seqPath_literal_undefined` (the literal mapping returns none; recursion depth is 2, so this
  is real undefinedness, not fuel exhaustion), `seqPath3_is_sequence`,
  `seqPath3_literal_undefined` (same for a three-member sequence).
- Modelling gaps: only predicate and sequence paths in this part.
- Prior knowledge: NOT FOUND (tracker search "path mapping", "sequence path").
- Confidence: high that the text is defective; impact nil in practice (all implementations
  read it the intended way).

## Checked and found sound

- Non-recursive in the full sense ⇒ unique outcome: if dependencies including siblings are
  well-founded, the circular definitions of Sec. 3.4/3.5/4 have exactly one consistent
  reading, constructed by bounded evaluation (`unique_reading`, `exists_reading`,
  `conforms_determined`, with the locality lemmas `evalC_congr`, `step_congr`). Covers
  sh:not/and/or/xone/node/property/qualified*/closed/minCount/maxCount/hasValue/in/deactivated.
- Recursion region is genuinely undefined: `ex:S sh:not ex:S` has no consistent reading
  (`rec_not_no_reading`), `ex:S sh:node ex:S` has two with different `sh:conforms`
  (`rec_node_two_readings`); both are recursive by the spec (`rec_not_recursive`,
  `rec_node_recursive`). This is what the spec leaves to implementations, so not a finding.
- SHACL-SHACL (Appendix C) is not recursive by 3.4.3 (checked by hand: ShapesListShape →
  ShapeShape is not closed back; PathShape uses a sh:zeroOrMorePath over `_:PathPath` instead
  of a shape cycle, as its comment says), and contains no qualified value shapes, so SHACL-1
  does not affect it.
- Pre-binding (Appendix A, Replace(X, μ) = join with Table(μ)) is well defined for the queries
  the spec itself uses, including FILTER-only ASK queries (the empty group translates to the
  empty BGP Z, which is replaced) and OPTIONAL/EXISTS; the restrictions (no MINUS, SERVICE,
  VALUES, AS ?var on pre-bound variables) remove the known problem cases. Its only surprising
  consequence is the zero-length behaviour noted in SHACL-2. (Not formalised in Lean.)
- Validation report count: each textual definition says "there is a validation result" per
  value node or per constraint, and results are "distinct new node[s]", so the number of
  results is determined for non-recursive graphs; sh:or/sh:not results are confined to
  conformance checks (3.5). sh:resultMessage is implementation-specific by design.
- ShEx 2.1 (read, not formalised): the negation requirement (5.7.4) counts both ShapeNot under
  an odd number of negations and EXTRA predicates as negative edges; EXTRA is exactly the case
  where matching counts are non-monotone in the typing, so within a stratum the union of correct
  typings is correct and completeTyping is well defined. The claim that completeTyping is
  independent of the chosen stratification matches Boneva, Labra Gayo, Prud'hommeaux (ISWC
  2017). No defect found.

## Candidates rejected

- Prose vs "potential definition in SPARQL" disagreements: the SPARQL definitions in Sec. 4 are
  explicitly "for illustration purposes only and have no formal status", so they cannot create
  a normative conflict (SHACL-2 is recorded as spec-vs-practice instead).
- sh:class with rdfs:subClassOf cycles: "SHACL subclass" is defined by finite triple sequences,
  well defined on cycles.
- sh:lessThan with incomparable values: explicitly a violation ("or where the two values cannot
  be compared").
- sh:uniqueLang with "en" vs "EN": depends on RDF 1.1's "MAY be converted to lower case", an
  RDF-level implementation choice, not a SHACL defect.
- sh:closed with non-IRI paths: the text says "explicitly enumerated as a value of sh:path",
  so complex paths are simply not counted; well defined.
- Value nodes as set vs multiset with alternative paths: Sec. 3.7 says "set", so minCount counts
  distinct nodes; unambiguous.
- Sibling-shape ambiguity when Q has several parents (Patel-Schneider 2017): resolved in the
  final text by taking the union over all parents.
- sh:targetWhere missing from "refers" in 1.2: already reported in #1298 and fixed in the 4 Dec
  2026 WD.

## Not covered

- Full validation reports (result multisets, sh:detail, sh:resultPath) in Lean; failures.
- sh:class, sh:datatype on data graphs, sh:nodeKind, string and range components,
  sh:equals/disjoint/lessThan in Lean; sh:entailment.
- A Lean model of SPARQL pre-binding; SHACL-SPARQL custom components.
- Decidability/consistency of the full list of ill-formedness rules (Appendix B); whether the
  SHACL-SHACL graph validates itself was not run.
- ShEx: no Lean formalisation; only the recursion/negation sections were read.
- Implementations other than pySHACL (TopBraid, Jena SHACL, rudof) were not run.
