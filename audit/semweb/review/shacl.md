# Review: shacl

Reviewer scratch: `/mnt/data2/leechuck/semweb-audit-scratch/shacl/review/` (fresh copies of
SHACL 2017 and SHACL 1.2 Core WD 4 Dec 2026, text dumps, tracker issues #92, #142, #565, #1199,
#1298, the W3C path tests, and a second SHACL-1 witness `sibling-variant-shapes.ttl`).
The re-fetched https://www.w3.org/TR/shacl/ is byte-identical to the auditor's copy.

## SHACL-1: "recursive shape" misses the sibling-shape dependency -> CONFIRMED

- Quote check: all quotes are verbatim. 3.4.3 (normative up to "The remainder of this section
  is informative"): the shape-expecting parameters are exactly sh:and, sh:not, sh:or,
  sh:property, sh:qualifiedValueShape, sh:node, sh:xone; "refers" is defined only through
  values of those parameters. 4.7.3 "TEXTUAL DEFINITION of Sibling Shapes" and of
  sh:qualifiedMinCount are verbatim and normative. SHACL 1.2 WD 6.7.3 is the same, adding
  sh:memberShape, sh:reifierShape, sh:someValue and "or if it has s2 as value for
  sh:targetWhere or sh:condition"; nothing about siblings.
- Closing text searched for: (a) whether sh:qualifiedValueShapesDisjoint or sibling shapes
  count as "refers": not found; it is not a shape-expecting parameter. (b) an ill-formedness
  rule forbidding a property shape as a value of sh:qualifiedValueShape: not found ("The values
  of sh:qualifiedValueShape in a shape must be well-formed shapes"; only node shapes are barred
  from *having* sh:qualifiedValueShape). (c) 3.4.1 lets processors report failures "due to
  resource exhaustion", so pySHACL's abort is not itself non-conformant, but this does not
  define a result. (d) No erratum (the errata page only points to the tracker).
- Witness rebuilt: from `semweb_ext/cases/shacl/sibling-liar-shapes.ttl`. Refers edges:
  S->P, S->R (sh:property), R->P (sh:qualifiedValueShape), P->Q (sh:qualifiedValueShape).
  Nothing refers to S, and P refers only to Q, so the closure has no loop: the common parent S
  refers to both property shapes, but neither refers back to S, and P does not reach R or S.
  No shape is recursive. Siblings of P: ps = {S}; values of sh:property/sh:qualifiedValueShape
  from S = {Q (via P), P (via R)}; minus P's own value Q gives {P}. Validation of target x
  against S validates x against P (sh:property, value node x); P's value nodes for ex:p are {x};
  C counts x iff x conforms to Q (empty shape, yes) and x does not conform to P. So
  "x conforms to P iff not (x conforms to P)" (min 1) or "iff x conforms to P" (max 0). The
  dependency is real. I built a less contrived variant: R's qualified value shape is a node
  shape N with `sh:property ex:P`; refers S->P, S->R, R->N, N->P, P->Q is acyclic, siblings(P)
  = {N}, and x conforms to N iff x conforms to P. pySHACL 0.40.2 again detects "recursion" on
  it. So the gap is not tied to a shape being its own sibling.
- "No outcome / two outcomes": the spec defines conformance and validation by mutually
  referring definitions (3.4, 3.5, Sec. 4 validators); for non-recursive graphs these unfold in
  finitely many steps, here they do not. Strictly, the text fixes no result; "zero or two
  consistent readings" is the fixpoint reading (as in Corman et al. and #1199), stated as such
  in the report's Lean section. Fair if phrased that way. The spec never says in so many words
  "non-recursive graphs have a defined result"; that half is implied (3.4.3 informative note:
  leaving recursion undefined lets implementations "issue a static set of SPARQL queries"),
  and that purpose plainly fails here.
- Lean vs claim: `refers`/`RefersPlus`/`Recursive` transcribe 3.4.3; `siblings` transcribes
  4.7.3 (ps, sh:property/sh:qualifiedValueShape, minus own value); `evalC` for `.qualified`
  counts as the text says. `liar_not_recursive`, `liar_not_consistent` (over all shapes and
  nodes), `truth_two_readings` (on the closed universe, justified by `truth_closedOn`) state the
  claim. Gaps: conformance-level only (no failures; a processor may legitimately fail);
  "consistent reading" is a fixpoint notion the spec does not name. Neither changes the
  finding.
- Prior knowledge: tracker search ("sibling", "qualifiedValueShapesDisjoint recursion"):
  nothing. #1199 (open) lists qualifiedValueShapesDisjoint as non-monotone but keeps "The
  definitions of refers and recursive shape" and asserts non-recursive shapes are
  "determinate" (line quoted in report is verbatim); this witness refutes that. Corman et al.
  KRDB18-01 A.2.4.8-9 translate siblings into negated conjuncts without remarking on the
  spec's definition. PARTLY KNOWN (non-locality, Patel-Schneider 2017) is honest; the recursion
  gap itself: NOT FOUND.
- Importance: the shapes graphs are unusual, but it breaks static recursion checks built on
  "refers" and the claim in the live 1.2 recursion proposal; worth reporting to #1199/#565.
- Corrected claim (wording only): "The definition of recursive shapes omits the dependency
  created by sh:qualifiedValueShapesDisjoint, so a shapes graph with no recursive shape can make
  a shape's conformance depend on its own negation (or on itself); the spec's definitions then
  fix no result, and its fixpoint readings number zero or two."

## SHACL-2: zero-length path at a focus node absent from the data graph -> CONFIRMED-NARROWER

- Quote check: 1.1 "An RDF term n has value v for SPARQL property path expression p in an RDF
  graph G if there is a solution mapping in the result of the SPARQL query SELECT ?s ?o WHERE
  { ?s p' ?o } on G that binds ?s to n and ?o to v" verbatim (normative); 3.7 "the set of nodes
  in the data graph that can be reached from the focus node with the path mapping of p"
  verbatim (normative); 2.1.3 "RDF terms produced by targets are not required to exist as nodes
  in the data graph" is after "The remainder of this introduction is informative". SPARQL 1.1
  18.4: var-var ZeroOrMorePath ranges over "t in nodes(G)", nodes(G) = subjects and objects.
- Closing text searched for: found a complication, not a closure. 3.4: "Validation of a focus
  node against a shape: Given a focus node in the data graph and a shape ..." and likewise for
  constraints. Read literally, validation of ex:a (not in the data graph) is not defined at all;
  read loosely, "nodes in the data graph" in 3.7 is equally loose. The 1.1 SPARQL-query
  definition is unambiguous on its own, though: no solution binds ?s to ex:a. W3C tests
  path-zeroOrMore-001 / path-zeroOrOne-001 use shapes graph = data graph, so all targets occur;
  the case is untested.
- Witness rebuilt: data `ex:b ex:p ex:c`; ex:a not in nodes(G); `?s ex:p* ?o` has solutions
  only with ?s in {b, c}; value nodes of ex:a = {}; sh:minCount 1 gives a result. pySHACL 0.40.2
  reports `Conforms: True` (re-run). For node shapes the value node is ex:a with no "in the data
  graph" proviso, so the asymmetry is real.
- Lean vs claim: `evalPath .spec` filters the closure by membership in nodesOf G, a faithful
  rendering of the var-var SPARQL semantics for this case; the theorems are by `decide` on the
  model. The theorem cannot reflect the 3.4 "focus node in the data graph" proviso.
- Prior knowledge: NOT FOUND in the SHACL tracker (my searches: "zeroOrMorePath",
  "zeroOrOnePath", "targetNode not in data graph", "focus node not in the data graph").
  The underlying SPARQL var/constant asymmetry of zero-length paths is well known in SPARQL.
- Importance: low; edge case (targets absent from data), but a real spec/implementation split.
- Corrected claim: "For a target node absent from the data graph, the normative text either
  gives an empty value-node set for zero-or-more / zero-or-one paths (1.1 + 3.7) or does not
  define the validation at all (3.4 speaks of focus nodes in the data graph), while
  implementations return the focus node; the W3C tests do not cover the case."

## SHACL-3: sh:datatype and ill-typed literals of non-SPARQL datatypes -> CONFIRMED-NARROWER

- Quote check: 4.1.2 sentence verbatim and normative (also in Appendix D); 1.2 WD says
  "SPARQL 1.2". SPARQL 1.1 17.1 list verbatim, but 17.1 also says "SPARQL language extensions
  may treat additional types as being derived from XML schema datatypes" and 17.3 speaks of
  "extended implementations" supporting additional datatypes.
- Closing text searched for: no definition of "datatypes supported by SPARQL 1.1" in SHACL.
  Given 17.1's extension clause, the natural reading is "whatever the SPARQL/datatype support of
  the processor is", i.e. implementation-dependent, not the strictly literal "only the 17.1
  list". Either way the result for `"2017-02-30"^^xsd:date` is not fixed by the text.
- Witness rebuilt: pySHACL reports violations (re-run: rdflib rejects the lexical form).
- Lean vs claim: `matchesDatatype` hard-codes the literal 17.1 reading; the theorems only pin
  that reading and do not express the disagreement between readings (report admits this).
- Prior knowledge: #142 and #1298 touch ill-typed integers only; NOT FOUND for non-listed types.
- Importance: moderate in practice (xsd:date is common), but close to an implicit
  implementation-defined choice.
- Corrected claim: "Whether sh:datatype rejects ill-typed literals of datatypes outside SPARQL
  1.1's operand list (e.g. xsd:date) depends on the undefined phrase 'datatypes supported by
  SPARQL 1.1', so conformant processors can disagree."

## SHACL-4: sequence path mapping has no base case -> CONFIRMED-NARROWER (editorial)

- Quote check: 2.3.1.2 verbatim, normative; identical in 1.2 WD 4.2.
- Closing text searched for: 2.3.1 "These rules define the path mapping path(p,G) ... of an
  RDF term p that is a SHACL property path"; a one-member list is none. No closing text.
- Witness rebuilt: correct, and broader than stated: for n >= 3 the recursion descends to a
  two-member tail and then to a one-member list, so the literal mapping is undefined for every
  sequence path, not only two-step ones. The alternative-path rule ("an AlternativePath for v2
  as elt2") is similarly loose.
- Lean vs claim: faithful to the literal reading; `none` with fuel 10 is genuine undefinedness
  (depth is 2), not fuel exhaustion.
- Prior knowledge: NOT FOUND. Importance: none in practice; it is an editorial slip that every
  reader repairs, so by the brief's own rules it should not be a headline finding.
- Corrected claim: "Read literally, 2.3.1.2 maps the tail of a sequence through a one-member
  list, which is no SHACL property path, so path(p,G) is undefined for every sequence path; an
  editorial defect with no practical effect."

## Positive results spot-checked

- `unique_reading` / `exists_reading` / `conforms_determined`: statements require a rank that
  decreases along `deps` (refers plus siblings), exactly the repaired notion; fine.
- `rec_not_no_reading`, `rec_node_two_readings`: consistent with 3.4.3 leaving recursion
  undefined; correctly not claimed as findings.
- SHACL-SHACL and pre-binding claims were not re-checked.

## Overall

SHACL-1 survives a real attempt at refutation: the definition of "refers" lists only
shape-expecting parameters, sh:qualifiedValueShapesDisjoint is not one, and the parent-to-child
edges never lead back from P to P. SHACL-2 and SHACL-3 are real but must be phrased as
underspecification (3.4's "focus node in the data graph"; "supported by SPARQL" is undefined and
SPARQL itself allows extensions). SHACL-4 is editorial and broader than stated.
