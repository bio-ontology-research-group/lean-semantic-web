# Shacl: specification repairs

Findings: `defects/logic/shacl.md`. Lean module: `LeanSemanticWeb/Logic/Shacl.lean` (compiles with
zero errors; repair theorems use only `propext`, `Classical.choice`, `Quot.sound`). Spec
references are to SHACL 2017 (https://www.w3.org/TR/shacl/). The SHACL 1.2 Core Working Draft
of 4 Dec 2026 keeps all four defective texts, so every repair applies to it too. No open pull
request or later draft repairs any of them.

## Lean coverage

| Finding | Defect certified | Repair certified | Not formalised |
|---|---|---|---|
| SHACL-1 (sibling shapes missing from "recursive") | yes, two witnesses | yes, in general | only conformance (`sh:conforms`), not result lists, failures or `sh:detail`; Core constraints without sh:class, sh:datatype, value-range/string/pair; paths without oneOrMore/zeroOrOne; "consistent reading" is our fixpoint reading of the circular text |
| SHACL-2 (zero-length path, target outside data graph) | partly: the 1.1 + 3.7 reading vs the substitution reading | yes: on the witness, plus general "unchanged for focus nodes in the data graph" | the third reading (3.4 leaves the validation undefined) is not modelled; no oneOrMore/zeroOrOne constructors |
| SHACL-3 (sh:datatype, "supported by SPARQL 1.1") | yes, two readings (17.1 list vs extended list) | on the witness plus small general lemmas | XSD lexical spaces are an abstract oracle; language-tagged and rdf: datatypes omitted |
| SHACL-4 (sequence path mapping, editorial) | partly: 2- and 3-member sequences, not every n | on witnesses, plus general lemma for IRI members | members that are themselves complex paths; alternative-path wording; arbitrary n for the defect |

Gaps closed in this round: the SHACL-1 repair is now proved in general. The only premise
formerly argued on paper, "a finite graph with no cycle is well-founded", is proved
(`acc_of_nonrec`, by pigeonhole `pigeon`), and the repaired outcome is built by
well-founded recursion (`repair_exists`). SHACL-2 got a general compatibility theorem
(`repair_zeroLength_compatible`). SHACL-3 got a parameterised two-reading theorem, and SHACL-4
a general lemma for IRI-member sequences.

Gaps left are those in the last column above.

## SHACL-1: count sibling shapes as references

- **Amended text** (3.4.3). Old: "A shape s1 in an RDF graph G refers to shape s2 in G if it
  has s2 as value for some non-list-taking, shape-expecting parameter of some constraint
  component or s2 as a member of the value for some list-taking, shape-expecting parameter of
  some constraint component."
  New: "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as value for some
  non-list-taking, shape-expecting parameter of some constraint component, or s2 as a member of
  the value for some list-taking, shape-expecting parameter of some constraint component, or if
  s1 has true as a value for sh:qualifiedValueShapesDisjoint and s2 is one of the sibling shapes
  for s1 (see 4.7.3)."
  For SHACL 1.2 WD 6.7.3, append the same last clause after "... or if it has s2 as value for
  sh:targetWhere or sh:condition".
  Add a note: "With this definition, every shapes graph without recursive shapes has a
  uniquely determined validation result."
- **Why this repair**: the sibling shapes are the only shapes whose conformance a Core
  validator consults without reaching them through a shape-expecting parameter. Adding them
  makes "refers" equal to "the shapes whose conformance the validator of s1 may check", so the
  split recursive / defined is exact.
  - Rejected: (a) forbid property shapes as values of sh:qualifiedValueShape. This does not
    cover the second witness, where the sibling is a node shape N with sh:property P.
  - Rejected: (b) drop sh:qualifiedValueShapesDisjoint, as Patel-Schneider proposed in 2017.
    It is too disruptive.
  - Rejected: (c) make sh:qualifiedValueShapesDisjoint shape-expecting. Its value is a
    boolean, so that is wrong.
  - Deployed behaviour: pySHACL already follows sibling shapes during validation and stops on
    the cycle (first witness) or warns of recursion (second witness). Its run-time
    detection therefore already treats these graphs as recursive.
- **Compatibility**: graphs recursive under 2017 stay recursive
  (`repair_recursive_monotone`). Newly recursive are only graphs where a shape with
  sh:qualifiedValueShapesDisjoint true reaches itself through a sibling. Such graphs had no
  well-defined result before. Ordinary uses, such as the spec's own hand/thumb/finger example,
  stay non-recursive. Static recursion checks (e.g. the proposed no-recursion profile, #875)
  must add the sibling edges.
- **Lean**:
  - `repair_liar_recursive`, `repair_truth_recursive`, `repair_var_recursive` and
    `repair_var_truth_recursive`: both witnesses are recursive under the repair.
  - In general, if no shape is recursive under the repaired definition, the outcome is
    determined: `repair_unique`, `repair_exists` and `repair_conforms_determined` show there
    is exactly one consistent reading and `sh:conforms` is fixed. They rest on `acc_of_nonrec`
    (no repaired cycle implies a well-founded dependency relation, proved with `pigeon` and
    `chain_path`) and on the locality lemma `step_congr`.
  - Positive example: `repair_hand_not_recursive` and `repair_hand_determined` cover the
    4.7.3 hand example, with sh:class replaced by sh:in.

## SHACL-2: evaluate value nodes from the focus node as a constant

- **Amended text**:
  - 1.1, old: "An RDF term n has value v for SPARQL property path expression p in an RDF graph
    G if there is a solution mapping in the result of the SPARQL query SELECT ?s ?o WHERE { ?s
    p' ?o } on G that binds ?s to n and ?o to v, where p' is SPARQL surface syntax for p."
    New: "An RDF term n has value v for SPARQL property path expression p in an RDF graph G if
    there is a solution mapping in the result of the SPARQL query SELECT ?o WHERE { $n p' ?o }
    on G, where $n is replaced by n, that binds ?o to v, where p' is SPARQL surface syntax for
    p."
  - 3.7, old: "the value nodes are the set of nodes in the data graph that can be reached from
    the focus node with the path mapping of p." New: "the value nodes are the set of RDF terms
    that are values of the focus node for the path mapping of p."
  - 3.4, old: "Given a focus node in the data graph and a shape in the shapes graph" (twice).
    New: "Given a focus node and a shape in the shapes graph".
- **Why this repair**: it matches what implementations do (pySHACL returns the focus node)
  and what the illustrative SPARQL definitions with `$this` suggest. It also matches the
  informative sentence in 2.1.3 that targets need not occur in the data graph.
  - Rejected: keep the 2017 reading and add a note. This would declare deployed behaviour
    non-conformant to save one edge case.
  - Rejected: forbid targets outside the data graph. That breaks sh:targetNode on absent
    nodes, which 2.1.3 explicitly allows.
- **Compatibility**: results change only for focus nodes absent from the data graph, and
  only for paths that can have zero length. For every focus node in the data graph and every
  path the value nodes are unchanged (`repair_zeroLength_compatible`). The SHACL-SPARQL
  pre-binding (Appendix A) still joins with the binding table. To stay consistent, Appendix A
  should note that a zero-length path evaluated with a pre-bound start term follows SPARQL's
  constant-term rule; otherwise SPARQL-based constraints keep the old result in this edge case.
- **Lean**:
  - `repair_zeroLength_witness`: on the witness, `sh:minCount 1` now holds.
  - `repair_zeroLength_compatible`: in general, for n in nodes(G) the two evaluations agree
    on every path. It uses `evalPath_spec_in_graph` and `closure_congr`.

## SHACL-3: fix the datatypes whose lexical form is checked

- **Amended text** (4.1.2). Old: "A literal matches a datatype if the literal's datatype has
  the same IRI and, for the datatypes supported by SPARQL 1.1, is not an ill-typed literal."
  New: "A literal matches a datatype if the literal's datatype has the same IRI and, if that
  IRI is one of the RDF-compatible XSD types listed in RDF 1.1 Concepts Section 5.1, the
  literal is not an ill-typed literal. For other datatype IRIs, SHACL processors MAY in
  addition reject literals that they recognize as ill-typed."
  For 1.2, cite RDF 1.2 Concepts.
- **Why this repair**: it replaces an undefined phrase with a closed, normative list that
  every RDF processor already knows. It matches pySHACL/rdflib, which reject ill-typed
  xsd:date. It keeps the W3C test datatype-ill-formed (xsd:byte).
  - Rejected: keep only the SPARQL 17.1 list. That would make the common xsd:date check
    non-conformant and contradict deployed engines.
  - Rejected: "all datatypes recognized by the processor" without a floor. That leaves the
    disagreement in place.
- **Compatibility**: ill-typed literals of RDF-compatible XSD types outside the 17.1 list
  (xsd:date, xsd:time, xsd:gYear, xsd:duration, xsd:anyURI, xsd:language, ...) become
  violations under processors that accepted them before. Well-typed literals and unknown
  datatypes are unaffected.
- **Lean**:
  - `repair_datatype_date_rejected`: the witness is now rejected.
  - `repair_datatype_byte_rejected`: the W3C test keeps its result.
  - `repair_datatype_extends`: everything rejected under the strict SPARQL reading stays
    rejected.
  - `repair_datatype_welltyped`: well-typed literals still match.
  - `repair_datatype_unknown`: unknown datatypes still match by IRI.
  - The repaired rule has a single reading, so the disagreement of
    `datatype_readings_differ` cannot occur.

## SHACL-4 (editorial): map sequence paths through their members

- **Amended text** (2.3.1.2). Old: "If p is a sequence path in G with list members v[1],
  v[2], ..., v[n] then path(p,G) is a SPARQL SequencePath of path(v[1],G) as elt1, and the
  results of the path mapping of the list node of v[2] as elt2."
  New: "If p is a sequence path in G with list members v[1], v[2], ..., v[n] then path(p,G)
  is a SPARQL SequencePath of path(v[1],G) as elt1 and, if n = 2, path(v[2],G) as elt2,
  otherwise a SPARQL SequencePath constructed in the same way from the members v[2], ...,
  v[n] as elt2."
  Analogous wording for 2.3.1.3: "... is a SPARQL AlternativePath with path(v[1],G) as elt1
  and, if n = 2, path(v[2],G) as elt2, otherwise an AlternativePath constructed in the same
  way from v[2], ..., v[n] as elt2."
- **Why this repair**: it is the reading every implementation already uses. Mapping members
  instead of list nodes also removes the dependence on rest nodes being blank nodes.
  Rejected: redefining a one-member list as a path, which would create a new path kind.
- **Compatibility**: none. Every implementation already behaves this way.
- **Lean**:
  - `repair_seqPath` and `repair_seqPath3`: the 2- and 3-member witnesses now map to the
    expected right-nested SequencePath.
  - `repair_seqOfMembers_iris` and `repair_seqOfIris_defined`: in general, for any sequence
    whose members are IRIs, the repaired mapping is the right-nested SequencePath and is
    defined for every n ≥ 2.
