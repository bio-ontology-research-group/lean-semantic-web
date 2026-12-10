import Owl2Verify.SemWeb.Full.ShaclFull.Syntax

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Report

  SHACL 2017, Sec. 1.5 (sh:entailment), 3.1 (owl:imports, informative pre-validation step),
  3.3 (sh:shapesGraph), 3.4 (validation of a data graph against a shapes graph, as the main
  executable function), 3.4.2 (ill-formed shapes graphs), 3.4.3 (recursion policy),
  3.6 / 3.6.1 (the validation report and its RDF results graph).
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

/-- 3.6.1 the validation report: sh:conforms (3.6.1.1), the values of sh:result (3.6.1.2) and
    sh:shapesGraphWellFormed (3.6.1.3, present only when the processor checked the syntax
    rules). -/
structure ValidationReport where
  conforms : Bool
  results : List ValidationResult
  shapesGraphWellFormed : Option Bool
deriving DecidableEq, Repr

/-- 1.5 "If a shapes graph contains any triple with the predicate sh:entailment and object E
    and the SHACL processor does not support E as an entailment regime for the given data
    graph then the processor MUST signal a failure.  Otherwise, the SHACL processor MUST
    provide the entailments for all of the values of sh:entailment in the shapes graph, and
    any inferred triples MUST be returned by all queries against the data graph during the
    validation process." -/
def applyEntailments (P : Params) (SG DG : Graph) : Outcome Graph :=
  (allValuesOf SG (sh "entailment")).foldl (fun acc E => do
    let g ← acc
    match P.entailment E with
    | some close => pure (close g)
    | none => .error "failure: unsupported entailment regime") (pure DG)

/-- 3.4 + 3.6 the validation of a data graph against a shapes graph, producing a validation
    report.  Steps:
    1. (3.6.1.3, 3.4.2) if `checkSyntax`, check all syntax rules of Appendix B; "If the shapes
       graph contains ill-formed nodes, then the result of the validation process is
       undefined.  A SHACL processor SHOULD produce a failure in this case."  This processor
       does.
    2. (3.4.3) "The validation with recursive shapes is not defined in SHACL and is left to
       SHACL processor implementations.  For example, SHACL processors may ... produce a
       failure when they detect recursion."  With `failOnRecursion` this processor does;
       otherwise it unfolds up to the fuel and fails on exhaustion.
    3. (1.5) entailments.
    4. (3.4) validation results = union over all shapes of the shapes graph.
    5. (3.6.1.1) "The value of sh:conforms is true if and only if the validation did not
       produce any validation results, and false otherwise."
    The data graph is first reduced to a duplicate-free triple list (a graph is a set).
    3.4 "During validation, the data graph and the shapes graph MUST remain immutable": the
    function is pure, so both inputs are unchanged by construction. -/
def validate (P : Params) (DG SG : Graph) (checkSyntax : Bool := true) : Outcome ValidationReport :=
  if checkSyntax && !wellFormed P SG then .error "failure: ill-formed shapes graph"
  else if P.failOnRecursion && hasRecursiveShape P.sparqlOn SG then .error "failure: recursive shapes"
  else do
    let DG' ← applyEntailments P SG (dedup DG)
    let rs ← validateGraph P DG' SG (defaultFuel P SG)
    pure { conforms := rs.isEmpty, results := rs,
           shapesGraphWellFormed := if checkSyntax then some true else none }

/-- 3.5 conformance checking of a data graph: true iff the report says sh:conforms true. -/
def conformsGraph (P : Params) (DG SG : Graph) : Outcome Bool := (validate P DG SG).map (·.conforms)

/-- 3.6.1.1 "The value of sh:conforms is true if and only if the validation did not produce
    any validation results, and false otherwise." -/
theorem validate_conforms_iff {P : Params} {DG SG : Graph} {b : Bool} {r : ValidationReport}
    (h : validate P DG SG b = .ok r) : r.conforms = true ↔ r.results = [] := by
  unfold validate at h
  split at h
  · cases h
  · split at h
    · cases h
    · simp only [bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases h
          simp [List.isEmpty_iff]

/-! ## 3.6.1 the results graph -/

/-- Blank nodes of the shapes graph reachable from `t` through blank-node objects (used to
    copy a complex sh:resultPath into the results graph). -/
def bnodeClosure (SG : Graph) (t : Term) : List Term :=
  reachRounds (fun n => ((triplesFrom SG n).map (·.o)).filter Term.isBlank) ((nodes SG).length + 2)
    (if t.isBlank then [t] else [])

/-- The RDF results graph of 3.6.1: "The result of a validation process is an RDF graph with
    exactly one SHACL instance of sh:ValidationReport."  Fresh blank nodes `_:report` and
    `_:result<i>` (3.6: "the validators always produce new result nodes").  A blank-node
    sh:resultPath is copied together with its triples from the shapes graph (3.6.2.2 "pointing
    at a well-formed SHACL property path"). -/
def reportGraph (SG : Graph) (r : ValidationReport) : Graph :=
  let rep : Term := .bnode "report"
  let head : Graph :=
    [⟨rep, rdf "type", sh "ValidationReport"⟩, ⟨rep, sh "conforms", if r.conforms then trueT else falseT⟩] ++
    (match r.shapesGraphWellFormed with
     | some b => [⟨rep, sh "shapesGraphWellFormed", if b then trueT else falseT⟩]
     | none => [])
  let one (i : Nat) (x : ValidationResult) : Graph :=
    let n : Term := .bnode ("result" ++ toString i)
    [⟨rep, sh "result", n⟩, ⟨n, rdf "type", sh "ValidationResult"⟩,
     ⟨n, sh "focusNode", x.focusNode⟩, ⟨n, sh "resultSeverity", x.resultSeverity⟩,
     ⟨n, sh "sourceConstraintComponent", x.sourceConstraintComponent⟩,
     ⟨n, sh "sourceShape", x.sourceShape⟩] ++
    (match x.resultPath with
     | some p => ⟨n, sh "resultPath", p⟩ ::
        (bnodeClosure SG p).flatMap (triplesFrom SG)
     | none => []) ++
    (match x.value with | some v => [⟨n, sh "value", v⟩] | none => []) ++
    x.resultMessage.map (fun m => ⟨n, sh "resultMessage", m⟩) ++
    (match x.sourceConstraint with | some c => [⟨n, sh "sourceConstraint", c⟩] | none => [])
  dedup (head ++ (r.results.zipIdx.flatMap (fun q => one q.2 q.1)))

/-! ## 3.1 owl:imports and 3.3 sh:shapesGraph (assembling the shapes graph) -/

/-- 3.1 (informative) "As a pre-validation step, SHACL processors SHOULD extend the originally
    provided shapes graph by transitively following and importing all referenced shapes
    graphs through the owl:imports predicate."  `load` dereferences a graph name (parameter:
    retrieval is outside SHACL). -/
def importsClosure (load : Term → Option Graph) : Nat → Graph → Graph
  | 0, G => G
  | n + 1, G =>
    let more := (allValuesOf G (owl "imports")).flatMap (fun i => (load i).getD [])
    let G' := dedup (G ++ more)
    if G'.length = G.length then G else importsClosure load n G'

/-- 3.3 "A data graph can include triples used to suggest one or more graphs to a SHACL
    processor with the predicate sh:shapesGraph.  Every value of sh:shapesGraph is an IRI
    representing a graph that SHOULD be included into the shapes graph used to validate the
    data graph."  The shapes graph: the union of the suggested graphs, with their imports. -/
def suggestedShapesGraph (load : Term → Option Graph) (rounds : Nat) (DG : Graph) : Graph :=
  importsClosure load rounds (dedup ((allValuesOf DG (sh "shapesGraph")).flatMap (fun g => (load g).getD [])))

end Owl2Verify.SemWeb.Full.ShaclFull
