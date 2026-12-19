import LeanSemanticWeb.Specs.ShaclFull.ExamplesSparql

/-!
# SHACL (full): defect statements, second file (batch d10)

NSH-1, NSH-8, NSH-15 and NSH-17. NSH-4 is recorded as not formalisable in the output file (on
finite graphs both readings of the list definition agree).
-/

namespace LeanSemanticWeb.Specs.ShaclFull.DefectProofs2
open LeanSemanticWeb.Specs.ShaclFull LeanSemanticWeb.Specs.ShaclFull.Examples

/-- NSH-1, SHACL 4.7.2: the heading names the component IRI `sh:PropertyShapeComponent`; the
module's transcription of the component with parameter `sh:property` (following the summary
and the vocabulary) has IRI `sh:PropertyConstraintComponent`, and no component of the Core
table has the heading's IRI, so the heading's IRI names no component of the specification. -/
theorem nsh_1_property_component_iri :
    ((coreComponents.find? (fun c => decide (c.mandatory = [sh "property"]))).map (·.iri)
        = some (sh "PropertyConstraintComponent")) ∧
    sh "PropertyShapeComponent" ∉ coreComponents.map (·.iri) ∧
    sh "PropertyShapeComponent" ≠ sh "PropertyConstraintComponent" := by
  decide +kernel

/-- Two graphs with the same two triples in two orders (NSH-8). -/
def vGraph1 : Graph :=
  [tr (ex "C") (sh "nodeValidator") (ex "v1"), tr (ex "C") (sh "nodeValidator") (ex "v2")]
def vGraph2 : Graph :=
  [tr (ex "C") (sh "nodeValidator") (ex "v2"), tr (ex "C") (sh "nodeValidator") (ex "v1")]

/-- NSH-8, SHACL 6.2.3 ("use one of the values of sh:nodeValidator"): a component with two
values of `sh:nodeValidator` has two readings of "one of", both consistent with the text, and
the module's choice (the first value in the order of the graph's triples) depends on the
serialisation order: two graphs with the same triples select different validators. -/
theorem nsh_8_validator_choice :
    (vGraph1.all (fun t => decide (t ∈ vGraph2)) = true ∧ vGraph2.all (fun t => decide (t ∈ vGraph1)) = true) ∧
    selectValidator vGraph1 (ex "C") false = some (ex "v1", true) ∧
    selectValidator vGraph2 (ex "C") false = some (ex "v2", true) ∧
    selectValidator vGraph1 (ex "C") false ≠ selectValidator vGraph2 (ex "C") false := by
  decide +kernel

/-- A triple with `sh:shapesGraph` and a literal value. -/
def sgTriple : Graph := [tr (ex "d") (sh "shapesGraph") (strLit "g")]

/-- NSH-15, SHACL 3.3 and Appendix B ("shapesGraph-nodeKind: Every value of sh:shapesGraph is
an IRI"): 3.3 puts the sh:shapesGraph triples in the data graph, but the rule is checked on
the shapes graph. A literal value in the data graph is not an error (validation gives a
report), while the same triple in the shapes graph makes the shapes graph ill-formed (failure). -/
theorem nsh_15_shapes_graph_rule_scope :
    isFailure (validate P0 sgTriple []) = false ∧
    isFailure (validate P0 [] sgTriple) = true ∧
    decide (("shapesGraph-nodeKind", strLit "g") ∈ syntaxViolations P0 sgTriple) = true := by
  decide +kernel

/-- HELPER: `validateSparqlComponent` with the `?failure` rule of 5.3 switched on (`fr = true`)
or off. -/
def validateSparqlComponentV (fr : Bool) (P : Params) (DG SG : Graph) (ctx : Ctx) (vn : List Term)
    (c : Constraint) : Outcome (List ValidationResult) :=
  let comp := c.component.iri
  match selectValidator SG comp ctx.propertyShape with
  | none => pure []
  | some (val, isSelect) =>
    let paramBs : Solution := c.params.filterMap (fun pv => (paramVarName pv.1).map (fun n => (n, pv.2)))
    let names := paramBs.map (·.1)
    let base := standardBindings P ctx.focus ctx.shape ++ paramBs
    let msgs := let m := values SG val (sh "message"); if m.isEmpty then values SG comp (sh "message") else m
    let finish (qsols : List Solution) (vnode : Option Term) : Outcome (List ValidationResult) :=
      if fr && failureSolution qsols then .error "failure: a solution binds ?failure to true"
      else pure (qsols.map (solutionToResult ctx comp none msgs vnode paramBs))
    if isSelect then
      match singleString SG val "select" with
      | none => .error "ill-formed shapes graph: SELECT-based validators have exactly one sh:select"
      | some qs => do
        let q ← prepareQuery P SG val qs (["this", "shapesGraph", "currentShape"] ++ names)
        let q ← substituteShapePath SG ctx q
        finish (evalSelectPrebound P.engine (datasetOf P DG SG) q base)
          (if ctx.propertyShape then none else some ctx.focus)
    else
      match singleString SG val "ask" with
      | none => .error "ill-formed shapes graph: ASK-based validators have exactly one sh:ask"
      | some qs => do
        let q ← prepareQuery P SG val qs (["this", "shapesGraph", "currentShape", "value"] ++ names)
        let qsols := (vn.filter (fun v =>
            !evalAskPrebound P.engine (datasetOf P DG SG) q (base ++ [("value", v)]))).map
          (fun v => [("this", ctx.focus), ("value", v)])
        finish qsols none

/-- The module's `validateSparqlComponent` is the reading with the `?failure` rule. -/
theorem validateSparqlComponent_is_reading_true :
    validateSparqlComponent = validateSparqlComponentV true := by
  rfl

/-- A SELECT-based validator whose query binds `?failure` to true for every value. -/
def qFailText : String :=
  "SELECT $this ?value ?failure WHERE { $this $PATH ?value . BIND(true AS ?failure) }"
def qFail : Query :=
  { form := .select false ["this", "value", "failure"],
    pattern := .extend (.bgp [⟨.var "this", .var "PATH", .var "value"⟩]) "failure" (.const trueT) }
def parseFail (s : String) : Option Query := if s = qFailText then some qFail else none
def PF : Params := { P0 with sparqlOn := true, engine := toyEngine parseFail }

/-- The component, its validator, and the data of NSH-17. -/
def sgFail : Graph :=
  [ a (ex "C") (sh "ConstraintComponent"), tr (ex "C") (sh "parameter") (b "p") ] ++
  [ tr (b "p") (sh "path") (ex "lang") ] ++
  [ tr (ex "C") (sh "propertyValidator") (b "v"), a (b "v") (sh "SPARQLSelectValidator"),
    tr (b "v") (sh "select") (strLit qFailText) ]
def dataFail : Graph := [tr (ex "x") (ex "germanLabel") (langLit "Spain" "en")]
def ctxFail : Ctx :=
  { focus := ex "x", shape := ex "S", path := some (ex "germanLabel"), propertyShape := true,
    severity := sh "Violation", messages := [] }
def cFail : Constraint := { component := { iri := ex "C", mandatory := [ex "lang"] }, params := [(ex "lang", strLit "de")] }

/-- NSH-17, SHACL 6.3 ("The production rules for the validation results are identical to those
for SPARQL-based constraints"): whether the `?failure` rule of 5.3 applies to components. For a
SELECT-based validator that binds `?failure` to true, the reading with the rule (the module's)
gives a failure, the reading without it gives one validation result. (HELPER
`validateSparqlComponentV`.) -/
theorem nsh_17_failure_rule_for_components :
    (match validateSparqlComponentV true PF dataFail sgFail ctxFail [langLit "Spain" "en"] cFail with
     | .error _ => true | .ok _ => false) = true ∧
    (match validateSparqlComponentV false PF dataFail sgFail ctxFail [langLit "Spain" "en"] cFail with
     | .error _ => false | .ok rs => rs.length == 1) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.ShaclFull.DefectProofs2
