import Owl2Verify.SemWeb.Full.Shacl12.Sparql

/-!
  Owl2Verify.SemWeb.Full.Shacl12.Rules

  SHACL 1.2 Inference Rules (W3C Working Draft 9 December 2026,
  https://www.w3.org/TR/shacl12-inference-rules/).  (The address
  https://www.w3.org/TR/shacl12-rules/ named in the task now redirects to "SPARQL 1.2 RL", a
  separate Datalog-style rule language; see the coverage file.)

  Covered: rules and rule types (3, 3.1), shape rules and global rules (3.2), conditions (3.3),
  deactivation (3.4), layers (3.5), order (3.6), run-once rules (3.7), expected derived triples
  (3.8), rule sets (4), rule entailment regimes (6), temporary triples (7), the general
  execution algorithm (8), custom rule processors (10, as failure on unknown processors),
  SPARQL rules (11.1, CONSTRUCT evaluation is a parameter), triple rules (11.2), SPARQL rule
  templates (12).  Iteration to a fixpoint uses a configured maximum (8 "Rule engines MAY also
  report a failure after a pre-configured maximum iteration count has been exceeded").
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-- Parameters of a rules engine.
    * `construct q evalG baseG μ`: SPARQL 1.2 CONSTRUCT evaluation of query text `q` on the
      evaluation graph, with the base graph as the named graph urn:graph:base (11.1) and
      pre-bound variables μ; `none` = invalid query (failure).
    * `supportedTypes`: rule types the engine implements (8 "If a rules engine is not able to
      execute a given rule because it does not support any of the rule types of the rule, then
      it reports a failure.").
    * `supportedProcessors`: values of sh:ruleProcessor the engine can handle (10).
    * `maxIterations`: 8, pre-configured maximum iteration count. -/
structure RuleParams where
  construct : String → Graph → Graph → Solution → Option Graph := fun _ _ _ _ => none
  supportedTypes : List Term := [sh "SPARQLRule", sh "TripleRule", sh "SPARQLRuleTemplate"]
  supportedProcessors : List Term := []
  maxIterations : Nat := 20
  supportedEntailments : List Term := []

/-- 3 "The SHACL instances of sh:Rule, including its subclasses sh:SPARQLRule and sh:TripleRule,
    are called SHACL rules." -/
def rulesOf (SG : Graph) : List Term := (nodes SG).filter (fun r => isShaclInstance SG r (sh "Rule"))

/-- 3.2 "A shape rule is a rule that is the object of a sh:rule triple." -/
def isShapeRule (SG : Graph) (r : Term) : Bool := !(subjectsOf SG (sh "rule") r).isEmpty

/-- 3.4 "Rules may be deactivated by setting sh:deactivated to true." -/
def ruleDeactivated (SG : Graph) (r : Term) : Bool := decide (trueT ∈ values SG r (sh "deactivated"))

/-- 3.5 "If unspecified ... the default layer of a rule is 0." -/
def ruleLayer (SG : Graph) (r : Term) : Int × Nat :=
  ((values SG r (sh "layer")).head?.bind numVal).getD (0, 0)

/-- 3.6 "If unspecified ... the default execution order is 0." -/
def ruleOrder (SG : Graph) (r : Term) : Int × Nat :=
  ((values SG r (sh "order")).head?.bind numVal).getD (0, 0)

/-- 3.7 "A rule that has true as its value for sh:runOnce is a run-once rule." -/
def isRunOnce (SG : Graph) (r : Term) : Bool := decide (trueT ∈ values SG r (sh "runOnce"))

/-- Distinct numbers, ascending ("compared as numbers, so that for example 1 and 1.0 are the
    same"). -/
def insertNum (x : Int × Nat) : List (Int × Nat) → List (Int × Nat)
  | [] => [x]
  | y :: ys => if decEq x y then y :: ys else if decLe x y then x :: y :: ys else y :: insertNum x ys

def sortedNums (xs : List (Int × Nat)) : List (Int × Nat) := xs.foldl (fun acc x => insertNum x acc) []

/-- 4 rule sets: "The default rule set of a graph is the set of all rules in the graph";
    "Rule sets can use the property sh:includesRuleSet to (transitively) include other rule
    sets." -/
def ruleSetRules (SG : Graph) (rs : Term) : List Term :=
  let sets := reachRounds (fun x => values SG x (sh "includesRuleSet")) (SG.length + 1) [rs]
  dedup (sets.flatMap (fun x => values SG x (sh "hasRule")))

/-- 10 "When used in a rule set, the values of sh:ruleProcessor from an included rule set also
    apply to the including rule set." -/
def ruleSetProcessors (SG : Graph) (rs : Term) : List Term :=
  let sets := reachRounds (fun x => values SG x (sh "includesRuleSet")) (SG.length + 1) [rs]
  dedup (sets.flatMap (fun x => values SG x (sh "ruleProcessor")))

/-- 3.1 the rule types of a rule that the engine supports; templates (12) count as the type
    sh:SPARQLRuleTemplate. -/
def ruleTemplateOf (SG : Graph) (r : Term) : Option Term :=
  (values SG r (rdf "type")).find? (fun T => isShaclInstance SG T (sh "SPARQLRuleTemplate"))

/-- Delete triples together with their triple annotations (the triples of their reifiers). -/
def deleteWithAnnotations (G : Graph) (ts : Graph) : Graph :=
  let rs := dedup (ts.flatMap (fun t => subjectsOf G (rdf "reifies") (.triple t.s t.p t.o)))
  G.filter (fun t => !decide (t ∈ ts) && !decide (t.s ∈ rs))

/-- 7 "A temporary triple is an inferred triple s p o for which the inference graph contains a
    reifier with the value sh:tempTriple true". -/
def temporaryTriples (inf : Graph) : Graph :=
  inf.filter (fun t => (subjectsOf inf (rdf "reifies") (.triple t.s t.p t.o)).any (fun r =>
    decide (⟨r, sh "tempTriple", trueT⟩ ∈ inf)))

/-- RDF 1.2 well-formed triple (11.2 "Skip ill-formed triples, for example when a blank node is
    used as predicate"): subject IRI or blank node, predicate IRI. -/
def wellFormedTriple (t : Triple) : Bool := t.s.isResource && t.p.isIRI

section Exec
variable (P : Params) (RP : RuleParams) (SG : Graph) (base : Graph)

/-- 8 focus nodes of a shape rule: "the set of all target nodes of the linked and
    non-deactivated shapes that conform to all non-deactivated conditions of the rule".
    Shape deactivation is evaluated without focus node (Observation 12). -/
def ruleFocusNodes (o : Ops) (evalG : Graph) (r : Term) : Outcome (List Term) := do
  let env := mkEnv P SG o
  let shapes ← filterM' (fun s => do
      let ds ← mapM' (fun e => isTrueOut (evalExprD env evalG none [] e)) (values SG s (sh "deactivated"))
      pure (!ds.any id)) (subjectsOf SG (sh "rule") r)
  let ts ← mapM' (fun s => o.targets evalG s) shapes
  let conds := (conditionsOf SG r)
  filterM' (fun n => do let bs ← mapM' (fun c => o.conforms evalG n c) conds; pure (bs.all id)) (dedup ts.flatten)

/-- 3.1 `execute(rule, focusNodes) -> inferredTriples`, for the built-in rule types: SPARQL
    rules (11.1), triple rules (11.2) and SPARQL rule templates (12).  Returns all produced
    triples (the caller removes those in the base graph). -/
def executeRule (o : Ops) (evalG : Graph) (r : Term) (focus : List Term) (global : Bool) : Outcome Graph := do
  let env := mkEnv P SG o
  let types := values SG r (rdf "type")
  let tmpl := ruleTemplateOf SG r
  let isSparql := decide (sh "SPARQLRule" ∈ types) || isShaclInstance SG r (sh "SPARQLRule")
  let isTriple := decide (sh "TripleRule" ∈ types) || isShaclInstance SG r (sh "TripleRule")
  let runQ := fun (q : String) (μ : Solution) =>
    match RP.construct q evalG base μ with
    | some g => (Except.ok g : Outcome Graph)
    | none => (Except.error "SPARQL rule: invalid CONSTRUCT query" : Outcome Graph)
  if isSparql && decide (sh "SPARQLRule" ∈ RP.supportedTypes) then
    match (oneVal SG r (sh "construct")).bind lexOf with
    | none => .error "SPARQL rule without single sh:construct"
    | some txt =>
      let q := prefixedQuery SG r txt
      if global then runQ q [] else do
        let gs ← mapM' (fun f => runQ q [("this", f)]) focus
        pure gs.flatten
  else if isTriple && decide (sh "TripleRule" ∈ RP.supportedTypes) then do
    let foci : List (Option Term) := if global then [none] else focus.map some
    let gs ← mapM' (fun (fo : Option Term) => do
        let get := fun (p : Term) => match oneVal SG r p with
          | some e => evalExprD env evalG fo [] e
          | none => pure (match fo with | some f => [f] | none => [])
        let S ← get (sh "subject")
        let Pp ← get (sh "predicate")
        let O ← get (sh "object")
        pure ((S.flatMap (fun s => Pp.flatMap (fun p => O.map (fun ob => (⟨s, p, ob⟩ : Triple))))).filter wellFormedTriple))
      foci
    pure (dedup gs.flatten)
  else match tmpl with
    | some T =>
      if !decide (sh "SPARQLRuleTemplate" ∈ RP.supportedTypes) then .error "unsupported rule type" else
      match (oneVal SG T (sh "construct")).bind lexOf with
      | none => .error "SPARQL rule template without single sh:construct"
      | some txt => do
        let q := prefixedQuery SG T txt
        let decls := values SG T (sh "parameter")
        -- 12 "Report a failure if any of the declared parameters that are not declared as
        -- sh:optional true have no value in R."
        let missing := decls.any (fun d => !decide (trueT ∈ values SG d (sh "optional")) &&
          (values SG d (sh "path")).all (fun p => (values SG r p).isEmpty))
        if missing then .error "SPARQL rule template: missing parameter value" else
        let pre := decls.filterMap (fun d => match values SG d (sh "path") with
          | [p] => match paramName SG d, (values SG r p).head? with
            | some n, some v => some (n, v)
            | _, _ => none
          | _ => none)
        if global then runQ q pre else do
          let gs ← mapM' (fun f => runQ q (("this", f) :: pre)) focus
          pure gs.flatten
    | none => .error "rule of unsupported rule type (8)"

/-- 8 "An execution of a rule": shape rules with their focus nodes, global rules with none. -/
def executeOne (o : Ops) (evalG : Graph) (r : Term) : Outcome Graph := do
  if isShapeRule SG r then do
    let fs ← ruleFocusNodes P SG o evalG r
    executeRule P RP SG base o evalG r fs false
  else executeRule P RP SG base o evalG r [] true

/-- 8 "an iteration over a set of rules": "The rules are divided into groups of rules that have
    the same execution order ... The groups are processed in ascending order. All rules of a
    group are executed using the same evaluation graph. After all rules of the group have been
    executed, the inferred triples from their execute functions are added to the inference
    graph".  State: (inference graph, triples inferred by rules).  The evaluation graph is
    base ∪ inference graph; operations are rebuilt for it. -/
def iterateOnce (rules : List Term) (st : Graph × Graph) : Outcome (Graph × Graph) :=
  let SGv := withVocab P.vocab SG
  let groups := (sortedNums (rules.map (ruleOrder SG))).map (fun o => rules.filter (fun r => decEq (ruleOrder SG r) o))
  groups.foldlM (fun (st : Graph × Graph) grp => do
      let evalG := base ++ st.1
      let o := opsD P SGv
      let outs ← mapM' (fun r => executeOne P RP SG base o evalG r) grp
      let new := (dedup outs.flatten).filter (fun t => !decide (t ∈ base))
      pure (dedup (st.1 ++ new), dedup (st.2 ++ new))) st

/-- Iterate until no new triples (bounded by `fuel`; exceeding it is a failure, 8). -/
def iterateFix (rules : List Term) : Nat → Graph × Graph → Outcome (Graph × Graph)
  | 0, _ => .error "maximum iteration count exceeded (8)"
  | k + 1, st => do
    let st' ← iterateOnce P RP SG base rules st
    if st'.1.length = st.1.length then pure st' else iterateFix rules k st'

/-- 3.8 expected derived triples of the rules of a layer: for each value p of
    sh:expectedPredicate and each non-deactivated property shape with sh:path p, "For each
    derived value node v of a focus node f, there is a derived triple with f as the subject, p
    as the predicate and v as the object."  Focus nodes of a property shape are read as its
    targets and the targets of the shapes that have it as a value of sh:property. -/
def derivedTriples (o : Ops) (evalG : Graph) (rules : List Term) : Outcome Graph := do
  let env := mkEnv P SG o
  let preds := dedup (rules.flatMap (fun r => values SG r (sh "expectedPredicate")))
  let gs ← mapM' (fun p => do
      let pss := (subjectsOf SG (sh "path") p).filter (fun ps => !decide (trueT ∈ values SG ps (sh "deactivated")))
      let per ← mapM' (fun ps => do
          let t1 ← o.targets evalG ps
          let t2 ← mapM' (fun s => o.targets evalG s) (subjectsOf SG (sh "property") ps)
          let foci := dedup (t1 ++ t2.flatten)
          let tr ← mapM' (fun f => do
              let vs ← mapM' (fun e => evalExprD env evalG (some f) [] e) (values SG ps (sh "values"))
              let asserted := match pathOf SG p with | some pa => pathValues evalG pa f | none => []
              let dvs ← if (asserted ++ vs.flatten).isEmpty then
                  mapM' (fun e => evalExprD env evalG (some f) [] e) (values SG ps (sh "defaultValue"))
                else pure []
              pure ((dedup (vs.flatten ++ dvs.flatten)).map (fun v => (⟨f, p, v⟩ : Triple))))
            foci
          pure tr.flatten) pss
      pure per.flatten) preds
  pure (dedup gs.flatten)

/-- 8 "The execution of a rule set":
    For all layers in the rule set (in ascending order): Compute the expected derived triples
    for all non-deactivated rules in the layer; Execute one iteration over all run-once rules in
    the layer; do Execute one iteration over all iterating rules in the layer while the
    iteration has produced newly inferred triples; Delete the derived triples (except those that
    were also inferred by rules) and their triple annotations.  Delete the temporary triples and
    their triple annotations.
    Returns the inference graph. -/
def executeRuleSet (rules : List Term) : Outcome Graph := do
  let SGv := withVocab P.vocab SG
  let procs := dedup (rules.flatMap (fun r => values SG r (sh "ruleProcessor")))
  if procs.any (fun x => !decide (x ∈ RP.supportedProcessors)) then .error "unsupported sh:ruleProcessor (10)" else
  let active := rules.filter (fun r => !ruleDeactivated SG r)
  let layers := sortedNums (active.map (ruleLayer SG))
  let st ← layers.foldlM (fun (st : Graph × Graph) lay => do
      let inLayer := active.filter (fun r => decEq (ruleLayer SG r) lay)
      let o := opsD P SGv
      let derived ← derivedTriples P SG o (base ++ st.1) inLayer
      let derived := derived.filter (fun t => !decide (t ∈ base) && !decide (t ∈ st.1))
      let st1 := (dedup (st.1 ++ derived), st.2)
      let st2 ← iterateOnce P RP SG base (inLayer.filter (isRunOnce SG)) st1
      let st3 ← iterateFix P RP SG base (inLayer.filter (fun r => !isRunOnce SG r)) RP.maxIterations st2
      let drop := derived.filter (fun t => !decide (t ∈ st3.2))
      pure (deleteWithAnnotations st3.1 drop, st3.2)) ([], [])
  pure (deleteWithAnnotations st.1 (temporaryTriples st.1))

end Exec

/-- 6 rule entailment: "the IRI sh:RulesEntailment, which executes all rules of the shapes
    graph, and rule sets, which execute only the rules of the given rule set"; "If the shapes
    graph has more than one such value for sh:entailment, or also has the value
    sh:RulesEntailment, then the rules of all of them are executed together as a single rule
    set".  Returns `none` if no rule entailment is requested. -/
def entailedRules (SG : Graph) : Option (List Term) :=
  let es := allValuesOf SG (sh "entailment")
  let sets := es.filter (fun e => isShaclInstance SG e (sh "RuleSet"))
  if decide (sh "RulesEntailment" ∈ es) then some (rulesOf SG)
  else if sets.isEmpty then none
  else some (dedup (sets.flatMap (ruleSetRules SG)))

/-- 6 "After these entailments have been executed, the data graph that gets validated by the
    SHACL validation engine is the evaluation graph, i.e. the union of the base graph and the
    inference graph." -/
def evaluationGraph (P : Params) (RP : RuleParams) (SG base : Graph) : Outcome Graph :=
  let SGv := withVocab P.vocab SG
  let es := allValuesOf SGv (sh "entailment")
  -- 6 "validation engines that do not support a given entailment regime MUST signal a failure
  -- if the shapes graph uses it as a value of sh:entailment."
  if es.any (fun e => !(e = sh "RulesEntailment" || isShaclInstance SGv e (sh "RuleSet") ||
      decide (e ∈ RP.supportedEntailments))) then .error "unsupported entailment regime (6)" else
  -- 10 "the values of sh:ruleProcessor from an included rule set also apply to the including
  -- rule set. A rules engine that encounters rules or rule sets with a value for
  -- sh:ruleProcessor that they are unable to handle MUST report a failure."
  let setProcs := (es.filter (fun e => isShaclInstance SGv e (sh "RuleSet"))).flatMap (ruleSetProcessors SGv)
  if setProcs.any (fun x => !decide (x ∈ RP.supportedProcessors)) then .error "unsupported sh:ruleProcessor (10)" else
  match entailedRules SGv with
  | none => .ok base
  | some rules => do
    let inf ← executeRuleSet P RP SGv base rules
    pure (base ++ inf)

end Owl2Verify.SemWeb.Full.Shacl12
