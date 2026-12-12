import Owl2Verify.SemWeb.Full.ShaclAf.Expressions

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Rules

  SHACL Advanced Features (W3C WG Note 08 June 2017), Sec. 8 SHACL rules:
  8.2 general syntax (sh:rule, rule types, 8.2.1 sh:condition, 8.2.2 sh:order,
  8.2.3 sh:deactivated), 8.3 the sh:Rules entailment regime, 8.4 the general execution
  procedure with its visibility policies, 8.5 triple rules, 8.6 SPARQL rules.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-! ## Except helpers -/

/-- All-or-failure map into `Except` (first failure wins). -/
def exMapAll {α β : Type} (f : α → Except String β) : List α → Except String (List β)
  | [] => .ok []
  | x :: xs => match f x with
    | .error e => .error e
    | .ok y => match exMapAll f xs with
      | .error e => .error e
      | .ok ys => .ok (y :: ys)

/-! ## 8.2 General syntax of SHACL rules -/

/-- 8.2 "The values of the property sh:rule at a shape are called SHACL rules." -/
def rulesOf (SG : Graph) (s : Term) : List Term := values SG s (sh "rule")

/-- 8.2 "Rule R has rule type T if R is a SHACL instance of T." -/
def hasRuleType (SG : Graph) (r ty : Term) : Bool := isShaclInstance SG r ty

/-- 8.2 rule-type: "Each SHACL rule has at least one rdf:type which is a IRI." -/
def ruleTypeOk (SG : Graph) (r : Term) : Bool := (values SG r (rdf "type")).any Term.isIRI

/-- 8.2.1 "A rule may have values for the property sh:condition to specify shapes that the
    focus nodes must conform to before the rule gets executed." -/
def conditionsOf (SG : Graph) (r : Term) : List Term := values SG r (sh "condition")

/-- 8.2.1 condition-node: "The values of sh:condition at a rule must be well-formed shapes." -/
def conditionNodeOk (C : ShaclCore) (SG : Graph) (r : Term) : Bool := (conditionsOf SG r).all (C.wfShape SG)

/-- Numeric datatypes for rule-order-datatype ("a numeric datatype such as xsd:decimal"):
    xsd:decimal, the XSD integer types, xsd:float, xsd:double (SPARQL 1.1 17.1 numeric
    types). -/
def isNumericDatatype (dt : String) : Bool :=
  dt = xsd "decimal" || dt = xsd "float" || dt = xsd "double" || isIntegerType dt

/-- 8.2.2 rule-order-maxCount "Each rule or shape may have at most one value for the property
    sh:order." and rule-order-datatype "The values of sh:order at rules and shapes are literals
    with a numeric datatype such as xsd:decimal." -/
def orderMaxCountOk (SG : Graph) (x : Term) : Bool := (values SG x (sh "order")).length ≤ 1
def orderDatatypeOk (SG : Graph) (x : Term) : Bool :=
  (values SG x (sh "order")).all (fun v => match v with | .lit l => isNumericDatatype l.dt | _ => false)

/-- 8.2.3 "Rules may be deactivated by setting sh:deactivated to true.  Deactivated rules are
    ignored by the rules engine." -/
def isDeactivated (SG : Graph) (r : Term) : Bool := decide (trueT ∈ values SG r (sh "deactivated"))

/-- 8.2.3 deactivated-maxCount "Each rule may have at most one value for the property
    sh:deactivated." and deactivated-in "The values of sh:deactivated are either of the
    xsd:boolean literals true or false." -/
def deactivatedMaxCountOk (SG : Graph) (r : Term) : Bool := (values SG r (sh "deactivated")).length ≤ 1
def deactivatedInOk (SG : Graph) (r : Term) : Bool := (values SG r (sh "deactivated")).all isBoolLit

/-! ## 8.3 The sh:Rules entailment regime -/

/-- 8.3 "SHACL defines the property sh:entailment to link a shapes graph with entailment
    regimes.  The IRI sh:Rules represents the SHACL rules entailment regime." -/
def requestsRules (SG : Graph) : Bool := SG.any (fun t => t.p = sh "entailment" && t.o = sh "Rules")

/-! ## 8.5 Triple rules -/

/-- 8.5 "a rule type called triple rules, identified by the IRI sh:TripleRule." -/
def tripleRuleType : Term := sh "TripleRule"

/-- 8.5 TripleRule-subject / -predicate / -object: "Each triple rule must have exactly one
    value of the property sh:subject (sh:predicate, sh:object) (which must be a well-formed
    node expression)." -/
def tripleRulePartOk (C : ShaclCore) (SG : Graph) (r : Term) (prop : String) : Bool :=
  match values SG r (sh prop) with
  | [e] => isNodeExpr C SG e
  | _ => false

/-- 8.5 the inferred triples for given node sets: "For each combination of members s of S, p
    of P and o of O, infer a triple with subject s, predicate p and object o."  No check that
    s is a resource or p an IRI is made (the text has none, Observation 12). -/
def tripleCombos (S Pr O : List Term) : Graph :=
  S.flatMap (fun s => Pr.flatMap (fun p => O.map (fun o => ⟨s, p, o⟩)))

/-- 8.5 EXECUTION OF TRIPLE RULES "Let S, P and O be the sets of nodes produced by evaluating
    the node expressions that are the values of sh:subject, sh:predicate and sh:object
    respectively at the triple rule." -/
def execTripleRule (P : Params) (SG DG : Graph) (r focus : Term) : Except String Graph :=
  match values SG r (sh "subject"), values SG r (sh "predicate"), values SG r (sh "object") with
  | [s], [p], [o] =>
    match nodeExprOf P.core SG s, nodeExprOf P.core SG p, nodeExprOf P.core SG o with
    | some es, some ep, some eo =>
      .ok (dedup (tripleCombos (eval P SG DG focus es) (eval P SG DG focus ep) (eval P SG DG focus eo)))
    | _, _, _ => .error "ill-formed triple rule: node expression"
  | _, _, _ => .error "ill-formed triple rule: sh:subject/sh:predicate/sh:object count"

/-! ## 8.6 SPARQL rules -/

/-- 8.6 "a rule type called SPARQL rules, identified by the IRI sh:SPARQLRule." -/
def sparqlRuleType : Term := sh "SPARQLRule"

/-- 8.6 construct-count "SPARQL rules must have exactly one value for the property
    sh:construct." and construct-datatype "The values of sh:construct are literals with
    datatype xsd:string." -/
def constructCountOk (SG : Graph) (r : Term) : Bool := (values SG r (sh "construct")).length = 1
def constructDatatypeOk (SG : Graph) : Bool := (allValuesOf SG (sh "construct")).all isXsdString

/-- 8.6 EXECUTION OF SPARQL RULES "Let Q be the SPARQL CONSTRUCT query derived from the values
    of the properties sh:construct and sh:prefixes of the SPARQL rule in the shapes graph.  For
    each focus node, execute the query Q pre-binding the variable this to the focus node, and
    infer the constructed triples." -/
def execSparqlRule (P : Params) (SG DG : Graph) (r focus : Term) : Except String Graph :=
  match values SG r (sh "construct") with
  | [c] =>
    match stringValue c with
    | some q =>
      match P.sparql.construct DG [("this", focus)] (withPrefixes SG r q) with
      | some g => .ok (dedup g)
      | none => .error "SPARQL rule: query could not be parsed"
    | none => .error "ill-formed SPARQL rule: sh:construct not a string"
  | _ => .error "ill-formed SPARQL rule: sh:construct count"

/-! ## 8.4 General execution instructions -/

/-- 8.4 "execute R using T as focus node following the execution instructions of its rule
    types"; "If a rules engine is not able to execute a given rule because it does not support
    any of the rule types of the rule, then it reports a failure."  For a rule with several
    supported types (8.2 "Rules can have multiple types ... The creator of such rules needs to
    make sure that such rules have consistent semantics") the first supported one is used, in
    the order sh:TripleRule, sh:SPARQLRule, then the extension types in the order of the
    rule's SHACL types. -/
def execRule (P : Params) (SG DG : Graph) (r focus : Term) : Except String Graph :=
  if hasRuleType SG r tripleRuleType then execTripleRule P SG DG r focus
  else if hasRuleType SG r sparqlRuleType then execSparqlRule P SG DG r focus
  else
    match (shaclTypes SG r).filterMap P.ext.ruleType with
    | ex :: _ => ex SG DG r focus
    | [] => .error "failure: unsupported rule type"

/-- 8.4 "for each target node T of S that conforms to all conditions of R".  Targets and
    conformance are computed in the current data graph. -/
def ruleFocusNodes (P : Params) (SG DG : Graph) (s r : Term) : List Term :=
  ((targetOf P SG DG s).1).filter (fun t => (conditionsOf SG r).all (fun c => P.core.conforms SG DG t c))

/-- One rule on all its focus nodes, all evaluated on the same graph DG: "If the same rule is
    executed on multiple target nodes then the newly inferred triples are not visible to the
    other target nodes." -/
def runRule (P : Params) (SG DG : Graph) (s r : Term) : Except String Graph :=
  (exMapAll (execRule P SG DG r) (ruleFocusNodes P SG DG s r)).map List.flatten

/-- A group of rules with the same execution order, all evaluated on the same graph DG: "If
    two rules have the same execution order then their newly inferred triples are not visible
    to each other." -/
def runRuleGroup (P : Params) (SG DG : Graph) (s : Term) (rs : List Term) : Except String Graph :=
  (exMapAll (runRule P SG DG s) rs).map List.flatten

/-- Add triples to a graph (set union). -/
def addTriples (G new : Graph) : Graph := G ++ dedup (new.filter (fun t => !(decide (t ∈ G))))

/-- 8.4 "for each non-deactivated rule R in the shape, ordered by execution order": rule
    groups of equal order in ascending order; the triples of a group become visible to later
    groups ("rules with larger values will be executed after those with smaller values").
    Returns the data graph after the shape's rules. -/
def runShapeGroups (P : Params) (SG : Graph) (s : Term) : List (List Term) → Graph → Except String Graph
  | [], G => .ok G
  | g :: gs, G =>
    match runRuleGroup P SG G s g with
    | .error e => .error e
    | .ok new => runShapeGroups P SG s gs (addTriples G new)

/-- The non-deactivated rules of shape s, grouped by equal sh:order, ascending (default 0). -/
def ruleGroups (C : ShaclCore) (SG : Graph) (s : Term) : List (List Term) :=
  let rs := (rulesOf SG s).filter (fun r => !isDeactivated SG r)
  groupByKey (orderOf C SG) (stableSort (fun a b => (orderOf C SG a).le (orderOf C SG b)) rs)

/-- The triples one shape infers when its rules run on DG. -/
def runShape (P : Params) (SG DG : Graph) (s : Term) : Except String Graph :=
  (runShapeGroups P SG s (ruleGroups P.core SG s) DG).map (fun G => G.drop DG.length)

/-- The shapes that carry rules, grouped by equal sh:order, ascending.  Only subjects of
    sh:rule triples are listed: a shape without rules infers nothing (modelling note). -/
def shapeGroups (C : ShaclCore) (SG : Graph) : List (List Term) :=
  let ss := allSubjectsOf SG (sh "rule")
  groupByKey (orderOf C SG) (stableSort (fun a b => (orderOf C SG a).le (orderOf C SG b)) ss)

/-- 8.4 "for each shape S in the shapes graph, ordered by execution order": "If two shapes
    have the same execution order then their newly inferred triples are not visible to each
    other."  Each shape of a group runs on the same graph; the union of their triples is added
    before the next group. -/
def runAllGroups (P : Params) (SG : Graph) : List (List Term) → Graph → Except String Graph
  | [], G => .ok G
  | g :: gs, G =>
    match exMapAll (runShape P SG G) g with
    | .error e => .error e
    | .ok news => runAllGroups P SG gs (addTriples G news.flatten)

/-- 8.4 "A SHACL rules engine is a computer procedure that takes as input a data graph and a
    shapes graph and is capable of adding triples to the data graph.  The new triples that are
    produced by a rules engine are called the inferred triples."  The procedure of 8.4 (one
    "iteration" over all rules: "this algorithm only covers a single 'iteration' over all
    rules"), returning the data graph with the inferred triples added.  "At no time are
    inferred triples visible to the shapes graph": SG is never changed. -/
def runRules (P : Params) (SG DG : Graph) : Except String Graph :=
  runAllGroups P SG (shapeGroups P.core SG) DG

/-- 8.4 the inferred triples (the triples of the result not in the input data graph). -/
def inferredTriples (P : Params) (SG DG : Graph) : Except String Graph :=
  (runRules P SG DG).map (fun G => G.drop DG.length)

/-- 8.3 "validation engines that do not support the SHACL rules entailment regime MUST signal
    a failure if this triple is present.  Validation engines that do support the SHACL rules
    entailment regime execute the rules following the rules execution instructions prior to
    performing the actual validation."  `validate` is SHACL validation (parameter). -/
def validateWithEntailment {α : Type} (P : Params) (supportsRules : Bool)
    (validate : Graph → Graph → α) (SG DG : Graph) : Except String α :=
  if requestsRules SG then
    if supportsRules then (runRules P SG DG).map (fun G => validate SG G)
    else .error "failure: sh:Rules entailment not supported"
  else .ok (validate SG DG)

/-! ## Structural facts -/

/-- 8.5: the triples of a triple rule are exactly the combinations of S, P and O. -/
theorem mem_tripleCombos (S Pr O : List Term) (t : Triple) :
    t ∈ tripleCombos S Pr O ↔ t.s ∈ S ∧ t.p ∈ Pr ∧ t.o ∈ O := by
  unfold tripleCombos
  cases t with
  | mk a b c =>
    simp only [List.mem_flatMap, List.mem_map, Triple.mk.injEq]
    constructor
    · rintro ⟨s, hs, p, hp, o, ho, rfl, rfl, rfl⟩; exact ⟨hs, hp, ho⟩
    · rintro ⟨hs, hp, ho⟩; exact ⟨a, hs, b, hp, c, ho, rfl, rfl, rfl⟩

/-- `addTriples` keeps every triple of the graph (rules only add triples). -/
theorem addTriples_superset (G new : Graph) (t : Triple) (h : t ∈ G) : t ∈ addTriples G new := by
  unfold addTriples; exact List.mem_append_left _ h

/-- The rules engine never removes a triple of the data graph (8.4 "capable of adding triples
    to the data graph"), for any grouping of shapes. -/
theorem runAllGroups_superset (P : Params) (SG : Graph) :
    ∀ (gs : List (List Term)) (G G' : Graph), runAllGroups P SG gs G = .ok G' → ∀ t ∈ G, t ∈ G'
  | [], G, G', h, t, ht => by
    simp only [runAllGroups, Except.ok.injEq] at h; subst h; exact ht
  | g :: gs, G, G', h, t, ht => by
    simp only [runAllGroups] at h
    split at h
    · cases h
    · exact runAllGroups_superset P SG gs _ G' h t (addTriples_superset _ _ t ht)

/-- 8.4 monotonicity: every triple of the input data graph is in the result of `runRules`. -/
theorem runRules_superset (P : Params) (SG DG G' : Graph) (h : runRules P SG DG = .ok G') :
    ∀ t ∈ DG, t ∈ G' := runAllGroups_superset P SG _ DG G' h

/-- 8.4 visibility: two rules of the same order are evaluated on the same graph, so swapping
    them does not change which triples the group infers. -/
theorem runRuleGroup_swap (P : Params) (SG DG : Graph) (s r₁ r₂ : Term) (a b : Graph)
    (h₁ : runRule P SG DG s r₁ = .ok a) (h₂ : runRule P SG DG s r₂ = .ok b) (t : Triple) :
    (∃ g, runRuleGroup P SG DG s [r₁, r₂] = .ok g ∧ t ∈ g) ↔
    (∃ g, runRuleGroup P SG DG s [r₂, r₁] = .ok g ∧ t ∈ g) := by
  simp [runRuleGroup, exMapAll, h₁, h₂, Except.map, or_comm]

end Owl2Verify.SemWeb.Full.ShaclAf
