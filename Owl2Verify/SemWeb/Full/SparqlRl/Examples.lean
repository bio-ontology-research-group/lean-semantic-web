import Owl2Verify.SemWeb.Full.SparqlRl.TestEnv
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Examples

  The examples of SPARQL 1.2 RL, Sections 3 and 4.3 (Examples 1-13), as checks. The rule sets
  are hand translations of the example text into the abstract syntax (the document does not
  define the mapping from the grammar to the abstract syntax, Observation 1). Expected
  inference graphs are the "inferred data" boxes of the document.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.Examples
open Owl2Verify.SemWeb.Full.SparqlRl Owl2Verify.SemWeb.Full.SparqlRl.TestEnv

/-! ## 3.1 Examples 1 and 2 -/

def g1 : Graph :=
  [tr ":frontend" ":callsService" ":app", tr ":app" ":queriesDatabase" ":db",
   tr ":db" ":hasVulnerability" ":vuln1"]

def rCalls : Rule := rule [tp (V "x") (P ":dependsOn") (V "y")] [T (V "x") (P ":callsService") (V "y")]
def rQueries : Rule :=
  rule [tp (V "x") (P ":dependsOn") (V "y")] [T (V "x") (P ":queriesDatabase") (V "y")]

/-- Example 1: Basic Example. -/
theorem example1 :
    inferIs g1 ⟨[rCalls, rQueries], [], []⟩
      [tr ":frontend" ":dependsOn" ":app", tr ":app" ":dependsOn" ":db"] = true := by
  decide +kernel

def rExposedDirect : Rule :=
  rule [tp (V "x") (P ":exposedTo") (V "v")]
    [T (V "x") (P ":dependsOn") (V "y"), T (V "y") (P ":hasVulnerability") (V "v")]

/-- Example 2: Depending on inferred triples. -/
theorem example2 :
    inferIs g1 ⟨[rCalls, rQueries, rExposedDirect], [], []⟩
      [tr ":app" ":exposedTo" ":vuln1", tr ":frontend" ":dependsOn" ":app",
       tr ":app" ":dependsOn" ":db"] = true := by
  decide +kernel

/-! ## 3.2 Example 3: recursion -/

def rExposedOwn : Rule :=
  rule [tp (V "x") (P ":exposedTo") (V "v")] [T (V "x") (P ":hasVulnerability") (V "v")]
def rExposedRec : Rule :=
  rule [tp (V "x") (P ":exposedTo") (V "v")]
    [T (V "x") (P ":dependsOn") (V "y"), T (V "y") (P ":exposedTo") (V "v")]

/-- Example 3: Rule Recursion. -/
theorem example3 :
    inferIs g1 ⟨[rCalls, rQueries, rExposedOwn, rExposedRec], [], []⟩
      [tr ":db" ":exposedTo" ":vuln1", tr ":app" ":exposedTo" ":vuln1",
       tr ":frontend" ":exposedTo" ":vuln1", tr ":frontend" ":dependsOn" ":app",
       tr ":app" ":dependsOn" ":db"] = true := by
  decide +kernel

/-- 3.2 "This last rule is a recursive rule": the dependency graph has the self-edge. -/
theorem example3_recursive :
    (buildDependencyGraph ⟨[rCalls, rQueries, rExposedOwn, rExposedRec], [], []⟩).contains
      ⟨3, 3, .openDep⟩ = true := by
  decide +kernel

/-! ## 3.3 Example 4: filtering -/

def g4 : Graph :=
  [tr ":app1" ":exposedTo" ":vuln1", tr ":app2" ":exposedTo" ":vuln2",
   trL ":vuln1" ":severity" (dec "9.1"), trL ":vuln2" ":severity" (dec "4.3")]

def rCritical : Rule :=
  rule [tp (V "x") (P ":status") (P ":criticallyExposed")]
    [T (V "x") (P ":exposedTo") (V "v"), T (V "v") (P ":severity") (V "s"),
     .filter (bin .ge (EV "s") (EL (dec "9.0")))]

/-- Example 4: Filtering. -/
theorem example4 :
    inferIs g4 ⟨[rCritical], [], []⟩ [tr ":app1" ":status" ":criticallyExposed"] = true := by
  decide +kernel

/-! ## 3.4 Example 5: negation as failure -/

def g5 : Graph :=
  [tr ":app" "rdf:type" ":Component", tr ":app" ":status" ":criticallyExposed",
   tr ":logger" "rdf:type" ":Component"]

def rSafe : Rule :=
  rule [tp (V "x") (P ":status") (P ":safeToDeploy")]
    [T (V "x") (P "rdf:type") (P ":Component"),
     .neg false [.tp (tp (V "x") (P ":status") (P ":criticallyExposed"))]]

/-- Example 5: Negation as failure. -/
theorem example5 :
    inferIs g5 ⟨[rSafe], [], []⟩ [tr ":logger" ":status" ":safeToDeploy"] = true := by
  decide +kernel

/-! ## 3.5 Examples 6 and 7: assignment, blank nodes in the head -/

def rRisk : Rule :=
  rule [tp (V "v") (P ":riskScore") (V "r")]
    [T (V "v") (P ":severity") (V "s"), T (V "v") (P ":exploitLikelihood") (V "p"),
     .assign "r" (bin .mul (EV "s") (EV "p"))]

def rNotify : Rule :=
  rule [tp (B "n") (P "rdf:type") (P ":Notification"), tp (B "n") (P ":concerns") (V "x")]
    [T (V "x") (P ":status") (P ":criticallyExposed")]

/-- Examples 6 and 7 are well-formed and are run-once rules (3.5 "Rules involving
    assignments, rules that create blank nodes from evaluation of the rule head ... are
    run-once rules"). -/
theorem example6_7 :
    rRisk.wellFormedB = true ∧ rRisk.runOnce = true ∧
    rNotify.wellFormedB = true ∧ rNotify.runOnce = true := by
  decide +kernel

/-- 3.5 Note: "A constant RDF term in a rule head does not make a rule a run-once rule". -/
theorem constant_head_general : rCritical.runOnce = false := by decide +kernel

/-- 3.5 "If evaluating the expression in an assignment causes an error, then the current
    solution mapping is rejected": the product of a decimal and an IRI is an error here. -/
theorem assignment_error_rejects :
    inferIs [trL ":v" ":severity" (dec "2.0"), tr ":v" ":exploitLikelihood" ":high"]
      ⟨[rRisk], [], []⟩ [] = true := by
  decide +kernel

/-! ## 3.6 Example 8: grouping and aggregation -/

def g8 : Graph :=
  [tr ":frontend" "rdf:type" ":Component", tr ":frontend" ":exposedTo" ":vuln1",
   tr ":frontend" ":exposedTo" ":vuln2", tr ":db" "rdf:type" ":Component",
   tr ":db" ":exposedTo" ":vuln1", tr ":logger" "rdf:type" ":Component"]

def rCount : Rule :=
  rule [tp (V "x") (P ":vulnerabilityCount") (V "n")]
    [T (V "x") (P "rdf:type") (P ":Component"),
     .group ["x"] [.tp (tp (V "x") (P ":exposedTo") (V "v"))] [count "n"]]

/-- Example 8: Grouping and Aggregation (no triple for `:logger`). -/
theorem example8 :
    inferIs g8 ⟨[rCount], [], []⟩
      [trL ":frontend" ":vulnerabilityCount" (int 2), trL ":db" ":vulnerabilityCount" (int 1)]
      = true := by
  decide +kernel

/-- 3.6 "?v ... cannot be used in a later rule element or in the rule head". -/
theorem example8_scope :
    (rule [tp (V "x") (P ":v") (V "v")] rCount.body).wellFormedB = false := by
  decide +kernel

/-! ## 3.8 Example 9: data blocks -/

def d9 : Graph :=
  [tr ":appV2" "rdf:type" ":Component",
   trL ":appV2" ":version" (.lit { lex := "2.0.0", dt := xsd "string" }),
   tr ":appV2" ":status" ":criticallyExposed"]

/-- Example 9 with an empty base graph: the data block triples are in the inference graph
    (3.8 "Triples in data blocks are added to the inference graph"). -/
theorem example9 : inferIs [] ⟨[], [d9], []⟩ d9 = true := by decide +kernel

/-! ## 3.9 Examples 10 and 11: matching base data -/

def g10 : Graph :=
  [trL ":A" ":distanceMiles" (int 5), trL ":A" ":distanceKilometers" (int 8),
   trL ":B" ":distanceMiles" (int 10)]

def kmExpr : Expr :=
  .app (.func (xsd "integer")) (.cons (bin .mul (EV "miles") (EL (dec "1.60934"))) .nil)

def rKm : Rule :=
  rule [tp (V "x") (P ":distanceKilometers") (V "kilometers")]
    [T (V "x") (P ":distanceMiles") (V "miles"),
     .neg true [.tp (tp (V "x") (P ":distanceKilometers") (V "km"))],
     .assign "kilometers" kmExpr]

/-- Example 10: Base Data with NOT. -/
theorem example10 :
    inferIs g10 ⟨[rKm], [], []⟩ [trL ":B" ":distanceKilometers" (int 16)] = true := by
  decide +kernel

def rKmGround : Rule :=
  ruleG [tp (V "x") (P ":distanceKilometers") (V "kilometers")]
    [T (V "x") (P ":distanceMiles") (V "miles"),
     .neg false [.tp (tp (V "x") (P ":distanceKilometers") (V "km"))],
     .assign "kilometers" kmExpr]

/-- Example 11: Base Data with WHERE; such rules "only rely on matching from the base graph"
    and have no dependencies (4.3), even on themselves. The document gives no output for
    Example 11. -/
theorem example11 :
    rKmGround.wellFormedB = true ∧ buildDependencyGraph ⟨[rKmGround], [], []⟩ = [] := by
  decide +kernel

/-- Without GROUND the rule of Example 10 depends on itself through its negation element and
    has no stratification (test `stratification-bad-05`). -/
theorem example10_without_ground :
    stratificationAlg ⟨[rule rKm.head [T (V "x") (P ":distanceMiles") (V "miles"),
      .neg false [.tp (tp (V "x") (P ":distanceKilometers") (V "km"))],
      .assign "kilometers" kmExpr]], [], []⟩ = none := by
  decide +kernel

/-! ## 4.3 Examples 12 and 13 -/

/-- Example 12: Open Dependency. -/
theorem example12 :
    buildDependencyGraph ⟨[rExposedDirect, rCalls], [], []⟩ = [⟨0, 1, .openDep⟩] := by
  decide +kernel

/-- Example 13: Closed Dependency. -/
theorem example13 :
    buildDependencyGraph ⟨[rSafe, rule [tp (V "x") (P ":status") (P ":criticallyExposed")]
      [T (V "x") (P ":exposedTo") (V "v")]], [], []⟩ = [⟨0, 1, .closedDep⟩] := by
  decide +kernel

/-- Example 12 at the level of the definitions of 4.3: the pattern `?x :dependsOn ?y` of the
    first rule matches the head template of the second rule. -/
theorem example12_prop :
    DependsOn rExposedDirect rCalls ∧ ¬ ClosedDep rExposedDirect rCalls := by
  refine ⟨⟨rfl, tp (V "x") (P ":dependsOn") (V "y"), by decide,
    tp (V "x") (P ":dependsOn") (V "y"), by decide, ?_⟩, ?_⟩
  · refine ⟨tr ":a" ":dependsOn" ":b", ⟨fun v => if v = "x" then I ":a" else I ":b",
      fun b => b, by decide, rfl⟩, fun v => if v = "x" then I ":a" else I ":b", fun _ => I ":z",
      by decide⟩
  · intro ⟨_, h⟩
    rcases h with ⟨tp', htp, _⟩ | h
    · simp [negPatterns, rExposedDirect, rule, T] at htp
    · exact absurd h (by decide)

end Owl2Verify.SemWeb.Full.SparqlRl.Examples
