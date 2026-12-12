import Owl2Verify.SemWeb.Full.SparqlRl.TestEnv
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Worked

  SPARQL 1.2 RL, Section 6.7 "Worked Example" (Example 14): the dependency graph (6.7.1), the
  stratification (6.7.2) and the inference graph (6.7.3), each checked against the text.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.Worked
open Owl2Verify.SemWeb.Full.SparqlRl Owl2Verify.SemWeb.Full.SparqlRl.TestEnv

/-- Example 14, data. -/
def g14 : Graph :=
  [tr ":frontend" "rdf:type" ":Component", tr ":frontend" ":dependsOn" ":app",
   tr ":app" "rdf:type" ":Component", tr ":app" ":dependsOn" ":db",
   tr ":app" ":dependsOn" ":logger",
   tr ":db" "rdf:type" ":Component", tr ":db" ":hasVulnerability" ":vuln1",
   tr ":logger" "rdf:type" ":Component", trL ":vuln1" ":severity" (dec "9.1")]

def R1 : Rule := rule [tp (V "x") (P ":exposedTo") (V "v")] [T (V "x") (P ":hasVulnerability") (V "v")]
def R2 : Rule := rule [tp (V "x") (P ":exposedTo") (V "v")]
  [T (V "x") (P ":dependsOn") (V "y"), T (V "y") (P ":exposedTo") (V "v")]
def R3 : Rule := rule [tp (V "x") (P ":status") (P ":criticallyExposed")]
  [T (V "x") (P ":exposedTo") (V "v"), T (V "v") (P ":severity") (V "s"),
   .filter (bin .ge (EV "s") (EL (dec "9.0")))]
def R4 : Rule := rule [tp (V "x") (P ":status") (P ":safeToDeploy")]
  [T (V "x") (P "rdf:type") (P ":Component"),
   .neg false [.tp (tp (V "x") (P ":status") (P ":criticallyExposed"))]]
def R5 : Rule := rule [tp (B "n") (P "rdf:type") (P ":Notification"), tp (B "n") (P ":concerns") (V "x")]
  [T (V "x") (P ":status") (P ":criticallyExposed")]

/-- Example 14, rules R1 to R5 (indices 0 to 4). -/
def rs14 : RuleSet := ⟨[R1, R2, R3, R4, R5], [], []⟩

/-- The rule set is well-formed. -/
theorem worked_wf : rs14.wellFormedB = true := by decide +kernel

/-- 6.7.1 "The dependency graph therefore has five vertices and six edges: R2 → R1 (open),
    R2 → R2 (open), R3 → R1 (open), R3 → R2 (open), R4 → R3 (closed), R5 → R3 (closed)". -/
theorem worked_dependency_graph :
    buildDependencyGraph rs14 =
      [⟨1, 0, .openDep⟩, ⟨1, 1, .openDep⟩, ⟨2, 0, .openDep⟩, ⟨2, 1, .openDep⟩,
       ⟨3, 2, .closedDep⟩, ⟨4, 2, .closedDep⟩] := by
  decide +kernel

/-- 6.7.1 "the only head template with predicate rdf:type is in R5, and its object :Notification
    is a different RDF term from :Component, so no generated triple can match", at the level
    of the definition of 4.3. -/
theorem worked_R4_type_not_R5 :
    ¬ TPMatchesTT (tp (V "x") (P "rdf:type") (P ":Component"))
      (tp (B "n") (P "rdf:type") (P ":Notification")) := by
  intro ⟨t1, ⟨σ, β, hg, _⟩, ⟨σ', β', hm⟩⟩
  rw [← hg] at hm
  simp only [TriplePattern.inst, tp, P, B, PTerm.inst, Triple.mk.injEq, Term.iri.injEq] at hm
  exact absurd hm.2.2 (by decide)

/-- 6.7.1 "?y :exposedTo ?v matches the head template ?x :exposedTo ?v of R1". -/
theorem worked_R2_matches_R1 :
    TPMatchesTT (tp (V "y") (P ":exposedTo") (V "v")) (tp (V "x") (P ":exposedTo") (V "v")) :=
  ⟨tr ":a" ":exposedTo" ":b", ⟨fun v => if v = "x" then I ":a" else I ":b", fun b => b,
    by decide, rfl⟩, fun v => if v = "y" then I ":a" else I ":b", fun _ => I ":z", by decide⟩

/-- 6.7.1 R5 is the only run-once rule; R4's dependency comes from its negation element. -/
theorem worked_run_once :
    rs14.rules.map Rule.runOnce = [false, false, false, false, true] := by decide +kernel

/-- 6.7.2 "Stratum 0: general R1, R2, R3; no run-once rules. Stratum 1: run-once R5; general
    R4". -/
theorem worked_stratification :
    stratificationAlg rs14 = some [⟨[], [0, 1, 2]⟩, ⟨[4], [3]⟩] := by decide +kernel

/-- The computed layers meet the conditions of a stratification (Boolean check). -/
theorem worked_stratification_ok :
    isStratificationB rs14 (buildDependencyGraph rs14) [⟨[], [0, 1, 2]⟩, ⟨[4], [3]⟩] = true := by
  decide +kernel

def n (k : Nat) : Term := .bnode (.fresh k)

/-- 6.7.3 "GI after stratum 1", with the blank nodes `_:n1, _:n2, _:n3` as the fresh blank
    nodes 0, 1, 2 (the inference graph is defined up to blank node renaming; this numbering is
    the one the evaluation produces). -/
def gi14 : Graph :=
  [tr ":db" ":exposedTo" ":vuln1", tr ":app" ":exposedTo" ":vuln1",
   tr ":frontend" ":exposedTo" ":vuln1", tr ":db" ":status" ":criticallyExposed",
   tr ":app" ":status" ":criticallyExposed", tr ":frontend" ":status" ":criticallyExposed",
   ⟨n 0, I "rdf:type", I ":Notification"⟩, ⟨n 0, I ":concerns", I ":db"⟩,
   ⟨n 1, I "rdf:type", I ":Notification"⟩, ⟨n 1, I ":concerns", I ":app"⟩,
   ⟨n 2, I "rdf:type", I ":Notification"⟩, ⟨n 2, I ":concerns", I ":frontend"⟩,
   tr ":logger" ":status" ":safeToDeploy"]

/-- 6.7.3: the inference graph of the worked example. -/
theorem worked_inference : inferIs g14 rs14 gi14 = true := by decide +kernel

/-- 6.7.3 "Evaluated during the first pass of stratum 0 ... R4 would have incorrectly concluded
    :frontend :status :safeToDeploy": evaluating all five rules as one layer of general rules
    (ignoring the stratification) gives that triple. -/
theorem worked_without_stratification :
    (match evalRuleSet tEnv g14 rs14 [⟨[], [3, 0, 1, 2]⟩] 40 with
     | some GI => GI.contains (tr ":frontend" ":status" ":safeToDeploy")
     | none => false) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.Worked
