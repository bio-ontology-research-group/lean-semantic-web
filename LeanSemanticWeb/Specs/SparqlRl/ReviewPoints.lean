import LeanSemanticWeb.Specs.SparqlRl.Worked
/-!
  LeanSemanticWeb.Specs.SparqlRl.ReviewPoints

  Statements for three points of the design review of SPARQL-RL in w3c/data-shapes issue 1410
  that the translation had not stated (see defects/sparql-rl-review-comparison.md, "Why the
  audit missed the points found only by the review"):

  * review 3.1, RL 6.4: "Any order of the solution mappings of the group may be used", although
    SPARQL Sum over `xsd:double` depends on the order (the set function was a parameter);
  * review 4.4, RL 4.1 / Appendix B: whether two identical rules are one rule or two is not
    said, and it changes the result (the translation chose lists and did not record it);
  * review 5.2, RL 3: "The rules are executed until no more triples are inferred" does not
    hold for run-once rules (a descriptive sentence that had no counterpart in Lean).

  Every statement is about the module's own `evalAggregate`, `infer`, `resolveImports`,
  `prepare`, `evalRuleSet` and `applyRule`. What is added here is named as such.
-/
namespace LeanSemanticWeb.Specs.SparqlRl.ReviewPoints
open LeanSemanticWeb.Specs.SparqlRl LeanSemanticWeb.Specs.SparqlRl.TestEnv
open LeanSemanticWeb.Specs.SparqlRl.Worked

/-! ## Review 3.1: SUM depends on the order of the group (RL 6.4)

  The part that was a parameter (`Env.setSum`) is defined first, from the texts RL delegates
  to. Numbers are restricted to `xsd:integer` literals and to `xsd:double` literals whose
  lexical form is an integer numeral (a legal `xsd:double` lexical form); everything else is
  an error in this instance. Addition on these doubles is exact integer arithmetic followed
  by IEEE 754 rounding to 53 significant bits, so no floating-point primitive of Lean is used.
-/

/-- IEEE 754-2008, 4.3: the five rounding-direction attributes (`roundTiesToEven` is the
    default for binary formats). The theorems below hold for each of them. -/
inductive Rounding where
  | tiesToEven | tiesToAway | towardPositive | towardNegative | towardZero
  deriving DecidableEq, Repr

/-- The number of low-order bits that must be dropped so that `a` fits in 53 bits (the
    precision of binary64); the first argument is fuel. -/
def excessBits : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, a => if a < 2 ^ 53 then 0 else 1 + excessBits f (a / 2)

/-- IEEE 754 binary64 rounding of an exact integer result `s`: the nearest representable
    value in the chosen direction, `none` on overflow (not needed below). Signed zero is not
    distinguished (the two results compared below have different values in every mode). -/
def roundDouble (r : Rounding) (s : Int) : Option Int :=
  let a := s.natAbs
  let k := excessBits 1100 a
  let q := a / 2 ^ k
  let rem := a % 2 ^ k
  let half := 2 ^ k / 2
  let up : Bool :=
    if rem = 0 then false else
    match r with
    | .tiesToEven => decide (rem > half) || (decide (rem = half) && decide (q % 2 = 1))
    | .tiesToAway => decide (rem ≥ half)
    | .towardPositive => decide (s > 0)
    | .towardNegative => decide (s < 0)
    | .towardZero => false
  let m := (if up then q + 1 else q) * 2 ^ k
  if m < 2 ^ 1024 then some (if s < 0 then -(m : Int) else (m : Int)) else none

def dblLit (n : Int) : Term := .lit { lex := toString n, dt := xsd "double" }

/-- `"..."^^xsd:double` with an integer numeral as lexical form. -/
def dbl (s : String) : Term := .lit { lex := s, dt := xsd "double" }

/-- Value of a numeric term of this instance, and whether it is an `xsd:double`. A double
    literal is accepted only if its integer value is exactly representable. -/
def numVal (r : Rounding) : Term → Option (Int × Bool)
  | .lit l =>
      match parseDec l.lex.toList with
      | some (v, 0) =>
          if l.dt == xsd "integer" then some (v, false)
          else if l.dt == xsd "double" then
            (if roundDouble r v == some v then some (v, true) else none)
          else none
      | _ => none
  | _ => none

/-- XPath and XQuery Functions and Operators 3.1, 4.2.1 `op:numeric-add`: "Returns the
    arithmetic sum of its operands: ($arg1 + $arg2)."; 4.2: "If the two operands of an
    arithmetic expression are not of the same type, subtype substitution and numeric type
    promotion are used to obtain two operands of the same type." and "The basic rules for
    addition, subtraction, and multiplication of ordinary numbers are not set out in this
    specification; they are taken as given. In the case of xs:double and xs:float the rules
    are as defined in [IEEE 754-2008]."
    Two integers add exactly; if one operand is a double, the exact sum is rounded to
    binary64. The lexical form written for a double result is the integer numeral of its
    value (any other choice of lexical form also maps different values to different terms). -/
def numericAdd (r : Rounding) (x y : Term) : Option Term :=
  match numVal r x, numVal r y with
  | some (a, da), some (b, db) =>
      if da || db then (roundDouble r (a + b)).map dblLit else some (intLit (a + b))
  | _, _ => none

/-- SPARQL 1.2 Query, 18.6.1.3 Sum: "Sum(S) = SumList(L), where L = Flatten(S) and SumList(L)
    is defined recursively as follows. If Card(L) = 0, then SumList(L) = "0"^^xsd:integer. If
    Card(L) = 1, then SumList(L) = op:numeric-add(L1, 0). If Card(L) > 1, then SumList(L) =
    op:numeric-add(L1, SumList(L2..n))." The argument is the sequence `M` of 6.4 (one value
    per solution mapping, `none` for an error); an error in an operand is an error. -/
def sparqlSum (add : Term → Term → Option Term) : List (Option Term) → Option Term
  | [] => some (intLit 0)
  | [x] => x.bind (fun x => add x (intLit 0))
  | x :: xs =>
      match x, sparqlSum add xs with
      | some x, some s => add x s
      | _, _ => none

/-- The sample instance of the SPARQL parameters, with SUM replaced by SPARQL Sum over
    `op:numeric-add` as defined above. -/
def sumEnv (r : Rounding) : Env := { tEnv with setSum := sparqlSum (numericAdd r) }

/-- The instance meets the hypotheses RL places on SPARQL functions (`Env.WF`). -/
theorem sumEnv_wf (r : Rounding) : (sumEnv r).WF := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- `SUM(?n)`. -/
def sumN : AggFunc := ⟨.SUM, .var "n", false⟩

/-- The solution sequence of one group: `?n` is -2^53, 1, 2^53 (all exact doubles). -/
def seqA : List Solution :=
  [[("n", dbl "-9007199254740992")], [("n", dbl "1")], [("n", dbl "9007199254740992")]]

/-- The same three solution mappings in another order. -/
def seqB : List Solution :=
  [[("n", dbl "1")], [("n", dbl "9007199254740992")], [("n", dbl "-9007199254740992")]]

/-- Review 3.1, RL 6.4 "Any order of the solution mappings of the group may be used": for the
    module's `evalAggregate` with SPARQL Sum, two orders of the same three solution mappings
    give two different RDF terms. In the order of `seqB` the sum is 1 in every rounding mode
    (2^53 + (-2^53) is exactly 0); in the order of `seqA` the inner sum 1 + 2^53 is not
    representable and is rounded, so the result is 0 (2 when the tie is rounded upwards or
    away from zero), never 1. -/
theorem sum_aggregate_depends_on_order (r : Rounding) :
    seqB.Perm seqA ∧
    evalAggregate (sumEnv r) sumN seqB = some (dbl "1") ∧
    evalAggregate (sumEnv r) sumN seqA =
      some (dbl (if r = .towardPositive ∨ r = .tiesToAway then "2" else "0")) ∧
    evalAggregate (sumEnv r) sumN seqA ≠ evalAggregate (sumEnv r) sumN seqB := by
  cases r <;> decide +kernel

/-- `RULE { :total :sum ?s } WHERE { GROUP { ?x :v ?n } AGG ?s = SUM(?n) }` (a group element
    without keys: one group). -/
def rSum : Rule :=
  rule [tp (P ":total") (P ":sum") (V "s")]
    [.group [] [.tp (tp (V "x") (P ":v") (V "n"))] [⟨"s", sumN⟩]]

def rsSum : RuleSet := { rules := [rSum] }

/-- A base graph with three `:v` values. -/
def gSumA : Graph :=
  [trL ":a" ":v" (dbl "-9007199254740992"), trL ":b" ":v" (dbl "1"),
   trL ":c" ":v" (dbl "9007199254740992")]

/-- The same RDF graph (the same set of triples), listed in another order. -/
def gSumB : Graph :=
  [trL ":b" ":v" (dbl "1"), trL ":c" ":v" (dbl "9007199254740992"),
   trL ":a" ":v" (dbl "-9007199254740992")]

/-- The inference graph of the module's `infer` for `rsSum`, `none` on any error. -/
def inferSum (r : Rounding) (G0 : Graph) : Option Graph :=
  match infer (sumEnv r) noImports 40 none G0 rsSum with
  | .ok GI => some GI
  | .error _ => none

/-- Review 3.1 at the level of the whole evaluation (RL 6.6; RL 3: "the same inference graph
    is produced regardless of the order of rule execution"). The rule set is well-formed and
    has one run-once rule; the two base graphs are the same set of triples; the only thing
    that differs is the order in which the solution mappings of the group are met, which 6.4
    leaves free. The inference graphs are `:total :sum "1"^^xsd:double` and
    `:total :sum "0"^^xsd:double` (roundTiesToEven, the IEEE default): two graphs without
    blank nodes that are not equal, so they are not isomorphic either. -/
theorem sum_inference_depends_on_order :
    rsSum.wellFormedB = true ∧ rSum.runOnce = true ∧
    sameSet gSumA gSumB = true ∧
    inferSum .tiesToEven gSumB = some [trL ":total" ":sum" (dbl "1")] ∧
    inferSum .tiesToEven gSumA = some [trL ":total" ":sum" (dbl "0")] := by
  decide +kernel

/-- The same in every IEEE rounding mode: the two inference graphs are never the same set. -/
theorem sum_inference_depends_on_order_any_rounding (r : Rounding) :
    (match inferSum r gSumA, inferSum r gSumB with
     | some GA, some GB => !sameSet GA GB
     | _, _ => false) = true := by
  cases r <;> decide +kernel

/-! ## Review 4.4: rule identity (RL 4.1 "Rule set", Appendix B `ruleSetMerge`)

  RL 4.1: "A rule set is a collection of zero or more rules, a collection of zero or more data
  blocks, and a collection of zero or more rule set imports." Appendix B:
  "MR.rules = RS1.rules ∪ RS2.rules". RL 4.4: "A stratification layer SL is a pair of disjoint
  sets of rules (SL.once, SL.general)." The module reads the collection as a list
  (`RuleSet.rules`, `ruleSetMerge` appends), so two equal rules stay two rules. The other
  reading takes `∪` and "sets of rules" literally: equal rules are one rule.
-/

/-- `RULE { _:n :about ?x } WHERE { ?x rdf:type :C }`: a blank node in the head. -/
def rNote : Rule := rule [tp (B "n") (P ":about") (V "x")] [T (V "x") (P "rdf:type") (P ":C")]

/-- A library rule set with that one rule; two libraries have this same content. -/
def lib : RuleSet := { rules := [rNote] }

/-- A rule set with no rules of its own that imports the two libraries. -/
def rsTwoImports : RuleSet :=
  { rules := [], imports := ["http://example/libA", "http://example/libB"] }

/-- Full import support; both URLs give the library. -/
def twoLibs : ImportEnv :=
  ⟨.full, fun u => if u == "http://example/libA" || u == "http://example/libB" then some lib
    else none⟩

def gC : Graph := [tr ":a" "rdf:type" ":C"]

/-- Helper of mine, the second reading: the rules of a rule set as a set (equal rules are one
    rule). Applied to the resolved rule set it gives what `RS1.rules ∪ RS2.rules` gives when
    `∪` is set union. -/
def rulesAsSet (rs : RuleSet) : RuleSet := { rs with rules := rs.rules.eraseDups }

/-- The resolved rule set as the module's imports algorithm (Appendix B) produces it: the
    rule twice. -/
theorem identical_rules_resolved :
    resolveImports twoLibs 40 none rsTwoImports = .ok { rules := [rNote, rNote] } := by
  simp [resolveImports, importsAlg, importsLoop, checkImport, twoLibs, rsTwoImports,
    standardizeApart, ruleSetMerge, lib, Except.map]

/-- The two readings of the rules of that resolved rule set: a list of two rules, a set of
    one. -/
theorem identical_rules_list_or_set :
    ({ rules := [rNote, rNote] } : RuleSet).rules.length = 2 ∧
    (rulesAsSet { rules := [rNote, rNote] }).rules = [rNote] := by
  decide +kernel

/-- First reading (the module's): `infer`, rules as a list. -/
def inferList : Option Graph :=
  match infer tEnv twoLibs 40 none gC rsTwoImports with
  | .ok GI => some GI
  | .error _ => none

/-- Second reading: the steps of the module's `infer` (`resolveImports`, `prepare`,
    `evalRuleSet`), with the rules of the resolved rule set taken as a set. -/
def inferSet : Option Graph :=
  match resolveImports twoLibs 40 none rsTwoImports with
  | .ok rs =>
      match prepare (rulesAsSet rs) with
      | .ok L => evalRuleSet tEnv gC (rulesAsSet rs) L 40
      | .error _ => none
  | .error _ => none

/-- Review 4.4: two imported rule sets contain the same run-once rule. With rules as a list
    the rule is evaluated twice and the inference graph has two triples with two new blank
    nodes; with rules as a set it is evaluated once and the graph has one triple. Graphs with
    different numbers of triples are not isomorphic, so the two readings of "collection" and
    "∪" give different results where RL promises results that agree up to blank node
    renaming. -/
theorem identical_rules_two_readings :
    rNote.runOnce = true ∧
    inferList = some [⟨n 0, I ":about", I ":a"⟩, ⟨n 1, I ":about", I ":a"⟩] ∧
    inferSet = some [⟨n 0, I ":about", I ":a"⟩] ∧
    (inferList.map List.length) ≠ (inferSet.map List.length) := by
  have hL : inferList = some [⟨n 0, I ":about", I ":a"⟩, ⟨n 1, I ":about", I ":a"⟩] := by
    simp only [inferList, infer, identical_rules_resolved, bind, Except.bind]
    decide +kernel
  have hS : inferSet = some [⟨n 0, I ":about", I ":a"⟩] := by
    simp only [inferSet, identical_rules_resolved]
    decide +kernel
  refine ⟨by decide +kernel, hL, hS, ?_⟩
  rw [hL, hS]; decide

/-! ## Review 5.2: "executed until no more triples are inferred" (RL 3, RL 3.10)

  RL 3 (non-normative overview): "The rules are executed until no more triples are inferred,
  and rules may be executed more than once as new inferred triples become available." RL 3.10:
  "Rule set evaluation proceeds until no further triples can be inferred from the inputs of
  the rule set and the base graph." The module proves the sentence for general rules
  (`generalLoop_closed`). The statement below compares it with the end state of the
  algorithm of 6.6 on the document's own worked example (6.7), which has the run-once rule R5.
-/

/-- The state of 6.6 (evaluation graph, inference graph, blank node counter) when the
    evaluation of the worked example has ended, with the stratification the document gives in
    6.7.2. This is the fold inside the module's `evalRuleSet`. -/
def endState14 : Option EvalState :=
  [⟨[], [0, 1, 2]⟩, ⟨[4], [3]⟩].foldlM (evalStratum tEnv g14 rs14 40) (initState g14 rs14)

/-- One further execution of rule `R` in the end state, as one step of 6.6 (`applyRule`):
    the number of triples it adds to the inference graph. -/
def newTriples (R : Rule) : Option Nat :=
  endState14.map (fun st => (applyRule tEnv g14 R st).1.GI.length - st.GI.length)

/-- Review 5.2: when the evaluation of the worked example has ended (inference graph: the 13
    triples of 6.7.3), a further execution of each general rule R1 to R4 infers nothing, but a
    further execution of the run-once rule R5 infers six triples that are not in the
    evaluation graph (three more notifications with new blank nodes), and a second further
    execution does so again. So evaluation does not run "until no more triples are inferred": it ends
    although a rule can still infer triples, because R5 is executed exactly once. -/
theorem run_once_rule_still_infers_at_end :
    endState14.map (fun st => sameSet st.GI gi14) = some true ∧
    [R1, R2, R3, R4].map newTriples = [some 0, some 0, some 0, some 0] ∧
    R5.runOnce = true ∧ newTriples R5 = some 6 ∧
    endState14.map (fun st => (applyRule tEnv g14 R5 st).2) = some true ∧
    endState14.map (fun st =>
      (applyRule tEnv g14 R5 (applyRule tEnv g14 R5 st).1).2) = some true := by
  decide +kernel

end LeanSemanticWeb.Specs.SparqlRl.ReviewPoints
