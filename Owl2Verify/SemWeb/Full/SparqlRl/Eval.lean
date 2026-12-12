import Owl2Verify.SemWeb.Full.SparqlRl.Depend
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Eval

  SPARQL 1.2 RL, Section 6 "Rule Set Evaluation": solution mappings, substitution, template
  instances, graph match, compatibility and merge (6.1); expression evaluation `evalFunction`
  (6.3) with the SPARQL functional forms; `evalAggregate` (6.4); `evalRuleElements` and
  `evalRule` (6.5); the evaluation of a rule set by strata (6.6).

  Parameters (delegated to SPARQL 1.2 Query): the ordinary functions and operators
  (`Env.apply`), the effective boolean value (`Env.ebv`), and the SPARQL set functions Min, Max
  and Sum (`Env.setMin`, `Env.setMax`, `Env.setSum`). Errors are `none`.

  Fuel: the "while ! finished" loop of 6.6 runs at most `fuel` passes per stratum; running out
  of fuel is reported (`none`), never silently truncated.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl

/-! ## 6.1 Evaluation definitions -/

/-- 6.1 "Solution mapping": a partial function from variables to RDF terms, as an association
    list (the first binding of a variable counts). `μ0` is `[]`. -/
abbrev Solution := List (Var × Term)

def Solution.dom (μ : Solution) : List Var := μ.map (·.1)

/-- Equality of solution mappings as partial functions. -/
def solEq (μ1 μ2 : Solution) : Bool :=
  μ1.all (fun p => μ2.lookup p.1 == μ1.lookup p.1) &&
  μ2.all (fun p => μ1.lookup p.1 == μ2.lookup p.1)

/-- 6.1 "Substitution function" `subst(μ, triple pattern)`: replace each variable in `dom(μ)`. -/
def PTerm.subst (μ : Solution) : PTerm → PTerm
  | .var v => match μ.lookup v with | some t => PTerm.ofTerm t | none => .var v
  | .tt s p o => .tt (s.subst μ) (p.subst μ) (o.subst μ)
  | t => t

def TriplePattern.subst (μ : Solution) (t : TriplePattern) : TriplePattern :=
  ⟨t.s.subst μ, t.p.subst μ, t.o.subst μ⟩

/-- A variable-free `PTerm` as an RDF term ("If the triple pattern result has no variables, then
    it is an RDF triple"). -/
def PTerm.toTerm? : PTerm → Option Term
  | .var _ => none
  | .iri s => some (.iri s)
  | .lit l => some (.lit l)
  | .bnode b => some (.bnode b)
  | .tt s p o => do pure (.triple (← s.toTerm?) (← p.toTerm?) (← o.toTerm?))

def TriplePattern.toTriple? (t : TriplePattern) : Option Triple := do
  pure ⟨← t.s.toTerm?, ← t.p.toTerm?, ← t.o.toTerm?⟩

/-- Replace blank nodes by blank nodes given by `f`. -/
def PTerm.mapBnodes (f : BNode → PTerm) : PTerm → PTerm
  | .bnode b => f b
  | .tt s p o => .tt (s.mapBnodes f) (p.mapBnodes f) (o.mapBnodes f)
  | t => t

def TriplePattern.mapBnodes (f : BNode → PTerm) (t : TriplePattern) : TriplePattern :=
  ⟨t.s.mapBnodes f, t.p.mapBnodes f, t.o.mapBnodes f⟩

/-- 6.1 "Template instance function" `replaceBlankNodes`: each blank node is replaced by a fresh
    blank node, the same one for every occurrence; the fresh blank nodes are
    `fresh c, fresh (c+1), ...` and the next unused counter is returned. -/
def replaceBlankNodes (head : List TripleTemplate) (c : Nat) : List TripleTemplate × Nat :=
  let bs := (head.flatMap TriplePattern.bnodes).eraseDups
  let f : BNode → PTerm := fun b => match bs.idxOf? b with
    | some k => .bnode (.fresh (c + k))
    | none => .bnode b
  (head.map (TriplePattern.mapBnodes f), c + bs.length)

/-- Match a pattern term against an RDF term, extending `μ` consistently. -/
def matchPT : PTerm → Term → Solution → Option Solution
  | .var v, t, μ => match μ.lookup v with
      | some t' => if t' == t then some μ else none
      | none => some (μ ++ [(v, t)])
  | .iri s, t, μ => if t == .iri s then some μ else none
  | .lit l, t, μ => if t == .lit l then some μ else none
  | .bnode b, t, μ => if t == .bnode b then some μ else none
  | .tt s p o, .triple s' p' o', μ => do
      let μ ← matchPT s s' μ
      let μ ← matchPT p p' μ
      matchPT o o' μ
  | .tt .., _, _ => none

/-- 6.1 "Graph match": `graphMatch(G, TP) = { μ | dom(μ) = V and subst(μ, TP) is a triple in
    G }`. -/
def graphMatch (G : Graph) (tp : TriplePattern) : List Solution :=
  G.filterMap fun t => do
    let μ ← matchPT tp.s t.s []
    let μ ← matchPT tp.p t.p μ
    matchPT tp.o t.o μ

/-- 6.1 "Solution compatible". -/
def compatible (μ1 μ2 : Solution) : Bool :=
  μ1.all (fun p => match μ2.lookup p.1 with
    | some t => μ1.lookup p.1 == some t
    | none => true)

/-- 6.1 "Solution merge": `μ(v) = μ1(v)` if `v ∈ dom(μ1)`, `μ2(v)` otherwise. -/
def merge (μ1 μ2 : Solution) : Solution :=
  μ1 ++ μ2.filter (fun p => (μ1.lookup p.1).isNone)

/-- 6.1 `merge(S1, S2)` on solution sequences. -/
def mergeSeq (S1 S2 : List Solution) : List Solution :=
  S1.flatMap fun μ1 => (S2.filter (compatible μ1)).map (merge μ1)

/-! ## 6.3 Evaluation of an expression -/

/-- Parameters delegated to SPARQL 1.2 Query: ordinary functions and operators (`apply`, which
    receives the solution mapping so that BNODE, UUID and STRUUID can produce a different value
    per solution), the effective boolean value, `xsd:boolean` literals, and the set functions
    of 6.4. -/
structure Env where
  apply : Op → List Term → Solution → Option Term
  ebv : Term → Option Bool
  boolLit : Bool → Term
  setMin : List (Option Term) → Option Term
  setMax : List (Option Term) → Option Term
  setSum : List (Option Term) → Option Term

/-- Hypotheses the document places on the parameters: NOW() "is defined to return the same
    point in time throughout a rule set evaluation"; functions other than BNODE, UUID and
    STRUUID do not depend on the solution mapping. -/
structure Env.WF (env : Env) : Prop where
  now_const : ∀ μ1 μ2, env.apply (.builtin .NOW) [] μ1 = env.apply (.builtin .NOW) [] μ2
  pure_ops : ∀ op args μ1 μ2, op ≠ .builtin .BNODE → op ≠ .builtin .UUID →
    op ≠ .builtin .STRUUID → env.apply op args μ1 = env.apply op args μ2

/-- SPARQL logical-or (functional form, errors as in SPARQL 17.2). -/
def logicalOr (env : Env) (a b : Option Term) : Option Term :=
  match a.bind env.ebv, b.bind env.ebv with
  | some true, _ | _, some true => some (env.boolLit true)
  | some false, some false => some (env.boolLit false)
  | _, _ => none

/-- SPARQL logical-and. -/
def logicalAnd (env : Env) (a b : Option Term) : Option Term :=
  match a.bind env.ebv, b.bind env.ebv with
  | some false, _ | _, some false => some (env.boolLit false)
  | some true, some true => some (env.boolLit true)
  | _, _ => none

/-- SPARQL IN / NOT IN (functional forms): `A = Bi` for some `i` decides; otherwise an error in
    some comparison gives an error. -/
def inForm (env : Env) (μ : Solution) (negated : Bool) (a : Option Term)
    (bs : List (Option Term)) : Option Term :=
  match a with
  | none => none
  | some a =>
    let rs := bs.map (fun b => (b.bind (fun b => env.apply .eq [a, b] μ)).bind env.ebv)
    if rs.any (· == some true) then some (env.boolLit !negated)
    else if rs.any (· == none) then none
    else some (env.boolLit negated)

/-- The value of `op` applied to the (already evaluated) arguments. Functional forms (IF,
    logical-or, logical-and, IN, NOT IN) look at the argument values "specifically for op" and
    ignore an error in an argument they do not need; argument evaluation has no side effects
    in this model, so evaluating an unused argument is unobservable. Ordinary functions need
    every argument without error. -/
def applyOp (env : Env) (μ : Solution) (op : Op) (vs : List (Option Term)) : Option Term :=
  match op, vs with
  | .builtin .IF, [c, t, f] =>
      match c.bind env.ebv with
      | some true => t
      | some false => f
      | none => none
  | .or, [a, b] => logicalOr env a b
  | .and, [a, b] => logicalAnd env a b
  | .inList, a :: bs => inForm env μ false a bs
  | .notInList, a :: bs => inForm env μ true a bs
  | _, _ => if vs.all Option.isSome then env.apply op (vs.filterMap id) μ else none

mutual
/-- 6.3 `evalFunction(F, μ)`: an RDF term evaluates to itself, a variable to `μ(F)`, an
    application by `applyOp`; `<<( s p o )>>` builds a triple term. -/
def evalFunction (env : Env) (μ : Solution) : Expr → Option Term
  | .term t => some t
  | .var v => μ.lookup v
  | .tripleTerm s p o =>
      match evalFunction env μ s, evalFunction env μ p, evalFunction env μ o with
      | some s, some p, some o =>
          let t := Term.triple s p o
          if t.wfTriple then some t else none
      | _, _, _ => none
  | .app op args => applyOp env μ op (evalArgs env μ args)
/-- Each argument evaluated (an error stays an error). -/
def evalArgs (env : Env) (μ : Solution) : Args → List (Option Term)
  | .nil => []
  | .cons e r => evalFunction env μ e :: evalArgs env μ r
end

/-! ## 6.4 Evaluation of an aggregate function -/

/-- Remove duplicate solution mappings (equality as partial functions). -/
def dedupSol : List Solution → List Solution
  | [] => []
  | μ :: S => if S.any (solEq μ) then dedupSol S else μ :: dedupSol S

/-- 6.4 `evalAggregate(AGGF, SEQ)`. COUNT is SPARQL Count (the number of values, errors not
    counted); MIN, MAX, SUM are the SPARQL set functions (parameters). -/
def evalAggregate (env : Env) (f : AggFunc) (SEQ : List Solution) : Option Term :=
  match f.argument with
  | .star =>
      let n := if f.distinct then (dedupSol SEQ).length else SEQ.length
      some (intLit n)
  | .var x =>
      let M := SEQ.map (fun μ => evalFunction env μ (.var x))
      let M := if f.distinct then M.eraseDups else M
      match f.name with
      | .COUNT => some (intLit (M.filterMap id).length)
      | .MIN => env.setMin M
      | .MAX => env.setMax M
      | .SUM => env.setSum M

/-! ## 6.5 Evaluation of a rule -/

/-- Restriction of `μ` to a set of variables (in the order of the set). -/
def restrict (μ : Solution) (vs : List Var) : Solution :=
  vs.eraseDups.filterMap (fun v => (μ.lookup v).map (v, ·))

/-- The triple pattern, filter and assignment cases of `evalRuleElements` on graph `G`. -/
def stepBasic (env : Env) (G : Graph) (SEQ : List Solution) : RuleElement → List Solution
  | .tp tp =>
      (graphMatch G tp).flatMap fun μ1 =>
        (SEQ.filter (compatible μ1)).map (merge μ1)
  | .filter e =>
      SEQ.filter fun μ => match evalFunction env μ e with
        | some x => env.ebv x == some true
        | none => false
  | .assign v e =>
      SEQ.filterMap fun μ => (evalFunction env μ e).map (fun x => μ ++ [(v, x)])
  | _ => SEQ

/-- `evalRuleElements` on a negation element body or group pattern (graph `G`). -/
def evalInner (env : Env) (S : List InnerElt) (SEQ : List Solution) (G : Graph) : List Solution :=
  S.foldl (fun SEQ e => stepBasic env G SEQ e.toRE) SEQ

/-- Group-element accumulation: `KGRP` as an association list in order of first appearance. -/
def addToGroup (keys : List Var) (K : List (Solution × List Solution)) (μx : Solution) :
    List (Solution × List Solution) :=
  let μk := restrict μx keys
  match K.find? (fun p => solEq p.1 μk) with
  | some _ => K.map (fun p => if solEq p.1 μk then (p.1, p.2 ++ [μx]) else p)
  | none => K ++ [(μk, [μx])]

/-- The group element case of `evalRuleElements`, for one input solution `μ`. -/
def evalGroupOne (env : Env) (G : Graph) (keys : List Var) (pat : List InnerElt)
    (aggs : List AggAssign) (μ : Solution) : List Solution :=
  let μp := restrict μ keys
  let SEQX := evalInner env pat [μp] G
  let K0 : List (Solution × List Solution) := if keys.isEmpty then [([], [])] else []
  let KGRP := SEQX.foldl (addToGroup keys) K0
  KGRP.filterMap fun (K, X) =>
    let vals := aggs.map (fun a => (a.aggVar, evalAggregate env a.func X))
    if vals.any (fun p => p.2.isNone) then none   -- "Error: drop the group"
    else
      let Z : Solution := vals.filterMap (fun p => p.2.map (p.1, ·))
      some (merge (merge Z K) μ)

/-- 6.5 `evalRuleElements(B, SEQ, G, GD)`. -/
def evalRuleElements (env : Env) (B : List RuleElement) (SEQ : List Solution) (G GD : Graph) :
    List Solution :=
  B.foldl (fun SEQ e => match e with
    | .neg g inner =>
        SEQ.filter fun μ =>
          (evalInner env inner [μ] (if g then GD else G)).isEmpty
    | .group keys pat aggs => SEQ.flatMap (evalGroupOne env G keys pat aggs)
    | e => stepBasic env G SEQ e) SEQ

/-- `evalInner` is `evalRuleElements` on the embedded sequence. -/
theorem evalRuleElements_map_toRE (env : Env) (S : List InnerElt) (SEQ : List Solution)
    (G GD : Graph) : evalRuleElements env (S.map InnerElt.toRE) SEQ G GD = evalInner env S SEQ G := by
  simp only [evalRuleElements, evalInner, List.foldl_map]
  congr 1; funext SEQ e; cases e <;> rfl

/-- 6.5 "Treating blank nodes as variables": each blank node is replaced by a variable not used
    in the rule. The variable name is `bnodeName b` ("_:label"), which contains `:` and so is
    not a VARNAME [154]. -/
def PTerm.bnodesToVars : PTerm → PTerm := PTerm.mapBnodes (fun b => .var (bnodeName b))

def TriplePattern.bnodesToVars (t : TriplePattern) : TriplePattern :=
  t.mapBnodes (fun b => .var (bnodeName b))

def InnerElt.bnodesToVars : InnerElt → InnerElt
  | .tp t => .tp t.bnodesToVars
  | e => e

def RuleElement.bnodesToVars : RuleElement → RuleElement
  | .tp t => .tp t.bnodesToVars
  | .neg g inner => .neg g (inner.map InnerElt.bnodesToVars)
  | .group k p a => .group k (p.map InnerElt.bnodesToVars) a
  | e => e

/-- Add a list of triples to a set, without duplicates (`OUT ∪ S`). -/
def addAll (A B : List Triple) : List Triple :=
  B.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) A

/-- 6.5 `evalRule(R, G, GD)`. The counter `c` supplies fresh blank nodes; the next counter is
    returned. Instantiated templates that are not RDF triples (an unbound variable, or a
    literal in subject position) are not added (Observation 7). -/
def evalRule (env : Env) (R : Rule) (G GD : Graph) (c : Nat) : List Triple × Nat :=
  let B := R.body.map RuleElement.bnodesToVars
  let SEQ := evalRuleElements env B [[]] (if R.evalground then GD else G) GD
  SEQ.foldl (fun (acc : List Triple × Nat) μ =>
    let (HT, c') := replaceBlankNodes R.head acc.2
    let S := HT.filterMap (fun tt => (tt.subst μ).toTriple?.bind
      (fun t => if t.wf then some t else none))
    (addAll acc.1 S, c')) ([], c)

/-! ## 6.6 Evaluation of a rule set -/

/-- State of 6.6: evaluation graph `GE`, inference graph `GI`, fresh blank node counter. -/
structure EvalState where
  GE : Graph
  GI : Graph
  c : Nat

/-- One rule evaluation in 6.6: `X = evalRule(R, GE, G0)`, `Y = {t ∈ X | t ∉ GE}`,
    `GI = GI ∪ Y`, `GE = GE ∪ Y`. Returns whether `Y` was non-empty. -/
def applyRule (env : Env) (G0 : Graph) (R : Rule) (st : EvalState) : EvalState × Bool :=
  let r := evalRule env R st.GE G0 st.c
  let Y := r.1.filter (fun t => !st.GE.contains t)
  ({ GE := st.GE ++ Y, GI := st.GI ++ Y, c := r.2 }, !Y.isEmpty)

/-- One pass of "foreach rule R in ST.general"; the flag is "not finished". -/
def passStep (env : Env) (G0 : Graph) (acc : EvalState × Bool) (R : Rule) : EvalState × Bool :=
  ((applyRule env G0 R acc.1).1, acc.2 || (applyRule env G0 R acc.1).2)

def generalPass (env : Env) (G0 : Graph) (rules : List Rule) (st : EvalState) :
    EvalState × Bool :=
  rules.foldl (passStep env G0) (st, false)

/-- "while ! finished", with fuel; `none` if the fuel runs out. -/
def generalLoop (env : Env) (G0 : Graph) (rules : List Rule) : Nat → EvalState → Option EvalState
  | 0, _ => none
  | f + 1, st =>
      if (generalPass env G0 rules st).2 then generalLoop env G0 rules f (generalPass env G0 rules st).1
      else some (generalPass env G0 rules st).1

/-- Evaluation of one stratum: "first evaluating each of the run-once rules of that stratum, and
    then evaluating general rules of the stratum repeatedly until no new triples are
    produced". -/
def evalStratum (env : Env) (G0 : Graph) (rs : RuleSet) (fuel : Nat) (st : EvalState)
    (sl : Layer) : Option EvalState :=
  let once := sl.once.filterMap (fun i => rs.rules[i]?)
  let general := sl.general.filterMap (fun i => rs.rules[i]?)
  generalLoop env G0 general fuel (once.foldl (fun st R => (applyRule env G0 R st).1) st)

/-- Initial state of 6.6: `GI = {t ∈ D | t ∉ G0}`, `GE = G0 ∪ D`. -/
def initState (G0 : Graph) (rs : RuleSet) : EvalState :=
  { GE := G0 ++ rs.dataGraph, GI := rs.dataGraph.filter (fun t => !G0.contains t), c := 0 }

/-- 6.6 Evaluation of a (resolved) rule set `RS` on base graph `G0`, given a stratification
    `LS` ("foreach stratum ST in LS"); the result is `GI`. -/
def evalRuleSet (env : Env) (G0 : Graph) (rs : RuleSet) (LS : Stratification) (fuel : Nat) :
    Option Graph :=
  (LS.foldlM (evalStratum env G0 rs fuel) (initState G0 rs)).map (·.GI)

/-! ## Theorems on evaluation -/

/-- Invariant: `G0 ⊆ GE` and `GI ∩ G0 = ∅`. -/
def Inv (G0 : Graph) (st : EvalState) : Prop := (∀ t ∈ G0, t ∈ st.GE) ∧ (∀ t ∈ st.GI, t ∉ G0)

theorem applyRule_inv (env : Env) (G0 : Graph) (R : Rule) (st : EvalState) (h : Inv G0 st) :
    Inv G0 (applyRule env G0 R st).1 := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun t ht => List.mem_append_left _ (h1 t ht), fun t ht hg => ?_⟩
  rcases List.mem_append.mp ht with ht | ht
  · exact h2 t ht hg
  · have h3 := (List.mem_filter.mp ht).2
    have h4 : st.GE.contains t = true := List.contains_iff_mem.mpr (h1 t hg)
    rw [h4] at h3; cases h3

theorem foldl_applyRule_inv (env : Env) (G0 : Graph) (rules : List Rule) :
    ∀ st, Inv G0 st → Inv G0 (rules.foldl (fun st R => (applyRule env G0 R st).1) st) := by
  induction rules with
  | nil => intro st h; exact h
  | cons R rules ih => intro st h; exact ih _ (applyRule_inv env G0 R st h)

theorem generalPass_inv (env : Env) (G0 : Graph) (rules : List Rule) :
    ∀ acc : EvalState × Bool, Inv G0 acc.1 → Inv G0 (rules.foldl (passStep env G0) acc).1 := by
  induction rules with
  | nil => intro acc h; exact h
  | cons R rules ih => intro acc h; exact ih _ (applyRule_inv env G0 R acc.1 h)

theorem generalLoop_inv (env : Env) (G0 : Graph) (rules : List Rule) :
    ∀ f st st', Inv G0 st → generalLoop env G0 rules f st = some st' → Inv G0 st' := by
  intro f
  induction f with
  | zero => intro st st' _ h; simp [generalLoop] at h
  | succ f ih =>
      intro st st' hi h
      have hp := generalPass_inv env G0 rules (st, false) hi
      simp only [generalLoop] at h
      split at h
      · exact ih _ _ hp h
      · simp only [Option.some.injEq] at h; subst h; exact hp

theorem evalStratum_inv (env : Env) (G0 : Graph) (rs : RuleSet) (fuel : Nat) (st st' : EvalState)
    (sl : Layer) (hi : Inv G0 st) (h : evalStratum env G0 rs fuel st sl = some st') :
    Inv G0 st' :=
  generalLoop_inv env G0 _ fuel _ st' (foldl_applyRule_inv env G0 _ st hi) h

theorem foldlM_inv (env : Env) (G0 : Graph) (rs : RuleSet) (fuel : Nat) :
    ∀ (LS : Stratification) st st', Inv G0 st →
      LS.foldlM (evalStratum env G0 rs fuel) st = some st' → Inv G0 st' := by
  intro LS
  induction LS with
  | nil => intro st st' hi h; simp only [List.foldlM, pure, Option.some.injEq] at h; subst h; exact hi
  | cons sl LS ih =>
      intro st st' hi h
      simp only [List.foldlM] at h
      cases hs : evalStratum env G0 rs fuel st sl with
      | none => rw [hs] at h; cases h
      | some st1 =>
          rw [hs] at h
          exact ih st1 st' (evalStratum_inv env G0 rs fuel st st1 sl hi hs) h

theorem initState_inv (G0 : Graph) (rs : RuleSet) : Inv G0 (initState G0 rs) := by
  refine ⟨fun t ht => List.mem_append_left _ ht, fun t ht hg => ?_⟩
  have h3 := (List.mem_filter.mp ht).2
  have h4 : G0.contains t = true := List.contains_iff_mem.mpr hg
  rw [h4] at h3; cases h3

/-- 6 "The inferred triples do not include triples present in the base graph"; 3.10 "the set
    of triples produced by the evaluation process that do not appear in the base graph". -/
theorem evalRuleSet_disjoint (env : Env) (G0 : Graph) (rs : RuleSet) (LS : Stratification)
    (fuel : Nat) (GI : Graph) (h : evalRuleSet env G0 rs LS fuel = some GI) :
    ∀ t ∈ GI, t ∉ G0 := by
  simp only [evalRuleSet, Option.map_eq_some_iff] at h
  obtain ⟨st, hst, rfl⟩ := h
  exact (foldlM_inv env G0 rs fuel LS _ st (initState_inv G0 rs) hst).2

/-- A pass that reports "finished" changed nothing, and in it every rule produced only triples
    already in the evaluation graph. -/
theorem pass_finished (env : Env) (G0 : Graph) (rules : List Rule) :
    ∀ (acc : EvalState × Bool), (rules.foldl (passStep env G0) acc).2 = false →
      acc.2 = false ∧ (rules.foldl (passStep env G0) acc).1.GE = acc.1.GE ∧
      ∀ R ∈ rules, ∃ c, ∀ t ∈ (evalRule env R acc.1.GE G0 c).1, t ∈ acc.1.GE := by
  induction rules with
  | nil => intro acc h; exact ⟨h, rfl, fun R hR => by cases hR⟩
  | cons R rules ih =>
      intro acc h
      obtain ⟨h1, h2, h3⟩ := ih _ h
      simp only [passStep, Bool.or_eq_false_iff] at h1
      obtain ⟨hf, hnew⟩ := h1
      -- `Y` was empty
      have hY : (evalRule env R acc.1.GE G0 acc.1.c).1.filter
          (fun t => !acc.1.GE.contains t) = [] := by
        simpa [applyRule] using hnew
      have hGE : (applyRule env G0 R acc.1).1.GE = acc.1.GE := by
        simp only [applyRule]; rw [hY, List.append_nil]
      refine ⟨hf, ?_, ?_⟩
      · rw [List.foldl_cons, h2]; exact hGE
      · intro R' hR'
        rcases List.mem_cons.mp hR' with rfl | hR'
        · refine ⟨acc.1.c, fun t ht => ?_⟩
          have : t ∉ (evalRule env R' acc.1.GE G0 acc.1.c).1.filter
              (fun t => !acc.1.GE.contains t) := by rw [hY]; simp
          simp only [List.mem_filter, Bool.not_eq_true', not_and, Bool.not_eq_false] at this
          exact List.contains_iff_mem.mp (this ht)
        · obtain ⟨c, hc⟩ := h3 R' hR'
          refine ⟨c, ?_⟩
          simp only [passStep] at hc; rw [hGE] at hc; exact hc

/-- When the "while ! finished" loop of 6.6 ends, the evaluation graph is closed under every
    general rule of the stratum: a further evaluation of any of them adds nothing. -/
theorem generalLoop_closed (env : Env) (G0 : Graph) (rules : List Rule) :
    ∀ f st st', generalLoop env G0 rules f st = some st' →
      ∀ R ∈ rules, ∃ c, ∀ t ∈ (evalRule env R st'.GE G0 c).1, t ∈ st'.GE := by
  intro f
  induction f with
  | zero => intro st st' h; simp [generalLoop] at h
  | succ f ih =>
      intro st st' h
      simp only [generalLoop] at h
      split at h
      · exact ih _ _ h
      · rename_i hfin
        simp only [Option.some.injEq] at h; subst h
        have hfin' : (generalPass env G0 rules st).2 = false := by simpa using hfin
        obtain ⟨_, hGE, hcl⟩ := pass_finished env G0 rules (st, false) hfin'
        intro R hR
        obtain ⟨c, hc⟩ := hcl R hR
        refine ⟨c, ?_⟩
        simp only [generalPass] at hGE ⊢
        rw [hGE]; exact hc

end Owl2Verify.SemWeb.Full.SparqlRl
