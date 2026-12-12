import Owl2Verify.SemWeb.Full.N3.Builtins

/-!
# Notation3: rule application (Language report "N3 Rules", "Rule Variables", "Rule Chaining",
"N3 Builtins") and the scoped builtins

The Language report describes forward chaining: "starting from a set of initial and inferred
statements, a reasoner will fire any N3 rule where the premise holds, each time adding the
inferences to the set, until no more N3 rules can be fired", with premises evaluated as triple
patterns joined left to right ("As with a SPARQL query, for each "matching triple", a join is
attempted with the remaining triples in the rule premise"), and builtin statements answered by
the builtins.  This file implements that procedure on abstract graphs (it is not derived from
the model theory; agreement is checked on the reports' examples only), plus the builtins that
need it: `log:equalTo`, `log:notEqualTo`, `log:includes`, `log:notIncludes`, `log:collectAllIn`,
`log:forAllIn`, `log:conclusion`, and the printing order of `log:outputString`.

Modelling notes:
* Rules are the top-level triples `<G1> log:implies <G2>`; `<G1> log:impliedBy <G2>` is used as
  the rule from `G2` to `G1` (the report: "Regarding general expressivity, these two reasoning
  modes can be considered equivalent").  Pattern variables of a rule: the universals of the
  document and the existentials of the premise; existentials of the conclusion become new
  variables (fresh blank nodes) at each firing.
* Graph terms inside patterns are matched as sets of triples of equal size, with their own
  quantified variables also bindable (simplified).
* The "reasoning scope" of the scoped builtins is the set of statements known at the time the
  builtin is evaluated, not the final deductive closure (simplified: the report's definition
  is non-monotonic and gives no evaluation order; Observation 14).
* Everything runs on fuel: `depth` for nested clause evaluation, `rounds` for the fixpoint.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-- Substitutions. -/
abbrev Subst := List (Var × Term)

/-- Applying a substitution (capture-avoiding total application). -/
def Subst.apply (σ : Subst) (t : Term) : Term := t.app (fun v => σ.lookup v) []

def Subst.applyT (σ : Subst) (t : Triple) : Triple := (σ.apply t.1, σ.apply t.2.1, σ.apply t.2.2)

mutual
/-- Matching a pattern against a value: variables in `pv` are bindable; all solutions (graph
terms are matched as sets). -/
def matchT (pv : List Var) (σ : Subst) : Term → Term → List Subst
  | .var v, t =>
      if pv.contains v then
        match σ.lookup v with
        | some u => if u == t then [σ] else []
        | none => [(v, t) :: σ]
      else if t == .var v then [σ] else []
  | .list xs, .list ys => matchL pv σ xs ys
  | .graph U E F, .graph U' E' F' =>
      if U.length = U'.length && E.length = E'.length && F.length = F'.length then
        matchSet (pv ++ U ++ E) σ F F'
      else []
  | .iri a, t => if t == .iri a then [σ] else []
  | .lit a, t => if t == .lit a then [σ] else []
  | .list _, _ => []
  | .graph .., _ => []
def matchL (pv : List Var) (σ : Subst) : List Term → List Term → List Subst
  | [], [] => [σ]
  | x :: xs, y :: ys => (matchT pv σ x y).flatMap fun σ' => matchL pv σ' xs ys
  | _, _ => []
def matchSet (pv : List Var) (σ : Subst) : List Triple → List Triple → List Subst
  | [], _ => [σ]
  | (s, p, o) :: ps, vs =>
      vs.flatMap fun v =>
        (matchT pv σ s v.1).flatMap fun σ1 =>
          (matchT pv σ1 p v.2.1).flatMap fun σ2 =>
            (matchT pv σ2 o v.2.2).flatMap fun σ3 => matchSet pv σ3 ps vs
end

/-- Matching a triple pattern against a statement. -/
def matchTriple (pv : List Var) (σ : Subst) (p v : Triple) : List Subst :=
  (matchT pv σ p.1 v.1).flatMap fun σ1 =>
    (matchT pv σ1 p.2.1 v.2.1).flatMap fun σ2 => matchT pv σ2 p.2.2 v.2.2

mutual
/-- Two-sided unification (no occurs check) for `log:notEqualTo` ("?c can be unified with :C"). -/
def unify (pv : List Var) (σ : Subst) : Term → Term → Option Subst
  | .var v, t =>
      if pv.contains v then
        match σ.lookup v with
        | some u => if u == t then some σ else none
        | none => some ((v, t) :: σ)
      else match t with
        | .var w => if v = w then some σ else if pv.contains w then some ((w, .var v) :: σ) else none
        | _ => none
  | t, .var w =>
      if pv.contains w then
        match σ.lookup w with
        | some u => if u == t then some σ else none
        | none => some ((w, t) :: σ)
      else none
  | .list xs, .list ys => unifyL pv σ xs ys
  | a, b => if a == b then some σ else none
def unifyL (pv : List Var) (σ : Subst) : List Term → List Term → Option Subst
  | [], [] => some σ
  | x :: xs, y :: ys => (unify pv σ x y).bind fun σ' => unifyL pv σ' xs ys
  | _, _ => none
end

/-- The variables of a term, including those quantified in nested graph terms. -/
def Term.allVars (t : Term) : List Var :=
  (t.cOcc.filterMap fun x => match x with | .var v => some v | _ => none).eraseDups

/-- The scope of a scoped builtin: "either a concretely stated N3 graph, or the reasoning scope
... If the scope is left open (that is, there is an unbound variable in the scope position), the
reasoning scope is assumed." -/
def scopeOf (facts : List Triple) : Term → List Triple
  | .graph _ _ F => F
  | _ => facts

/-- Statements of a graph term, with the graph's own quantified variables as pattern variables. -/
def clauseOf : Term → Option (List Var × List Triple)
  | .graph U E F => some (U ++ E, F)
  | _ => none

/-- A solver for nested clauses: statements, pattern variables, triple patterns; `none` when the
fuel is exhausted. -/
abbrev SubSolver := Option (List Triple → List Var → List Triple → List Subst)

/-- The theory-box statements of a builtin statement (`none`: not a builtin), with `sub` for the
clauses of the scoped builtins. -/
def builtinStatements (B : BParams) (sub : SubSolver) (facts : List Triple) (pv : List Var)
    (p : String) (s o : Term) : Option (List (Term × Term)) :=
  if p = logNS ++ "equalTo" then
    -- "true if and only if $s and $o are the same N3 term"; binds variables
    some (match unify pv [] s o with
      | some θ => [(θ.apply s, θ.apply s)]
      | none => [])
  else if p = logNS ++ "notEqualTo" then
    -- `$s+ log:notEqualTo $o+`: "true if and only if $s and $o are _not_ the same N3 term"
    some (if Mode.ok .inBound s && Mode.ok .inBound o && (unify pv [] s o).isNone then [(s, o)] else [])
  else if p = logNS ++ "includes" || p = logNS ++ "notIncludes" then
    match sub, clauseOf o with
    | some solveSub, some (qv, F) =>
        let sols := solveSub (scopeOf facts s) (pv ++ qv ++ o.allVars) F
        if p = logNS ++ "includes" then some (sols.map fun θ => (s, θ.apply o))
        else some (if sols.isEmpty then [(s, o)] else [])
    | _, _ => some []
  else if p = logNS ++ "collectAllIn" then
    match sub, s with
    | some solveSub, .list [tmpl, clause, res] =>
        match clauseOf clause with
        | some (qv, F) =>
            let sols := solveSub (scopeOf facts o) (pv ++ qv ++ clause.allVars) F
            let coll := Term.list (sols.map fun θ => θ.apply tmpl).eraseDups
            some (if matchesPat res coll then [(.list [tmpl, clause, coll], o)] else [])
        | none => some []
    | _, _ => some []
  else if p = logNS ++ "forAllIn" then
    match sub, s with
    | some solveSub, .list [c1, c2] =>
        match clauseOf c1, clauseOf c2 with
        | some (q1, F1), some (q2, F2) =>
            let sc := scopeOf facts o
            let sols := solveSub sc (pv ++ q1 ++ c1.allVars) F1
            let ok := sols.all fun θ =>
              !(solveSub sc (pv ++ q2 ++ (θ.apply c2).allVars) (F2.map θ.applyT)).isEmpty
            some (if ok then [(s, o)] else [])
        | _, _ => some []
    | _, _ => some []
  else
    match (basicBuiltins B).lookup p with
    | some b => some (withModes p b s o)
    | none => none

/-- Evaluate a premise (a list of triple patterns) left to right against `facts`, answering
builtin statements with the builtins. -/
def solveWith (B : BParams) (sub : SubSolver) (facts : List Triple) (pv : List Var) (σ : Subst) :
    List Triple → List Subst
  | [] => [σ]
  | t :: ts =>
      let t' := σ.applyT t
      let here : List Subst := match t'.2.1 with
        | .iri p =>
            match builtinStatements B sub facts pv p t'.1 t'.2.2 with
            | some stmts => stmts.flatMap fun (s', o') =>
                (matchT pv σ t'.1 s').flatMap fun σ1 => matchT pv σ1 t'.2.2 o'
            | none => facts.flatMap fun f => matchTriple pv σ t' f
        | _ => facts.flatMap fun f => matchTriple pv σ t' f
      here.flatMap fun σ' => solveWith B sub facts pv σ' ts

/-- The solver with `depth` levels of nested clauses. -/
def solve (B : BParams) : Nat → List Triple → List Var → Subst → List Triple → List Subst
  | 0, facts, pv, σ, ts => solveWith B none facts pv σ ts
  | d + 1, facts, pv, σ, ts =>
      solveWith B (some fun facts' pv' F => solve B d facts' pv' [] F) facts pv σ ts

/-! ## Rules and forward chaining -/

/-- A rule: pattern variables, premise, conclusion, existentials of the conclusion. -/
structure Rule where
  pv : List Var
  premise : List Triple
  concl : List Triple
  conclE : List Var

/-- The rules of a graph: `<G1> log:implies <G2>` and `<G1> log:impliedBy <G2>` at the top
level. -/
def rulesOf (G : Graph) : List Rule :=
  G.F.filterMap fun t => match t with
    | (.graph _ E1 F1, p, .graph _ E2 F2) =>
        if p == logImplies then some ⟨G.U ++ E1, F1, F2, E2⟩
        else if p == logImpliedBy then some ⟨G.U ++ E2, F2, F1, E1⟩
        else none
    | _ => none

/-- Conclusion instance of one firing: existentials of the conclusion become fresh variables. -/
def instantiate (r : Rule) (σ : Subst) (k : Nat) : List Triple :=
  let ren : Subst := r.conclE.zipIdx.map fun (v, i) => (v, .var ("_:sk" ++ toString k ++ "_" ++ toString i))
  r.concl.map (Subst.applyT (ren ++ σ))

/-- One round: every rule against the current statements; new statements are appended.  A rule
fires at most once per binding of its pattern variables (`fired`). -/
def round (B : BParams) (depth : Nat) (rules : List Rule)
    (st : List Triple × Nat × List (Nat × Subst)) : List Triple × Nat × List (Nat × Subst) :=
  rules.zipIdx.foldl (fun acc (r, ri) =>
    (solve B depth acc.1 r.pv [] r.premise).foldl (fun acc' σ =>
      let σ' := σ.filter fun b => r.pv.contains b.1
      if acc'.2.2.contains (ri, σ') then acc'
      else
        let inst := instantiate r σ' acc'.2.1
        let new := inst.filter fun t => !acc'.1.contains t
        (acc'.1 ++ new, acc'.2.1 + 1, (ri, σ') :: acc'.2.2)) acc) st

/-- Forward chaining to a fixpoint ("until no more N3 rules can be fired"), at most `rounds`
rounds. -/
def forward (B : BParams) (depth : Nat) (rules : List Rule) :
    Nat → List Triple × Nat × List (Nat × Subst) → List Triple
  | 0, st => st.1
  | n + 1, st =>
      let st' := round B depth rules st
      if st'.1.length = st.1.length then st'.1 else forward B depth rules n st'

/-- The statements derivable from a graph (its triples, then rule conclusions). -/
def closure (B : BParams) (G : Graph) (rounds : Nat := 8) (depth : Nat := 3) : List Triple :=
  forward B depth (rulesOf G) rounds (G.F, 0, [])

/-- `log:conclusion`: "$o is the set of conclusions which can be drawn from $s (deductive
closure), by applying any rules it contains to the data it contains". -/
def bLogConclusion (B : BParams) : Builtin := fun s _ =>
  match s with
  | .graph U E F => [(s, .graph U E (closure B ⟨U, E, F⟩))]
  | _ => []

/-- Insertion of a keyed entry into a list sorted by key. -/
def insKey (e : String × String) : List (String × String) → List (String × String)
  | [] => [e]
  | x :: xs => if strLt x.1 e.1 then x :: insKey e xs else e :: x :: xs

/-- Insertion sort by key (stable for equal keys up to reversal; structural, so the kernel can
evaluate it). -/
def insSort : List (String × String) → List (String × String)
  | [] => []
  | x :: xs => insKey x (insSort xs)

/-- `log:outputString`: "The N3 reasoner will print the object strings in the order of the
subject keys" (keys compared as strings of their text; the report leaves the rest to the
reasoner). -/
def outputStrings (facts : List Triple) : List String :=
  let key : Term → String := fun t => match t with
    | .iri i => i | .lit l => l.lex | .var v => v | _ => ""
  let entries := facts.filterMap fun t =>
    if t.2.1 == .iri (logNS ++ "outputString") then
      match t.2.2 with | .lit l => some (key t.1, l.lex) | _ => none
    else none
  (insSort entries).map (·.2)

/-! ## Checks: the Language report's rule examples (parsed from N3 text) -/

/-- Closure of a document text. -/
def closureOf (s : String) (rounds : Nat := 6) : List Triple :=
  match toAbstract testParams (cps (pfx ++ s)) with
  | .ok G => closure testB G rounds
  | .error _ => []

def mathP : String := "@prefix math: <http://www.w3.org/2000/10/swap/math#> . "
def listP : String := "@prefix list: <http://www.w3.org/2000/10/swap/list#> . "
def stringP : String := "@prefix string: <http://www.w3.org/2000/10/swap/string#> . "
def logP : String := "@prefix log: <http://www.w3.org/2000/10/swap/log#> . "

/-- "Rule Variables": with `:spiderman a :SuperHero .` the rule `{ ?x a :SuperHero } => { ?x a
:Imaginary }` infers `:spiderman a :Imaginary`. -/
theorem rule_variables_example :
    (closureOf ":spiderman a :SuperHero . { ?x a :SuperHero } => { ?x a :Imaginary } .").contains
      (ex "spiderman", rdfType, ex "Imaginary") = true := by
  decide +kernel

/-- "Rule Chaining": the third rule fires on the first rule's conclusion:
`:44th :suitable-observer :spiderman`. -/
theorem rule_chaining_example :
    let c := closureOf (":spiderman a :WebSlinger . :44th :traffic :heavy . " ++
      "{ ?slinger a :WebSlinger } => { ?slinger :locomotion :flying } . " ++
      "{ ?heli a :Helicopter } => { ?heli :locomotion :flying } . " ++
      "{ ?flyer :locomotion :flying . ?street :traffic :heavy } => { ?street :suitable-observer ?flyer } .")
    c.contains (ex "spiderman", ex "locomotion", ex "flying") = true ∧
    c.contains (ex "44th", ex "suitable-observer", ex "spiderman") = true := by
  decide +kernel

/-- The backward-chaining version ("the following is equivalent to the prior example") gives the
same conclusion when `<=` rules are used from right to left. -/
theorem backward_rules_example :
    (closureOf (":spiderman a :WebSlinger . :44th :traffic :heavy . " ++
      "{ ?slinger :locomotion :flying } <= { ?slinger a :WebSlinger } . " ++
      "{ ?heli :locomotion :flying } <= { ?heli a :Helicopter } . " ++
      "{ ?flyer :locomotion :flying . ?street :traffic :heavy } => { ?street :suitable-observer ?flyer } .")).contains
      (ex "44th", ex "suitable-observer", ex "spiderman") = true := by
  decide +kernel

/-- "Simple Builtins": `( ?cm 100 ) math:quotient ?m` on `:spiderman :heightInCm 180`. -/
theorem quotient_rule_example :
    (closureOf (mathP ++ ":spiderman :heightInCm 180 . { ?person :heightInCm ?cm . ( ?cm 100 ) math:quotient ?m . } => { ?person :heightInMeter ?m } .")).contains
      (ex "spiderman", ex "heightInMeter", .lit ⟨"1.8", xsdDecimal, none⟩) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
