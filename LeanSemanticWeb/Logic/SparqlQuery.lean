/-!
  LeanSemanticWeb.Logic.SparqlQuery

  Audit of the W3C SPARQL 1.1 Query Language, Section 18 ("Definition of SPARQL"),
  https://www.w3.org/TR/sparql11-query/ (Recommendation, 21 March 2013), with
  cross-checks against the SPARQL 1.2 Query Language Working Draft of 1 December 2026
  (https://www.w3.org/TR/sparql12-query/).

  What is modelled (transcribed from Sections 18.3, 18.5, 18.6):
  * RDF terms, query variables, solution mappings (partial functions V -> RDF-T),
    compatibility, merge;
  * multisets of solution mappings, represented as lists (card[Ω](μ) = count of μ);
  * basic graph pattern matching with RDF instance mappings for blank nodes
    (Section 18.3.1), with multiplicity = number of distinct instance mappings σ;
  * the algebra operators Join, LeftJoin (Filter(Join) ∪ Diff), Filter, Union, Minus,
    Extend, inline data (VALUES), Project (sub-SELECT), and the SPARQL 1.2 symbol
    ContextSolution;
  * FILTER expressions with errors and effective boolean value, BOUND, equality, NOT,
    and EXISTS, under two semantics:
      - `Sem.v11`: SPARQL 1.1 Section 18.6, exists(P) is true iff
        eval(D(G), substitute(P, μ)) is non-empty;
      - `Sem.v12`: SPARQL 1.2 WD Section 17.4.1.4 / 18.6.2, exists evaluates the
        translated pattern with the context mapping μctx = μ, every group graph pattern
        translating to `Join(ContextSolution, ...)`.

  Global modelling simplifications (each also repeated near its definition):
  * At most `NV = 4` query variables (numbered 0..3); a solution mapping is a list of
    length NV whose i-th entry is the binding of variable i (`none` = unbound).
  * Literals are opaque identifiers `lit n`; two literals are equal iff same identifier,
    i.e. we work over a single datatype with identity as value equality. No arithmetic;
    witnesses that use `2*?v` in the specification use `?v`, which does not change the
    phenomenon (only whether the expression errors on an unbound variable matters).
  * EBV: booleans have their own value; any RDF term has EBV error (enough for all
    witnesses, which only test boolean results of =, BOUND, NOT and EXISTS).
  * Dataset = the default graph only (no GRAPH); the scoping graph is taken to be the
    active graph itself (the renaming of blank nodes in 18.3.2 does not affect any
    witness here, see the comment at `w_bnode`).
  * Evaluation is fuel-bounded because substitution (1.1 EXISTS) does not decrease the
    syntax tree; every theorem uses enough fuel and the result `noFuel` never occurs in
    a stated result.
  * Legality of queries (scope rules) is not modelled: theorems about W4/W5 are conditional
    on the query being accepted.
  * Order of solutions in a list is not significant (multisets); stated results are the
    lists the evaluator produces.

  Zero `sorry`, zero `axiom`, zero `native_decide`; core Lean 4 only.
-/

namespace LeanSemanticWeb.Logic.SparqlQuery

/-! ## 1. RDF terms, variables, solution mappings (Sections 18.1.1, 18.1.4, 18.1.8, 18.3) -/

/-- RDF-T = I ∪ RDF-L ∪ RDF-B (18.1.1). Terms are identified by numbers. -/
inductive Term where
  | iri (n : Nat)
  | lit (n : Nat)
  | bnode (n : Nat)
  deriving DecidableEq, Repr

/-- A position that may hold a variable or an RDF term. The algebra of Section 18 has
    positions that admit only variables (the target of Extend, VALUES variable lists,
    projection lists, the argument of BOUND); we still allow `term` there so that the
    result of `substitute` (18.6), which replaces variables by terms everywhere, can be
    represented and then checked by `wfP`. -/
inductive VT where
  | var (v : Nat)
  | term (t : Term)
  deriving DecidableEq, Repr

abbrev Triple := Term × Term × Term
/-- An RDF graph: a finite list of triples. -/
abbrev Graph := List Triple

/-- Number of query variables in the model. -/
def NV : Nat := 4

/-- A solution mapping μ : V ⇀ RDF-T, stored as a list of length NV
    (entry i = μ(?i), `none` = i ∉ dom(μ)). -/
abbrev Mu := List (Option Term)

/-- μ0, the mapping with empty domain (18.3). -/
def mu0 : Mu := List.replicate NV none

def getV : Mu → Nat → Option Term
  | [], _ => none
  | a :: _, 0 => a
  | _ :: as, n + 1 => getV as n

def setV : Mu → Nat → Term → Mu
  | [], _, _ => []
  | _ :: as, 0, t => some t :: as
  | a :: as, n + 1, t => a :: setV as n t

/-- Per-variable agreement used by compatibility (18.3, "Compatible Mappings"). -/
def agree : Option Term → Option Term → Bool
  | some x, some y => decide (x = y)
  | _, _ => true

/-- μ1 and μ2 are compatible iff they agree on every variable in both domains. -/
def compat : Mu → Mu → Bool
  | a :: as, b :: bs => agree a b && compat as bs
  | _, _ => true

def oplus : Option Term → Option Term → Option Term
  | some x, _ => some x
  | none, y => y

/-- merge(μ1, μ2) = μ1 ∪ μ2 (meaningful when compatible). -/
def merge : Mu → Mu → Mu
  | [], m => m
  | a :: as, [] => a :: as
  | a :: as, b :: bs => oplus a b :: merge as bs

/-- dom(μ1) ∩ dom(μ2) = ∅. -/
def disjointDom : Mu → Mu → Bool
  | some _ :: _, some _ :: _ => false
  | _ :: as, _ :: bs => disjointDom as bs
  | _, _ => true

/-! ## 2. Multiset operators (Section 18.5) on plain lists -/

/-- Join(Ω1, Ω2) = { merge(μ1, μ2) | μ1 ∈ Ω1, μ2 ∈ Ω2, compatible }, with
    card = sum over pairs of products (one list entry per pair). -/
def joinL (Ω1 Ω2 : List Mu) : List Mu :=
  Ω1.flatMap fun μ1 => Ω2.filterMap fun μ2 => if compat μ1 μ2 then some (merge μ1 μ2) else none

/-- Minus(Ω1, Ω2) = { μ ∈ Ω1 | ∀ μ' ∈ Ω2, μ, μ' not compatible or dom disjoint }. -/
def minusL (Ω1 Ω2 : List Mu) : List Mu :=
  Ω1.filter fun μ => Ω2.all fun μ' => !compat μ μ' || disjointDom μ μ'

/-- dom(μ) ∩ dom(μ') ∩ vs = ∅. -/
def disjointOn (vs : List Nat) (μ μ' : Mu) : Bool :=
  vs.all fun v => (getV μ v).isNone || (getV μ' v).isNone

/-- Repaired Minus (#441 proposal): disjointness restricted to the variables `vs`. -/
def minusOnL (vs : List Nat) (Ω1 Ω2 : List Mu) : List Mu :=
  Ω1.filter fun μ => Ω2.all fun μ' => !compat μ μ' || disjointOn vs μ μ'

/-- Filter(Join(Ω1,Ω2)) part of LeftJoin, for an abstract test `f` ("expr(μ) has EBV true").
    `f` is a function of the mapping only: in 18.5, expr(μ) depends on μ (and the fixed
    dataset/active graph) and on nothing else. -/
def filterJoin (f : Mu → Bool) (Ω1 Ω2 : List Mu) : List Mu :=
  (joinL Ω1 Ω2).filter f

/-- Diff(Ω1, Ω2, expr) (18.5): μ ∈ Ω1 such that every μ' ∈ Ω2 is incompatible or gives a
    merge whose expr is not EBV-true (reading of errata-query-12 / SPARQL 1.2). -/
def diffL (f : Mu → Bool) (Ω1 Ω2 : List Mu) : List Mu :=
  Ω1.filter fun μ => Ω2.all fun μ' => !compat μ μ' || !f (merge μ μ')

/-- LeftJoin(Ω1, Ω2, expr) = Filter(expr, Join(Ω1, Ω2)) ∪ Diff(Ω1, Ω2, expr). -/
def leftJoinL (f : Mu → Bool) (Ω1 Ω2 : List Mu) : List Mu :=
  filterJoin f Ω1 Ω2 ++ diffL f Ω1 Ω2

/-- The "Written in full" expansion of LeftJoin printed in SPARQL 1.1, Section 18.5,
    transcribed literally (third set uses ∃ ... is false). -/
def leftJoinFull (f : Mu → Bool) (Ω1 Ω2 : List Mu) : List Mu :=
  filterJoin f Ω1 Ω2
  ++ Ω1.filter (fun μ1 => Ω2.all (fun μ2 => !compat μ1 μ2) || Ω2.isEmpty)
  ++ Ω1.filter (fun μ1 => Ω2.any (fun μ2 => compat μ1 μ2 && !f (merge μ1 μ2)))

/-! ## 3. Algebra syntax with FILTER expressions (Sections 17, 18.2, 18.5, 18.6) -/

mutual
/-- FILTER expressions (fragment). `vt` is a variable or constant. -/
inductive Expr where
  | vt (x : VT)
  | eq (a b : Expr)
  | bound (x : VT)
  | not (a : Expr)
  | exists (p : Pat)

/-- Algebra expressions (fragment of the symbols listed in 18.2 plus SPARQL 1.2's
    ContextSolution). `values` is inline data (one row per list, `none` = UNDEF);
    `project a xs` stands for ToMultiSet(Project(ToList(a), xs)) (a sub-SELECT). -/
inductive Pat where
  | bgp (tps : List (VT × VT × VT))
  | join (a b : Pat)
  | leftJoin (a b : Pat) (e : Expr)
  | filter (e : Expr) (a : Pat)
  | union (a b : Pat)
  | minus (a b : Pat)
  /-- REPAIR of SPARQLQUERY-7 (proposal in w3c/sparql-query#441): Minus whose
      disjoint-domain test only looks at the variables `vs` in-scope in the right operand. -/
  | minusOn (a b : Pat) (vs : List Nat)
  | extend (a : Pat) (x : VT) (e : Expr)
  | values (xs : List VT) (rows : List (List (Option Term)))
  | project (a : Pat) (xs : List VT)
  | ctx
end

/-- The empty basic graph pattern Z (18.1.6). -/
def Z : Pat := .bgp []

/-! ### Well-formedness of algebra expressions
  Positions that the algebra (and the grammar) admit only variables in:
  the variable of Extend (`BIND(expr AS ?v)`, `SELECT (expr AS ?v)`), the variables of
  VALUES, the projection list, the argument of BOUND; and triple patterns are members of
  (RDF-T ∪ V) × (I ∪ V) × (RDF-T ∪ V) (18.1.5), so the predicate is an IRI or a variable. -/

def isVar : VT → Bool
  | .var _ => true
  | _ => false

def predOK : VT → Bool
  | .var _ => true
  | .term (.iri _) => true
  | _ => false

mutual
def wfE : Expr → Bool
  | .vt _ => true
  | .eq a b => wfE a && wfE b
  | .bound x => isVar x
  | .not a => wfE a
  | .exists p => wfP p

def wfP : Pat → Bool
  | .bgp tps => tps.all fun tp => predOK tp.2.1
  | .join a b => wfP a && wfP b
  | .leftJoin a b e => wfP a && wfP b && wfE e
  | .filter e a => wfE e && wfP a
  | .union a b => wfP a && wfP b
  | .minus a b => wfP a && wfP b
  | .minusOn a b _ => wfP a && wfP b
  | .extend a x e => wfP a && isVar x && wfE e
  | .values xs _ => xs.all isVar
  | .project a xs => wfP a && xs.all isVar
  | .ctx => true
end

/-! ### substitute (SPARQL 1.1, 18.6)
  "substitute(pattern, μ) = the pattern formed by replacing every occurrence of a variable
   v in pattern by μ(v) for each v in dom(μ)" — transcribed literally: every occurrence,
  in every position, including nested EXISTS. -/

def substVT (μ : Mu) : VT → VT
  | .var v => match getV μ v with
    | some t => .term t
    | none => .var v
  | x => x

mutual
def substE (μ : Mu) : Expr → Expr
  | .vt x => .vt (substVT μ x)
  | .eq a b => .eq (substE μ a) (substE μ b)
  | .bound x => .bound (substVT μ x)
  | .not a => .not (substE μ a)
  | .exists p => .exists (substP μ p)

def substP (μ : Mu) : Pat → Pat
  | .bgp tps => .bgp (tps.map fun tp => (substVT μ tp.1, substVT μ tp.2.1, substVT μ tp.2.2))
  | .join a b => .join (substP μ a) (substP μ b)
  | .leftJoin a b e => .leftJoin (substP μ a) (substP μ b) (substE μ e)
  | .filter e a => .filter (substE μ e) (substP μ a)
  | .union a b => .union (substP μ a) (substP μ b)
  | .minus a b => .minus (substP μ a) (substP μ b)
  | .minusOn a b vs => .minusOn (substP μ a) (substP μ b) vs
  | .extend a x e => .extend (substP μ a) (substVT μ x) (substE μ e)
  | .values xs rows => .values (xs.map (substVT μ)) rows
  | .project a xs => .project (substP μ a) (xs.map (substVT μ))
  | .ctx => .ctx
end

/-! ### Basic graph pattern matching (18.3.1)
  μ is a solution iff there is a pattern instance mapping P = μ∘σ (σ an RDF instance
  mapping on the blank nodes of the BGP) with P(BGP) ⊆ G; card[Ω](μ) = number of distinct σ.
  We enumerate all assignments of graph terms to the "slots" (distinct variables and
  distinct blank nodes of the BGP). Each satisfying assignment is one (μ, σ) pair; listing
  its μ-part once per assignment gives exactly the specified multiplicity.
  Gap: σ ranges over functions on the blank nodes occurring in the BGP (the standard
  reading; instance mappings that differ only outside the BGP are not counted). -/

inductive Slot where
  | v (n : Nat)
  | b (n : Nat)
  deriving DecidableEq

def memB {α} [DecidableEq α] (a : α) : List α → Bool
  | [] => false
  | x :: xs => decide (a = x) || memB a xs

def dedup {α} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if memB a as then dedup as else a :: dedup as

def slotOf : VT → Option Slot
  | .var n => some (.v n)
  | .term (.bnode n) => some (.b n)
  | .term _ => none

def lookupS : List Slot → List Term → Slot → Option Term
  | s :: ss, t :: ts, x => if s = x then some t else lookupS ss ts x
  | _, _, _ => none

def inst (ss : List Slot) (asg : List Term) : VT → Option Term
  | .var n => lookupS ss asg (.v n)
  | .term (.bnode n) => lookupS ss asg (.b n)
  | .term t => some t

def matchTP (G : Graph) (ss : List Slot) (asg : List Term) (tp : VT × VT × VT) : Bool :=
  match inst ss asg tp.1, inst ss asg tp.2.1, inst ss asg tp.2.2 with
  | some s, some p, some o => memB (s, p, o) G
  | _, _, _ => false

def allAssign (cands : List Term) : Nat → List (List Term)
  | 0 => [[]]
  | n + 1 => cands.flatMap fun t => (allAssign cands n).map (t :: ·)

def graphTerms (G : Graph) : List Term :=
  dedup (G.flatMap fun tr => [tr.1, tr.2.1, tr.2.2])

def evalBGP (G : Graph) (tps : List (VT × VT × VT)) : List Mu :=
  let ss := dedup (tps.flatMap fun tp => [tp.1, tp.2.1, tp.2.2].filterMap slotOf)
  ((allAssign (graphTerms G) ss.length).filter fun asg => tps.all (matchTP G ss asg)).map
    fun asg => (List.range NV).map fun i => lookupS ss asg (.v i)

/-! ### Values, results, evaluation -/

/-- Values of expressions: an error, a boolean, or an RDF term. -/
inductive Val where
  | err
  | bool (b : Bool)
  | term (t : Term)
  deriving DecidableEq, Repr

/-- Effective boolean value (17.2.2), simplified: booleans only; terms → error. -/
def ebv : Val → Option Bool
  | .bool b => some b
  | _ => none

/-- Outcome of evaluating an algebra expression: a multiset, or one of three failures:
    `illFormed` = the expression is not a well-formed algebra expression (e.g. Extend whose
    target is an RDF term), `undefined` = an operator applied where the specification
    says it is undefined ("Extend is undefined when var in dom(μ)"), `noFuel`. -/
inductive Out (α : Type) where
  | ok (a : α)
  | illFormed
  | undefined
  | noFuel
  deriving DecidableEq, Repr

def mapOut {β : Type} (f : Mu → Out β) : List Mu → Out (List β)
  | [] => .ok []
  | μ :: ms =>
    match f μ, mapOut f ms with
    | .ok b, .ok bs => .ok (b :: bs)
    | .illFormed, _ => .illFormed
    | .undefined, _ => .undefined
    | .noFuel, _ => .noFuel
    | .ok _, .illFormed => .illFormed
    | .ok _, .undefined => .undefined
    | .ok _, .noFuel => .noFuel

def bindOut {α β : Type} (x : Out α) (f : α → Out β) : Out β :=
  match x with
  | .ok a => f a
  | .illFormed => .illFormed
  | .undefined => .undefined
  | .noFuel => .noFuel

/-- LeftJoin with an Out-valued test, per 18.5: for each μ1, the merges with compatible μ2
    whose expr is EBV-true, plus μ1 itself if no compatible μ2 gives EBV-true (Diff). -/
def ljOut (t : Mu → Out Bool) : List Mu → List Mu → Out (List Mu)
  | [], _ => .ok []
  | μ1 :: rest, Ω2 =>
    let ms := (Ω2.filter (compat μ1)).map (merge μ1)
    bindOut (mapOut t ms) fun bs =>
    bindOut (ljOut t rest Ω2) fun r =>
      .ok (((ms.zip bs).filterMap fun mb => if mb.2 then some mb.1 else none)
            ++ (if bs.any id then [] else [μ1]) ++ r)

def restrict (xs : List Nat) (μ : Mu) : Mu :=
  (List.range NV).map fun i => if memB i xs then getV μ i else none

def varsOf : List VT → Option (List Nat)
  | [] => some []
  | .var v :: r => (varsOf r).map (v :: ·)
  | .term _ :: _ => none

def rowToMu : List Nat → List (Option Term) → Mu
  | v :: vs, some t :: ts => setV (rowToMu vs ts) v t
  | _ :: vs, none :: ts => rowToMu vs ts
  | _, _ => mu0

def boolTerm (b : Bool) : Term := .lit (if b then 1 else 0)

/-- Which definition of EXISTS is used. -/
inductive Sem where
  | v11  -- SPARQL 1.1, 18.6: eval(D(G), substitute(P, μ)) non-empty
  | v12  -- SPARQL 1.2 WD: eval(D(G), P, μctx := μ) non-empty
  deriving DecidableEq

mutual
/-- expr(μ) (17, 18.1.8). SPARQL errors are the value `Val.err`; `Out` failures come only
    from evaluating an EXISTS pattern that is ill-formed or undefined. -/
def evalE (fuel : Nat) (G : Graph) (sem : Sem) (μ : Mu) : Expr → Out Val
  | .vt (.var v) => .ok (match getV μ v with | some t => .term t | none => .err)
  | .vt (.term t) => .ok (.term t)
  | .eq a b =>
    match fuel with
    | 0 => .noFuel
    | n + 1 =>
      bindOut (evalE n G sem μ a) fun va =>
      bindOut (evalE n G sem μ b) fun vb =>
        .ok (match va, vb with
          | .term x, .term y => .bool (decide (x = y))
          | .bool x, .bool y => .bool (decide (x = y))
          | _, _ => .err)
  | .bound (.var v) => .ok (.bool (getV μ v).isSome)
  | .bound (.term _) => .illFormed
  | .not a =>
    match fuel with
    | 0 => .noFuel
    | n + 1 => bindOut (evalE n G sem μ a) fun va =>
        .ok (match ebv va with | some b => .bool (!b) | none => .err)
  | .exists p =>
    match fuel with
    | 0 => .noFuel
    | n + 1 =>
      match sem with
      | .v11 => bindOut (evalP n G sem mu0 (substP μ p)) fun l => .ok (.bool !l.isEmpty)
      | .v12 => bindOut (evalP n G sem μ p) fun l => .ok (.bool !l.isEmpty)

/-- eval(D(G), P) (18.6); `ctx` is the SPARQL 1.2 context mapping μctx. -/
def evalP (fuel : Nat) (G : Graph) (sem : Sem) (ctx : Mu) : Pat → Out (List Mu)
  | p =>
    match fuel with
    | 0 => .noFuel
    | n + 1 =>
      match p with
      | .bgp tps => .ok (evalBGP G tps)
      | .ctx => .ok [ctx]
      | .join a b =>
        bindOut (evalP n G sem ctx a) fun A => bindOut (evalP n G sem ctx b) fun B =>
          .ok (joinL A B)
      | .union a b =>
        bindOut (evalP n G sem ctx a) fun A => bindOut (evalP n G sem ctx b) fun B =>
          .ok (A ++ B)
      | .minus a b =>
        bindOut (evalP n G sem ctx a) fun A => bindOut (evalP n G sem ctx b) fun B =>
          .ok (minusL A B)
      | .minusOn a b vs =>
        bindOut (evalP n G sem ctx a) fun A => bindOut (evalP n G sem ctx b) fun B =>
          .ok (minusOnL vs A B)
      | .filter e a =>
        bindOut (evalP n G sem ctx a) fun A =>
        bindOut (mapOut (fun μ => bindOut (evalE n G sem μ e) fun v => .ok (ebv v == some true)) A)
          fun bs => .ok (((A.zip bs).filter (·.2)).map (·.1))
      | .leftJoin a b e =>
        bindOut (evalP n G sem ctx a) fun A => bindOut (evalP n G sem ctx b) fun B =>
          ljOut (fun μ => bindOut (evalE n G sem μ e) fun v => .ok (ebv v == some true)) A B
      | .extend a x e =>
        match x with
        | .term _ => .illFormed
        | .var v =>
          bindOut (evalP n G sem ctx a) fun A =>
            mapOut (fun μ =>
              match getV μ v with
              | some _ => .undefined  -- "Extend is undefined when var in dom(μ)"
              | none => bindOut (evalE n G sem μ e) fun val =>
                  match val with
                  | .term t => .ok (setV μ v t)
                  | .bool b => .ok (setV μ v (boolTerm b))
                  | .err => .ok μ) A
      | .values xs rows =>
        match varsOf xs with
        | none => .illFormed
        | some vs => .ok (rows.map (rowToMu vs))
      | .project a xs =>
        match varsOf xs with
        | none => .illFormed
        | some vs => bindOut (evalP n G sem ctx a) fun A => .ok (A.map (restrict vs))
end

/-- Top-level evaluation: μctx is initially μ0 (SPARQL 1.2, 18.6.2). -/
def run (G : Graph) (sem : Sem) (p : Pat) : Out (List Mu) := evalP 40 G sem mu0 p


/-! ## 4. Generic results: identities the specification states, proved -/

theorem agree_self (x : Option Term) : agree x x = true := by
  cases x <;> simp [agree]

theorem oplus_none_right (x : Option Term) : oplus x none = x := by
  cases x <;> rfl

theorem merge_self (b : Mu) : merge b b = b := by
  induction b with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [merge, oplus, ih]

theorem compat_self (b : Mu) : compat b b = true := by
  induction b with
  | nil => rfl
  | cons x xs ih => simp [compat, agree_self, ih]

theorem merge_replicate_left (n : Nat) (m : Mu) (h : m.length = n) :
    merge (List.replicate n none) m = m := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [merge]
  | succ k ih =>
    cases m with
    | nil => simp at h
    | cons b bs =>
      simp at h
      simp [List.replicate, merge, oplus, ih bs h]

theorem compat_replicate_left (n : Nat) (m : Mu) : compat (List.replicate n none) m = true := by
  induction n generalizing m with
  | zero => simp [compat]
  | succ k ih =>
    cases m with
    | nil => simp [List.replicate, compat]
    | cons b bs => simp [List.replicate, compat, agree, ih]

theorem merge_replicate_right (n : Nat) (m : Mu) (h : m.length = n) :
    merge m (List.replicate n none) = m := by
  induction m generalizing n with
  | nil => cases n <;> simp_all [merge]
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ k =>
      simp at h
      simp [List.replicate, merge, oplus_none_right, ih k h]

theorem compat_replicate_right (n : Nat) (m : Mu) : compat m (List.replicate n none) = true := by
  induction m generalizing n with
  | nil => simp [compat]
  | cons a as ih =>
    cases n with
    | zero => simp [compat]
    | succ k => cases a <;> simp [List.replicate, compat, agree, ih]

theorem disjointDom_replicate_right (n : Nat) (m : Mu) :
    disjointDom m (List.replicate n none) = true := by
  induction m generalizing n with
  | nil => simp [disjointDom]
  | cons a as ih =>
    cases n with
    | zero => cases a <;> simp [disjointDom]
    | succ k => cases a <;> simp [List.replicate, disjointDom, ih]

/-- 18.3: "Ω0 ... This is the join identity" and 18.2.2.8: "The empty graph pattern Z is
    the identity for join" — left identity, as an equality of lists (hence of multisets,
    with every cardinality preserved). Hypothesis: all mappings have the common length NV. -/
theorem join_unit_left (Ω : List Mu) (h : ∀ μ ∈ Ω, μ.length = NV) : joinL [mu0] Ω = Ω := by
  simp only [joinL, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction Ω with
  | nil => rfl
  | cons μ rest ih =>
    have hμ : μ.length = NV := h μ (by simp)
    have hr : ∀ ν ∈ rest, ν.length = NV := fun ν hν => h ν (by simp [hν])
    simp [mu0, compat_replicate_left, merge_replicate_left NV μ hμ]
    simpa [mu0, compat_replicate_left] using ih hr

/-- Right identity of Join (the second simplification rule "Replace join(A, Z) by A"). -/
theorem join_unit_right (Ω : List Mu) (h : ∀ μ ∈ Ω, μ.length = NV) : joinL Ω [mu0] = Ω := by
  induction Ω with
  | nil => rfl
  | cons μ rest ih =>
    have hμ : μ.length = NV := h μ (by simp)
    have hr : ∀ ν ∈ rest, ν.length = NV := fun ν hν => h ν (by simp [hν])
    have := ih hr
    simp only [joinL] at this ⊢
    simp [List.flatMap_cons, mu0, compat_replicate_right, merge_replicate_right NV μ hμ]
    simpa [mu0, compat_replicate_right] using this

/-- The empty BGP evaluates to Ω0 = {μ0} on every graph (18.3.1, last sentence). -/
theorem evalBGP_empty (G : Graph) : evalBGP G [] = [mu0] := rfl

/-- 18.5, Minus: "P MINUS {} would otherwise be empty for any pattern P" — with the
    disjoint-domain clause, Minus(Ω, Ω0) = Ω for every Ω. -/
theorem minus_unit_right (Ω : List Mu) : minusL Ω [mu0] = Ω := by
  simp [minusL, mu0, disjointDom_replicate_right]

/-- ... and without the disjoint-domain clause Minus(Ω, Ω0) would indeed be empty. -/
theorem minus_without_disjoint_clause_empty (Ω : List Mu) :
    (Ω.filter fun μ => [mu0].all fun μ' => !compat μ μ') = [] := by
  simp [mu0, compat_replicate_right]

theorem merge_merge_right (a b : Mu) : merge (merge a b) b = merge a b := by
  induction a generalizing b with
  | nil => simp [merge, merge_self]
  | cons x xs ih =>
    cases b with
    | nil => simp [merge]
    | cons y ys => cases x <;> cases y <;> simp [merge, oplus, ih]

theorem compat_merge_right (a b : Mu) (h : compat a b = true) : compat (merge a b) b = true := by
  induction a generalizing b with
  | nil => simp [merge, compat_self]
  | cons x xs ih =>
    cases b with
    | nil => simp [merge, compat]
    | cons y ys =>
      simp [compat] at h
      obtain ⟨hxy, hr⟩ := h
      cases x <;> cases y <;> simp_all [merge, oplus, compat, agree]

/-- 18.5, LeftJoin: "As these are distinct, the cardinality of LeftJoin is cardinality of
    these individual components of the definition." For the normative definition
    Filter(expr, Join(Ω1, Ω2)) ∪ Diff(Ω1, Ω2, expr), no mapping occurs in both parts,
    for any test `f` that depends only on the mapping. CHECKED: holds. -/
theorem leftJoin_parts_disjoint (f : Mu → Bool) (Ω1 Ω2 : List Mu) (μ : Mu)
    (h1 : μ ∈ filterJoin f Ω1 Ω2) (h2 : μ ∈ diffL f Ω1 Ω2) : False := by
  simp only [filterJoin, diffL, joinL, List.mem_filter, List.mem_flatMap,
    List.mem_filterMap] at h1 h2
  obtain ⟨⟨μ1, _, μ2, hμ2, hif⟩, hf⟩ := h1
  obtain ⟨_, hall⟩ := h2
  rw [List.all_eq_true] at hall
  have key := hall μ2 hμ2
  by_cases hc : compat μ1 μ2 = true
  · simp [hc] at hif
    subst hif
    simp [compat_merge_right μ1 μ2 hc, merge_merge_right, hf] at key
  · simp [hc] at hif

/-- Corollary: cardinalities add (card[LeftJoin](μ) = card[Filter(Join)](μ) + card[Diff](μ)). -/
theorem leftJoin_card (f : Mu → Bool) (Ω1 Ω2 : List Mu) (μ : Mu) :
    (leftJoinL f Ω1 Ω2).count μ = (filterJoin f Ω1 Ω2).count μ + (diffL f Ω1 Ω2).count μ := by
  simp [leftJoinL, List.count_append]

/-! ## 5. Witnesses -/

def x0 : VT := .var 0
def x1 : VT := .var 1
def x2 : VT := .var 2
def x3 : VT := .var 3
def I (n : Nat) : VT := .term (.iri n)
def L (n : Nat) : VT := .term (.lit n)
/-- An expression with EBV true (used for the `true` of LeftJoin(…, true)). -/
def tt : Expr := .eq (.vt (I 0)) (.vt (I 0))

/-! ### W1. EXISTS: blank nodes substituted into BGPs act as variables
  (SPARQL EXISTS CG report, Issue 3; w3c/sparql-query#74).
  Data: `_:c :p :d . :e :q :b .`  (iri 1 = :p, 2 = :d, 3 = :e, 4 = :q, 5 = :b)
  Query: `SELECT ?x { ?x :p :d FILTER EXISTS { ?x :q :b } }`.
  1.1: substitute gives BGP(_:c :q :b); 18.3.1 maps the blank node _:c by an RDF instance
  mapping, so it matches `:e :q :b`: EXISTS is true and ?x = _:c is returned.
  Scoping graph (18.3.2): μ(?x) is a blank node of the scoping graph, which shares no
  blank nodes with the data; either way the substituted blank node is a pattern blank node
  and is existentially mapped, so taking the scoping graph to be G changes nothing. -/
def G1 : Graph := [(.bnode 0, .iri 1, .iri 2), (.iri 3, .iri 4, .iri 5)]
def Q1_11 : Pat := .filter (.exists (.bgp [(x0, I 4, I 5)])) (.bgp [(x0, I 1, I 2)])
/-- SPARQL 1.2 translation of the same query (each group starts with ContextSolution). -/
def Q1_12 : Pat :=
  .filter (.exists (.join .ctx (.bgp [(x0, I 4, I 5)]))) (.join .ctx (.bgp [(x0, I 1, I 2)]))

theorem w_bnode_substitute :
    substP [some (.bnode 0), none, none, none] (.bgp [(x0, I 4, I 5)])
      = .bgp [(.term (.bnode 0), I 4, I 5)] := rfl

theorem w_bnode_v11 : run G1 .v11 Q1_11 = .ok [[some (.bnode 0), none, none, none]] := by decide
theorem w_bnode_v12 : run G1 .v12 Q1_12 = .ok [] := by decide

/-! ### W2. EXISTS: substitution flips MINUS to its disjoint-domain case
  (CG report Issue 4; w3c/sparql-query#75).
  Data `:d :p :c`; query `SELECT ?x { ?x :p :c FILTER EXISTS { ?x :p :c MINUS { ?x :p :c } } }`.
  The inner pattern has no solutions at all, yet 1.1 EXISTS is true. -/
def G2 : Graph := [(.iri 3, .iri 1, .iri 2)]
def inner2 : Pat := .minus (.bgp [(x0, I 1, I 2)]) (.bgp [(x0, I 1, I 2)])
def Q2_11 : Pat := .filter (.exists inner2) (.bgp [(x0, I 1, I 2)])

theorem w_minus_inner_empty : run G2 .v11 inner2 = .ok [] := by decide
theorem w_minus_flip_v11 : run G2 .v11 Q2_11 = .ok [[some (.iri 3), none, none, none]] := by decide

/-! ### W3. SPARQL 1.2 WD: ContextSolution correlates both sides of MINUS inside EXISTS
  (w3c/sparql-query#441, open). Data `:a :p :o`.
  `SELECT * { ?0 :p ?1 FILTER NOT EXISTS { ?2 :p :o MINUS { ?3 :p :o } } }`
  The inner pattern alone is non-empty (MINUS with disjoint variables removes nothing),
  so NOT EXISTS should be false and the answer empty; under 1.2 both MINUS operands carry
  ?0, ?1 from the context, the RHS removes everything, and every row is returned. -/
def G3 : Graph := [(.iri 1, .iri 2, .iri 3)]
def inner3_12 : Pat := .minus (.join .ctx (.bgp [(x2, I 2, I 3)])) (.join .ctx (.bgp [(x3, I 2, I 3)]))
def Q3_12 : Pat := .filter (.not (.exists inner3_12)) (.join .ctx (.bgp [(x0, I 2, x1)]))
def Q3_11 : Pat :=
  .filter (.not (.exists (.minus (.bgp [(x2, I 2, I 3)]) (.bgp [(x3, I 2, I 3)])))) (.bgp [(x0, I 2, x1)])

theorem w_ctx_minus_inner_nonempty :
    run G3 .v12 inner3_12 = .ok [[none, none, some (.iri 1), none]] := by decide
theorem w_ctx_minus_v12 : run G3 .v12 Q3_12 = .ok [[some (.iri 1), some (.iri 3), none, none]] := by decide
theorem w_ctx_minus_v11 : run G3 .v11 Q3_11 = .ok [] := by decide

/-! ### W4. BIND inside EXISTS re-binding an outer variable
  Data `:a :p 2`. Query `SELECT * { ?0 :p ?1 FILTER EXISTS { BIND(1 AS ?1) } }`.
  The literal wording of 18.2.1 and 10.1 does not forbid this BIND (it is the first element
  of its group), but the editor states the intent that it is illegal (w3c/sparql-query#295),
  and the semantic definition of in-scope arguably forbids it in 1.2. The theorems below are
  CONDITIONAL on the query being accepted: the model cannot express legality.
  1.1: substitute(Extend(Z, ?1, 1), μ) = Extend(Z, 2, 1): not an algebra expression.
  1.2 WD: Extend(ContextSolution, ?1, 1) with μctx(?1) = 2: Extend is undefined. -/
def G4 : Graph := [(.iri 1, .iri 2, .lit 2)]
def inner4_11 : Pat := .extend Z x1 (.vt (L 1))
def Q4_11 : Pat := .filter (.exists inner4_11) (.bgp [(x0, I 2, x1)])
def Q4_12 : Pat := .filter (.exists (.extend .ctx x1 (.vt (L 1)))) (.join .ctx (.bgp [(x0, I 2, x1)]))

theorem w_bind_exists_wf_before : wfP Q4_11 = true := by decide
theorem w_bind_exists_wf_after :
    wfP (substP [some (.iri 1), some (.lit 2), none, none] inner4_11) = false := by decide
theorem w_bind_exists_v11 : run G4 .v11 Q4_11 = .illFormed := by decide
theorem w_bind_exists_v12 : run G4 .v12 Q4_12 = .undefined := by decide

/-- Other positions where 1.1 substitution yields a non-algebra term: VALUES variables,
    sub-SELECT projection variables, BOUND, and the predicate of a triple pattern (a literal
    substituted into (I ∪ V) position). -/
theorem w_substitute_illformed_positions :
    let μ : Mu := [some (.lit 7), none, none, none]
    wfP (.values [x0] [[some (.lit 7)]]) = true ∧ wfP (substP μ (.values [x0] [[some (.lit 7)]])) = false ∧
    wfP (.project (.bgp [(x0, I 1, x1)]) [x0]) = true ∧
      wfP (substP μ (.project (.bgp [(x0, I 1, x1)]) [x0])) = false ∧
    wfE (.bound x0) = true ∧ wfE (substE μ (.bound x0)) = false ∧
    wfP (.bgp [(x1, x0, x2)]) = true ∧ wfP (substP μ (.bgp [(x1, x0, x2)])) = false := by
  decide

/-! ### W5. Trailing VALUES and SELECT (expr AS ?v) on the same variable
  `SELECT (1 AS ?0) WHERE { } VALUES ?0 { 2 }` (any data).
  Legality is unclear in the text: the 18.2.4.4 check (VS = variables visible in the WHERE
  pattern, and PV) accepts it, while the general 18.2.1 sentence "The variable v must not be
  in-scope at the point of the (expr AS v) form" arguably rejects it. The model does not
  express legality; the theorems hold under the 18.2.4.4 reading: 18.2.4.3 joins VALUES
  *before* 18.2.4.4 adds Extend, giving
  Extend(Join(Z, ToMultiSet(data)), ?0, 1): Extend undefined. The order intended by the
  editors (w3c/sparql-query#215, VALUES joined last) gives the empty result. -/
def valuesData : Pat := .values [x0] [[some (.lit 2)]]
def Q5_spec : Pat := .extend (.join Z valuesData) x0 (.vt (L 1))
def Q5_valuesLast : Pat := .join (.extend Z x0 (.vt (L 1))) valuesData

theorem w_values_as_spec : run [] .v11 Q5_spec = .undefined := by decide
theorem w_values_as_values_last : run [] .v11 Q5_valuesLast = .ok [] := by decide

/-! ### W6 (REFUTED as a defect; kept as an editorial observation).
  18.2.1 and 10.1 ("The variable introduced by the BIND clause must not have been used in the
  group graph pattern up to the point of use in BIND.") both reject rdf-tests BINDscope7.
  The 19.8 note ("must not be already in-use within the immediately preceding TriplesBlock")
  is a weaker, cumulative restriction: it simply does not flag BINDscope7. Restrictions are
  cumulative, so this is not a contradiction. The predicates below model which query each
  rule *flags*; `true` means "this rule raises no objection", not "the query is legal". -/
inductive GElem where
  | triples (vs : List Nat)   -- a TriplesBlock
  | group (vs : List Nat)     -- a nested { ... } (GraphPatternNotTriples) with its in-scope vars
  | bind (v : Nat)            -- BIND(expr AS ?v)
  deriving DecidableEq

def GElem.scope : GElem → List Nat
  | .triples vs => vs
  | .group vs => vs
  | .bind v => [v]

/-- No objection from the rule of 18.2.1 / 10.1 (all preceding elements). -/
def ruleScope : List GElem → List GElem → Bool
  | _, [] => true
  | pre, e :: rest =>
    (match e with
     | .bind v => !(pre.any fun p => memB v p.scope)
     | _ => true) && ruleScope (pre ++ [e]) rest

/-- No objection from the grammar note of 19.8 (immediately preceding TriplesBlock only). -/
def ruleNote : Option GElem → List GElem → Bool
  | _, [] => true
  | prev, e :: rest =>
    (match e, prev with
     | .bind v, some (.triples vs) => !memB v vs
     | _, _ => true) && ruleNote (some e) rest

/-- rdf-tests syntax-BINDscope7.rq (an approved NegativeSyntaxTest11):
    `{ { :s :p ?o . :s :q ?o1 . } BIND((1+?o) AS ?o1) }`  (?o = 0, ?o1 = 1). -/
def bindscope7 : List GElem := [.group [0, 1], .bind 1]
/-- syntax-BINDscope6.rq: `{ :s :p ?o . :s :q ?o1 . BIND((1+?o) AS ?o1) }`. -/
def bindscope6 : List GElem := [.triples [0, 1], .bind 1]

/-- The grammar note is weaker than 18.2.1/10.1: it does not flag BINDscope7, which 18.2.1
    (and the test suite) rejects. Editorial only. -/
theorem w_bindscope7_note_weaker :
    ruleNote none bindscope7 = true ∧ ruleScope [] bindscope7 = false := by decide
theorem w_bindscope6_rules_agree :
    ruleNote none bindscope6 = false ∧ ruleScope [] bindscope6 = false := by decide

/-! ### W7. Negated property sets: the 1.1 definition does not constrain dom(μ)
  18.4: eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G, such that the
  IRI of p ∉ S }. Transcribed literally as a predicate on μ.
  KNOWN: w3c/sparql-query#395 (O. Hartig, Jun 2026), point 1; fixed in the 1.2 draft by
  PR #420 (merged 1 Oct 2026). -/
def muPrime (μ : Mu) : VT → Option Term
  | .var v => getV μ v
  | .term t => some t

def npsLit (G : Graph) (S : List Nat) (x y : VT) (μ : Mu) : Prop :=
  ∃ s p o, (s, p, o) ∈ G ∧ muPrime μ x = some s ∧ muPrime μ y = some o ∧
    ∃ n, p = .iri n ∧ n ∉ S

def G7 : Graph := [(.iri 1, .iri 2, .iri 3)]

/-- `:a !:q :b` over `{ :a :p :b }`: every mapping binding an unrelated variable ?2 to any
    term t is a member — infinitely many distinct solutions, none of them μ0, the one
    solution SPARQL 1.2 (and every implementation) returns. -/
theorem w_nps_unbounded (t : Term) :
    npsLit G7 [9] (I 1) (I 3) [none, none, some t, none] := by
  refine ⟨.iri 1, .iri 2, .iri 3, by simp [G7], rfl, rfl, 2, rfl, by decide⟩

theorem w_nps_spurious_binding (t : Term) :
    npsLit G7 [9] x0 x1 [some (.iri 1), some (.iri 3), some t, none] := by
  refine ⟨.iri 1, .iri 2, .iri 3, by simp [G7], rfl, rfl, 2, rfl, by decide⟩

theorem w_nps_injective (t u : Term) (h : ([none, none, some t, none] : Mu) = [none, none, some u, none]) :
    t = u := by simpa using h

/-! ### W8. Implicit grouping over no solutions (errata-query-21)
  18.5.1: Group(exprlist, Ω) = { ListEval(exprlist, μ) → {…} | μ in Ω } and 18.2.4.1
  uses Group((1), P) for implicit grouping. With Ω empty there are no groups, so
  `SELECT (COUNT(*) AS ?c) { ?s ?p ?o }` on an empty graph has no row, while
  `SELECT (COUNT(*) AS ?c) {}` has one row with ?c = 1 (Ω = Ω0). -/
def groupConst (Ω : List Mu) : List (Nat × List Mu) := dedup (Ω.map fun _ => (1, Ω))
def countStarRows (Ω : List Mu) : List Mu :=
  (groupConst Ω).map fun kΩ => setV mu0 0 (.lit kΩ.2.length)

theorem w_count_empty_graph : countStarRows (evalBGP [] [(x0, x1, x2)]) = [] := by decide
theorem w_count_empty_pattern :
    countStarRows (evalBGP [] []) = [[some (.lit 1), none, none, none]] := by decide

/-! ### W9. Doubly nested FILTER in OPTIONAL: the two simplification readings
  (acknowledged in 18.2.2 itself). Data `:a :p 1 . :a :q 2`;
  `SELECT * { ?s :p ?v OPTIONAL { { ?s :q ?w FILTER(?v = 1) } } }` (s=0, v=1, w=2). -/
def G9 : Graph := [(.iri 1, .iri 2, .lit 1), (.iri 1, .iri 3, .lit 2)]
def F9 : Expr := .eq (.vt x1) (.vt (L 1))
/-- Simplification after translation (the "preferred reading"). -/
def Q9_after : Pat := .leftJoin (.bgp [(x0, I 2, x1)]) (.filter F9 (.bgp [(x0, I 3, x2)])) tt
/-- Simplification during translation. -/
def Q9_during : Pat := .leftJoin (.bgp [(x0, I 2, x1)]) (.bgp [(x0, I 3, x2)]) F9

theorem w_nested_filter_after : run G9 .v11 Q9_after = .ok [[some (.iri 1), some (.lit 1), none, none]] := by
  decide
theorem w_nested_filter_during :
    run G9 .v11 Q9_during = .ok [[some (.iri 1), some (.lit 1), some (.lit 2), none]] := by decide

/-! ### W10. errata-query-9: the BIND example in 18.2.3 vs. the algorithm of 18.2.2.6
  `{ ?s :p ?v . {} BIND (?v AS ?v2) }` (spec uses 2*?v), data `:a :p 1`. -/
def G10 : Graph := [(.iri 1, .iri 2, .lit 1)]
def Q10_example : Pat := .join (.bgp [(x0, I 2, x1)]) (.extend Z x2 (.vt x1))
def Q10_algorithm : Pat := .extend (.join (.bgp [(x0, I 2, x1)]) Z) x2 (.vt x1)

theorem w_bind_example : run G10 .v11 Q10_example = .ok [[some (.iri 1), some (.lit 1), none, none]] := by
  decide
theorem w_bind_algorithm :
    run G10 .v11 Q10_algorithm = .ok [[some (.iri 1), some (.lit 1), some (.lit 1), none]] := by decide

/-! ### W11. errata-query-7: the "Written in full" LeftJoin is not the definition.
  Ω1 = {μ0}, Ω2 = {{?1↦1}, {?1↦2}}, expr = (?1 = 1). -/
def f11 (μ : Mu) : Bool := getV μ 1 == some (.lit 1)
def Ω2_11 : List Mu := [[none, some (.lit 1), none, none], [none, some (.lit 2), none, none]]

theorem w_leftjoin_definition : leftJoinL f11 [mu0] Ω2_11 = [[none, some (.lit 1), none, none]] := by
  decide
theorem w_leftjoin_written_in_full :
    leftJoinFull f11 [mu0] Ω2_11 = [[none, some (.lit 1), none, none], mu0] := by decide

/-! ## 6. Repairs (see defects/logic/repairs/sparql-query.md) -/

/-! ### Helper lemmas on mappings -/

theorem getV_replicate_none (n v : Nat) : getV (List.replicate n none) v = none := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih => cases v <;> simp [List.replicate, getV, ih]

theorem getV_setV_ne (μ : Mu) (v w : Nat) (t : Term) (h : v ≠ w) :
    getV (setV μ w t) v = getV μ v := by
  induction μ generalizing v w with
  | nil => rfl
  | cons a as ih =>
    cases w with
    | zero => cases v with
      | zero => exact absurd rfl h
      | succ v' => rfl
    | succ w' => cases v with
      | zero => rfl
      | succ v' => exact ih v' w' (by omega)

theorem length_setV (μ : Mu) (w : Nat) (t : Term) : (setV μ w t).length = μ.length := by
  induction μ generalizing w with
  | nil => rfl
  | cons a as ih => cases w <;> simp [setV, ih]

theorem memB_cons {α} [DecidableEq α] (a x : α) (xs : List α) :
    memB a (x :: xs) = (decide (a = x) || memB a xs) := rfl

theorem rowToMu_length (vs : List Nat) (ts : List (Option Term)) : (rowToMu vs ts).length = NV := by
  induction vs generalizing ts with
  | nil => cases ts <;> rfl
  | cons v vs ih =>
    cases ts with
    | nil => rfl
    | cons o ts => cases o <;> simp [rowToMu, length_setV, ih]

theorem rowToMu_unbound (vs : List Nat) (ts : List (Option Term)) (v : Nat)
    (h : memB v vs = false) : getV (rowToMu vs ts) v = none := by
  induction vs generalizing ts with
  | nil => cases ts <;> exact getV_replicate_none NV v
  | cons w ws ih =>
    rw [memB_cons] at h
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    cases ts with
    | nil => exact getV_replicate_none NV v
    | cons o ts =>
      cases o with
      | none => exact ih ts h.2
      | some t => simp only [rowToMu]; rw [getV_setV_ne _ v w t h.1]; exact ih ts h.2

theorem varsOf_map_var (xs : List Nat) : varsOf (xs.map VT.var) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [varsOf, ih]

theorem mapOut_ok {β : Type} (f : Mu → Out β) (g : Mu → β) (Ω : List Mu)
    (h : ∀ μ ∈ Ω, f μ = .ok (g μ)) : mapOut f Ω = .ok (Ω.map g) := by
  induction Ω with
  | nil => rfl
  | cons μ rest ih =>
    have h1 := h μ (by simp)
    have h2 := ih (fun ν hν => h ν (by simp [hν]))
    simp [mapOut, h1, h2]

/-! ### SPARQLQUERY-1 repair: static rule for assignments inside EXISTS
  Amended rule (repairs file): inside `EXISTS { P }` / `NOT EXISTS { P }`, no `BIND(expr AS v)`
  or `(expr AS v)` anywhere in P (including nested sub-SELECTs and EXISTS) may name a variable
  that is in-scope at the FILTER. `assignTargets` collects every Extend target. -/
mutual
def assignTargetsE : Expr → List VT
  | .vt _ => []
  | .eq a b => assignTargetsE a ++ assignTargetsE b
  | .bound _ => []
  | .not a => assignTargetsE a
  | .exists p => assignTargets p

def assignTargets : Pat → List VT
  | .bgp _ => []
  | .join a b => assignTargets a ++ assignTargets b
  | .leftJoin a b e => assignTargets a ++ assignTargets b ++ assignTargetsE e
  | .filter e a => assignTargetsE e ++ assignTargets a
  | .union a b => assignTargets a ++ assignTargets b
  | .minus a b => assignTargets a ++ assignTargets b
  | .minusOn a b _ => assignTargets a ++ assignTargets b
  | .extend a x e => x :: (assignTargets a ++ assignTargetsE e)
  | .values _ _ => []
  | .project a _ => assignTargets a
  | .ctx => []
end

/-- The repaired static check, given the variables in-scope at the FILTER. -/
def existsAssignOK (scope : List Nat) (p : Pat) : Bool :=
  (assignTargets p).all fun x => match x with
    | .var v => !memB v scope
    | .term _ => true

/-- The witness of SPARQLQUERY-1 (scope at the FILTER = {?0, ?1}) is rejected. -/
theorem repair_bind_exists_rejects_witness :
    existsAssignOK [0, 1] (.extend .ctx x1 (.vt (L 1))) = false := by decide

/-- The positive EXISTS patterns of W1-W3 are still accepted. -/
theorem repair_bind_exists_keeps_examples :
    existsAssignOK [0] (.join .ctx (.bgp [(x0, I 4, I 5)])) = true ∧
    existsAssignOK [0] inner2 = true ∧ existsAssignOK [0, 1] inner3_12 = true := by decide

/-- General, for the class of the witness (a BIND first in the EXISTS group, 1.2 semantics):
    if the context's domain is covered by the scope (as the in-scope rules guarantee) and the
    repaired check passes, the target is unbound in μctx and Extend is defined. -/
theorem repair_bind_exists_class (G : Graph) (sem : Sem) (scope : List Nat) (μ : Mu) (v : Nat)
    (t : Term) (hdom : ∀ w, getV μ w ≠ none → memB w scope = true)
    (hok : existsAssignOK scope (.extend .ctx (.var v) (.vt (.term t))) = true) :
    evalP 3 G sem μ (.extend .ctx (.var v) (.vt (.term t))) = .ok [setV μ v t] := by
  have hv : getV μ v = none := by
    cases hg : getV μ v with
    | none => rfl
    | some u =>
      have := hdom v (by simp [hg])
      simp [existsAssignOK, assignTargets, this] at hok
  simp [evalP, evalE, bindOut, mapOut, hv]

/-! ### SPARQLQUERY-2 repair: the SELECT-expression check also covers trailing VALUES
  Amended 18.2.4.4: "variable must not appear in VS, nor in the variables of a trailing VALUES
  clause, nor in PV". -/
def selectAsOK (VS valuesVars PV : List Nat) (v : Nat) : Bool :=
  !memB v VS && !memB v valuesVars && !memB v PV

theorem repair_values_as_rejects_witness : selectAsOK [] [0] [] 0 = false := by decide

/-- General: for every trailing VALUES block (any variables `xs`, any rows) and every
    `SELECT (t AS ?v) WHERE {}` passing the repaired check, the 18.2.4 algebra
    Extend(Join(Z, data), ?v, t) is defined and evaluates to the VALUES rows extended by ?v. -/
theorem repair_values_as_general (G : Graph) (sem : Sem) (xs : List Nat)
    (rows : List (List (Option Term))) (v : Nat) (t : Term) (PV : List Nat)
    (hok : selectAsOK [] xs PV v = true) :
    evalP 3 G sem mu0 (.extend (.join Z (.values (xs.map VT.var) rows)) (.var v) (.vt (.term t)))
      = .ok ((rows.map (rowToMu xs)).map fun μ => setV μ v t) := by
  have hx : memB v xs = false := by
    simp [selectAsOK] at hok
    cases h : memB v xs <;> simp_all
  have hlen : ∀ μ ∈ rows.map (rowToMu xs), μ.length = NV := by
    intro μ hμ
    simp only [List.mem_map] at hμ
    obtain ⟨r, _, rfl⟩ := hμ
    exact rowToMu_length xs r
  have hj : joinL [mu0] (rows.map (rowToMu xs)) = rows.map (rowToMu xs) := join_unit_left _ hlen
  have hun : ∀ μ ∈ rows.map (rowToMu xs), getV μ v = none := by
    intro μ hμ
    simp only [List.mem_map] at hμ
    obtain ⟨r, _, rfl⟩ := hμ
    exact rowToMu_unbound xs r v hx
  have hm := mapOut_ok
    (fun μ => match getV μ v with
      | some _ => Out.undefined
      | none => bindOut (evalE 1 G sem μ (.vt (.term t))) fun val =>
          match val with
          | .term t => .ok (setV μ v t)
          | .bool b => .ok (setV μ v (boolTerm b))
          | .err => .ok μ)
    (fun μ => setV μ v t) (rows.map (rowToMu xs))
    (by intro μ hμ; simp [hun μ hμ, evalE, bindOut])
  simp only [evalP, Z, bindOut, varsOf_map_var, evalBGP_empty, hj]
  exact hm

/-! ### SPARQLQUERY-4 repair (SPARQL 1.2 WD 18.5, PR #420): dom(μ) = Var(x, y) -/
def npsRep (G : Graph) (S : List Nat) (x y : VT) (μ : Mu) : Prop :=
  npsLit G S x y μ ∧ ∀ v, getV μ v ≠ none → (x = .var v ∨ y = .var v)

/-- Witness: the repaired definition has exactly one solution μ0 for `:a !:q :b`
    (among mappings of the model's length). -/
theorem repair_nps_witness_unique (μ : Mu) (hl : μ.length = NV) :
    npsRep G7 [9] (I 1) (I 3) μ ↔ μ = mu0 := by
  constructor
  · intro ⟨_, hd⟩
    match μ, hl with
    | [a, b, c, d], _ =>
      have ha := hd 0; have hb := hd 1; have hc := hd 2; have hd' := hd 3
      cases a <;> cases b <;> cases c <;> cases d <;> simp_all [getV, I, mu0, NV]
  · intro h
    subst h
    refine ⟨⟨.iri 1, .iri 2, .iri 3, by simp [G7], rfl, rfl, 2, rfl, by decide⟩, ?_⟩
    intro v hv
    exact absurd (getV_replicate_none NV v) hv

/-- General: under the repaired definition, every solution binds only endpoint variables,
    so the spurious mapping of `w_nps_spurious_binding` is excluded for every t. -/
theorem repair_nps_excludes_spurious (t : Term) :
    ¬ npsRep G7 [9] x0 x1 [some (.iri 1), some (.iri 3), some t, none] := by
  intro ⟨_, hd⟩
  have := hd 2 (by simp [getV])
  simp [x0, x1] at this

/-! ### SPARQLQUERY-5, -6: the SPARQL 1.2 EXISTS (μctx) repairs the substitution defects -/
def Q2_12 : Pat :=
  .filter (.exists (.minus (.join .ctx (.bgp [(x0, I 1, I 2)])) (.join .ctx (.bgp [(x0, I 1, I 2)]))))
    (.join .ctx (.bgp [(x0, I 1, I 2)]))

/-- 1.2 gives the intended answer (no rows) where 1.1 substitution returned ?x = :d. -/
theorem repair_minus_flip_v12 : run G2 .v12 Q2_12 = .ok [] := by decide
/-- (`w_bnode_v12` is the corresponding repair certificate for SPARQLQUERY-5.) -/
theorem repair_bnode_v12 : run G1 .v12 Q1_12 = .ok [] := w_bnode_v12

/-! ### SPARQLQUERY-7 repair: Minus restricted to the in-scope variables of the right operand -/
def Q3_rep : Pat :=
  .filter (.not (.exists (.minusOn (.join .ctx (.bgp [(x2, I 2, I 3)]))
    (.join .ctx (.bgp [(x3, I 2, I 3)])) [3]))) (.join .ctx (.bgp [(x0, I 2, x1)]))

/-- Witness: the repaired Minus restores the intended (empty) answer of the #441 query. -/
theorem repair_ctx_minus_witness : run G3 .v12 Q3_rep = .ok [] := by decide

/-- The repair does not break W2: with in-scope variables {?0} of the MINUS operand,
    the 1.2 EXISTS still returns no rows. -/
theorem repair_ctx_minus_keeps_w2 :
    run G2 .v12 (.filter (.exists (.minusOn (.join .ctx (.bgp [(x0, I 1, I 2)]))
      (.join .ctx (.bgp [(x0, I 1, I 2)])) [0])) (.join .ctx (.bgp [(x0, I 1, I 2)]))) = .ok [] := by
  decide

/-- General: outside EXISTS, restricting to all NV variables is the 1.1 Minus (for mappings
    of the model's length), so the repair changes nothing at top level. -/
theorem disjointOn_all (μ μ' : Mu) (h1 : μ.length = NV) (h2 : μ'.length = NV) :
    disjointOn (List.range NV) μ μ' = disjointDom μ μ' := by
  match μ, μ', h1, h2 with
  | [a, b, c, d], [a', b', c', d'], _, _ =>
    cases a <;> cases a' <;> cases b <;> cases b' <;> cases c <;> cases c' <;> cases d <;> cases d' <;>
      rfl

theorem all_congr_mem {α} (l : List α) (f g : α → Bool) (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.all_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem repair_minusOn_all (Ω1 Ω2 : List Mu) (h1 : ∀ μ ∈ Ω1, μ.length = NV)
    (h2 : ∀ μ ∈ Ω2, μ.length = NV) : minusOnL (List.range NV) Ω1 Ω2 = minusL Ω1 Ω2 := by
  unfold minusOnL minusL
  apply List.filter_congr
  intro μ hμ
  apply all_congr_mem
  intro μ' hμ'
  rw [disjointOn_all μ μ' (h1 μ hμ) (h2 μ' hμ')]

/-! ### SPARQLQUERY-8 repair (Seaborne 2020): Group('group-all', Ω) = { (1 → Ω) } -/
def countStarRowsRep (Ω : List Mu) : List Mu :=
  [(1, Ω)].map fun kΩ => setV mu0 0 (.lit kΩ.2.length)

theorem repair_count_empty_graph :
    countStarRowsRep (evalBGP [] [(x0, x1, x2)]) = [[some (.lit 0), none, none, none]] := by decide
theorem repair_count_empty_pattern :
    countStarRowsRep (evalBGP [] []) = [[some (.lit 1), none, none, none]] := by decide

theorem dedup_replicate {α} [DecidableEq α] (a : α) (n : Nat) :
    dedup (List.replicate (n + 1) a) = [a] := by
  induction n with
  | zero => simp [dedup, memB]
  | succ k ih =>
    rw [List.replicate_succ, dedup]
    have : memB a (List.replicate (k + 1) a) = true := by simp [List.replicate_succ, memB]
    rw [this]; exact ih

/-- General: on every non-empty solution multiset the repair agrees with the 1.1 text. -/
theorem repair_count_agrees_nonempty (Ω : List Mu) (h : Ω ≠ []) :
    countStarRowsRep Ω = countStarRows Ω := by
  cases Ω with
  | nil => exact absurd rfl h
  | cons μ rest =>
    have : (μ :: rest).map (fun _ => ((1 : Nat), μ :: rest)) = List.replicate (rest.length + 1) (1, μ :: rest) := by
      simp [List.map_const', List.replicate_succ]
    simp only [countStarRows, countStarRowsRep, groupConst, this, dedup_replicate]

/-! ### SPARQLQUERY-9: with the 1.2 translation (groups start with ContextSolution) the
  "during" simplification can no longer fire; the result is the preferred reading. -/
def Q9_12 : Pat :=
  .leftJoin (.join .ctx (.bgp [(x0, I 2, x1)]))
    (.join .ctx (.filter F9 (.join .ctx (.bgp [(x0, I 3, x2)])))) tt

theorem repair_nested_filter_v12 :
    run G9 .v12 Q9_12 = .ok [[some (.iri 1), some (.lit 1), none, none]] := by decide

/-! ### SPARQLQUERY-10 repairs (errata-7/7a, errata-9; adopted in the 1.2 WD) -/
/-- The expansion with clauses 2 and 3 merged (errata-7a) is Diff, i.e. the definition. -/
def leftJoinFixed (f : Mu → Bool) (Ω1 Ω2 : List Mu) : List Mu :=
  filterJoin f Ω1 Ω2 ++ Ω1.filter (fun μ1 => Ω2.all fun μ2 => !compat μ1 μ2 || !f (merge μ1 μ2))

theorem repair_leftjoin_fixed (f : Mu → Bool) (Ω1 Ω2 : List Mu) :
    leftJoinFixed f Ω1 Ω2 = leftJoinL f Ω1 Ω2 := rfl

/-- The 1.2 WD example for `{ ?s :p ?v . {} BIND (2*?v AS ?v2) }`:
    Extend(Join(Join({}, BGP(?s :p ?v)), {}), ?v2, 2*?v) gives the algorithm's answer. -/
def Q10_12example : Pat := .extend (.join (.join Z (.bgp [(x0, I 2, x1)])) Z) x2 (.vt x1)
theorem repair_bind_example_v12 :
    run G10 .v11 Q10_12example = .ok [[some (.iri 1), some (.lit 1), some (.lit 1), none]] := by decide

/-!
## Headline theorems

Generic (proved for all inputs):
* `join_unit_left`, `join_unit_right`, `evalBGP_empty` — Z / Ω0 is the identity for Join
  (18.2.2.8, 18.3), as list equality, so all cardinalities are preserved.
* `minus_unit_right`, `minus_without_disjoint_clause_empty` — the stated reason for the
  disjoint-domain clause of Minus (18.5) is correct.
* `leftJoin_parts_disjoint`, `leftJoin_card` — "As these are distinct" (18.5 LeftJoin) holds
  for the normative Filter(Join) ∪ Diff form.

Witnesses (kernel-checked by `decide`):
* `w_bnode_substitute`, `w_bnode_v11`, `w_bnode_v12` — 1.1 EXISTS: blank node acts as variable.
* `w_minus_inner_empty`, `w_minus_flip_v11` — 1.1 EXISTS: MINUS flipped.
* `w_ctx_minus_inner_nonempty`, `w_ctx_minus_v12`, `w_ctx_minus_v11` — 1.2 WD ContextSolution
  makes MINUS operands correlated.
* `w_bind_exists_wf_before`, `w_bind_exists_wf_after`, `w_bind_exists_v11`,
  `w_bind_exists_v12`, `w_substitute_illformed_positions` — BIND/VALUES/SELECT/BOUND/predicate
  under EXISTS: ill-formed (1.1) or undefined (1.2 WD), conditional on the query being
  accepted (the editor says it is meant to be illegal, #295; the text does not say so).
* `w_values_as_spec`, `w_values_as_values_last` — trailing VALUES vs SELECT AS (under the
  18.2.4.4 reading of legality; legality itself is not modelled).
* `w_bindscope7_note_weaker`, `w_bindscope6_rules_agree` — editorial: the 19.8 BIND note is
  weaker than 18.2.1/10.1 (not a contradiction).
* `w_nps_unbounded`, `w_nps_spurious_binding`, `w_nps_injective` — NPS definition (18.4);
  known (#395, fixed by PR #420).
* `w_count_empty_graph`, `w_count_empty_pattern` — implicit grouping over no solutions.
* `w_nested_filter_after`, `w_nested_filter_during` — simplification readings.
* `w_bind_example`, `w_bind_algorithm` — errata-query-9.
* `w_leftjoin_definition`, `w_leftjoin_written_in_full` — errata-query-7.

Repairs (Section 6; see defects/logic/repairs/sparql-query.md):
* SPARQLQUERY-1: `repair_bind_exists_rejects_witness`, `repair_bind_exists_keeps_examples`,
  `repair_bind_exists_class` (general for the witness class: Extend defined).
* SPARQLQUERY-2: `repair_values_as_rejects_witness`, `repair_values_as_general` (general:
  every trailing VALUES + SELECT AS passing the repaired check evaluates, no undefined Extend).
* SPARQLQUERY-4: `repair_nps_witness_unique`, `repair_nps_excludes_spurious`.
* SPARQLQUERY-5 and -6: `repair_bnode_v12`, `repair_minus_flip_v12`.
* SPARQLQUERY-7: `repair_ctx_minus_witness`, `repair_ctx_minus_keeps_w2`, `disjointOn_all`,
  `repair_minusOn_all` (general: equals 1.1 Minus when all variables are considered).
* SPARQLQUERY-8: `repair_count_empty_graph`, `repair_count_empty_pattern`,
  `repair_count_agrees_nonempty` (general: unchanged on non-empty input).
* SPARQLQUERY-9: `repair_nested_filter_v12`.
* SPARQLQUERY-10: `repair_leftjoin_fixed`, `repair_bind_example_v12`.
-/

end LeanSemanticWeb.Logic.SparqlQuery
