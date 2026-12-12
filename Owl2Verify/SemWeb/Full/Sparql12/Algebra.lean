import Owl2Verify.SemWeb.Full.Sparql12.Expr

/-!
  Owl2Verify.SemWeb.Full.Sparql12.Algebra

  SPARQL 1.2 Query section 18, the new or changed parts:
  * 18.2 the algebraic syntax (new section): algebraic query expressions including
    `ContextSolution`, multisets and sequences of solution mappings, `Path(x, ppe, y)` with
    triple-pattern endpoints and no blank nodes;
  * 18.5 property path evaluation `ppeval` (endpoints, "asserted triple" in nodes(G));
  * 18.6 operators Filter, Join, Diff, LeftJoin, Union, Minus, Extend (now with dataset D and
    active graph G), ToList, OrderBy, Project (new multiplicity formula), Distinct, Reduced,
    Slice (new 1-based definition), ToMultiSet;
  * 18.6.1 aggregates: ListEval, the "same list" relation, Group, Aggregation with Dedup,
    AggregateJoin, Flatten, Card, Count, Sum, Avg, Min, Max, GroupConcat, Sample (rewritten);
  * 18.6.2 the evaluation function eval(D(G), AQE, mu_ctx) (new third argument);
  * 17.4.1.4 the new formal definition of EXISTS / NOT EXISTS, and expression evaluation
    (17.2) with respect to a solution mapping, a dataset and an active graph.

  Nondeterministic choices of the text (order of ToList, OrderBy among undefined pairs, Reduced,
  Sample) are fixed by a `Choice` record.  `fuel` bounds the evaluation depth (a modelling
  device: every finite query is evaluated exactly once the fuel exceeds its size).
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

/-! ## 18.2 Algebraic syntax and expressions -/

/-- 18.6.1.1 the built-in set functions. -/
inductive SetFn | count | sum | min | max | avg | groupConcat | sample
  deriving DecidableEq, Repr

/-- Built-in functions on RDF terms (17.4.2, 17.4.6, and those of 17.4.3 modelled in `Expr`). -/
inductive Fn
  | str | lang | langdir | hasLang | hasLangDir | datatype | isIri | isBlank | isLiteral
  | isNumeric | isTriple | triple | subject | predicate | object | strlang | strlangdir | strdt
  | sameTerm | concat | strbefore | strafter | contains | ucase | lcase | strlen
  deriving DecidableEq, Repr

mutual
/-- SPARQL expressions (17), with EXISTS / NOT EXISTS holding an algebraic query expression
(the translation of their group graph pattern, 17.4.1.4). -/
inductive Expr where
  | var (v : Var)
  | const (t : Term)
  | or (a b : Expr)
  | and (a b : Expr)
  | not (a : Expr)
  | eq (a b : Expr)
  | neq (a b : Expr)
  | lt (a b : Expr)
  | bound (v : Var)
  | ifE (c a b : Expr)
  | coalesce (l : List Expr)
  | inE (a : Expr) (l : List Expr)
  | notIn (a : Expr) (l : List Expr)
  | call (f : Fn) (args : List Expr)
  | ext (name : Iri) (args : List Expr)
  | exists (A : Alg)
  | notExists (A : Alg)

/-- 18.2 "An algebraic query expression is defined recursively as follows".  Group and
Aggregation are folded into `aggJoin` (as Issue 230 in the text proposes); `graph` takes an IRI
or a variable; `path` endpoints are IRIs, literals, variables or triple patterns. -/
inductive Alg where
  | bgp (B : BGP)
  | ms (Ω : List Mu)
  | sq (Ψ : List Mu)
  | ctx
  | path (x : PNode) (p : PPE) (y : PNode)
  | union (a b : Alg)
  | join (a b : Alg)
  | minus (a b : Alg)
  | leftJoin (a b : Alg) (e : Expr)
  | filter (e : Expr) (a : Alg)
  | extend (a : Alg) (v : Var) (e : Expr)
  | graph (x : PNode) (a : Alg)
  | toMultiset (a : Alg)
  | toList (a : Alg)
  /-- AggregateJoin(A1, ..., An) with Ai = Aggregation(exprlist_i, func_i, distinct_i,
  scalarvals_i, Group(keys, A)); `none` as exprlist is `*`; `sep` is scalarvals("separator");
  the result binds agg_i (the variable). -/
  | aggJoin (keys : List Expr) (a : Alg)
      (aggs : List (Var × Option (List Expr) × SetFn × Bool × Option String))
  | orderBy (a : Alg) (cmps : List (Expr × Bool))
  | project (a : Alg) (vs : List Var)
  | distinct (a : Alg)
  | reduced (a : Alg)
  | slice (a : Alg) (offset : Nat) (limit : Option Nat)
end

/-- 18.2: "A basic graph pattern that is free of blank nodes is an algebraic query expression";
"Path(x, ppe, y) ... x is an IRI, a literal, a variable, or a triple pattern"; "Graph(x, A) ...
x is an IRI or a variable"; "Group(exprlist, A) ... exprlist is a nonempty sequence";
"AggregateJoin(A1, ..., An) ... n ≥ 1"; "OrderBy(A, comparators) ... one or more". -/
def Alg.wf : Alg → Bool
  | .bgp B => B.freeOfBnodes
  | .path x p y => x.isPathEndpoint && y.isPathEndpoint && p.wf
  | .union a b | .join a b | .minus a b | .leftJoin a b _ => a.wf && b.wf
  | .filter _ a | .extend a _ _ | .toMultiset a | .toList a | .project a _ | .distinct a
  | .reduced a | .slice a _ _ => a.wf
  | .graph x a => (match x with | .term (.iri _) | .var _ => true | _ => false) && a.wf
  | .aggJoin keys a aggs => !keys.isEmpty && !aggs.isEmpty && a.wf
  | .orderBy a cmps => !cmps.isEmpty && a.wf
  | .ms _ | .sq _ | .ctx => true

/-! ## Parameters: arithmetic and nondeterministic choices -/

/-- op:numeric-add and op:numeric-divide (XPath, parameters). -/
structure Arith where
  add : Term → Term → Option Term
  divide : Term → Term → Option Term

/-- The free choices left by the text. -/
structure Choice where
  /-- ToList: "a sequence of mappings mu in Omega in any order" (a permutation) -/
  toList : List Mu → List Mu := id
  /-- Reduced: multiplicity between 1 and the original -/
  reduced : List Mu → List Mu := id
  /-- Sample: some element of the flattened list -/
  sample : List (Option Term) → Option (Option Term) := List.head?

/-- Extension functions (17.6), a parameter. -/
abbrev ExtFns := Iri → List Term → Option Term

/-- The evaluation context of expressions: XPath parameters, arithmetic, choices, extension
functions. -/
structure Ctx where
  X : XsdOps
  A : Arith
  C : Choice := {}
  ext : ExtFns := fun _ _ => none

/-! ## 18.6 Operators on multisets and sequences -/

/-- 18.6 Join(Omega1, Omega2) = { merge(mu1, mu2) | compatible }, multiplicities multiply. -/
def joinMs (Ω1 Ω2 : List Mu) : List Mu :=
  Ω1.flatMap fun μ1 => Ω2.filterMap fun μ2 => if compatible μ1 μ2 then some (merge μ1 μ2) else none

/-- 18.6 Union: multiplicities add. -/
def unionMs (Ω1 Ω2 : List Mu) : List Mu := Ω1 ++ Ω2

/-- 18.6 Minus: "mu in Omega1 . for all mu' in Omega2, either mu and mu' are not compatible or
dom(mu) and dom(mu') are disjoint". -/
def minusMs (Ω1 Ω2 : List Mu) : List Mu :=
  Ω1.filter fun μ => Ω2.all fun μ' => !compatible μ μ' || μ.all (fun (v, _) => (μ'.lookup v).isNone)

/-- 18.6 Project: [ Proj(mu, PV) | mu in Psi ], order preserving. -/
def projectSq (Ψ : List Mu) (PV : List Var) : List Mu := Ψ.map (·.restrict PV)

/-- 18.6 Distinct: one occurrence of each mapping, keeping the first occurrence (order
preserving, "The order of Distinct(Psi) must preserve any ordering given by OrderBy"). -/
def distinctSq (Ψ : List Mu) : List Mu := distinctAux [] Ψ
where
  distinctAux (seen : List Mu) : List Mu → List Mu
    | [] => []
    | μ :: r => if seen.contains μ then distinctAux seen r else μ :: distinctAux (μ :: seen) r

/-- 18.6 "subseq(Psi, i, j) is the subsequence of Psi that starts with the i-th element of Psi
and ends with the j-th element" (1-based, inclusive). -/
def subseq (Ψ : List Mu) (i j : Nat) : List Mu := (Ψ.drop (i - 1)).take (j + 1 - i)

/-- 18.6 Definition: Slice, the five cases, literally. -/
def slice (Ψ : List Mu) (offset : Nat) : Option Nat → List Mu
  | none => if offset ≥ Ψ.length then [] else subseq Ψ (offset + 1) Ψ.length
  | some limit =>
      if offset ≥ Ψ.length ∨ limit = 0 then []
      else if limit ≥ Ψ.length - offset then subseq Ψ (offset + 1) Ψ.length
      else subseq Ψ (offset + 1) (offset + limit)

/-- The new 1-based definition agrees with the SPARQL 1.1 reading "Slice(Psi, start, length)[i]
= Psi[start+i]": drop the offset, then take the limit. -/
theorem slice_eq_drop_take (Ψ : List Mu) (offset : Nat) (limit : Option Nat) :
    slice Ψ offset limit = match limit with
      | none => Ψ.drop offset
      | some l => (Ψ.drop offset).take l := by
  cases limit with
  | none =>
    simp only [slice, subseq]
    split
    · rename_i h; simp [List.drop_eq_nil_of_le h]
    · rename_i h
      simp only [Nat.add_sub_cancel]
      rw [List.take_of_length_le]; simp
  | some l =>
    simp only [slice, subseq, Nat.add_sub_cancel]
    split
    · rename_i h
      rcases h with h | h
      · simp [List.drop_eq_nil_of_le h]
      · simp [h]
    · split
      · rename_i h1 h2
        rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]
      · have : offset + l + 1 - (offset + 1) = l := by omega
        rw [this]

/-- 18.6 Project multiplicity, as written: "multiplicity( mu | Project(Psi, PV) ) = sum(
multiplicity( mu' | Psi ) | mu' in Psi such that mu' = Proj(mu, PV) )" (Observation 5: the
roles of mu and mu' are swapped with respect to the operator). -/
def projectMultAsWritten (Ψ : List Mu) (PV : List Var) (μ : Mu) : Nat :=
  ((dedup Ψ).filter (fun μ' => μ' == μ.restrict PV)).foldl (fun n μ' => n + Ψ.count μ') 0

/-- ... and the reading that matches the operator: sum over mu' with mu = Proj(mu', PV). -/
def projectMultIntended (Ψ : List Mu) (PV : List Var) (μ : Mu) : Nat :=
  ((dedup Ψ).filter (fun μ' => μ'.restrict PV == μ)).foldl (fun n μ' => n + Ψ.count μ') 0

/-! ## 18.5 Property path evaluation -/

/-- 18.5 Definition: Node set of a graph, "nodes(G) = { n | n is an RDF term that is used as a
subject or object of an asserted triple of G }" (terms inside triple terms are not included). -/
def nodes (G : Graph) : List Term := dedup (G.flatMap fun (s, _, o) => [s, o])

/-- An endpoint: a term (IRI, literal, or a triple pattern without variables, which denotes a
triple term) or a variable.  A triple pattern endpoint with variables is not defined by the
text ("The table above needs to be extended with an entry for the case of x being a triple
pattern", Editor's note; Observation 6): `none`. -/
def endpoint : PNode → Option (Term ⊕ Var)
  | .var v => some (.inr v)
  | x => (x.inst []).map Sum.inl

def ptOf : Term ⊕ Var → PNode
  | .inl t => .term t
  | .inr v => .var v

/-- A fresh variable for the Seq case (name contains ':' so it never clashes with a query
variable; the fuel makes nested ones distinct). -/
def seqVar (n : Nat) : Var := ⟨"_:seq" ++ toString n⟩

/-- 18.5 ALP_recurse(x, ppe, V): "if ( x in V ) return; add x to V; X = reachableTerms(x, ppe);
For n:term in X: ALP_recurse(n, ppe, V)".  `fuel` bounds the recursion depth; each level adds
a new term, so |nodes(G)| + 2 suffices. -/
def alpRec (reach : Term → List Term) : Nat → Term → List Term → List Term
  | 0, _, V => V
  | f + 1, x, V =>
      if x ∈ V then V else (reach x).foldl (fun W n => alpRec reach f n W) (V ++ [x])

/-- 18.5 ppeval(X, ppe, Y) on the active graph G. -/
def ppeval (G : Graph) : Nat → Term ⊕ Var → PPE → Term ⊕ Var → List Mu
  | 0, _, _, _ => []
  | _ + 1, x, .link i, y => evalBGP G [⟨ptOf x, .term (.iri i), ptOf y⟩]
  | f + 1, x, .inv p, y => ppeval G f y p x
  | f + 1, x, .seq p q, y =>
      let V : Var := seqVar f
      let A := joinMs (ppeval G f x p (.inr V)) (ppeval G f (.inr V) q y)
      let PV := [x, y].filterMap fun e => match e with | .inr v => some v | .inl _ => none
      projectSq A PV
  | f + 1, x, .alt p q, y => unionMs (ppeval G f x p y) (ppeval G f x q y)
  | f + 1, x, .zeroOrOne p, y =>
      match x, y with
      | .inl xt, .inr vy =>
          dedup ([[(vy, xt)]] ++ (ppeval G f (.inl xt) p (.inr vy)))
      | .inr vx, .inl yt =>
          dedup ([[(vx, yt)]] ++ (ppeval G f (.inr vx) p (.inl yt)))
      | .inl xt, .inl yt =>
          if xt = yt ∨ !(ppeval G f (.inl xt) p (.inl yt)).isEmpty then [mu0] else []
      | .inr vx, .inr vy =>
          dedup ((nodes G).map (fun n => Mu.ofList [(vx, n), (vy, n)]) ++
            ppeval G f (.inr vx) p (.inr vy))
  | f + 1, x, .zeroOrMore p, y =>
      let reach : Term → List Term := fun t =>
        (ppeval G f (.inl t) p (.inr (seqVar f))).filterMap (·.lookup (seqVar f))
      let alp : Term → List Term := fun t => alpRec reach ((nodes G).length + 2) t []
      match x, y with
      | .inl xt, .inr vy => (alp xt).map fun n => [(vy, n)]
      | .inr vx, .inr vy =>
          (nodes G).flatMap fun t => (alp t).map fun n => Mu.ofList [(vx, t), (vy, n)]
      | .inr vx, .inl yt =>
          let reachInv : Term → List Term := fun t =>
            (ppeval G f (.inr (seqVar f)) p (.inl t)).filterMap (·.lookup (seqVar f))
          (alpRec reachInv ((nodes G).length + 2) yt []).map fun n => [(vx, n)]
      | .inl xt, .inl yt => if yt ∈ alp xt then [mu0] else []
  | f + 1, x, .oneOrMore p, y =>
      let reach : Term → List Term := fun t =>
        (ppeval G f (.inl t) p (.inr (seqVar f))).filterMap (·.lookup (seqVar f))
      let one : Term → List Term := fun t =>
        (reach t).foldl (fun W n => alpRec reach ((nodes G).length + 2) n W) []
      match x, y with
      | .inl xt, .inr vy => (one xt).map fun n => [(vy, n)]
      | .inr vx, .inr vy =>
          (nodes G).flatMap fun t => (one t).map fun n => Mu.ofList [(vx, t), (vy, n)]
      | .inr vx, .inl yt =>
          let reachInv : Term → List Term := fun t =>
            (ppeval G f (.inr (seqVar f)) p (.inl t)).filterMap (·.lookup (seqVar f))
          ((reachInv yt).foldl (fun W n => alpRec reachInv ((nodes G).length + 2) n W) []).map
            fun n => [(vx, n)]
      | .inl xt, .inl yt => if yt ∈ one xt then [mu0] else []
  | _ + 1, x, .nps S, y =>
      let ok : Triple → Bool := fun (_, p, _) =>
        match p with | .iri i => !S.contains i | _ => false
      dedup (G.filter ok |>.filterMap fun (s, _, o) =>
        match x, y with
        | .inr vx, .inr vy => if vx = vy then (if s = o then some [(vx, s)] else none)
            else some (Mu.ofList [(vx, s), (vy, o)])
        | .inr vx, .inl yt => if o = yt then some [(vx, s)] else none
        | .inl xt, .inr vy => if s = xt then some [(vy, o)] else none
        | .inl xt, .inl yt => if s = xt ∧ o = yt then some mu0 else none)

/-- Path(X, ppe, Y) on PNode endpoints. -/
def evalPath (G : Graph) (fuel : Nat) (x : PNode) (p : PPE) (y : PNode) : List Mu :=
  match endpoint x, endpoint y with
  | some ex, some ey => ppeval G fuel ex p ey
  | _, _ => []

/-! ## 18.6.1 Aggregates -/

/-- 18.6.1 the "same" relation on ListEval results: same length, and position-wise both the
same RDF term or both errors. -/
def sameList (L L' : List (Option Term)) : Bool := L == L'

/-- 18.6.1 Dedup: order-preserving, duplicate-free, first occurrences. -/
def dedupAux : List (List (Option Term)) → List (List (Option Term)) → List (List (Option Term))
  | [], _ => []
  | L :: r, seen => if seen.any (sameList L) then dedupAux r seen else L :: dedupAux r (seen ++ [L])

def dedupFirst (l : List (List (Option Term))) : List (List (Option Term)) := dedupAux l []

/-- 18.6.1.1 Definition: Flatten, "( x | L in S and x in L )". -/
def flatten (S : List (List (Option Term))) : List (Option Term) := S.flatten

/-- 18.6.1.2 Count(S) = Card(L') where L' is Flatten(S) "with all error elements removed". -/
def countFn (S : List (List (Option Term))) : Option Term :=
  some (.lit (.typed (toString ((flatten S).filter Option.isSome).length) xsdInteger))

def zeroInt : Term := .lit (.typed "0" xsdInteger)

/-- 18.6.1.3 SumList: "If Card(L) = 0 ... "0"^^xsd:integer; If Card(L) = 1, then
op:numeric-add(L1, 0); If Card(L) > 1 ... op:numeric-add(L1, SumList(L2..n))". -/
def sumList (A : Arith) : List (Option Term) → Option Term
  | [] => some zeroInt
  | [x] => do let a ← x; A.add a zeroInt
  | x :: r => do let a ← x; let b ← sumList A r; A.add a b

/-- 18.6.1.4 Avg: "If Count(S) = 0, then Avg(S) = "0"^^xsd:integer", else Sum(S)/Count(S). -/
def avgFn (A : Arith) (S : List (List (Option Term))) : Option Term :=
  if ((flatten S).filter Option.isSome).length = 0 then some zeroInt
  else do
    let s ← sumList A (flatten S)
    let c ← countFn S
    A.divide s c

/-- Insertion sort by the ORDER BY ascending order; pairs with undefined order keep their
relative position (one admissible choice). -/
def insertAsc (X : XsdOps) (a : Option Term) : List (Option Term) → List (Option Term)
  | [] => [a]
  | b :: r => if orderLt X a b == some true then a :: b :: r else b :: insertAsc X a r

def sortAsc (X : XsdOps) (l : List (Option Term)) : List (Option Term) :=
  l.foldr (insertAsc X) []

/-- 18.6.1.5 Min: Flatten(S) "ordered as per the ORDER BY ASC clause", the first element; error
if empty.  An error element sorts like "no value" (lowest), so it is the minimum
(Observation 11). -/
def minFn (X : XsdOps) (S : List (List (Option Term))) : Option Term :=
  match sortAsc X (flatten S) with
  | [] => none
  | x :: _ => x

/-- 18.6.1.6 Max: ordered as per ORDER BY DESC, the first element. -/
def maxFn (X : XsdOps) (S : List (List (Option Term))) : Option Term :=
  match (sortAsc X (flatten S)).reverse with
  | [] => none
  | x :: _ => x

/-- 18.6.1.7 GCList: "" if empty; CONCAT("", L1) if one; CONCAT(L1, sep, GCList(L2..n, sep)). -/
def gcList (sep : String) : List (Option Term) → Option Term
  | [] => some (.lit (.str ""))
  | [x] => do let a ← x; fConcat [.lit (.str ""), a]
  | x :: r => do let a ← x; let b ← gcList sep r; fConcat [a, .lit (.str sep), b]

/-- 18.6.1.8 Sample: error if Card(S) = 0, else some v in Flatten(S). -/
def sampleFn (C : Choice) (S : List (List (Option Term))) : Option Term :=
  if S.length = 0 then none else (C.sample (flatten S)).getD none

def applySetFn (c : Ctx) (f : SetFn) (sep : Option String) (S : List (List (Option Term))) :
    Option Term :=
  match f with
  | .count => countFn S
  | .sum => sumList c.A (flatten S)
  | .avg => avgFn c.A S
  | .min => minFn c.X S
  | .max => maxFn c.X S
  | .groupConcat => gcList (sep.getD " ") (flatten S)
  | .sample => sampleFn c.C S

/-! ## 15.1 / 18.6 OrderBy -/

/-- 15.1 "The relative order of two solutions is the relative order of the two solutions with
respect to the first ordering comparator in the sequence.  For solutions where the
substitutions of the solution bindings produce the same RDF term, the order is the relative
order ... with respect to the next ordering comparator."  "The descending order is the reverse
of the ascending order."  `false` when the order is undefined. -/
def cmpBefore (X : XsdOps) : List (Option Term × Bool) → List (Option Term × Bool) → Bool
  | (x, asc) :: r, (y, _) :: s =>
      if x == y then cmpBefore X r s
      else if asc then orderLt X x y == some true else orderLt X y x == some true
  | _, _ => false

/-- Stable insertion (one admissible ordering when pairs are unordered). -/
def insertBy (before : Mu → Mu → Bool) (μ : Mu) : List Mu → List Mu
  | [] => [μ]
  | ν :: r => if before μ ν then μ :: ν :: r else ν :: insertBy before μ r

/-! ## 18.6.2 Evaluation semantics and 17.2 expression evaluation -/

def exprListAll (p : Option Term → Bool) (l : List (Option Term)) : Bool := l.all p

/-- Evaluation of a built-in function on evaluated arguments. -/
def applyFn (c : Ctx) : Fn → List Term → Option Term
  | .str, [a] => fStr a
  | .lang, [a] => fLang a
  | .langdir, [a] => fLangDir a
  | .hasLang, [a] => some (boolTerm (fHasLang a))
  | .hasLangDir, [a] => some (boolTerm (fHasLangDir a))
  | .datatype, [a] => fDatatype a
  | .isIri, [a] => some (boolTerm (fIsIRI a))
  | .isBlank, [a] => some (boolTerm (fIsBlank a))
  | .isLiteral, [a] => some (boolTerm (fIsLiteral a))
  | .isNumeric, [a] => some (boolTerm (fIsNumeric c.X a))
  | .isTriple, [a] => some (boolTerm (fIsTriple a))
  | .triple, [s, p, o] => fTriple s p o
  | .subject, [a] => fSubject a
  | .predicate, [a] => fPredicate a
  | .object, [a] => fObject a
  | .strlang, [a, b] => fStrlang a b
  | .strlangdir, [a, b, d] => fStrlangdir a b d
  | .strdt, [a, b] => fStrdt a b
  | .sameTerm, [a, b] => some (boolTerm (sameTerm a b))
  | .concat, l => fConcat l
  | .strbefore, [a, b] => fStrbefore a b
  | .strafter, [a, b] => fStrafter a b
  | .contains, [a, b] => fContains a b
  | .ucase, [a] => fUcase a
  | .lcase, [a] => fLcase a
  | .strlen, [a] => fStrlen a
  | _, _ => none

def optBool (b : Option Bool) : Option Term := b.map boolTerm

/-- 18.6 Extend(mu', var, expr): mu' ∪ {(var, value)} if var not in dom and the value is a term;
mu' if the value is an error; "undefined if var in dom(mu')" (`none`). -/
def extendMu (μ : Mu) (v : Var) (val : Option Term) : Option Mu :=
  if (μ.lookup v).isSome then none
  else match val with
    | some t => some (Mu.insert v t μ)
    | none => some μ

mutual
/-- 17.2 / 18.6: expr(mu, D, G), "the result of evaluating expression expr with respect to mu,
in the context of dataset D with active graph G".  `none` is an error. -/
def evalE (c : Ctx) (D : Dataset) (G : Graph) : Nat → Mu → Expr → Option Term
  | 0, _, _ => none
  | _ + 1, μ, .var v => μ.lookup v
  | _ + 1, _, .const t => some t
  | f + 1, μ, .or a b =>
      optBool (logicalOr ((evalE c D G f μ a).bind (ebvBool c.X)) ((evalE c D G f μ b).bind (ebvBool c.X)))
  | f + 1, μ, .and a b =>
      optBool (logicalAnd ((evalE c D G f μ a).bind (ebvBool c.X)) ((evalE c D G f μ b).bind (ebvBool c.X)))
  | f + 1, μ, .not a => optBool (logicalNot ((evalE c D G f μ a).bind (ebvBool c.X)))
  | f + 1, μ, .eq a b => do
      let x ← evalE c D G f μ a; let y ← evalE c D G f μ b; optBool (opEq c.X x y)
  | f + 1, μ, .neq a b => do
      let x ← evalE c D G f μ a; let y ← evalE c D G f μ b; optBool (opNeq c.X x y)
  | f + 1, μ, .lt a b => do
      let x ← evalE c D G f μ a; let y ← evalE c D G f μ b; optBool (opLt c.X x y)
  | _ + 1, μ, .bound v => some (boolTerm (μ.lookup v).isSome)
  | f + 1, μ, .ifE cnd a b =>
      match (evalE c D G f μ cnd).bind (ebvBool c.X) with
      | some true => evalE c D G f μ a
      | some false => evalE c D G f μ b
      | none => none
  | f + 1, μ, .coalesce l => (List.map (evalE c D G f μ) l).findSome? id
  | f + 1, μ, .inE a l => do
      let x ← evalE c D G f μ a
      optBool ((List.map (evalE c D G f μ) l).foldl
        (fun acc y => logicalOr acc (y.bind (opEq c.X x))) (some false))
  | f + 1, μ, .notIn a l => do
      let x ← evalE c D G f μ a
      optBool ((List.map (evalE c D G f μ) l).foldl
        (fun acc y => logicalAnd acc (y.bind (opNeq c.X x))) (some true))
  | f + 1, μ, .call fn args => do
      let vs ← (List.map (evalE c D G f μ) args).mapM id
      applyFn c fn vs
  | f + 1, μ, .ext n args => do
      let vs ← (List.map (evalE c D G f μ) args).mapM id
      c.ext n vs
  -- 17.4.1.4: "true"^^xsd:boolean if eval(D(G), A, mu) is not empty, "false" if empty
  | f + 1, μ, .exists A => some (boolTerm !(evalA c D G f μ A).isEmpty)
  -- "NOT EXISTS { pattern } is equivalent to fn:not(EXISTS { pattern })"
  | f + 1, μ, .notExists A => some (boolTerm (evalA c D G f μ A).isEmpty)

/-- 18.6.2 eval(D(G), AQE, mu_ctx). -/
def evalA (c : Ctx) (D : Dataset) (G : Graph) : Nat → Mu → Alg → List Mu
  | 0, _, _ => []
  -- "eval( D(G), BGP, mu_ctx ) = [[BGP]]_G"
  | _ + 1, _, .bgp B => evalBGP G B
  -- Issue 225: not defined in the text for multisets/sequences; identity (Observation 7)
  | _ + 1, _, .ms Ω => Ω
  | _ + 1, _, .sq Ψ => Ψ
  -- "multiset that contains only mu_ctx, with a multiplicity of 1"
  | _ + 1, μc, .ctx => [μc]
  | f + 1, _, .path x p y => evalPath G (f + 1) x p y
  -- Filter(F, Omega, D, G): EBV(expr(mu, D, G)) is "true"^^xsd:boolean
  | f + 1, μc, .filter e a =>
      (evalA c D G f μc a).filter fun μ =>
        match evalE c D G f μ e with
        | some t => filterAccepts c.X t
        | none => false
  | f + 1, μc, .join a b => joinMs (evalA c D G f μc a) (evalA c D G f μc b)
  -- LeftJoin = Filter(expr, Join(O1, O2), D, G) ∪ Diff(O1, O2, expr, D, G)
  | f + 1, μc, .leftJoin a b e =>
      let Ω1 := evalA c D G f μc a
      let Ω2 := evalA c D G f μc b
      let ok : Mu → Bool := fun μ => match evalE c D G f μ e with
        | some t => filterAccepts c.X t
        | none => false
      (joinMs Ω1 Ω2).filter ok ++
        Ω1.filter fun μ => Ω2.all fun μ' => !compatible μ μ' || !ok (merge μ μ')
  | f + 1, μc, .minus a b => minusMs (evalA c D G f μc a) (evalA c D G f μc b)
  | f + 1, μc, .union a b => unionMs (evalA c D G f μc a) (evalA c D G f μc b)
  | f + 1, μc, .extend a v e =>
      (evalA c D G f μc a).filterMap fun μ => extendMu μ v (evalE c D G f μ e)
  -- Graph(x, A): named graph x, or every graph name (IRI or blank node) for a variable
  | f + 1, μc, .graph x a =>
      match x with
      | .term n => match D.graphOf? n with
          | some Gx => evalA c D Gx f μc a
          | none => []
      | .var v => D.named.foldl (fun Ω (gn, G') =>
          unionMs Ω (joinMs (evalA c D G' f μc a) [[(v, gn)]])) []
      | .tp .. => []
  | f + 1, μc, .toMultiset a => evalA c D G f μc a
  | f + 1, μc, .toList a => c.C.toList (evalA c D G f μc a)
  | f + 1, μc, .aggJoin keys a aggs =>
      let Ψ := c.C.toList (evalA c D G f μc a)
      -- Group(exprlist, Psi): key -> [ mu' | ListEval(exprlist, mu') same as key ]
      let keyOf : Mu → List (Option Term) := fun μ => List.map (evalE c D G f μ) keys
      let ks := dedupFirst (Ψ.map keyOf)
      ks.map fun k =>
        let grp := Ψ.filter fun μ => sameList (keyOf μ) k
        aggs.foldl (fun μacc (v, args, fn, dist, sep) =>
          -- M(Psi) = [ ListEval(exprlist, mu) | mu in Psi ]; COUNT(*) special case
          let val : Option Term := match args with
            | none =>
                let n := if dist then (distinctSq grp).length else grp.length
                some (.lit (.typed (toString n) xsdInteger))
            | some es =>
                let M := grp.map fun μ => List.map (evalE c D G f μ) es
                applySetFn c fn sep (if dist then dedupFirst M else M)
          -- "if eval(D(G), Ai, mu_ctx) is an error, it is ignored"
          match val with
          | some t => Mu.insert v t μacc
          | none => μacc) mu0
  | f + 1, μc, .orderBy a cmps =>
      let Ψ := evalA c D G f μc a
      let keyOf : Mu → List (Option Term × Bool) := fun μ =>
        (List.map (evalE c D G f μ) (cmps.map Prod.fst)).zip (cmps.map Prod.snd)
      Ψ.foldr (fun μ l => insertBy (fun μ ν => cmpBefore c.X (keyOf μ) (keyOf ν)) μ l) []
  | f + 1, μc, .project a vs => projectSq (evalA c D G f μc a) vs
  | f + 1, μc, .distinct a => distinctSq (evalA c D G f μc a)
  | f + 1, μc, .reduced a => c.C.reduced (evalA c D G f μc a)
  | f + 1, μc, .slice a off lim => slice (evalA c D G f μc a) off lim
end

/-- The top level: "The active graph is initially the default graph of D and mu_ctx is
initially the empty solution mapping mu0." -/
def evalQuery (c : Ctx) (D : Dataset) (fuel : Nat) (A : Alg) : List Mu := evalA c D D.dflt fuel mu0 A

/-- With mu_ctx = mu0, ContextSolution is the identity of Join on the left: Join(ContextSolution,
A) evaluates exactly like A (the role of the empty BGP Z in SPARQL 1.1). -/
theorem joinMs_mu0 (Ω : List Mu) : joinMs [mu0] Ω = Ω := by
  simp only [joinMs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have : ∀ μ2 : Mu, (if compatible mu0 μ2 then some (merge mu0 μ2) else none) = some μ2 := by
    intro μ2; simp [compatible, mu0, merge]
  simp [this]

theorem eval_ctx_join (c : Ctx) (D : Dataset) (G : Graph) (f : Nat) (A : Alg) :
    evalA c D G (f + 2) mu0 (.join .ctx A) = evalA c D G (f + 1) mu0 A := by
  simp only [evalA]
  exact joinMs_mu0 _

end Owl2Verify.SemWeb.Full.Sparql12
