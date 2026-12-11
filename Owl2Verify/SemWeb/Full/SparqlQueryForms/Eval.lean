import Owl2Verify.SemWeb.Full.SparqlQueryForms.Parser

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.Eval

  A local executable evaluator for SPARQL 1.1 queries, following the definitions of
  section 18 (translation 18.2, basic graph pattern matching 18.3, property paths 18.4,
  algebra operators 18.5, aggregates 18.5.1, evaluation 18.6) closely enough to run the
  worked examples of sections 2 to 14, together with what sections 2 to 14 themselves
  define: the dataset construction of 13.2 (FROM, FROM NAMED), GRAPH (13.3), SERVICE (14,
  a parameter), BIND/VALUES (10), aggregates and the GROUP BY (expr AS v) rule of 11.2,
  subqueries (12), and the CONSTRUCT and ASK forms used in section 2.

  Section 18 and sections 15-17 are formalised in full by the modules `SparqlAlgebra` and
  `SparqlExpressions`; this evaluator is deliberately independent of them (they are
  developed in parallel). Its expression library is a fragment of section 17: xsd:integer
  and xsd:decimal arithmetic and comparison with exact rationals, simple literal and
  xsd:string comparison, booleans and effective boolean value, the logical connectives with
  the error rules of 17.2, IN / NOT IN, IF, COALESCE, BOUND, STR, LANG, DATATYPE, the
  isX tests, sameTerm, CONCAT, STRLEN, UCASE/LCASE (ASCII), CONTAINS, STRSTARTS, STRENDS,
  LANGMATCHES (basic ranges), STRLANG, STRDT, IRI/URI (absolute arguments), and the seven
  aggregates. REGEX, extension functions, SERVICE and DESCRIBE are parameters. Any other
  built-in evaluates to an error.

  Fuel: evaluation and translation take a depth bound; running out is an `.error` (for
  algebra) or an evaluation error (for expressions); every checked example result is an
  `.ok` value, so fuel did not run out there.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## Algebra (18.2.2.3, 18.4, 18.5) -/

/-- Property path expressions in the algebra (18.2.2.3): link, inv, seq, alt,
ZeroOrMorePath, OneOrMorePath, ZeroOrOnePath, NPS. -/
inductive PathA where
  | link (i : IRI)
  | inv (p : PathA)
  | seq (p q : PathA)
  | alt (p q : PathA)
  | zeroOrMore (p : PathA)
  | oneOrMore (p : PathA)
  | zeroOrOne (p : PathA)
  | nps (s : List IRI)
  deriving DecidableEq, Repr

/-- An aggregate in the algebra: set function name, DISTINCT, argument (`none` for `*`),
separator scalar value. -/
structure AggSpecOf (E : Type) where
  name : Str
  distinct : Bool
  arg : Option E
  sep : Option Str

/-- SPARQL algebra expressions (the symbols of 18.2 and 18.5 used by the evaluator). -/
inductive Alg where
  | bgp (ts : List (TV × TV × TV))
  | path (x : TV) (p : PathA) (y : TV)
  | join (a b : Alg)
  | leftJoin (a b : Alg) (e : Expr Alg)
  | filter (e : Expr Alg) (a : Alg)
  | union (a b : Alg)
  | minus (a b : Alg)
  | graph (g : TV) (a : Alg)
  | service (silent : Bool) (g : TV) (a : Alg)
  | extend (a : Alg) (v : Var) (e : Expr Alg)
  /-- Inline data (ToMultiSet of the data of VALUES). -/
  | table (rows : List Mu)
  /-- Group(exprlist, P) followed by Aggregation for each (agg[i], aggregate) and
  AggregateJoin (18.5.1): one solution per group binding the agg[i] variables. -/
  | groupAgg (keys : List (Expr Alg)) (aggs : List (Var × AggSpecOf (Expr Alg))) (a : Alg)
  | orderBy (a : Alg) (conds : List (Bool × Expr Alg))
  | project (a : Alg) (vs : List Var)
  | distinct (a : Alg)
  | reduced (a : Alg)
  | slice (a : Alg) (start : Nat) (len : Option Nat)
  | toMultiset (a : Alg)

/-- The empty basic graph pattern Z (18.2.2.6 "the empty pattern, a basic graph pattern
which is the empty set"). -/
def Alg.Z : Alg := .bgp []

/-! ## Parameters -/

/-- What the evaluator takes from outside. -/
structure Params where
  /-- REGEX (17.4.3.14, XPath fn:matches): text, pattern, flags; `none` is an error. -/
  regex : Str → Str → Str → Option Bool
  /-- Extension functions (17.6). -/
  extFun : IRI → List Term → Option Term
  /-- 13.2 "the dataset should include graphs that are obtained from representations of the
  resources identified by the given IRIs"; `none` when no graph can be obtained. -/
  retrieve : IRI → Option Graph
  /-- 13.2 "the dataset that the query service would use if no dataset description is
  provided in a query". -/
  serviceDataset : Dataset
  /-- 13.2 "The RDF dataset may also be specified in a SPARQL protocol request, in which case
  the protocol description overrides any description in the query itself": (FROM, FROM
  NAMED) of the protocol request, if any. -/
  protocolDataset : Option (List IRI × List IRI)
  /-- 13.2 "A query service may refuse a query request if the dataset description is not
  acceptable to the service." -/
  accepts : List IRI → List IRI → Bool
  /-- 14 (SPARQL 1.1 Federated Query): the solutions of a pattern sent to an endpoint;
  `none` when the request fails. -/
  service : Term → Alg → Option (List Mu)
  /-- 16.4 DESCRIBE: "The query service ... determine[s] the RDF graph" describing the
  resources. -/
  describe : Dataset → List Term → Graph

/-! ## Values (fragment of 17.1-17.3) -/

/-- The numeric types handled: xsd:integer and xsd:decimal (type promotion integer ⊂
decimal). xsd:float and xsd:double are not handled (their operations are an error). -/
inductive NumT where
  | int | dec
  deriving DecidableEq, Repr

/-- Numeric value of a literal. -/
def numOf : Term → Option (NumT × Q)
  | .lit ⟨lex, some dt, none⟩ =>
    if dt == xsdInteger then (parseIntegerLex lex).map (.int, ·)
    else if dt == xsdDecimal then (parseDecimalLex lex).map (.dec, ·)
    else none
  | _ => none

/-- A numeric result as a literal (canonical lexical form). -/
def mkNum : NumT → Q → Option Term
  | .int, q => if q.isInt then some (.lit ⟨q.integerLex, some xsdInteger, none⟩) else none
  | .dec, q => q.decimalLex.map fun l => .lit ⟨l, some xsdDecimal, none⟩

/-- Type promotion (17.3 "numeric type promotion"). -/
def NumT.join : NumT → NumT → NumT
  | .int, .int => .int
  | _, _ => .dec

/-- String value of a simple literal (kind 0) or an xsd:string literal (kind 1). -/
def strOf : Term → Option (Nat × Str)
  | .lit ⟨s, none, none⟩ => some (0, s)
  | .lit ⟨s, some dt, none⟩ => if dt == xsdString then some (1, s) else none
  | _ => none

/-- Boolean value of an xsd:boolean literal with a valid lexical form. -/
def boolOf : Term → Option Bool
  | .lit ⟨lex, some dt, none⟩ =>
    if dt == xsdBoolean then
      if lex == k!"true" || lex == k!"1" then some true
      else if lex == k!"false" || lex == k!"0" then some false else none
    else none
  | _ => none

/-- An xsd:boolean literal. -/
def boolT (b : Bool) : Term := .lit ⟨if b then k!"true" else k!"false", some xsdBoolean, none⟩

/-- 17.2.2 Effective Boolean Value (fragment): booleans, integers and decimals, simple
literals and xsd:strings; anything else is a type error (`none`). An invalid boolean or
numeric lexical form has EBV false. -/
def ebv (t : Term) : Option Bool :=
  match t with
  | .lit ⟨lex, some dt, none⟩ =>
    if dt == xsdBoolean then some ((boolOf t).getD false)
    else if dt == xsdInteger || dt == xsdDecimal then
      some (match numOf t with | some (_, q) => q.num != 0 | none => false)
    else if dt == xsdString then some (!lex.isEmpty)
    else none
  | .lit ⟨lex, none, none⟩ => some (!lex.isEmpty)
  | _ => none

/-- 17.3 '=' (fragment): numeric values, strings of the same kind, booleans by value;
otherwise RDFterm-equal (17.4.1.7: a type error for two different literals). -/
def termEq (a b : Term) : Option Bool :=
  match numOf a, numOf b with
  | some (_, x), some (_, y) => some (x == y)
  | _, _ =>
    match strOf a, strOf b with
    | some (k1, s1), some (k2, s2) => if k1 == k2 then some (s1 == s2) else
        if a == b then some true else none
    | _, _ =>
      match boolOf a, boolOf b with
      | some x, some y => some (x == y)
      | _, _ => if a == b then some true else if a.isLit && b.isLit then none else some false

/-- 17.3 '<' (fragment): numerics, strings of the same kind, booleans. -/
def termLt (a b : Term) : Option Bool :=
  match numOf a, numOf b with
  | some (_, x), some (_, y) => some (x.lt y)
  | _, _ =>
    match strOf a, strOf b with
    | some (k1, s1), some (k2, s2) => if k1 == k2 then some (decide (s1 < s2)) else none
    | _, _ =>
      match boolOf a, boolOf b with
      | some x, some y => some (!x && y)
      | _, _ => none

/-- Arithmetic (17.3 op:numeric-add/subtract/multiply/divide): integer op integer is
integer except division, which yields xsd:decimal. -/
def arith (op : Str) (a b : Term) : Option Term := do
  let (ta, x) ← numOf a
  let (tb, y) ← numOf b
  let t := ta.join tb
  if op == k!"+" then mkNum t (x.add y)
  else if op == k!"-" then mkNum t (x.sub y)
  else if op == k!"*" then mkNum t (x.mul y)
  else if op == k!"/" then do let q ← x.div y; mkNum .dec q
  else none

/-- 15.1 ordering used by ORDER BY and MIN/MAX (fragment): unbound or error < blank nodes <
IRIs < literals; literals by '<' where defined, otherwise by lexical form; IRIs by their
characters. -/
def orderLt : Option Term → Option Term → Bool
  | none, some _ => true
  | some (.bnode _), some (.iri _) => true
  | some (.bnode _), some (.lit _) => true
  | some (.iri _), some (.lit _) => true
  | some (.iri a), some (.iri b) => decide (a < b)
  | some (.lit a), some (.lit b) =>
    match termLt (.lit a) (.lit b) with
    | some r => r
    | none => decide (a.lex < b.lex)
  | _, _ => false

/-- ASCII case mapping (UCASE / LCASE are Unicode case mappings: simplified). -/
def upChar (c : Char) : Char := if inR c 0x61 0x7A then Char.ofNat (c.toNat - 32) else c
def lowChar (c : Char) : Char := if inR c 0x41 0x5A then Char.ofNat (c.toNat + 32) else c

/-- Is `p` a prefix / suffix / infix of `s`. -/
def isPrefixOfL (p s : Str) : Bool := s.take p.length == p
def isInfixOfL (p s : Str) : Bool :=
  let rec go : Str → Bool
    | [] => p.isEmpty
    | c :: r => isPrefixOfL p (c :: r) || go r
  go s

/-- String literal argument of string functions (17.4.3.1.1): simple literal, plain literal
with language tag, or xsd:string; returns lexical form and language tag. -/
def strArg : Term → Option (Str × Option Str)
  | .lit ⟨s, none, l⟩ => some (s, l)
  | .lit ⟨s, some dt, none⟩ => if dt == xsdString then some (s, none) else none
  | _ => none

/-- Built-in calls of the local fragment (17.4); arguments already evaluated. Functional
forms (BOUND, IF, COALESCE) are handled by the evaluator. -/
def callBuiltin (P : Params) (name : Str) (args : List (Option Term)) : Option Term :=
  if name == k!"CONCAT" then do
    -- 17.4.3.12 with errata-query-4: CONCAT() = "" and CONCAT(X) = X
    let parts ← args.mapM fun o => o.bind strArg
    let lex := parts.foldl (fun acc (s, _) => acc ++ s) []
    let langs := parts.map Prod.snd
    let sameLang := match langs with
      | l :: r => if r.all (· == l) then l else none
      | [] => none
    some (.lit ⟨lex, none, sameLang⟩)
  else
  match name, args with
  | n, [some t] =>
    if n == k!"STR" then
      match t with
      | .iri i => some (.lit ⟨i, none, none⟩)
      | .lit l => some (.lit ⟨l.lex, none, none⟩)
      | .bnode _ => none
    else if n == k!"LANG" then
      match t with
      | .lit l => some (.lit ⟨l.lang.getD [], none, none⟩)
      | _ => none
    else if n == k!"DATATYPE" then
      match t with
      | .lit ⟨_, some d, none⟩ => some (.iri d)
      | .lit ⟨_, none, none⟩ => some (.iri xsdString)
      | _ => none
    else if n == k!"isIRI" || n == k!"isURI" then some (boolT t.isIRI)
    else if n == k!"isBLANK" then some (boolT t.isBNode)
    else if n == k!"isLITERAL" then some (boolT t.isLit)
    else if n == k!"isNUMERIC" then some (boolT (numOf t).isSome)
    else if n == k!"STRLEN" then (strArg t).map fun (s, _) =>
      .lit ⟨natChars s.length, some xsdInteger, none⟩
    else if n == k!"UCASE" then (strArg t).map fun (s, l) => .lit ⟨s.map upChar, none, l⟩
    else if n == k!"LCASE" then (strArg t).map fun (s, l) => .lit ⟨s.map lowChar, none, l⟩
    else if n == k!"IRI" || n == k!"URI" then
      match t with
      | .iri i => some (.iri i)
      | .lit ⟨s, none, none⟩ => if isAbsoluteIRI s then some (.iri s) else none
      | _ => none
    else none
  | n, [some a, some b] =>
    if n == k!"sameTerm" then some (boolT (a == b))
    else if n == k!"CONTAINS" || n == k!"STRSTARTS" || n == k!"STRENDS" then do
      let (s, _) ← strArg a
      let (p, _) ← strArg b
      if n == k!"CONTAINS" then some (boolT (isInfixOfL p s))
      else if n == k!"STRSTARTS" then some (boolT (isPrefixOfL p s))
      else some (boolT (isPrefixOfL p.reverse s.reverse))
    else if n == k!"LANGMATCHES" then do
      let (tag, _) ← strArg a
      let (rng, _) ← strArg b
      let t' := tag.map lowChar
      let r' := rng.map lowChar
      if r' == k!"*" then some (boolT (!tag.isEmpty))
      else some (boolT (t' == r' || isPrefixOfL (r' ++ ['-']) t'))
    else if n == k!"STRLANG" then
      match a, b with
      | .lit ⟨s, none, none⟩, .lit ⟨l, none, none⟩ => some (.lit ⟨s, none, some l⟩)
      | _, _ => none
    else if n == k!"STRDT" then
      match a, b with
      | .lit ⟨s, none, none⟩, .iri d => some (.lit ⟨s, some d, none⟩)
      | _, _ => none
    else if n == k!"REGEX" then do
      let (s, _) ← strArg a
      let (p, _) ← strArg b
      boolT <$> P.regex s p []
    else none
  | n, [some a, some b, some c] =>
    if n == k!"REGEX" then do
      let (s, _) ← strArg a
      let (p, _) ← strArg b
      let (f, _) ← strArg c
      boolT <$> P.regex s p f
    else none
  | _, _ => none

/-! ## Solution mappings (18.3) -/

/-- 18.3 "Two solution mappings μ1 and μ2 are compatible if, for every variable v in
dom(μ1) and in dom(μ2), μ1(v) = μ2(v)." -/
def compatible (a b : Mu) : Bool :=
  a.all fun (v, t) => match b.get v with | some t' => t == t' | none => true

/-- 18.3 merge(μ1, μ2) = μ1 ∪ μ2. -/
def mergeMu (a b : Mu) : Mu := a ++ b.filter fun (v, _) => (a.get v).isNone

/-- Restriction of a solution to a set of variables (Proj of 18.5 Project). -/
def Mu.restrict (μ : Mu) (vs : List Var) : Mu := μ.filter fun (v, _) => vs.contains v

/-- Value of a term-or-variable under μ. -/
def TV.under (μ : Mu) : TV → Option Term
  | .term t => some t
  | .var v => μ.get v

/-! ## 18.3.1 Basic graph pattern matching -/

/-- Keys of a combined pattern instance mapping P = μ(σ(x)): query variables (μ) and blank
nodes of the pattern (σ). -/
inductive PKey where
  | v (x : Var)
  | b (l : Str)
  deriving DecidableEq

/-- Match one pattern position against a term under the current assignment. -/
def matchPos (asg : List (PKey × Term)) (p : TV) (t : Term) : Option (List (PKey × Term)) :=
  let key : Option PKey := match p with
    | .var x => some (.v x)
    | .term (.bnode l) => some (.b l)
    | .term _ => none
  match key with
  | none => match p with
    | .term c => if c == t then some asg else none
    | .var _ => none
  | some k => match asg.lookup k with
    | some t' => if t' == t then some asg else none
    | none => some ((k, t) :: asg)

/-- All extensions of an assignment that map the triple patterns into the graph. -/
def matchTPs (G : Graph) : List (TV × TV × TV) → List (PKey × Term) → List (List (PKey × Term))
  | [], asg => [asg]
  | (s, p, o) :: rest, asg =>
    G.flatMap fun (ts, tp, to) =>
      match matchPos asg s ts with
      | none => []
      | some a1 => match matchPos a1 p tp with
        | none => []
        | some a2 => match matchPos a2 o to with
          | none => []
          | some a3 => matchTPs G rest a3

/-- 18.3.1 "μ is a solution for BGP from G when there is a pattern instance mapping P such
that P(BGP) is a subgraph of G and μ is the restriction of P to the query variables in BGP"
and "card[Ω](μ) = card[Ω](number of distinct RDF instance mappings, σ, such that P = μ(σ) is
a pattern instance mapping and P(BGP) is a subgraph of G)": one solution per distinct
assignment (μ, σ), restricted to the variables. The scoping graph is the active graph
itself (see the coverage notes). -/
def evalBGP (G : Graph) (bgp : List (TV × TV × TV)) : List Mu :=
  (matchTPs G bgp []).map fun asg =>
    Mu.norm (asg.filterMap fun (k, t) => match k with | .v x => some (x, t) | .b _ => none)

/-! ## 18.5 Algebra operators on multisets (lists) -/

/-- Join(Ω1, Ω2) = { merge(μ1, μ2) | μ1 in Ω1 and μ2 in Ω2, μ1 and μ2 compatible },
with multiplicities multiplied. -/
def opJoin (a b : List Mu) : List Mu :=
  a.flatMap fun m1 => b.filterMap fun m2 => if compatible m1 m2 then some (Mu.norm (mergeMu m1 m2)) else none

/-- Union: multiset union. -/
def opUnion (a b : List Mu) : List Mu := a ++ b

/-- Minus(Ω1, Ω2) = { μ | μ in Ω1 . ∀ μ' in Ω2, either μ and μ' are not compatible or
dom(μ) and dom(μ') are disjoint }. -/
def opMinus (a b : List Mu) : List Mu :=
  a.filter fun m => b.all fun m' =>
    !compatible m m' || m.dom.all fun v => !m'.dom.contains v

/-- Distinct: first occurrence of each solution. -/
def opDistinct (a : List Mu) : List Mu := (a.map Mu.norm).eraseDups

/-- Slice(Ψ, start, length). -/
def opSlice (a : List Mu) (start : Nat) (len : Option Nat) : List Mu :=
  let r := a.drop start
  match len with | some l => r.take l | none => r

/-- Insertion of a solution into a sorted list with a strict order `lt`. -/
def insertBy (lt : Mu → Mu → Bool) (x : Mu) : List Mu → List Mu
  | [] => [x]
  | y :: r => if lt y x then y :: insertBy lt x r else x :: y :: r

/-! ## Translation helpers (18.2.2.3, 18.2.2.4) -/

/-- 18.2.2.3 Translate property path expressions: iri → link(iri), ^path → inv(path),
!(iri1|...|irin) → NPS({...}), !(^iri1|...|^irin) → inv(NPS({...})), mixed →
alt(NPS({forward}), inv(NPS({inverse}))), path1/path2 → seq, path1|path2 → alt, path* →
ZeroOrMorePath, path+ → OneOrMorePath, path? → ZeroOrOnePath. -/
def trPath : PathX → PathA
  | .iri i => .link i
  | .inv p => .inv (trPath p)
  | .seq p q => .seq (trPath p) (trPath q)
  | .alt p q => .alt (trPath p) (trPath q)
  | .zeroOrMore p => .zeroOrMore (trPath p)
  | .oneOrMore p => .oneOrMore (trPath p)
  | .zeroOrOne p => .zeroOrOne (trPath p)
  | .nps items =>
    let fwd := items.filterMap fun (i, x) => if i then none else some x
    let bwd := items.filterMap fun (i, x) => if i then some x else none
    if bwd.isEmpty then .nps fwd
    else if fwd.isEmpty then .inv (.nps bwd)
    else .alt (.nps fwd) (.inv (.nps bwd))

/-- A translated triple-block item: a triple pattern or a Path(X, P, Y). -/
inductive TItem where
  | tp (t : TV × TV × TV)
  | pth (x : TV) (p : PathA) (y : TV)

/-- Fresh variable ?V of 18.2.2.4 (generated names start with a dot). -/
def freshVar (n : Nat) : Var := k!".v" ++ natChars n

/-- 18.2.2.4 Translate property path patterns: "X link(iri) Y → X iri Y; X inv(iri) Y →
Y iri X; X seq(P, Q) Y → X P ?V . ?V Q Y (errata-query-18); X P Y → Path(X, P, Y)",
earlier rows preferred. The counter supplies fresh variables. -/
def trPP (x : TV) (p : PathA) (y : TV) (n : Nat) : Nat → List TItem × Nat
  | 0 => ([.pth x p y], n)
  | fuel + 1 =>
    match p with
    | .link i => ([.tp (x, .term (.iri i), y)], n)
    | .inv (.link i) => ([.tp (y, .term (.iri i), x)], n)
    | .seq a b =>
      let v : TV := .var (freshVar n)
      let (l1, n1) := trPP x a v (n + 1) fuel
      let (l2, n2) := trPP v b y n1 fuel
      (l1 ++ l2, n2)
    | _ => ([.pth x p y], n)

/-- 18.2.2.5 "any adjacent triple patterns are collected together to form a basic graph
pattern BGP(triples)"; Path(...) items stay separate; the pieces are joined in order. -/
def groupItems : List TItem → List Alg
  | [] => []
  | .tp t :: rest =>
    match groupItems rest with
    | .bgp ts :: more => .bgp (t :: ts) :: more
    | more => .bgp [t] :: more
  | .pth x p y :: rest => .path x p y :: groupItems rest

/-- Join a list of algebra expressions left to right (starting from Z). -/
def joinAll (as : List Alg) : Alg := as.foldl .join .Z

/-- Translate an expanded TriplesBlock: predicates that are variables give triple patterns,
paths are translated by 18.2.2.3 and 18.2.2.4. Pattern blank nodes at the ends of a
Path(...) are read as hidden variables ".l..." (see Observations). -/
def trTriples (ts : List PTriple) (n : Nat) : Alg × Nat :=
  let hide : TV → TV := fun
    | .term (.bnode l) => .var l
    | t => t
  let (items, n') := ts.foldl (fun (acc : List TItem × Nat) (s, p, o) =>
    match p with
    | .var v => (acc.1 ++ [.tp (s, .var v, o)], acc.2)
    | .path px =>
      let (l, m) := trPP s (trPath px) o acc.2 64
      let l' := l.map fun | .pth x q y => .pth (hide x) q (hide y) | it => it
      (acc.1 ++ l', m)) ([], n)
  (joinAll (groupItems items), n')

/-- 18.2.2.8 Simplification: replace join(Z, A) by A and join(A, Z) by A, everywhere
("Applying the simplification step after all the translation of graph patterns is the
preferred reading"). -/
def simpA : Nat → Alg → Alg
  | 0, a => a
  | fuel + 1, a =>
    let se : Expr Alg → Expr Alg := simpE fuel
    match a with
    | .join x y =>
      let x' := simpA fuel x
      let y' := simpA fuel y
      match x', y' with
      | .bgp [], b => b
      | b, .bgp [] => b
      | b, c => .join b c
    | .leftJoin x y e => .leftJoin (simpA fuel x) (simpA fuel y) (se e)
    | .filter e x => .filter (se e) (simpA fuel x)
    | .union x y => .union (simpA fuel x) (simpA fuel y)
    | .minus x y => .minus (simpA fuel x) (simpA fuel y)
    | .graph g x => .graph g (simpA fuel x)
    | .service s g x => .service s g (simpA fuel x)
    | .extend x v e => .extend (simpA fuel x) v (se e)
    | .groupAgg ks ags x =>
      .groupAgg (ks.map se) (ags.map fun (v, s) => (v, { s with arg := s.arg.map se }))
        (simpA fuel x)
    | .orderBy x cs => .orderBy (simpA fuel x) (cs.map fun (b, e) => (b, se e))
    | .project x vs => .project (simpA fuel x) vs
    | .distinct x => .distinct (simpA fuel x)
    | .reduced x => .reduced (simpA fuel x)
    | .slice x s l => .slice (simpA fuel x) s l
    | .toMultiset x => .toMultiset (simpA fuel x)
    | b => b
where
  /-- Simplification inside expressions (EXISTS patterns). -/
  simpE : Nat → Expr Alg → Expr Alg
  | 0, e => e
  | f + 1, e =>
    match e with
    | .bin op x y => .bin op (simpE f x) (simpE f y)
    | .un op x => .un op (simpE f x)
    | .inE ng x l => .inE ng (simpE f x) (l.map (simpE f))
    | .call nm l => .call nm (l.map (simpE f))
    | .func i d l => .func i d (l.map (simpE f))
    | .exists ng p => .exists ng (simpA f p)
    | .agg nm d x s => .agg nm d (x.map (simpE f)) s
    | x => x

/-! ## 18.2.1 Variable scope -/

/-- Variables of a TV list. -/
def tvVars (xs : List TV) : List Var := xs.filterMap fun | .var v => some v | _ => none

/-- Union of variable lists without repetition. -/
def vunion (a b : List Var) : List Var := a ++ (b.filter fun v => !a.contains v).eraseDups

mutual
/-- 18.2.1 in-scope variables of a group graph pattern (table of 18.2.1). -/
def scopeGGP : Nat → GGP → List Var
  | 0, _ => []
  | f + 1, .group els => scopeEls f els
  | f + 1, .sub q => scopeSel f q

/-- "Group { P1 P2 ... }: v is in-scope if it is in-scope in one or more of P1, P2, ..." -/
def scopeEls : Nat → List Elem → List Var
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, e :: r => vunion (scopeElem f e) (scopeEls f r)

/-- The rows of the 18.2.1 table for each element; FILTER and MINUS add nothing ("use of a
variable in FILTER, or in MINUS does not cause a variable to be in-scope"). -/
def scopeElem : Nat → Elem → List Var
  | 0, _ => []
  | _ + 1, .triples ts =>
    (ts.flatMap fun (s, p, o) =>
      tvVars [s, o] ++ (match p with | .var v => [v] | .path _ => [])).eraseDups
  | f + 1, .union alts => alts.foldl (fun acc g => vunion acc (scopeGGP f g)) []
  | f + 1, .optional p => scopeGGP f p
  | _ + 1, .minus _ => []
  | f + 1, .graph g p => vunion (tvVars [g]) (scopeGGP f p)
  | f + 1, .service _ g p => vunion (tvVars [g]) (scopeGGP f p)
  | _ + 1, .filter _ => []
  | _ + 1, .bind _ v => [v]
  | _ + 1, .values vs _ => vs

/-- "SELECT .. v .. { P }: v is in-scope; SELECT ... (expr AS v): v is in-scope; GROUP BY
(expr AS v): v is in-scope; SELECT * { P }: v is in-scope in P"; VALUES: the variables. -/
def scopeSel : Nat → Sel → List Var
  | 0, _ => []
  | f + 1, .mk _ star items w gb _ _ _ _ vals =>
    let base := if star then scopeGGP f w
      else items.map fun | .var v => v | .as _ v => v
    let gbv := gb.filterMap fun | .as _ v => some v | .expr _ => none
    let vv := match vals with | some (vs, _) => vs | none => []
    vunion (vunion base gbv) vv
end

/-! ## Expressions: aggregates and variables -/

/-- Does an expression contain an aggregate (outside EXISTS patterns)? -/
def hasAgg {P} : Nat → Expr P → Bool
  | 0, _ => false
  | f + 1, e =>
    match e with
    | .agg .. => true
    | .bin _ a b => hasAgg f a || hasAgg f b
    | .un _ a => hasAgg f a
    | .inE _ a l => hasAgg f a || l.any (hasAgg f)
    | .call _ l => l.any (hasAgg f)
    | .func _ _ l => l.any (hasAgg f)
    | _ => false

/-- Variables of an expression outside aggregates and EXISTS. -/
def exprVars {P} : Nat → Expr P → List Var
  | 0, _ => []
  | f + 1, e =>
    match e with
    | .var v => [v]
    | .bin _ a b => exprVars f a ++ exprVars f b
    | .un _ a => exprVars f a
    | .inE _ a l => exprVars f a ++ l.flatMap (exprVars f)
    | .call _ l => l.flatMap (exprVars f)
    | .func _ _ l => l.flatMap (exprVars f)
    | _ => []

/-! ## 18.2 Translation to the algebra -/

/-- Merge adjacent TriplesBlock elements (they are adjacent once filters are removed). -/
def mergeTriples : List Elem → List Elem
| [] => []
| .triples a :: rest =>
  match mergeTriples rest with
  | .triples b :: more => .triples (a ++ b) :: more
  | more => .triples a :: more
| e :: rest => e :: mergeTriples rest

/-- Translation state: next fresh variable and next aggregate index. -/
structure TState where
  fresh : Nat := 0
  aggI : Nat := 1

abbrev TM := StateT TState (Except Str)

/-- 18.2.4.1 "agg[i] is a temporary variable". -/
def aggVar (i : Nat) : Var := k!".agg" ++ natChars i

mutual
/-- Translate an expression (EXISTS { P } becomes exists(translate(P)), 18.2.2.2; NOT
EXISTS is kept as negated exists, i.e. fn:not(exists(...))). -/
def trE : Nat → Expr GGP → TM (Expr Alg)
  | 0, _ => throw k!"fuel"
  | f + 1, e =>
    match e with
    | .var v => pure (.var v)
    | .const t => pure (.const t)
    | .bin op a b => do return .bin op (← trE f a) (← trE f b)
    | .un op a => do return .un op (← trE f a)
    | .inE ng a l => do return .inE ng (← trE f a) (← trEs f l)
    | .call nm l => do return .call nm (← trEs f l)
    | .func i d l => do return .func i d (← trEs f l)
    | .exists ng p => do return .exists ng (← trGGP f p)
    | .agg nm d a s => do
      match a with
      | some x => return .agg nm d (some (← trE f x)) s
      | none => return .agg nm d none s

def trEs : Nat → List (Expr GGP) → TM (List (Expr Alg))
  | 0, _ => throw k!"fuel"
  | _ + 1, [] => pure []
  | f + 1, e :: r => do return (← trE f e) :: (← trEs f r)

/-- 18.2.2.6 Translate graph patterns, with 18.2.2.2 (collect FILTERs), 18.2.2.5 (adjacent
triple patterns form one BGP; the filters removed first, so a FILTER does not split a
basic graph pattern, 5.2.3) and 18.2.2.7 (filters of the group). -/
def trGGP : Nat → GGP → TM Alg
  | 0, _ => throw k!"fuel"
  | f + 1, .sub q => do return .toMultiset (← trSel f q)
  | f + 1, .group els => do
    let filters := els.filterMap fun | .filter e => some e | _ => none
    let rest := mergeTriples (els.filter fun | .filter _ => false | _ => true)
    let g ← trEls f rest .Z
    let fs ← trEs f filters
    match fs with
    | [] => return g
    | e :: es => return .filter (es.foldl (fun acc x => .bin k!"&&" acc x) e) g

/-- "For each element E in the GroupGraphPattern" (in lexical order, errata-query-2). -/
def trEls : Nat → List Elem → Alg → TM Alg
  | 0, _, _ => throw k!"fuel"
  | _ + 1, [], g => pure g
  | f + 1, e :: r, g => do
    let g' ← match e with
      | .optional p => do
        let a ← trGGP f p
        match a with
        | .filter fe a2 => pure (Alg.leftJoin g a2 fe)
        | _ => pure (Alg.leftJoin g a (.const (boolT true)))
      | .minus p => Alg.minus g <$> trGGP f p
      | .bind ex v => Alg.extend g v <$> trE f ex
      | other => Alg.join g <$> trElem f other
    trEls f r g'

/-- Translation of the remaining forms: TriplesBlock, GroupOrUnionGraphPattern,
GraphGraphPattern, ServiceGraphPattern, InlineData. -/
def trElem : Nat → Elem → TM Alg
  | 0, _ => throw k!"fuel"
  | f + 1, e =>
    match e with
    | .triples ts => do
      let s ← get
      let (a, n) := trTriples ts s.fresh
      set { s with fresh := n }
      return a
    | .union alts => trUnion f alts
    | .graph g p => do return .graph g (← trGGP f p)
    | .service sl g p => do return .service sl g (← trGGP f p)
    | .values vs rows =>
      -- "data is formed by forming a solution mapping from the variable in the corresponding
      -- position in list of variables (or single variable), omitting a binding if the
      -- BindingValue is the word UNDEF"
      return .table (rows.map fun row =>
        Mu.norm ((vs.zip row).filterMap fun (v, o) => o.map (v, ·)))
    | _ => throw k!"unexpected element"

/-- "If the form is GroupOrUnionGraphPattern: Let A := undefined; For each element G ...
If A is undefined A := Translate(G) Else A := Union(A, Translate(G))". -/
def trUnion : Nat → List GGP → TM Alg
  | 0, _ => throw k!"fuel"
  | _ + 1, [] => throw k!"empty union"
  | f + 1, g :: r => do
    let a ← trGGP f g
    trUnionAcc f r a

def trUnionAcc : Nat → List GGP → Alg → TM Alg
  | 0, _, _ => throw k!"fuel"
  | _ + 1, [], a => pure a
  | f + 1, g :: r, a => do trUnionAcc f r (.union a (← trGGP f g))

/-- 18.2.4 and 18.2.5: one query level (grouping, aggregates, HAVING, VALUES, SELECT
expressions, ORDER BY, projection, DISTINCT, REDUCED, OFFSET/LIMIT). Returns the algebra
expression of the level. -/
def trSel : Nat → Sel → TM Alg
  | 0, _ => throw k!"fuel"
  | f + 1, .mk m star items w gb hv ob lim off vals => do
    let p0 ← trGGP f w
    -- 11.2 "GROUP BY (?x + ?y AS ?z). This is equivalent to { ... BIND (?x + ?y AS ?z) }
    -- GROUP BY ?z."
    let mut p := p0
    let mut keys : List (Expr GGP) := []
    for c in gb do
      match c with
      | .expr e => keys := keys ++ [e]
      | .as e v =>
        p := .extend p v (← trE f e)
        keys := keys ++ [.var v]
    let selExprs : List (Expr GGP) := items.filterMap fun | .as e _ => some e | .var _ => none
    let usesAgg := selExprs.any (hasAgg 1000) || hv.any (hasAgg 1000) ||
      ob.any fun | .mk _ e => hasAgg 1000 e
    let grouped := !gb.isEmpty || usesAgg
    -- E: list of (variable, expression) pairs, 18.2.4.1 and 18.2.4.4
    let mut E : List (Var × Expr Alg) := []
    let mut havingA : List (Expr Alg) := []
    let mut orderA : List (Bool × Expr Alg) := []
    let mut selA : List (Var × Expr Alg) := []
    if grouped then
      -- Step: GROUP BY / implicit grouping "Group((1), P)"
      let keysA ← trEs f (if gb.isEmpty then [.const (.lit (numLiteral .integer k!"1"))] else keys)
      let mut aggs : List (Var × AggSpecOf (Expr Alg)) := []
      -- "For each (X AS Var) in SELECT, each HAVING(X), and each ORDER BY X in Q:
      --  For each unaggregated variable V in X: Replace V with Sample(V);
      --  For each aggregate R(args ; scalarvals) now in X: A[i] := Aggregation(...);
      --  Replace R(...) with agg[i] in Q"
      for it in items do
        match it with
        | .as e v =>
          let (e', aggs') ← repAgg f (← trE f e) aggs
          aggs := aggs'
          selA := selA ++ [(v, e')]
        | .var _ => pure ()
      for h in hv do
        let (e', aggs') ← repAgg f (← trE f h) aggs
        aggs := aggs'
        havingA := havingA ++ [e']
      for o in ob do
        match o with
        | .mk asc e =>
          let (e', aggs') ← repAgg f (← trE f e) aggs
          aggs := aggs'
          orderA := orderA ++ [(asc, e')]
      -- "For each variable V appearing outside of an aggregate: A[i] := Aggregation(V,
      -- Sample, {}, G); E := E append (V, agg[i])" (the projected plain variables)
      for it in items do
        match it with
        | .var v =>
          let s ← get
          let av := aggVar s.aggI
          set { s with aggI := s.aggI + 1 }
          aggs := aggs ++ [(av, ⟨k!"SAMPLE", false, some (.var v), none⟩)]
          E := E ++ [(v, .var av)]
        | .as _ _ => pure ()
      -- "P := AggregateJoin(A)"
      p := .groupAgg keysA aggs p
    else
      for it in items do
        match it with
        | .as e v => selA := selA ++ [(v, ← trE f e)]
        | .var _ => pure ()
      for h in hv do havingA := havingA ++ [← trE f h]
      for o in ob do
        match o with
        | .mk asc e => orderA := orderA ++ [(asc, ← trE f e)]
    -- 18.2.4.2 HAVING: "For each HAVING(E) in Q: P := Filter(E, P)"
    for h in havingA do p := .filter h p
    -- 18.2.4.3 VALUES: "P := Join(P, ToMultiSet(data))"
    match vals with
    | some (vs, rows) =>
      p := .join p (.table (rows.map fun row =>
        Mu.norm ((vs.zip row).filterMap fun (v, o) => o.map (v, ·))))
    | none => pure ()
    -- 18.2.4.4 SELECT expressions. VS: in-scope variables of the pattern, or the GROUP BY
    -- variables when grouping (non-projected group variables are not visible).
    let VS : List Var :=
      if grouped then keys.filterMap fun | .var v => some v | _ => none
      else (scopeGGP 1000 w).filter Var.isNamed
    let VSall : List Var := match vals with
      | some (vs, _) => vunion VS vs
      | none => VS
    let mut PV : List Var := []
    if star then PV := VSall
    for it in items do
      match it with
      | .var v => PV := vunion PV [v]
      | .as _ v =>
        -- "variable must not appear in VS nor in PV; if it does then generate a syntax
        -- error and stop"
        if VSall.contains v || PV.contains v then throw (k!"syntax error: AS ?" ++ v)
        PV := PV ++ [v]
    E := E ++ selA
    for (v, e) in E do p := .extend p v e
    -- 18.2.5: ToList, ORDER BY, Projection, DISTINCT, REDUCED, OFFSET/LIMIT
    if !orderA.isEmpty then p := .orderBy p orderA
    p := .project p PV
    match m with
    | .distinct => p := .distinct p
    | .reduced => p := .reduced p
    | .none => pure ()
    if lim.isSome || off.isSome then p := .slice p (off.getD 0) lim
    return p

/-- Replace unaggregated variables by Sample(V) and aggregates by agg[i] (18.2.4.1). -/
def repAgg : Nat → Expr Alg → List (Var × AggSpecOf (Expr Alg)) →
    TM (Expr Alg × List (Var × AggSpecOf (Expr Alg)))
  | 0, _, _ => throw k!"fuel"
  | f + 1, e, aggs =>
    match e with
    | .agg nm d a s => do
      let st ← get
      let av := aggVar st.aggI
      set { st with aggI := st.aggI + 1 }
      return (.var av, aggs ++ [(av, ⟨nm, d, a, s⟩)])
    | .var v => do
      let st ← get
      let av := aggVar st.aggI
      set { st with aggI := st.aggI + 1 }
      return (.var av, aggs ++ [(av, ⟨k!"SAMPLE", false, some (.var v), none⟩)])
    | .bin op a b => do
      let (a', g1) ← repAgg f a aggs
      let (b', g2) ← repAgg f b g1
      return (.bin op a' b', g2)
    | .un op a => do
      let (a', g1) ← repAgg f a aggs
      return (.un op a', g1)
    | .call nm l => do
      let (l', g1) ← repAggs f l aggs
      return (.call nm l', g1)
    | .func i d l => do
      let (l', g1) ← repAggs f l aggs
      return (.func i d l', g1)
    | .inE ng a l => do
      let (a', g1) ← repAgg f a aggs
      let (l', g2) ← repAggs f l g1
      return (.inE ng a' l', g2)
    | other => pure (other, aggs)

def repAggs : Nat → List (Expr Alg) → List (Var × AggSpecOf (Expr Alg)) →
    TM (List (Expr Alg) × List (Var × AggSpecOf (Expr Alg)))
  | 0, _, _ => throw k!"fuel"
  | _ + 1, [], aggs => pure ([], aggs)
  | f + 1, e :: r, aggs => do
    let (e', g1) ← repAgg f e aggs
    let (r', g2) ← repAggs f r g1
    return (e' :: r', g2)
end

end Owl2Verify.SemWeb.Full.SparqlQueryForms
