import Owl2Verify.SemWeb.Full.SparqlExpressions.Translate
/-
  SPARQL 1.1 Query Language, section 15 (solution sequences and modifiers) and section 16
  (query forms: SELECT, CONSTRUCT, ASK, DESCRIBE).
  The solutions produced by graph pattern matching (section 18) are an INPUT of this part: every
  function takes the unordered solution collection as a list.  Expression evaluation uses the
  evaluator of section 17 with a context built per solution.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-! ## Solutions -/

/-- A solution: a partial function from variables to RDF terms, as a finite association list. -/
abbrev Sol := List (String × Term)

def Sol.get (μ : Sol) (v : String) : Option Term := (μ.find? (·.1 == v)).map (·.2)
def Sol.dom (μ : Sol) : List String := μ.map (·.1)
/-- Equality as partial functions. -/
def Sol.same (μ ν : Sol) : Bool :=
  μ.all (fun p => ν.get p.1 == some p.2) && ν.all (fun p => μ.get p.1 == some p.2)
def Sol.set (μ : Sol) (v : String) (t : Term) : Sol := (v, t) :: μ.filter (·.1 != v)
def Sol.restrict (vs : List String) (μ : Sol) : Sol := μ.filter (fun p => vs.contains p.1)

/-- A solution sequence with positions. -/
def indexed {α : Type} (xs : List α) : List (Nat × α) :=
  go 0 xs
where
  go (i : Nat) : List α → List (Nat × α)
    | [] => []
    | x :: r => (i, x) :: go (i + 1) r

/-- 17 (introduction): "FILTERs eliminate any solutions that, when substituted into the expression,
either result in an effective boolean value of false or produce an error." -/
def filterKeeps {G : Type} (P : Params) (c : Ctx G) (e : Expr G) : Bool :=
  ebvOpt P (e.eval P c) == some true

/-- The solutions that survive a FILTER. -/
def filterSols {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (e : Expr G) (sols : List Sol) : List Sol :=
  ((indexed sols).filter (fun p => filterKeeps P (ctxOf p.1 p.2) e)).map (·.2)

/-! ## 15.1 ORDER BY -/

/-- "(Lowest) no value assigned ..., Blank nodes, IRIs, RDF literals". -/
def kindRank : Option Term → Nat
  | none => 0
  | some (.bnode _) => 1
  | some (.iri _) => 2
  | some (.lit _) => 3

/-- The order between two distinct literals: the "<" operator (17.3) where it is defined, and
"A plain literal is lower than an RDF literal with type xsd:string of the same lexical form."
`none` = undefined. -/
def litOrder (P : Params) (a b : Term) : Option Ordering :=
  if a = b then some .eq else
  let viaOps : Option Ordering :=
    if applyBinary P .lt (some a) (some b) == some (boolTerm true) then some .lt
    else if applyBinary P .gt (some a) (some b) == some (boolTerm true) then some .gt
    else if applyBinary P .eq (some a) (some b) == some (boolTerm true) then some .eq
    else none
  match a, b with
  | .lit (.plain x none), .lit (.typed y dt) => if dt == xsdString && x == y then some .lt else viaOps
  | .lit (.typed x dt), .lit (.plain y none) => if dt == xsdString && x == y then some .gt else viaOps
  | _, _ => viaOps

/-- The relative order of two values (a term, or `none` = no value): unbound, then blank nodes,
then IRIs ("ordered by comparing them as simple literals"), then literals.  "There is no relative
ordering of blank nodes"; `none` = undefined. -/
def orderCmp (P : Params) (a b : Option Term) : Option Ordering :=
  if kindRank a < kindRank b then some .lt
  else if kindRank b < kindRank a then some .gt
  else match a, b with
    | none, none => some .eq
    | some (.bnode x), some (.bnode y) => if x == y then some .eq else none
    | some (.iri x), some (.iri y) => some (cmpList x.toList y.toList)
    | some x, some y => litOrder P x y
    | _, _ => none

/-- An order comparator: an expression and ASC (default) or DESC. -/
structure OrderComparator (G : Type) where
  expr : Expr G
  descending : Bool

/-- [24] OrderCondition as a comparator. -/
def OrderCondition.comparator (res : Iri → String) : OrderCondition → OrderComparator GroupGraphPattern
  | .asc e => ⟨brE res e, false⟩
  | .desc e => ⟨brE res e, true⟩
  | .constraint c => ⟨constraintE res c, false⟩
  | .var v => ⟨.var v.name, false⟩

def ordRev : Ordering → Ordering
  | .lt => .gt | .eq => .eq | .gt => .lt

/-- "The relative order of two solutions is the relative order ... with respect to the first
ordering comparator in the sequence. For solutions where the substitutions of the solution
bindings produce the same RDF term, the order is ... with respect to the next ordering
comparator. The relative order of two solutions is undefined if no order expression evaluated for
the two solutions produces distinct RDF terms."  An evaluation error counts as "no value". -/
def solCmp {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (cs : List (OrderComparator G))
    (i : Nat) (μ : Sol) (j : Nat) (ν : Sol) : Option Ordering :=
  match cs with
  | [] => none
  | c :: rest =>
      let a := c.expr.eval P (ctxOf i μ)
      let b := c.expr.eval P (ctxOf j ν)
      if a = b then solCmp P ctxOf rest i μ j ν
      else (orderCmp P a b).map (fun o => if c.descending then ordRev o else o)

/-- Stable insertion: after all elements that are not greater. -/
def insertSorted {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertSorted lt x ys

/-- A computable ORDER BY (insertion sort, ties and undefined comparisons keep input order). -/
def orderBy {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (cs : List (OrderComparator G))
    (sols : List (Nat × Sol)) : List (Nat × Sol) :=
  sols.foldl (fun acc x =>
    insertSorted (fun a b => solCmp P ctxOf cs a.1 a.2 b.1 b.2 == some .lt) x acc) []

/-- The specification of ordering: "Ordering a sequence of solutions always results in a sequence
with the same number of solutions in it", and no solution is strictly less than an earlier one. -/
def IsOrderingOf {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (cs : List (OrderComparator G))
    (xs ys : List (Nat × Sol)) : Prop :=
  List.Perm ys xs ∧ List.Pairwise (fun a b => solCmp P ctxOf cs b.1 b.2 a.1 a.2 ≠ some .lt) ys

theorem insertSorted_perm {α : Type} (lt : α → α → Bool) (x : α) (l : List α) :
    List.Perm (insertSorted lt x l) (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem foldl_insertSorted_perm {α : Type} (lt : α → α → Bool) (xs acc : List α) :
    List.Perm (xs.foldl (fun a x => insertSorted lt x a) acc) (acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x r ih =>
    simp only [List.foldl_cons]
    refine (ih (insertSorted lt x acc)).trans ?_
    refine List.Perm.trans (List.Perm.append_right r (insertSorted_perm lt x acc)) ?_
    simp only [List.cons_append]
    exact List.perm_middle.symm

/-- "Ordering a sequence of solutions always results in a sequence with the same number of
solutions in it" (here: a permutation). -/
theorem orderBy_perm {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (cs : List (OrderComparator G))
    (sols : List (Nat × Sol)) : List.Perm (orderBy P ctxOf cs sols) sols := by
  unfold orderBy
  simpa using foldl_insertSorted_perm
    (fun a b => solCmp P ctxOf cs a.1 a.2 b.1 b.2 == some .lt) sols []

theorem orderBy_length {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (cs : List (OrderComparator G))
    (sols : List (Nat × Sol)) : (orderBy P ctxOf cs sols).length = sols.length :=
  (orderBy_perm P ctxOf cs sols).length_eq

/-! ## 15.2-15.5 Projection, DISTINCT, REDUCED, OFFSET, LIMIT -/

/-- 15.2 Projection: "a new solution is formed using a specified selection of the variables". -/
def project (vs : List String) (μ : Sol) : Sol := Sol.restrict vs μ

/-- 15.3.1 DISTINCT: "Only one solution that binds the same variables to the same RDF terms is
returned". Keeps the first of each class. -/
def distinctSols (xs : List Sol) : List Sol :=
  xs.foldl (fun acc x => if acc.any (Sol.same x) then acc else acc ++ [x]) []

def cnt (s : Sol) (l : List Sol) : Nat := (l.filter (Sol.same s)).length

/-- 15.3.2 REDUCED: "The cardinality of any set of variable bindings in a REDUCED solution set is
at least one and not more than the cardinality of the solution set with no DISTINCT or REDUCED". -/
def IsReducedOf (xs ys : List Sol) : Prop :=
  ∀ s, (cnt s xs = 0 → cnt s ys = 0) ∧ (1 ≤ cnt s xs → 1 ≤ cnt s ys ∧ cnt s ys ≤ cnt s xs)

theorem isReducedOf_self (xs : List Sol) : IsReducedOf xs xs := by
  intro s
  exact ⟨fun h => h, fun h => ⟨h, Nat.le_refl _⟩⟩

/-- 15.4 OFFSET: "causes the solutions generated to start after the specified number of solutions". -/
def offsetSols (n : Nat) (xs : List Sol) : List Sol := xs.drop n
/-- 15.5 LIMIT: "puts an upper bound on the number of solutions returned". -/
def limitSols (n : Option Nat) (xs : List Sol) : List Sol :=
  match n with | none => xs | some k => xs.take k

theorem offset_zero (xs : List Sol) : offsetSols 0 xs = xs := rfl
theorem limit_zero (xs : List Sol) : limitSols (some 0) xs = [] := rfl

/-- DISTINCT, REDUCED or neither. -/
inductive DupMode where
  | all | distinct | reduced
  deriving DecidableEq, Repr

/-- The solution modifiers of [18] in semantic form. -/
structure SolMods (G : Type) where
  order : List (OrderComparator G)
  dup : DupMode
  offset : Nat
  limit : Option Nat

/-- Apply "Modifiers ... in the order given by the list above": order, projection, distinct,
reduced, offset, limit.  `vs` is the projection (`none` = no projection).  REDUCED is
implemented by the identity, which is a permitted behaviour. -/
def applyModifiers {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (m : SolMods G)
    (vs : Option (List String)) (sols : List Sol) : List Sol :=
  let ordered := (orderBy P ctxOf m.order (indexed sols)).map (·.2)
  let projected := match vs with | none => ordered | some l => ordered.map (project l)
  let dedup := match m.dup with
    | .all => projected
    | .distinct => distinctSols projected
    | .reduced => projected
  limitSols m.limit (offsetSols m.offset dedup)

/-! ## 16.1 SELECT -/

/-- An item of the SELECT clause. -/
inductive SItem (G : Type) where
  | var (v : String)
  | expr (e : Expr G) (v : String)

inductive SProj (G : Type) where
  | star
  | items (l : List (SItem G))

/-- 16.1.2: "(expr AS v)": "the rules of assignment in SELECT expression are the same as for
assignment in BIND" - bound to the value if the expression evaluates without error, otherwise
left unbound; items are evaluated left to right, later items seeing earlier ones. -/
def extendSelect {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (i : Nat) :
    List (SItem G) → Sol → Sol
  | [], μ => μ
  | .var _ :: r, μ => extendSelect P ctxOf i r μ
  | .expr e v :: r, μ =>
      match e.eval P (ctxOf i μ) with
      | some t => extendSelect P ctxOf i r (μ.set v t)
      | none => extendSelect P ctxOf i r μ

/-- 16.1.1: "The syntax SELECT * is an abbreviation that selects all of the variables that are
in-scope at that point in the query" (`scope`, computed from section 18.2.1). -/
def SProj.vars {G : Type} (scope : List String) : SProj G → List String
  | .star => scope
  | .items l => l.map (fun it => match it with | .var v => v | .expr _ v => v)

/-- The result of SELECT: the variables and the solution sequence. -/
def selectResult {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (proj : SProj G)
    (scope : List String) (m : SolMods G) (sols : List Sol) : List String × List Sol :=
  let extended := match proj with
    | .star => sols
    | .items l => (indexed sols).map (fun p => extendSelect P ctxOf p.1 l p.2)
  let vs := proj.vars scope
  (vs, applyModifiers P ctxOf m (some vs) extended)

/-! ## 16.2 CONSTRUCT -/

/-- A node of a graph template: variable, RDF term, or blank node label. -/
inductive TNode where
  | var (v : String)
  | term (t : Term)
  | bnode (label : String)
  deriving DecidableEq, Repr

abbrev TTriple := TNode × TNode × TNode
abbrev Triple := Term × Term × Term

/-- Instantiate a node for the solution number `i`.  "The blank node labels are scoped to the
template for each solution": one fresh blank node per label and solution (the freshness is the
parameter `bnodeLabelAt`, as for BNODE(label), 17.4.2.9). -/
def instNode (P : Params) (i : Nat) (μ : Sol) : TNode → Option Term
  | .var v => μ.get v
  | .term t => some t
  | .bnode l => some (.bnode (P.bnodeLabelAt i l))

/-- "An illegal RDF construct, such as a literal in subject or predicate position". -/
def legalTriple : Triple → Bool
  | (s, p, _) =>
      (match s with | .iri _ => true | .bnode _ => true | .lit _ => false) &&
      (match p with | .iri _ => true | _ => false)

/-- A triple instantiated for a solution; dropped if it has an unbound variable or is illegal. -/
def instTriple (P : Params) (i : Nat) (μ : Sol) (t : TTriple) : Option Triple :=
  match instNode P i μ t.1, instNode P i μ t.2.1, instNode P i μ t.2.2 with
  | some s, some p, some o => if legalTriple (s, p, o) then some (s, p, o) else none
  | _, _, _ => none

def dedupTriples (ts : List Triple) : List Triple :=
  ts.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []

/-- 16.2: "taking each query solution in the solution sequence, substituting for the variables in
the graph template, and combining the triples into a single RDF graph by set union". -/
def constructGraph (P : Params) (tpl : List TTriple) (sols : List Sol) : List Triple :=
  dedupTriples ((indexed sols).flatMap (fun p => tpl.filterMap (instTriple P p.1 p.2)))

/-- 16.2.3: the solution modifiers act on the solution sequence before instantiation. -/
def constructResult {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (m : SolMods G)
    (tpl : List TTriple) (sols : List Sol) : List Triple :=
  constructGraph P tpl (applyModifiers P ctxOf m none sols)

/-- 16.2.4 CONSTRUCT WHERE: "the template and the pattern are the same and the pattern is just a
basic graph pattern": the template triples are matched as a basic graph pattern (`matchBGP`, a
parameter of section 18) and then used as the template. -/
def constructShort {G : Type} (P : Params) (ctxOf : Nat → Sol → Ctx G) (m : SolMods G)
    (matchBGP : List TTriple → List Sol) (tpl : List TTriple) : List Triple :=
  constructResult P ctxOf m tpl (matchBGP tpl)

theorem mem_dedup_foldl (ts acc : List Triple) (t : Triple) (h : t ∈ acc ∨ t ∈ ts) :
    t ∈ ts.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) acc := by
  induction ts generalizing acc with
  | nil => simpa using h
  | cons x r ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : acc.contains x = true
    · simp only [hc, ite_true]
      rcases h with h | h
      · exact Or.inl h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.contains_iff_mem.mp hc)
        · exact Or.inr h
    · have hc' : acc.contains x = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ite_false]
      rcases h with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl (List.mem_append_right _ (List.mem_singleton_self _))
        · exact Or.inr h

theorem mem_indexed_go {α : Type} (x : α) (xs : List α) (k : Nat) (h : x ∈ xs) :
    ∃ i, (i, x) ∈ indexed.go k xs := by
  induction xs generalizing k with
  | nil => simp at h
  | cons y r ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨k, by simp [indexed.go]⟩
    · obtain ⟨i, hi⟩ := ih (k + 1) h
      exact ⟨i, by simp [indexed.go, hi]⟩

/-- "The graph template can contain triples with no variables (known as ground or explicit
triples), and these also appear in the output RDF graph" (when the solution sequence is non-empty
and the triple is legal). -/
theorem ground_triple_in_output (P : Params) (t : Triple) (hl : legalTriple t = true) (tpl : List TTriple)
    (sols : List Sol) (μ : Sol) (hμ : μ ∈ sols)
    (ht : (TNode.term t.1, TNode.term t.2.1, TNode.term t.2.2) ∈ tpl) :
    t ∈ constructGraph P tpl sols := by
  obtain ⟨s, p, o⟩ := t
  unfold constructGraph
  apply mem_dedup_foldl
  right
  obtain ⟨i, hi⟩ := mem_indexed_go μ sols 0 hμ
  rw [List.mem_flatMap]
  refine ⟨(i, μ), hi, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨_, ht, ?_⟩
  simp [instTriple, instNode, hl]

/-! ## 16.3 ASK -/

/-- 16.3: "test whether or not a query pattern has a solution". -/
def askResult (sols : List Sol) : Bool := !sols.isEmpty

/-! ## 16.4 DESCRIBE (informative): the description is a parameter -/

/-- A resource named in the DESCRIBE clause: a variable or an IRI. -/
inductive DescribeItem where
  | var (v : String)
  | iri (s : String)

/-- "The DESCRIBE form takes each of the resources identified in a solution, together with any
resources directly named by IRI"; `DESCRIBE *` describes all the variables of the query. -/
def describeResources (items : List DescribeItem) (star : Option (List String)) (sols : List Sol) :
    List Term :=
  let names : List String := match star with
    | some vs => vs
    | none => items.filterMap (fun it => match it with | .var v => some v | .iri _ => none)
  let iris : List Term := items.filterMap (fun it => match it with | .iri s => some (Term.iri s) | .var _ => none)
  let found := sols.flatMap (fun μ => names.filterMap (fun v => μ.get v))
  (iris ++ found).foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []

/-- "assembles a single RDF graph by taking a description which can come from any information
available": `describer` is determined by the query service. -/
def describeGraph (describer : Term → List Triple) (rs : List Term) : List Triple :=
  dedupTriples (rs.flatMap describer)

/-! ## Results of the four query forms -/

inductive QueryResult where
  | solutions (vars : List String) (rows : List Sol)
  | graph (g : List Triple)
  | boolean (b : Bool)

end Owl2Verify.SemWeb.Full.SparqlExpressions
