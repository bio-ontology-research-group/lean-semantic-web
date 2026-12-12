import Owl2Verify.SemWeb.Full.SparqlRl.Syntax
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.WellFormed

  SPARQL 1.2 RL, Section 4.2 "Well-formedness Conditions": in-scope variables (4.2.1), in-use
  variables (4.2.2), triple pattern blocks and localized blank nodes (4.2.3), well-formed
  sequences, rules and rule sets (4.2.4).

  Sets of variables are lists read as sets (union is `++`, membership is `∈`).
  The loops "foreach k = 1 to i" are folds over `S.take i`, carrying the in-scope set
  `inScope(S, k-1, V0)` (and, for `inUse`, the in-use set) as accumulator.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl

/-! ## 4.2.1 In-scope variables -/

/-- One step of `inScope`: the variables an element adds. -/
def inScopeStep (V : List Var) : RuleElement → List Var
  | .tp t => V ++ t.vars
  | .assign v _ => V ++ [v]
  | .group keys _ aggs => V ++ keys ++ aggs.map (·.aggVar)
  | .filter _ | .neg .. => V    -- "Filter and negation elements do not add variables."

/-- 4.2.1 `inScope(S, i, V0)`. -/
def inScopeAt (S : List RuleElement) (i : Nat) (V0 : List Var) : List Var :=
  (S.take i).foldl inScopeStep V0

/-- 4.2.1 `inScope(S, V0) = inScope(S, N, V0)`. -/
def inScope (S : List RuleElement) (V0 : List Var) : List Var :=
  inScopeAt S S.length V0

/-- `inScope` on a negation element body or group pattern. -/
def inScopeI (S : List InnerElt) (V0 : List Var) : List Var := inScope (S.map InnerElt.toRE) V0

theorem inScopeAt_zero (S : List RuleElement) (V0 : List Var) : inScopeAt S 0 V0 = V0 := by
  simp [inScopeAt]

theorem inScope_eq_foldl (S : List RuleElement) (V0 : List Var) :
    inScope S V0 = S.foldl inScopeStep V0 := by
  simp [inScope, inScopeAt]

/-- Variables are never removed from scope. -/
theorem inScopeStep_mono (V : List Var) (e : RuleElement) : ∀ x ∈ V, x ∈ inScopeStep V e := by
  intro x hx; cases e <;> simp [inScopeStep, hx]

theorem foldl_inScopeStep_mono (S : List RuleElement) :
    ∀ (V : List Var), ∀ x ∈ V, x ∈ S.foldl inScopeStep V := by
  induction S with
  | nil => intro V x hx; simpa using hx
  | cons e S ih => intro V x hx; exact ih _ x (inScopeStep_mono V e x hx)

/-! ## 4.2.2 In-use variables -/

/-- Set difference on lists. -/
def setMinus (A B : List Var) : List Var := A.filter (fun x => !B.contains x)

/-- Set intersection on lists. -/
def setInter (A B : List Var) : List Var := A.filter (fun x => B.contains x)

/-- `inUse` for a negation element body or group pattern. These sequences contain only triple
    pattern, filter and assignment elements, for which the algorithm leaves `U` unchanged
    (`inUse_map_toRE` proves agreement with `inUseAt`). -/
def inUseI (_S : List InnerElt) (_V0 : List Var) (U0 : List Var) : List Var := U0

/-- One step of `inUse` with `Vin` the in-scope set before the element. -/
def inUseStep (Vin U : List Var) (elt : RuleElement) : List Var :=
  let Vout := inScopeStep Vin elt
  match elt with
  | .neg _ inner =>
      let W := inScopeI inner Vin ++ inUseI inner Vin U
      U ++ setMinus W Vout
  | .group keys pat _ =>
      let GKin := setInter keys Vin
      let GUin := U ++ setMinus Vin keys
      let W := inScopeI pat GKin ++ inUseI pat GKin GUin
      U ++ setMinus W Vout
  | _ => U

/-- Fold carrying `(inScope(S,k,V0), inUse(S,k,V0,U0))`. -/
def inUseFold : List RuleElement → List Var × List Var → List Var × List Var
  | [], acc => acc
  | e :: S, (V, U) => inUseFold S (inScopeStep V e, inUseStep V U e)

/-- 4.2.2 `inUse(S, i, V0, U0)`. -/
def inUseAt (S : List RuleElement) (i : Nat) (V0 U0 : List Var) : List Var :=
  (inUseFold (S.take i) (V0, U0)).2

/-- 4.2.2 `inUse(S, V0, U0)`. -/
def inUse (S : List RuleElement) (V0 U0 : List Var) : List Var := inUseAt S S.length V0 U0

theorem inUseFold_fst (S : List RuleElement) (V U : List Var) :
    (inUseFold S (V, U)).1 = S.foldl inScopeStep V := by
  induction S generalizing V U with
  | nil => rfl
  | cons e S ih => simp [inUseFold, ih]

/-- The in-scope component carried by the `inUse` fold is exactly `inScope(S, i, V0)`. -/
theorem inUseFold_fst_take (S : List RuleElement) (i : Nat) (V0 U0 : List Var) :
    (inUseFold (S.take i) (V0, U0)).1 = inScopeAt S i V0 := by
  simp [inUseFold_fst, inScopeAt]

theorem inUseAt_zero (S : List RuleElement) (V0 U0 : List Var) : inUseAt S 0 V0 U0 = U0 := by
  simp [inUseAt, inUseFold]

/-- On a sequence of triple pattern, filter and assignment elements the algorithm of 4.2.2
    never changes `U`: this justifies `inUseI`. -/
theorem inUse_map_toRE (S : List InnerElt) (V0 U0 : List Var) :
    inUse (S.map InnerElt.toRE) V0 U0 = inUseI S V0 U0 := by
  simp only [inUse, inUseAt, List.length_map, inUseI]
  induction S generalizing V0 with
  | nil => rfl
  | cons e S ih =>
      cases e <;> simp [inUseFold, inUseStep, InnerElt.toRE, ih]

/-! ## 4.2.3 Use of blank nodes -/

/-- A triple pattern block: a maximal run of adjacent triple pattern elements. -/
abbrev TPBlock := List TriplePattern

/-- Close the block being accumulated ("if tpBlock is not empty: add tpBlock to blocks"). -/
def closeBlock (acc : List TPBlock × TPBlock) : List TPBlock :=
  if acc.2.isEmpty then acc.1 else acc.1 ++ [acc.2]

/-- Loop body of `tpBlocks` on a negation element body or group pattern (no further nesting). -/
def tpStepI (acc : List TPBlock × TPBlock) : InnerElt → List TPBlock × TPBlock
  | .tp t => (acc.1, acc.2 ++ [t])
  | _ => (closeBlock acc, [])

/-- `tpBlocks` of a negation element body or group pattern. -/
def tpBlocksI (S : List InnerElt) : List TPBlock :=
  closeBlock (S.foldl tpStepI ([], []))

/-- Loop body of the 4.2.3 algorithm: a triple pattern element is added to `tpBlock`; any
    other element ends the block before it, and a negation element or group element adds the
    blocks of its inner sequence. -/
def tpStep (acc : List TPBlock × TPBlock) : RuleElement → List TPBlock × TPBlock
  | .tp t => (acc.1, acc.2 ++ [t])
  | .neg _ inner => (closeBlock acc ++ tpBlocksI inner, [])
  | .group _ pat _ => (closeBlock acc ++ tpBlocksI pat, [])
  | _ => (closeBlock acc, [])

/-- 4.2.3 algorithm `tpBlocks(S)`; the final `closeBlock` is "A triple pattern block that ends
    the sequence S". -/
def tpBlocks (S : List RuleElement) : List TPBlock :=
  closeBlock (S.foldl tpStep ([], []))

/-- `tpBlocksI` agrees with `tpBlocks` on embedded inner sequences. -/
theorem tpBlocks_map_toRE (S : List InnerElt) : tpBlocks (S.map InnerElt.toRE) = tpBlocksI S := by
  have h : ∀ acc e, tpStep acc (InnerElt.toRE e) = tpStepI acc e := by
    intro acc e; cases e <;> rfl
  simp only [tpBlocks, tpBlocksI, List.foldl_map, h]

/-- The blank nodes of a block, each listed once. -/
def TPBlock.bnodes (b : TPBlock) : List BNode := (b.flatMap TriplePattern.bnodes).eraseDups

/-- Boolean `Nodup`. -/
def nodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- 4.2.3 "S has localized blank nodes if no blank node occurs in more than one triple pattern
    block of tpBlocks(S)." -/
def localizedBlankNodes (S : List RuleElement) : Bool :=
  nodupB ((tpBlocks S).flatMap TPBlock.bnodes)

/-! ## 4.2.4 Well-formed rules -/

def subsetB (A B : List Var) : Bool := A.all (fun x => B.contains x)
def disjointB (A B : List Var) : Bool := A.all (fun x => !B.contains x)

/-- Conditions of 4.2.4 for a triple pattern, filter or assignment element at a position with
    in-scope set `V` and in-use set `U`. -/
def basicOK (V U : List Var) : RuleElement → Bool
  | .tp t => disjointB t.vars U
  | .filter e => subsetB e.vars V
  | .assign v e => subsetB e.vars V && !(V ++ U).contains v
  | _ => true

/-- 4.2.4 well-formed sequence, for a negation element body or group pattern. -/
def wfSeqI : List InnerElt → List Var → List Var → Bool
  | [], _, _ => true
  | e :: S, V, U => basicOK V U e.toRE && wfSeqI S (inScopeStep V e.toRE) (inUseStep V U e.toRE)

/-- 4.2.4 conditions for a group element `GRP` with `Vin`, `Uin`. -/
def groupOK (Vin Uin : List Var) (keys : List Var) (pat : List InnerElt)
    (aggs : List AggAssign) : Bool :=
  let GKin := setInter keys Vin
  let GUin := Uin ++ setMinus Vin keys
  let inner := inScopeI pat GKin
  -- the group pattern is a well-formed sequence given GK_in and GU_in
  wfSeqI pat GKin GUin &&
  -- each member of the group keys is in inScope(GRP.pattern, GK_in)
  subsetB keys inner &&
  -- no aggregation variable in V_in ∪ U_in ∪ inScope(..) ∪ inUse(..)
  disjointB (aggs.map (·.aggVar)) (Vin ++ Uin ++ inner ++ inUseI pat GKin GUin) &&
  -- no two aggregation assignments have the same aggregation variable
  nodupB (aggs.map (·.aggVar)) &&
  -- each aggregation argument that is a variable is in inScope(GRP.pattern, GK_in)
  aggs.all (fun a => match a.func.argument with
    | .var x => inner.contains x
    | .star => true)

/-- 4.2.4 "A sequence of rule elements, S, is a well-formed sequence, given ... V0 and ... U0":
    the conditions for each `elt[i]`, with `inScope(S, i-1, V0)` and `inUse(S, i-1, V0, U0)`
    carried along. -/
def wfSeq : List RuleElement → List Var → List Var → Bool
  | [], _, _ => true
  | e :: S, V, U =>
      (match e with
       | .neg _ inner => wfSeqI inner V U
       | .group keys pat aggs => groupOK V U keys pat aggs
       | _ => basicOK V U e) &&
      wfSeq S (inScopeStep V e) (inUseStep V U e)

/-- `wfSeqI` agrees with `wfSeq` on embedded inner sequences. -/
theorem wfSeq_map_toRE (S : List InnerElt) (V U : List Var) :
    wfSeq (S.map InnerElt.toRE) V U = wfSeqI S V U := by
  induction S generalizing V U with
  | nil => rfl
  | cons e S ih => cases e <;> simp [wfSeq, wfSeqI, InnerElt.toRE, ih]

/-- 4.2.4 "A rule is a well-formed rule if": the body is a well-formed sequence given empty
    `V0`, `U0`; the body has localized blank nodes; each head variable is in `inScope(B, {})`. -/
def Rule.wellFormedB (r : Rule) : Bool :=
  wfSeq r.body [] [] && localizedBlankNodes r.body &&
  subsetB (r.head.flatMap TriplePattern.vars) (inScope r.body [])

def Rule.WellFormed (r : Rule) : Prop := r.wellFormedB = true

instance (r : Rule) : Decidable r.WellFormed := inferInstanceAs (Decidable (_ = true))

/-- 4.2.4 "A rule set is a well-formed rule set if all rules of the rule set are well-formed
    rules." -/
def RuleSet.wellFormedB (rs : RuleSet) : Bool := rs.rules.all Rule.wellFormedB

def RuleSet.WellFormed (rs : RuleSet) : Prop := rs.wellFormedB = true

instance (rs : RuleSet) : Decidable rs.WellFormed := inferInstanceAs (Decidable (_ = true))

/-- In a well-formed rule every head variable is in scope at the end of the body (used by the
    evaluation: instantiated head templates are ground). -/
theorem Rule.WellFormed.head_vars {r : Rule} (h : r.WellFormed) :
    ∀ t ∈ r.head, ∀ x ∈ t.vars, x ∈ inScope r.body [] := by
  intro t ht x hx
  simp only [Rule.WellFormed, Rule.wellFormedB, Bool.and_eq_true, subsetB, List.all_eq_true,
    List.mem_flatMap, List.contains_iff_mem] at h
  exact h.2 x ⟨t, ht, hx⟩

end Owl2Verify.SemWeb.Full.SparqlRl
