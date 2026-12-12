import Owl2Verify.SemWeb.Full.LdPatch.Parser

/-!
# LD Patch: semantics (Section 4), error handling (4.3.8), pathological graphs (4.3.9)

* 4.1: instantiation of argument graphs: variables take "the last node to which it was bound";
  blank nodes of the patch are fresh, numbered after every `fresh` blank node of the target
  graph, so they are "distinct from any node initially present in the target graph"
  (`inst_fresh_not_in`, `Theorems.lean`).
* 4.2: path expressions on node sets.
* 4.3.1-4.3.7: the seven operations; UpdateList by the algorithm of Appendix A (the only arc-
  level description in the document; 4.3.7 gives the list-level meaning, `sliceReplace`).
* 4.3.8: the 422 conditions, the 400 conditions (from the parser), atomicity (`serve`).
* 4.3.9: unambiguous blank nodes.

Fuel: list walks (`listMembers`) and the Cut closure (`cutSet`) run at most `|G| + 1` rounds.
A well-formed collection has fewer cells than `G` has triples, and each round of the Cut
closure adds a blank node that is the object of a triple of `G` or stops, so `|G| + 1` rounds
reach the fixpoint (modelling note, not proved). A cyclic `rdf:rest` chain runs out of fuel and
is then "not a well-formed collection".
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- Decidable equality of `Except` values (for kernel checks). -/
instance instDecEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) :=
  fun a b => match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun h' => by cases h'; exact h rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun h' => by cases h'; exact h rfl)
  | .ok _, .error _ => isFalse (fun h => by cases h)
  | .error _, .ok _ => isFalse (fun h => by cases h)

/-! ## Execution state and errors -/

/-- The execution errors of 4.3.8, all answered with 422 Unprocessable Entity, and the
use of an unbound variable (a parse error, 400, that cannot arise for a parsed patch). -/
inductive EErr where
  /-- "If a Bind statement fails to match exactly one node". -/
  | bindNotOne
  /-- "If a Unicity constraint is violated". -/
  | unicity
  /-- "If a Cut operation fails to remove any triple". -/
  | cutNothing
  /-- "If a Cut operation is called on a variable not bound to a blank node". -/
  | cutNotBNode
  /-- "If a DeleteExisting attempts to remove a non-existing triple". -/
  | deleteExistingMissing
  /-- "If a AddNew attempts to add an already existing triple". -/
  | addNewExisting
  /-- "If the subject and predicate provided to an UpdateList do not have a unique object". -/
  | noUniqueObject
  /-- "... or if this object is not a well-formed collection". -/
  | notCollection
  /-- "If an index in a slice expression is greater than the length of the rdf:List" (and the
  other out-of-range cases, Observations). -/
  | sliceRange
  /-- A variable without a binding (400, 4.3.8 last item). -/
  | unbound (v : Text)
  deriving DecidableEq, Repr

/-- HTTP status of an execution error. -/
def EErr.code : EErr → Nat
  | .unbound _ => 400
  | _ => 422

/-- State of a processor: the current target graph, the variable bindings (most recent
first), and the offset for the patch's fresh blank nodes. -/
structure ESt where
  G : Graph
  vars : List (Text × Term) := []
  off : Nat := 0

/-- Rename the parser's fresh blank node `k` to `off + k`. -/
def shiftTerm (off : Nat) : Term → Term
  | .bnode (.fresh k) => .bnode (.fresh (off + k))
  | t => t

/-- 4.1: the node an argument-graph node stands for. "The value of a variables is the last node
to which it was bound." -/
def ESt.node (st : ESt) : PNode → Except EErr Term
  | .term t => .ok (shiftTerm st.off t)
  | .var v => match st.vars.lookup v with
    | some t => .ok t
    | none => .error (.unbound v)

/-- 4.1: an argument graph instantiated to a set of triples. -/
def ESt.inst (st : ESt) (g : ArgGraph) : Except EErr Graph :=
  g.mapM fun t => do
    let s ← st.node t.s
    let o ← st.node t.o
    pure ⟨s, t.p, o⟩

/-! ## 4.2 Path expressions -/

/-- StepForward: "following the corresponding outgoing arcs in the target graph". -/
def stepFwd (G : Graph) (p : Term) (N : NodeSet) : NodeSet :=
  dedup (G.filterMap fun t => if decide (t.s ∈ N) && t.p == p then some t.o else none)

/-- StepBackward: "following the corresponding incoming arcs in reverse in the target graph". -/
def stepBwd (G : Graph) (p : Term) (N : NodeSet) : NodeSet :=
  dedup (G.filterMap fun t => if decide (t.o ∈ N) && t.p == p then some t.s else none)

/-- Objects of `(s, p, ?)`. -/
def objects (G : Graph) (s p : Term) : NodeSet := stepFwd G p [s]

/-- The members of the RDF collection starting at `x`, if it is a well-formed collection:
`rdf:nil`, or a node with exactly one `rdf:first` and exactly one `rdf:rest` whose rest is a
well-formed collection (Observations: "well-formed collection" is not defined). -/
def listMembers (G : Graph) : Nat → Term → Option (List Term)
  | 0, _ => none
  | f + 1, x =>
      if x = rdfNil then some [] else
      match objects G x rdfFirst, objects G x rdfRest with
      | [e], [r] => (listMembers G f r).map (e :: ·)
      | _, _ => none

def fuelOf (G : Graph) : Nat := G.length + 1

/-- StepAt: "following n rdf:rest arcs and one rdf:first arc in order to reach the
corresponding member of an RDF collection. It is equivalent to a sequence of n+1 StepForwards
with the corresponding IRIs. A negative index n denotes the n-th element from the end of the
list counting backwards." -/
def stepAt (G : Graph) (n : Int) (N : NodeSet) : NodeSet :=
  if 0 ≤ n then
    stepFwd G rdfFirst (Nat.repeat (stepFwd G rdfRest) n.toNat N)
  else
    dedup (N.filterMap fun x => match listMembers G (fuelOf G) x with
      | some ms =>
          let j := (ms.length : Int) + n
          if 0 ≤ j then ms[j.toNat]? else none
      | none => none)

mutual
/-- 4.2: "a series of one or more Steps ... or Constraints, which are applied in order from left
to right"; `/` "behaves like a left-associated operator where the left operand is a node set,
the right operand is a Step, and the result is a node set". -/
def evalPath (G : Graph) (val : PNode → Except EErr Term) : Path → NodeSet → Except EErr NodeSet
  | .nil, N => .ok N
  | .cons e rest, N => do
      let N' ← evalElt G val e N
      evalPath G val rest N'

/-- One element. Unicity "checks that the current node set contains exactly one node"
(violation: 422, 4.3.8). A Filter "keeps only the nodes that satisfy the enclosed path, i.e.
those from which the enclosed path reaches at least one node"; with `= value`, "only the nodes
for which that particular value is reached through the enclosed path are kept". The enclosed
path is run from each node separately (Observations). -/
def evalElt (G : Graph) (val : PNode → Except EErr Term) : PathElt → NodeSet → Except EErr NodeSet
  | .step (.fwd p), N => .ok (stepFwd G (.iri p) N)
  | .step (.bwd p), N => .ok (stepBwd G (.iri p) N)
  | .step (.at n), N => .ok (stepAt G n N)
  | .unicity, N => if (dedup N).length = 1 then .ok (dedup N) else .error .unicity
  | .filter p eq, N => do
      let target ← match eq with
        | none => pure none
        | some v => (val v).map some
      let rs ← N.mapM fun x => evalPath G val p [x]
      pure ((N.zip rs).filterMap fun (x, r) => match target with
        | none => if r.isEmpty then none else some x
        | some t => if t ∈ r then some x else none)
end

/-! ## 4.3.6 Cut -/

/-- The blank nodes reached from `b` by following outgoing arcs to blank-node objects, `b`
included ("does the same recursively for all objects of those triples being blank nodes"). -/
def cutSet (G : Graph) (b : Term) : NodeSet :=
  Nat.repeat (fun S => dedup (S ++ G.filterMap fun t =>
    if decide (t.s ∈ S) && t.o.isBNode then some t.o else none)) (fuelOf G) [b]

/-- The triples Cut removes: "all the outgoing arcs for b from the target graph, and does the
same recursively for all objects of those triples being blank nodes. Finally, it removes all
incoming arcs of b." -/
def cutRemoved (G : Graph) (b : Term) : Graph :=
  let S := cutSet G b
  G.filter fun t => decide (t.s ∈ S) || t.o == b

/-- The target graph after Cut. -/
def cutGraph (G : Graph) (b : Term) : Graph := gMinus G (cutRemoved G b)

/-! ## 4.3.7 UpdateList -/

/-- 4.3.7: "A negative index denotes elements from the end of the list counting backwards ...
An omitted value is interpreted as the length of the collection." Indexes out of `0..len`
("greater than the length of the rdf:List", and negative ones before the start) and
`imin > imax` after normalisation give `none` (422, Observations). -/
def normIdx (len : Nat) : Option Int → Option Nat
  | none => some len
  | some i =>
      let j := if i < 0 then (len : Int) + i else i
      if 0 ≤ j ∧ j ≤ len then some j.toNat else none

/-- Both indexes normalised, in order. -/
def normSlice (len : Nat) (sl : Slice) : Option (Nat × Nat) :=
  match normIdx len sl.imin, normIdx len sl.imax with
  | some a, some b => if a ≤ b then some (a, b) else none
  | _, _ => none

/-- 4.3.7, list-level meaning: "it replaces a slice of a list by another list"; "The Slice
expression will denote the slice of the list being preceded by imin elements, and spanning over
(imax - imin) elements." -/
def sliceReplace {α : Type} (xs : List α) (a b : Nat) (ys : List α) : List α :=
  xs.take a ++ ys ++ xs.drop b

/-- The slice itself, as listed in the examples of 4.3.7. -/
def sliceOf {α : Type} (xs : List α) (a b : Nat) : List α := (xs.drop a).take (b - a)

/-- "the object of the triple (s, p, ?) from the target graph" (the first one found). -/
def objOf (G : Graph) (s p : Term) : Term := ((objects G s p).head?).getD rdfNil

/-- Appendix A, the UpdateList algorithm on `rdf:first`/`rdf:rest` arcs, for normalised
indexes `imin ≤ imax`; `col` is the instantiated argument graph of the collection with first
node `fst` and last cell `lst` (none for the empty collection). -/
def updateListAlg (G : Graph) (s p : Term) (imin imax : Nat) (col : Graph)
    (fstLst : Option (Term × Term)) : Graph :=
  -- Let spre be s, ppre be p and opre the object of the triple (s, p, ?) from the target graph.
  -- Repeat imin times: Set spre to opre, ppre to rdf:rest and opre to the object of the triple
  -- (opre, rdf:rest, ?) from the target graph.
  let (spre, ppre, opre) := Nat.repeat (fun (x : Term × Term × Term) =>
    (x.2.2, rdfRest, objOf G x.2.2 rdfRest)) imin (s, p, objOf G s p)
  -- Let spost be spre, ppost be ppre and opost be opre. Repeat (imax-imin) times:
  let (G, spost, ppost, opost) := Nat.repeat (fun (x : Graph × Term × Term × Term) =>
    let (G, sp, pp, op) := x
    -- Remove from the target graph the arcs (spost, ppost, opost).
    let G := gMinus G [⟨sp, pp, op⟩]
    -- Let elt be the object of the triple (opost, rdf:first, ?). Remove from the target graph
    -- the arc (opost, rdf:first, elt). If elt is a blank node, Then apply the Cut operation on
    -- elt.
    let elt := objOf G op rdfFirst
    let G := gMinus G [⟨op, rdfFirst, elt⟩]
    let G := if elt.isBNode then cutGraph G elt else G
    -- Set spost to opost, ppost to rdf:rest and opost to the object of the triple
    -- (opost, rdf:rest, ?) from the target graph.
    (G, op, rdfRest, objOf G op rdfRest)) (imax - imin) (G, spre, ppre, opre)
  -- Remove from the target graph the arcs (spre, ppre, opre) and (spost, ppost, opost).
  let G := gMinus G [⟨spre, ppre, opre⟩, ⟨spost, ppost, opost⟩]
  match fstLst with
  -- If col is the empty collection Then Add in the target graph the arc (spre, ppre, opost).
  | none => gUnion G [⟨spre, ppre, opost⟩]
  -- Else Add all the arcs resulting from the parsing of col to the target graph, ...
  -- Remove from the target graph the arc (lst, rdf:rest, rdf:nil).
  -- Add in the target graph the arcs (spre, ppre, fst) and (lst, rdf:rest, opost).
  | some (fst, lst) =>
      let G := gUnion G col
      let G := gMinus G [⟨lst, rdfRest, rdfNil⟩]
      gUnion G [⟨spre, ppre, fst⟩, ⟨lst, rdfRest, opost⟩]

/-! ## 4.3.1-4.3.7 Statements -/

/-- Execute one statement. -/
def ESt.exec (st : ESt) : Stmt → Except EErr ESt
  | .bind v value path => do
      -- 4.3.1: Value "will be used as starting point when following the path expression";
      -- "The process results in the variable being bound to exactly one node."
      let start ← st.node value
      let N ← evalPath st.G st.node path [start]
      match dedup N with
      | [x] => pure { st with vars := (v, x) :: st.vars }
      | _ => throw .bindNotOne
  | .add g => do
      -- 4.3.2: "All triples in g must be added to the target graph."
      let g ← st.inst g
      pure { st with G := gUnion st.G g }
  | .addNew g => do
      -- 4.3.3: "AddNew fails when trying to add an already existing triple."
      let g ← st.inst g
      if g.any (fun t => decide (t ∈ st.G)) then throw .addNewExisting
      pure { st with G := gUnion st.G g }
  | .delete g => do
      -- 4.3.4: "All triples in g must be removed from the target graph."
      let g ← st.inst g
      pure { st with G := gMinus st.G g }
  | .deleteExisting g => do
      -- 4.3.5: "DeleteExisting fails when trying to delete a non-existing triple."
      let g ← st.inst g
      if g.all (fun t => decide (t ∈ st.G)) then pure { st with G := gMinus st.G g }
      else throw .deleteExistingMissing
  | .cut v => do
      let b ← st.node (.var v)
      if b.isBNode then
        let r := cutRemoved st.G b
        if r.isEmpty then throw .cutNothing
        pure { st with G := gMinus st.G r }
      else throw .cutNotBNode
  | .updateList s p sl col => do
      let sT ← st.node s
      let pT : Term := .iri p
      let o ← match objects st.G sT pT with
        | [o] => pure o
        | _ => throw .noUniqueObject
      let ms ← match listMembers st.G (fuelOf st.G) o with
        | some ms => pure ms
        | none => throw .notCollection
      let (a, b) ← match normSlice ms.length sl with
        | some ab => pure ab
        | none => throw .sliceRange
      let g ← st.inst col.graph
      let cells := col.cells.map (shiftTerm st.off)
      let fl := match cells.head?, cells.getLast? with
        | some f, some l => some (f, l)
        | _, _ => none
      pure { st with G := updateListAlg st.G sT pT a b g fl }

/-- Execute the statements in order. -/
def ESt.run (st : ESt) : List Stmt → Except EErr ESt
  | [] => .ok st
  | s :: ss => do
      let st' ← st.exec s
      st'.run ss

/-- Section 3: "A conforming LD Patch processor is a system capable of executing a Linked Data
patch against an RDF Graph ... It would either return a new graph or update the input graph in
place." -/
def applyPatch (G : Graph) (p : Patch) : Except EErr Graph :=
  (ESt.run { G := G, off := G.freshBound } p.stmts).map (·.G)

/-! ## 4.3.8 Error handling and the server -/

/-- The answer of an LD Patch server to an HTTP PATCH with an LD Patch document: the status
code and the target graph afterwards. -/
structure Response where
  code : Nat
  graph : Graph

/-- A server processing an LD Patch document against the target graph. Parse errors are 400;
execution errors are 422 (400 for an unbound variable); on success the new graph with status
200 (RFC 5789 2.1 also allows 204; the choice is a modelling note). "The server MUST apply the
entire set of changes atomically ... If the entire patch document cannot be successfully
applied ... the server MUST NOT apply any of the changes." -/
def serve (env : Env) (target : Text) (G : Graph) (doc : Text) : Response :=
  match parse env target doc with
  | .error _ => ⟨400, G⟩
  | .ok p => match applyPatch G p with
    | .ok G' => ⟨200, G'⟩
    | .error e => ⟨e.code, G⟩

/-! ## 4.3.9 Pathological graphs -/

/-- Values without variables (`n` and the filter values of a path in 4.3.9 are IRIs or
literals). -/
def constNode : PNode → Except EErr Term
  | .term t => .ok t
  | .var v => .error (.unbound v)

/-- 4.3.9: "a blank node b is said to be unambiguous in G if there exists a couple (n, p) where
n is an IRI or a literal [and] p is a Path Expression such that applying p to {n} results in
the singleton set {b}." -/
def Unambiguous (G : Graph) (b : Term) : Prop :=
  ∃ (n : Term) (p : Path), n.isIriOrLit = true ∧ evalPath G constNode p [n] = .ok [b]

/-- Ambiguous blank nodes ("pathological"). -/
def Ambiguous (G : Graph) (b : Term) : Prop := b.isBNode = true ∧ ¬ Unambiguous G b

/-- "Given an RDF graph G" with an ambiguous blank node: a pathological graph. -/
def Pathological (G : Graph) : Prop := ∃ b, b ∈ G.flatMap (fun t => [t.s, t.o]) ∧ Ambiguous G b

end Owl2Verify.SemWeb.Full.LdPatch
