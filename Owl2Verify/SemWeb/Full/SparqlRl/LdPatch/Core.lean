import Owl2Verify.SemWeb.Full.SparqlRl.Syntax
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Core

  Linked Data Patch Format (W3C Working Group Note 28 July 2015), Sections 3 and 4: the
  abstract patch (statements Bind, Add, AddNew, Delete, DeleteExisting, Cut, UpdateList), path
  expressions (4.2), the operational semantics of every operation (4.3.1-4.3.7, UpdateList by
  the algorithm of Appendix A), the error conditions with their HTTP status codes and the
  atomicity of PATCH (4.3.8), the static checks the document assigns to parsing (unbound
  variables, wrong slice order, undeclared prefixes), and unambiguous blank nodes (4.3.9).

  RDF terms and triples are those of `SparqlRl.Syntax` (triple terms are not used). Blank node
  identifiers of the patch denote fresh blank nodes (`BNode.fresh k`), allocated in order of
  first use; the hypothesis that the target graph has no `fresh` blank nodes is stated where it
  is used. Graphs are lists read as sets.

  Fuel: walks along `rdf:rest` chains, the recursion of Cut and the path filters are bounded by
  the size of the graph plus one (`fuelOf`), which suffices for acyclic chains; a cyclic chain
  is rejected as "not a well-formed collection".
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.LdPatch
open Owl2Verify.SemWeb.Full.SparqlRl

/-! ## Abstract syntax -/

/-- [12] `value ::= iri | literal | VAR1` (and [11] `varOrIRI`). -/
inductive PVal where
  | iri (s : String)
  | lit (l : Literal)
  | var (v : String)
  deriving DecidableEq, Repr

/-- [14] `step ::= '^' iri | iri | INDEX`: StepForward, StepBackward, StepAt. -/
inductive Step where
  | fwd (p : String)
  | bwd (p : String)
  | at (i : Int)
  deriving DecidableEq, Repr

mutual
/-- [13] path elements: `'/' step` or a constraint [15] (`'[' path ('=' value)? ']'` or `'!'`). -/
inductive PathElt where
  | step (s : Step)
  | filter (p : Path) (eq : Option PVal)
  | unicity
/-- [13] `path ::= ( '/' step | constraint )*`. -/
inductive Path where
  | nil
  | cons (e : PathElt) (rest : Path)
end

deriving instance DecidableEq for PathElt, Path

def Path.ofList : List PathElt → Path
  | [] => .nil
  | e :: es => .cons e (Path.ofList es)

/-- Nodes of an argument graph: "LD Patch allows variables in subject and object positions";
    blank node identifiers are scoped to the document. -/
inductive ANode where
  | iri (s : String)
  | lit (l : Literal)
  | bnode (label : String)
  | var (v : String)
  deriving DecidableEq, Repr

/-- A triple of an argument graph (after Turtle expansion of `;`, `,`, `[ ]`, collections). -/
structure ATriple where
  s : ANode
  p : String
  o : ANode
  deriving DecidableEq, Repr

abbrev ArgGraph := List ATriple

/-- [16] `slice ::= INDEX? '..' INDEX?`. -/
structure Slice where
  imin : Option Int
  imax : Option Int
  deriving DecidableEq, Repr

/-- [3] statements. UpdateList's argument is a collection: its elements, and the triples of
    nested structures inside the elements. -/
inductive Stmt where
  | bind (v : String) (value : PVal) (path : Path)
  | add (g : ArgGraph)
  | addNew (g : ArgGraph)
  | delete (g : ArgGraph)
  | deleteExisting (g : ArgGraph)
  | cut (v : String)
  | updateList (s : PVal) (p : String) (slice : Slice) (elems : List ANode) (extra : ArgGraph)
  deriving DecidableEq

/-- [1] `ldpatch ::= prologue statement*`; the prologue's prefixes are kept for the check of
    4.3.8 (prefixed names are expanded in the statements). -/
structure Patch where
  prefixes : List (String × String) := []
  stmts : List Stmt

/-! ## Errors (4.3.8) -/

/-- HTTP status codes required by 4.3.8. -/
inductive Status where
  | badRequest       -- 400
  | unprocessable    -- 422
  deriving DecidableEq, Repr

instance {α : Type} [DecidableEq α] : DecidableEq (Except Status α) := fun a b =>
  match a, b with
  | .ok x, .ok y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun h' => by cases h'; exact h rfl)
  | .error x, .error y => if h : x = y then isTrue (h ▸ rfl) else isFalse (fun h' => by cases h'; exact h rfl)
  | .ok _, .error _ => isFalse (fun h => by cases h)
  | .error _, .ok _ => isFalse (fun h => by cases h)

def Status.code : Status → Nat
  | .badRequest => 400
  | .unprocessable => 422

/-! ## State -/

/-- Execution state: the target graph, variable bindings ("The value of a variables is the last
    node to which it was bound"), and the document-scoped blank nodes. -/
structure PState where
  G : Graph
  vars : List (String × Term) := []
  bnodes : List (String × Nat) := []
  next : Nat := 0

def rdfFirst : Term := .iri (rdfNs "first")
def rdfRest : Term := .iri (rdfNs "rest")
def rdfNil : Term := .iri (rdfNs "nil")

def fuelOf (G : Graph) : Nat := G.length + 1

/-- Value of a `PVal` ([12]); an unbound variable is a 400 (4.3.8 last item). -/
def PState.value (st : PState) : PVal → Except Status Term
  | .iri s => .ok (.iri s)
  | .lit l => .ok (.lit l)
  | .var v => match st.vars.lookup v with
      | some t => .ok t
      | none => .error .badRequest

/-- Instantiate an argument graph node; a blank node identifier denotes a fresh blank node,
    the same for every use in the document (4.1). -/
def PState.node (st : PState) : ANode → Except Status (Term × PState)
  | .iri s => .ok (.iri s, st)
  | .lit l => .ok (.lit l, st)
  | .var v => match st.vars.lookup v with
      | some t => .ok (t, st)
      | none => .error .badRequest
  | .bnode b => match st.bnodes.lookup b with
      | some k => .ok (.bnode (.fresh k), st)
      | none => .ok (.bnode (.fresh st.next), { st with bnodes := (b, st.next) :: st.bnodes, next := st.next + 1 })

/-- 4.1 "Turtle semantics must be applied to parse them as a set of triples that we call an
    argument graph". -/
def PState.argGraph (st : PState) : ArgGraph → Except Status (Graph × PState)
  | [] => .ok ([], st)
  | t :: ts => do
      let (s, st) ← st.node t.s
      let (o, st) ← st.node t.o
      let (g, st) ← st.argGraph ts
      pure (⟨s, .iri t.p, o⟩ :: g, st)

/-! ## 4.2 Path expressions -/

def setAdd (N : List Term) (x : Term) : List Term := if N.contains x then N else N ++ [x]
def setOf (N : List Term) : List Term := N.foldl setAdd []

/-- StepForward: "following the corresponding outgoing arcs". -/
def stepFwd (G : Graph) (p : Term) (N : List Term) : List Term :=
  setOf (G.filterMap (fun t => if N.contains t.s && t.p == p then some t.o else none))

/-- StepBackward: "following the corresponding incoming arcs in reverse". -/
def stepBwd (G : Graph) (p : Term) (N : List Term) : List Term :=
  setOf (G.filterMap (fun t => if N.contains t.o && t.p == p then some t.s else none))

/-- The members of the RDF collection starting at `x` (following `rdf:rest`), with fuel. -/
def listMembers (G : Graph) : Nat → Term → Option (List Term)
  | 0, _ => none
  | f + 1, x =>
      if x == rdfNil then some [] else
      match stepFwd G rdfFirst [x], stepFwd G rdfRest [x] with
      | [e], [r] => (listMembers G f r).map (e :: ·)
      | _, _ => none

/-- StepAt: "following n rdf:rest arcs and one rdf:first arc ... A negative index n denotes the
    n-th element from the end of the list counting backwards." -/
def stepAt (G : Graph) (i : Int) (N : List Term) : List Term :=
  if 0 ≤ i then
    stepFwd G rdfFirst ((List.range i.toNat).foldl (fun N _ => stepFwd G rdfRest N) N)
  else
    setOf (N.filterMap fun x => match listMembers G (fuelOf G) x with
      | some ms =>
          let j := (ms.length : Int) + i
          if 0 ≤ j then ms[j.toNat]? else none
      | none => none)

mutual
/-- Evaluate a path on a node set, left to right. A violated unicity constraint is a 422
    (4.3.8). -/
def evalPath (G : Graph) (val : PVal → Except Status Term) : Path → List Term → Except Status (List Term)
  | .nil, N => .ok N
  | .cons e rest, N => do
      let N' ← evalElt G val e N
      evalPath G val rest N'
/-- One step or constraint. A filter "keeps only the nodes that satisfy the enclosed path, i.e.
    those from which the enclosed path reaches at least one node", or with `= value`, "only the
    nodes for which that particular value is reached". -/
def evalElt (G : Graph) (val : PVal → Except Status Term) : PathElt → List Term → Except Status (List Term)
  | .step (.fwd p), N => .ok (stepFwd G (.iri p) N)
  | .step (.bwd p), N => .ok (stepBwd G (.iri p) N)
  | .step (.at i), N => .ok (stepAt G i N)
  | .unicity, N => if (setOf N).length = 1 then .ok N else .error .unprocessable
  | .filter p eq, N => do
      let rs ← N.mapM (fun x => evalPath G val p [x])
      let target ← match eq with
        | none => pure none
        | some v => (val v).map some
      pure ((N.zip rs).filterMap (fun (x, r) => match target with
        | none => if r.isEmpty then none else some x
        | some t => if r.contains t then some x else none))
end

/-! ## 4.3 Operations -/

def graphUnion (G g : Graph) : Graph := g.foldl (fun G t => if G.contains t then G else G ++ [t]) G
def graphMinus (G g : Graph) : Graph := G.filter (fun t => !g.contains t)

/-- Blank nodes reachable from `b` by outgoing arcs to blank node objects, including `b`. -/
def cutClosure (G : Graph) : Nat → List Term → List Term → List Term
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | f + 1, seen, x :: todo =>
      if seen.contains x then cutClosure G f seen todo else
      let objs := G.filterMap (fun t => if t.s == x then
        (match t.o with | .bnode _ => some t.o | _ => none) else none)
      cutClosure G f (seen ++ [x]) (todo ++ objs)

/-- 4.3.6 Cut on blank node `b`: "removes all the outgoing arcs for b from the target graph, and
    does the same recursively for all objects of those triples being blank nodes. Finally, it
    removes all incoming arcs of b." Returns the new graph and the removed triples. -/
def cutGraph (G : Graph) (b : Term) : Graph × Graph :=
  let C := cutClosure G (fuelOf G * fuelOf G) [] [b]
  let removed := G.filter (fun t => C.contains t.s || t.o == b)
  (G.filter (fun t => !(C.contains t.s || t.o == b)), removed)

/-- The unique object of `(s, p, ?)`, if there is exactly one. -/
def uniqueObj (G : Graph) (s p : Term) : Option Term :=
  match stepFwd G p [s] with
  | [o] => some o
  | _ => none

/-- The first object of `(s, p, ?)` ("the object of the triple (s, p, ?) from the target
    graph"). -/
def objOf (G : Graph) (s p : Term) : Term :=
  (G.find? (fun t => t.s == s && t.p == p)).map (·.o) |>.getD rdfNil

/-- 4.3.7: normalise slice indexes for a list of length `len`: "A negative index denotes
    elements from the end of the list counting backwards ... An omitted value is interpreted as
    the length of the collection." `none`: an index out of range (4.3.8 "greater than the
    length of the rdf:List"), or the indexes in the wrong order after normalisation
    (Observation 13). -/
def normSlice (len : Nat) (sl : Slice) : Option (Nat × Nat) :=
  let norm : Option Int → Option Nat := fun i => match i with
    | none => some len
    | some i => let j := if i < 0 then (len : Int) + i else i
                if 0 ≤ j ∧ j ≤ len then some j.toNat else none
  match norm sl.imin, norm sl.imax with
  | some a, some b => if a ≤ b then some (a, b) else none
  | _, _ => none

/-- 4.3.7 list-level meaning: "it replaces a slice of a list by another list"; the slice is
    "preceded by i_min elements, and spanning over (i_max - i_min) elements". -/
def sliceReplace {α : Type} (xs : List α) (a b : Nat) (ys : List α) : List α :=
  xs.take a ++ ys ++ xs.drop b

/-- Build the arcs of a new collection with cells `fresh k, fresh (k+1), ...`: the triples,
    the first cell, the last cell. -/
def buildCollection (elems : List Term) (k : Nat) : Graph × Option Term × Option Term :=
  let cells := (List.range elems.length).map (fun i => Term.bnode (.fresh (k + i)))
  let firsts := (cells.zip elems).map (fun (c, e) => (⟨c, rdfFirst, e⟩ : Triple))
  let rests := (cells.zip ((cells.drop 1) ++ [rdfNil])).map (fun (c, r) => (⟨c, rdfRest, r⟩ : Triple))
  (firsts ++ rests, cells.head?, cells.getLast?)

/-- Appendix A, the UpdateList algorithm on `rdf:first` / `rdf:rest` arcs, for
    `UpdateList s p imin..imax col` with normalised indexes, the collection elements, the
    triples of nested structures, and the first unused fresh blank node counter. -/
def updateListAlg (G : Graph) (s p : Term) (imin imax : Nat) (col : List Term) (k : Nat) :
    Graph :=
  -- Let s_pre be s, p_pre be p and o_pre the object of (s, p, ?)
  let o := objOf G s p
  -- Repeat i_min times
  let (spre, ppre, opre) := (List.range imin).foldl (fun (x : Term × Term × Term) _ =>
    (x.2.2, rdfRest, objOf G x.2.2 rdfRest)) (s, p, o)
  -- Repeat (i_max - i_min) times, removing arcs and cutting blank node elements
  let (G, spost, ppost, opost) := (List.range (imax - imin)).foldl
    (fun (x : Graph × Term × Term × Term) _ =>
      let (G, sp, pp, op) := x
      let G := G.filter (fun t => t != ⟨sp, pp, op⟩)
      let elt := objOf G op rdfFirst
      let G := G.filter (fun t => t != ⟨op, rdfFirst, elt⟩)
      let G := match elt with | .bnode _ => (cutGraph G elt).1 | _ => G
      let next := objOf G op rdfRest
      (G, op, rdfRest, next)) (G, spre, ppre, opre)
  -- Remove (s_pre, p_pre, o_pre) and (s_post, p_post, o_post)
  let G := G.filter (fun t => t != ⟨spre, ppre, opre⟩ && t != ⟨spost, ppost, opost⟩)
  if col.isEmpty then graphUnion G [⟨spre, ppre, opost⟩]
  else
    let (arcs, fst, lst) := buildCollection col k
    let G := graphUnion G arcs
    match fst, lst with
    | some fst, some lst =>
        let G := G.filter (fun t => t != ⟨lst, rdfRest, rdfNil⟩)
        graphUnion G [⟨spre, ppre, fst⟩, ⟨lst, rdfRest, opost⟩]
    | _, _ => G

/-- One statement (4.3.1-4.3.7) with the error conditions of 4.3.8. -/
def PState.exec (st : PState) : Stmt → Except Status PState
  | .bind v value path => do
      let start ← st.value value
      let N ← evalPath st.G st.value path [start]
      -- "If a Bind statement fails to match exactly one node" → 422
      match setOf N with
      | [x] => pure { st with vars := (v, x) :: st.vars }
      | _ => throw .unprocessable
  | .add g => do
      let (g, st) ← st.argGraph g
      pure { st with G := graphUnion st.G g }
  | .addNew g => do
      let (g, st) ← st.argGraph g
      -- "If a AddNew attempts to add an already existing triple" → 422
      if g.any (st.G.contains ·) then throw .unprocessable
      pure { st with G := graphUnion st.G g }
  | .delete g => do
      let (g, st) ← st.argGraph g
      pure { st with G := graphMinus st.G g }
  | .deleteExisting g => do
      let (g, st) ← st.argGraph g
      -- "If a DeleteExisting attempts to remove a non-existing triple" → 422
      if g.all (st.G.contains ·) then pure { st with G := graphMinus st.G g }
      else throw .unprocessable
  | .cut v => do
      let b ← st.value (.var v)
      match b with
      | .bnode _ =>
          let (G', removed) := cutGraph st.G b
          -- "If a Cut operation fails to remove any triple" → 422
          if removed.isEmpty then throw .unprocessable
          pure { st with G := G' }
      -- "If a Cut operation is called on a variable not bound to a blank node" → 422
      | _ => throw .unprocessable
  | .updateList s p sl elems extra => do
      let sT ← st.value s
      -- "If the subject and predicate ... do not have a unique object, or if this object is
      -- not a well-formed collection" → 422
      let some o := uniqueObj st.G sT (.iri p) | throw .unprocessable
      let some ms := listMembers st.G (fuelOf st.G) o | throw .unprocessable
      let some (a, b) := normSlice ms.length sl | throw .unprocessable
      let (col, st) ← elems.foldlM (fun (acc : List Term × PState) e => do
        let (t, st) ← acc.2.node e
        pure (acc.1 ++ [t], st)) ([], st)
      let (ex, st) ← st.argGraph extra
      let G := updateListAlg st.G sT (.iri p) a b col st.next
      pure { st with G := graphUnion G ex, next := st.next + col.length }

/-! ## Static checks assigned to parsing (4.3.8: 400 Bad Request) -/

def PVal.vars : PVal → List String
  | .var v => [v]
  | _ => []

mutual
def Path.vars : Path → List String
  | .nil => []
  | .cons e r => e.vars ++ r.vars
def PathElt.vars : PathElt → List String
  | .step _ | .unicity => []
  | .filter p eq => p.vars ++ (eq.map PVal.vars).getD []
end

def ANode.vars : ANode → List String
  | .var v => [v]
  | _ => []

def ArgGraph.vars (g : ArgGraph) : List String := g.flatMap (fun t => t.s.vars ++ t.o.vars)

/-- Variables a statement uses. -/
def Stmt.uses : Stmt → List String
  | .bind _ value path => value.vars ++ path.vars
  | .add g | .addNew g | .delete g | .deleteExisting g => ArgGraph.vars g
  | .cut v => [v]
  | .updateList s _ _ elems extra => s.vars ++ elems.flatMap ANode.vars ++ ArgGraph.vars extra

/-- "If a variable is used without being previously bound, then the parsing fails" (400). -/
def varsBoundBefore : List String → List Stmt → Bool
  | _, [] => true
  | bound, s :: rest =>
      s.uses.all (bound.contains ·) &&
      varsBoundBefore (match s with | .bind v _ _ => v :: bound | _ => bound) rest

/-- "If the indexes in a slice expression are in the wrong order (e.g. 2868..42), then the
    parsing fails" (400). Read for two indexes of the same sign (Observation 13). -/
def sliceOrderOK (sl : Slice) : Bool :=
  match sl.imin, sl.imax with
  | some a, some b => if (0 ≤ a) == (0 ≤ b) then a ≤ b else true
  | _, _ => true

def Stmt.sliceOK : Stmt → Bool
  | .updateList _ _ sl _ _ => sliceOrderOK sl
  | _ => true

/-- "If a prefix name (PNAME_NS) is used without being previously declared, then the parsing
    fails" (400): the prefixes used in the statements, against the prologue. -/
def prefixesDeclared (prologue : List (String × String)) (used : List String) : Bool :=
  used.all (fun p => (prologue.lookup p).isSome)

/-- The static checks of a patch (the prefixed names used are given, since the abstract
    statements hold expanded IRIs). -/
def Patch.staticOK (p : Patch) (usedPrefixes : List String) : Bool :=
  prefixesDeclared p.prefixes usedPrefixes && varsBoundBefore [] p.stmts && p.stmts.all Stmt.sliceOK

/-! ## Processors and servers -/

/-- A conforming LD Patch processor: execute the statements in order on the target graph. -/
def applyPatch (G : Graph) (p : Patch) : Except Status Graph :=
  (p.stmts.foldlM PState.exec { G := G }).map (·.G)

/-- 4.3.8 server behaviour: status 400 if the static checks fail; otherwise the patch is
    applied "atomically": on any failure the status of the failure and the unchanged graph,
    on success 200 and the new graph. -/
def serve (G : Graph) (p : Patch) (usedPrefixes : List String) : Nat × Graph :=
  if !p.staticOK usedPrefixes then (400, G) else
  match applyPatch G p with
  | .ok G' => (200, G')
  | .error e => (e.code, G)

/-- 4.3.8 (RFC 5789): "If the entire patch document cannot be successfully applied ... the
    server MUST NOT apply any of the changes". -/
theorem serve_atomic (G : Graph) (p : Patch) (u : List String) :
    (serve G p u).1 ≠ 200 → (serve G p u).2 = G := by
  unfold serve
  split
  · intro _; rfl
  · split
    · intro h; exact absurd rfl h
    · intro _; rfl

/-- A failure is reported with 400 or 422 only. -/
theorem serve_codes (G : Graph) (p : Patch) (u : List String) :
    (serve G p u).1 = 200 ∨ (serve G p u).1 = 400 ∨ (serve G p u).1 = 422 := by
  unfold serve
  split
  · exact Or.inr (Or.inl rfl)
  · split
    · exact Or.inl rfl
    · rename_i e _
      cases e
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- Instantiating an argument graph fails only with 400 (an unbound variable). -/
theorem node_err (st : PState) (a : ANode) (e : Status) (h : st.node a = .error e) :
    e = .badRequest := by
  cases a with
  | iri s => simp [PState.node] at h
  | lit l => simp [PState.node] at h
  | var v =>
      simp only [PState.node] at h
      split at h
      · cases h
      · cases h; rfl
  | bnode b =>
      simp only [PState.node] at h
      split at h <;> cases h

theorem argGraph_err (g : ArgGraph) : ∀ (st : PState) (e : Status),
    st.argGraph g = .error e → e = .badRequest := by
  induction g with
  | nil => intro st e h; simp [PState.argGraph] at h
  | cons t ts ih =>
      intro st e h
      simp only [PState.argGraph, bind, Except.bind] at h
      split at h
      · rename_i e' h1; cases h; exact node_err _ _ _ h1
      · split at h
        · rename_i e' h1; cases h; exact node_err _ _ _ h1
        · split at h
          · rename_i e' h1; cases h; exact ih _ _ h1
          · cases h

/-- 4.3.2 "If an argument graph contains one or more triples that already exist in the target
    graph, the Add operation does not fail": Add never yields 422 (only an unbound variable,
    400, can stop it). -/
theorem add_not_422 (st : PState) (g : ArgGraph) : st.exec (.add g) ≠ .error .unprocessable := by
  intro h
  simp only [PState.exec, bind, Except.bind] at h
  split at h
  · rename_i e h1; cases h; cases argGraph_err g st _ h1
  · cases h

/-- 4.3.4 Delete "does not fail if one of those triples did not exist in the target graph". -/
theorem delete_not_422 (st : PState) (g : ArgGraph) : st.exec (.delete g) ≠ .error .unprocessable := by
  intro h
  simp only [PState.exec, bind, Except.bind] at h
  split at h
  · rename_i e h1; cases h; cases argGraph_err g st _ h1
  · cases h

/-! ## 4.3.9 Pathological graphs -/

/-- 4.3.9: "a blank node b is said to be unambiguous in G if there exists a couple (n, p) where
    n is an IRI or a literal [and] p is a Path Expression such that applying p to {n} results
    in the singleton set {b}". -/
def constVal : PVal → Except Status Term
  | .iri s => .ok (.iri s)
  | .lit l => .ok (.lit l)
  | .var _ => .error .badRequest

def isIriOrLit : Term → Prop
  | .iri _ | .lit _ => True
  | _ => False

def Unambiguous (G : Graph) (b : Term) : Prop :=
  ∃ (nd : Term) (p : Path), isIriOrLit nd ∧ evalPath G constVal p [nd] = .ok [b]

end Owl2Verify.SemWeb.Full.SparqlRl.LdPatch
