import Owl2Verify.SemWeb.Full.LdPatch.Rdf

/-!
# LD Patch: abstract syntax (the "Linked Data patch" of Section 3)

Section 3: "A conforming LD Patch parser is a system capable of parsing LD Patch documents.
The resulting abstract concept is called a Linked Data patch". The document gives no abstract
syntax of its own (D.2: "Removed the abstract model section"), so the abstract syntax below is
read off the grammar of Section 6 and the components named in Section 4.3:

* Bind: "defined by three components: Var, Value and Path" (4.3.1);
* Add, AddNew, Delete, DeleteExisting: "a single argument: an argument graph g" (4.3.2-4.3.5);
* Cut: a variable (grammar [9]);
* UpdateList: "four components: a variable or IRI, a predicate, a Slice expression, and an
  argument graph containing an RDF collection" (4.3.7).

Argument graphs are the result of applying Turtle semantics to `triples` / `collection` (4.1),
with variables allowed in subject and object positions. IRIs are already resolved and prefixed
names already expanded (done by the parser, `Parser.lean`).
-/

namespace Owl2Verify.SemWeb.Full.LdPatch

/-- A node of an argument graph, or a `value` ([12] `iri | literal | VAR1`) or `varOrIRI`
([11]): an RDF term or a variable (4.1 "LD Patch allows variables in subject and object
positions"). -/
inductive PNode where
  | term (t : Term)
  | var (name : Text)
  deriving DecidableEq, Repr

/-- A triple of an argument graph; the predicate is an IRI ([11t] `predicate ::= iri`, [9t]
`'a'` is `rdf:type`). -/
structure ATriple where
  s : PNode
  p : Term
  o : PNode
  deriving DecidableEq, Repr

/-- 4.1 "a set of triples that we call an argument graph". -/
abbrev ArgGraph := List ATriple

/-- [14] `step ::= '^' iri | iri | INDEX` (4.2: StepForward, StepBackward, StepAt). -/
inductive Step where
  | fwd (p : Text)
  | bwd (p : Text)
  | at (n : Int)
  deriving DecidableEq, Repr

mutual
/-- One element of [13] `path ::= ( '/' step | constraint )*`; [15] `constraint ::= '[' path
( '=' value )? ']' | '!'` (4.2: Filter with an optional equality constraint, Unicity). -/
inductive PathElt where
  | step (s : Step)
  | filter (p : Path) (eq : Option PNode)
  | unicity
/-- [13] path expressions, as a list of elements applied "in order from left to right". -/
inductive Path where
  | nil
  | cons (e : PathElt) (rest : Path)
end

deriving instance DecidableEq for PathElt, Path
deriving instance Repr for PathElt, Path

/-- Build a path from a list of elements. -/
def Path.ofList : List PathElt → Path
  | [] => .nil
  | e :: es => .cons e (Path.ofList es)

/-- [16] `slice ::= INDEX? '..' INDEX?` (4.3.7 "two optional 0-based indexes imin and
imax"). -/
structure Slice where
  imin : Option Int
  imax : Option Int
  deriving DecidableEq, Repr

/-- The argument of UpdateList: "an argument graph containing an RDF collection" (4.3.7).
`cells` are the blank nodes of the collection's cells in order, `elems` the members in order,
`extra` the triples of nested structures inside the members (e.g. `[ ... ]` members). -/
structure Coll where
  cells : List Term
  elems : List PNode
  extra : ArgGraph
  deriving DecidableEq, Repr

/-- The first node of the collection (`rdf:nil` for the empty collection). -/
def Coll.head (c : Coll) : PNode :=
  match c.cells with
  | x :: _ => .term x
  | [] => .term rdfNil

/-- Turtle semantics of a collection ([15t], Turtle 7: "rdf:first" / "rdf:rest" arcs, the last
cell's rest is `rdf:nil`): the arcs of the cells. -/
def collArcs : List Term → List PNode → ArgGraph
  | c :: cs, e :: es =>
      ⟨.term c, rdfFirst, e⟩ ::
      ⟨.term c, rdfRest, match cs with | c' :: _ => .term c' | [] => .term rdfNil⟩ ::
      collArcs cs es
  | _, _ => []

/-- The whole argument graph of an UpdateList collection. -/
def Coll.graph (c : Coll) : ArgGraph := collArcs c.cells c.elems ++ c.extra

/-- [3] statements; the components named in 4.3.1-4.3.7. -/
inductive Stmt where
  | bind (var : Text) (value : PNode) (path : Path)
  | add (g : ArgGraph)
  | addNew (g : ArgGraph)
  | delete (g : ArgGraph)
  | deleteExisting (g : ArgGraph)
  | cut (var : Text)
  | updateList (s : PNode) (p : Text) (slice : Slice) (col : Coll)
  deriving DecidableEq, Repr

/-- [1] `ldpatch ::= prologue statement*`; the prologue's prefix declarations are kept (they
are already applied to the statements). -/
structure Patch where
  prefixes : List (Text × Text)
  stmts : List Stmt
  deriving DecidableEq, Repr

/-! ## Variables used by a statement (for the check "a variable is used without being
previously bound", 4.3.8) -/

def PNode.vars : PNode → List Text
  | .var v => [v]
  | .term _ => []

mutual
def Path.vars : Path → List Text
  | .nil => []
  | .cons e r => e.vars ++ r.vars
def PathElt.vars : PathElt → List Text
  | .step _ | .unicity => []
  | .filter p eq => p.vars ++ (match eq with | some v => v.vars | none => [])
end

def ArgGraph.vars (g : ArgGraph) : List Text := g.flatMap (fun t => t.s.vars ++ t.o.vars)

/-- Variables a statement reads. -/
def Stmt.uses : Stmt → List Text
  | .bind _ value path => value.vars ++ path.vars
  | .add g | .addNew g | .delete g | .deleteExisting g => ArgGraph.vars g
  | .cut v => [v]
  | .updateList s _ _ col => s.vars ++ ArgGraph.vars col.graph

/-- Variables bound before each statement, in order: 4.3.1 "After being bound, the variable can
be used in the subsequent statements." -/
def varsBoundBefore : List Text → List Stmt → Bool
  | _, [] => true
  | bound, s :: rest =>
      s.uses.all (fun v => decide (v ∈ bound)) &&
      varsBoundBefore (match s with | .bind v _ _ => v :: bound | _ => bound) rest

end Owl2Verify.SemWeb.Full.LdPatch
