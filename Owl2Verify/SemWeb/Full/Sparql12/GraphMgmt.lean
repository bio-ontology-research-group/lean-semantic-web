import Owl2Verify.SemWeb.Full.Sparql12.Update

/-!
  Owl2Verify.SemWeb.Full.Sparql12.GraphMgmt

  SPARQL 1.2 Update 4.3.5 Clear Operation and 4.4 Graph Management Operations (Create, Drop)
  as functions on graph stores, and the shortcuts COPY, MOVE and ADD of 3.2.3-3.2.5; the
  success and failure conditions of 3.2.1-3.2.5.  Graph stores that "do not record empty named
  graphs" are a parameter of the failure conditions.
-/

namespace Owl2Verify.SemWeb.Full.Sparql12

deriving instance DecidableEq for Dataset

/-! ## Graph store updates -/

/-- Replace (or add) the graph of the slot `n`. -/
def GraphStore.setNamed (GS : GraphStore) (n : Term) (G : Graph) : GraphStore :=
  if (GS.graphOf? n).isSome then
    { GS with named := GS.named.map fun (m, H) => if m == n then (m, G) else (m, H) }
  else { GS with named := GS.named ++ [(n, G)] }

def GraphStore.removeNamed (GS : GraphStore) (n : Term) : GraphStore :=
  { GS with named := GS.named.filter fun (m, _) => !(m == n) }

/-! ## 4.3.5 Clear, 4.4.1 Create, 4.4.2 Drop (the formal definitions) -/

/-- 4.3.5 OpClear(GS, iri) = GS if iri is not a graph name; otherwise the slot of iri holds the
empty graph. -/
def opClear (GS : GraphStore) (iri : Term) : GraphStore :=
  if (GS.graphOf? iri).isNone then GS else GS.setNamed iri []

/-- 4.3.5 OpCleardef(GS) = {{}} union {(iri_i, G_i)}. -/
def opCleardef (GS : GraphStore) : GraphStore := { GS with dflt := [] }

/-- 4.3.5 OpClearnamed(GS) = {DG} union {(iri_i, {})}. -/
def opClearnamed (GS : GraphStore) : GraphStore :=
  { GS with named := GS.named.map fun (n, _) => (n, []) }

/-- 4.3.5 OpClearall(GS) = {{}} union {(iri_i, {})}. -/
def opClearall (GS : GraphStore) : GraphStore := opCleardef (opClearnamed GS)

/-- 4.4.1 OpCreate(GS, iri) = GS union {(iri, {})} if iri is not a graph name; otherwise GS. -/
def opCreate (GS : GraphStore) (iri : Term) : GraphStore :=
  if (GS.graphOf? iri).isNone then { GS with named := GS.named ++ [(iri, [])] } else GS

/-- 4.4.2 OpDrop(GS, iri) = GS if iri is not a graph name; otherwise the slot is removed. -/
def opDrop (GS : GraphStore) (iri : Term) : GraphStore :=
  if (GS.graphOf? iri).isNone then GS else GS.removeNamed iri

/-- 4.4.2 OpDropdef(GS) = OpCleardef(GS) ("the default graph cannot be removed"). -/
def opDropdef (GS : GraphStore) : GraphStore := opCleardef GS

/-- 4.4.2 OpDropnamed(GS) = {DG}. -/
def opDropnamed (GS : GraphStore) : GraphStore := { GS with named := [] }

/-- 4.4.2 OpDropall(GS) = {{}}. -/
def opDropall (_GS : GraphStore) : GraphStore := ⟨[], []⟩

/-! ## 3.2.1-3.2.5 CREATE, DROP, CLEAR with SILENT; COPY, MOVE, ADD -/

/-- A graph reference of the graph management syntax: `DEFAULT` or `GRAPH iri`. -/
inductive GRef where
  | dflt
  | named (iri : Term)
  deriving DecidableEq, Repr

def GraphStore.graphAt? (GS : GraphStore) : GRef → Option Graph
  | .dflt => some GS.dflt
  | .named n => GS.graphOf? n

def GraphStore.setAt (GS : GraphStore) : GRef → Graph → GraphStore
  | .dflt, G => { GS with dflt := G }
  | .named n, G => GS.setNamed n G

/-- 3.2.1 CREATE: "For stores that record empty graphs, this will create a new empty graph in
the store ... If the graph already exists, then a failure SHOULD be returned, except when the
SILENT keyword is used; ... the contents of already existing graphs are unchanged.  If the graph
may not be created (`canCreate`), then a failure MUST be returned, except when the SILENT
keyword is used.  Stores that do not record empty named graphs will always return success on
creation of a non-existing graph."  Failure is `none`; with SILENT a failure leaves the store
unchanged. -/
def doCreate (recordsEmpty silent : Bool) (canCreate : Term → Bool) (GS : GraphStore) (iri : Term) :
    Option GraphStore :=
  if (GS.graphOf? iri).isSome then
    (if recordsEmpty && !silent then none else some GS)
  else if !canCreate iri then (if silent then some GS else none)
  else some (if recordsEmpty then opCreate GS iri else GS)

/-- 3.2.2 DROP of a named graph: "If the store records the existence of empty graphs, then the
service, by default, SHOULD return failure if the specified named graph does not exist. If SILENT
is present, the result of the operation will always be success.  Stores that do not record empty
graphs will always return success." -/
def doDrop (recordsEmpty silent : Bool) (GS : GraphStore) (iri : Term) : Option GraphStore :=
  if (GS.graphOf? iri).isNone then (if recordsEmpty && !silent then none else some GS)
  else some (opDrop GS iri)

/-- 3.2 CLEAR of a named graph (same failure rule as DROP). -/
def doClear (recordsEmpty silent : Bool) (GS : GraphStore) (iri : Term) : Option GraphStore :=
  if (GS.graphOf? iri).isNone then (if recordsEmpty && !silent then none else some GS)
  else some (opClear GS iri)

/-- 3.2.3 COPY: "inserting all data from an input graph into a destination graph.  Data from the
input graph is not affected, but data from the destination graph, if any, is removed before
insertion"; copying a graph onto itself leaves the data as it was. -/
def opCopy (GS : GraphStore) (src dst : GRef) : GraphStore :=
  if src = dst then GS else GS.setAt dst ((GS.graphAt? src).getD [])

/-- 3.2.4 MOVE: COPY, then "the input graph is removed after insertion" (DROP: the default graph
is cleared); moving a graph onto itself leaves the data as it was. -/
def opMove (GS : GraphStore) (src dst : GRef) : GraphStore :=
  if src = dst then GS else
  match src with
  | .dflt => opCleardef (opCopy GS src dst)
  | .named n => (opCopy GS src dst).removeNamed n

/-- 3.2.5 ADD: "inserting all data from an input graph into a destination graph ... initial data
from the destination graph, if any, is kept intact"; "If the destination graph does not exist, it
will be created". -/
def opAdd (GS : GraphStore) (src dst : GRef) : GraphStore :=
  GS.setAt dst (gUnion ((GS.graphAt? dst).getD []) ((GS.graphAt? src).getD []))

/-- 3.2.3-3.2.5 the failure rule of COPY, MOVE, ADD: "By default, the service MAY return failure
if the input graph does not exist.  If SILENT is present, the result of the operation will always
be success" -- failure only when the store records empty graphs, the graph does not exist and
SILENT is absent. -/
def doCopyLike (op : GraphStore → GRef → GRef → GraphStore) (recordsEmpty silent : Bool)
    (GS : GraphStore) (src dst : GRef) : Option GraphStore :=
  if (GS.graphAt? src).isNone && recordsEmpty && !silent then none else some (op GS src dst)

/-! ## Checks -/

def gx (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
def tr1 : Triple := (gx "s", gx "p", gx "o")
def tr2 : Triple := (gx "s2", gx "p", gx "o")
def tr3 : Triple := (gx "s3", gx "p", gx "o")
def store0 : GraphStore := ⟨[tr1], [(gx "a", [tr2]), (gx "b", [tr3])]⟩

/-- CLEAR / DROP variants of 4.3.5 and 4.4.2 on a store with graphs a and b. -/
theorem clear_drop_variants :
    opClear store0 (gx "a") = ⟨[tr1], [(gx "a", []), (gx "b", [tr3])]⟩ ∧
    opClear store0 (gx "zz") = store0 ∧
    opCleardef store0 = ⟨[], [(gx "a", [tr2]), (gx "b", [tr3])]⟩ ∧
    opClearnamed store0 = ⟨[tr1], [(gx "a", []), (gx "b", [])]⟩ ∧
    opClearall store0 = ⟨[], [(gx "a", []), (gx "b", [])]⟩ ∧
    opDrop store0 (gx "a") = ⟨[tr1], [(gx "b", [tr3])]⟩ ∧
    opDrop store0 (gx "zz") = store0 ∧
    opDropdef store0 = opCleardef store0 ∧
    opDropnamed store0 = ⟨[tr1], []⟩ ∧
    opDropall store0 = ⟨[], []⟩ := by decide +kernel

/-- CREATE: a new empty slot; an existing graph is unchanged. -/
theorem create_cases :
    opCreate store0 (gx "c") = ⟨[tr1], [(gx "a", [tr2]), (gx "b", [tr3]), (gx "c", [])]⟩ ∧
    opCreate store0 (gx "a") = store0 ∧
    doCreate true false (fun _ => true) store0 (gx "a") = none ∧
    doCreate true true (fun _ => true) store0 (gx "a") = some store0 ∧
    doCreate false false (fun _ => true) store0 (gx "c") = some store0 ∧
    doCreate true false (fun _ => false) store0 (gx "c") = none ∧
    doCreate true true (fun _ => false) store0 (gx "c") = some store0 := by decide +kernel

/-- DROP / CLEAR of a missing graph: failure only for a store that records empty graphs, without
SILENT. -/
theorem drop_failure :
    doDrop true false store0 (gx "zz") = none ∧ doDrop true true store0 (gx "zz") = some store0 ∧
    doDrop false false store0 (gx "zz") = some store0 ∧
    doClear true false store0 (gx "zz") = none ∧
    doDrop true false store0 (gx "a") = some (opDrop store0 (gx "a")) := by decide +kernel

/-- COPY, MOVE and ADD, including the difference to DROP/INSERT when source and destination are
the same graph. -/
theorem copy_move_add :
    opCopy store0 .dflt (.named (gx "a")) = ⟨[tr1], [(gx "a", [tr1]), (gx "b", [tr3])]⟩ ∧
    opCopy store0 (.named (gx "a")) (.named (gx "a")) = store0 ∧
    opMove store0 (.named (gx "a")) (.named (gx "b")) = ⟨[tr1], [(gx "b", [tr2])]⟩ ∧
    opMove store0 .dflt (.named (gx "a")) = ⟨[], [(gx "a", [tr1]), (gx "b", [tr3])]⟩ ∧
    opMove store0 (.named (gx "a")) (.named (gx "a")) = store0 ∧
    opAdd store0 (.named (gx "a")) (.named (gx "b")) = ⟨[tr1], [(gx "a", [tr2]), (gx "b", [tr3, tr2])]⟩ ∧
    opAdd store0 .dflt (.named (gx "new")) = ⟨[tr1], [(gx "a", [tr2]), (gx "b", [tr3]), (gx "new", [tr1])]⟩ ∧
    doCopyLike opAdd true false store0 (.named (gx "zz")) .dflt = none ∧
    doCopyLike opAdd true true store0 (.named (gx "zz")) .dflt = some (opAdd store0 (.named (gx "zz")) .dflt) := by
  decide +kernel

/-! ## Query 18.4.2 Treatment of blank nodes: the scoping graph -/

/-- Replace every blank node label `l` by `f l` (also inside triple terms). -/
def renameBWith (f : String → String) : Term → Term
  | .bnode l => .bnode (f l)
  | .tt s p o => .tt (renameBWith f s) (renameBWith f p) (renameBWith f o)
  | t => t

/-- 18.4.2 the scoping graph: "the active graph of DS but with its blank nodes uniformly
replaced by new blank nodes that are not in DS, much as is done when merging RDF graphs".  `f` is
the replacement of labels. -/
def scopingGraph (f : String → String) (G : Graph) : Graph :=
  G.map fun (s, p, o) => (renameBWith f s, renameBWith f p, renameBWith f o)

/-- The replacement is uniform (one new label for each label, different labels stay different)
and the new blank nodes are not in DS (`dsLabels`: the blank node labels of DS). -/
def ScopingRenaming (dsLabels : List String) (f : String → String) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ ∀ a, f a ∉ dsLabels

/-- 18.4.2 "The same scoping graph is used for all solutions to a single query": the BGP is
evaluated over the scoping graph, with one `f` for the whole query. -/
def evalBGPScoped (f : String → String) (G : Graph) (B : BGP) : List Mu :=
  evalBGP (scopingGraph f G) B

/-- A blank node of the data is returned as a blank node of the scoping graph, not as the node of
the active graph itself. -/
theorem scoping_example :
    evalBGPScoped (fun l => "#sc." ++ l) [(.bnode "b", gx "p", gx "o")]
      [⟨.var ⟨"x"⟩, .term (gx "p"), .term (gx "o")⟩] = [[(⟨"x"⟩, .bnode "#sc.b")]] ∧
    ScopingRenaming ["b"] (fun l => "#sc." ++ l) := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · intro a b h
    simpa using h
  · intro a h
    have h2 : ("#sc." ++ a).length = ("b" : String).length := by
      simp at h; rw [h]
    simp [String.length_append] at h2
    have : ("b" : String).length = 1 := by decide
    have h5 : ("#sc." : String).length = 4 := by decide
    omega

end Owl2Verify.SemWeb.Full.Sparql12
