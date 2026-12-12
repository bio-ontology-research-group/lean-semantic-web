import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval

/-!
# Turtle 7.1-7.3 read word for word: one global parser state

Turtle 7.1 lists the parser state items `curSubject`, `curPredicate`, `curObject`,
`curReifier`, `curTripleTerm` as single global variables ("Term Constructors can create a stack
of these values indicated by using language such as "records the curSubject and
curPredicate.""), and 7.3 says which productions set, record and restore them.  This file runs
exactly those actions on the abstract syntax of `TurtleSyntax`:

* "The subject production sets the curSubject.  The verb production sets the curPredicate.  The
  object and ttObject productions set the curObject" (7.3); 7.1 adds that `curSubject` "is bound
  to the subject, rtSubject, ttSubject, blankNodePropertyList, collection, and annotationBlock
  productions" and `curObject` to "the object, rtObject, and ttObject productions";
* "Each object N in the document produces an RDF triple: curSubject curPredicate N" (7.3);
* 7.3.1 reifier, 7.3.2 reified triple, 7.3.3 annotation, 7.3.4 annotation block, 7.3.5 property
  list, 7.3.6 collection, with exactly the records and restores the text names.

Two charitable readings are taken where RDF 1.1 Turtle already had the same wording (so that the
comparison isolates what is new in 1.2): the node produced by the first part of `triples`
(subject, `blankNodePropertyList` or `reifiedTriple`) becomes `curSubject`, and the collection
links use the list nodes (Observation TTL-1 of the RDF 1.1 translation).

`TurtleEval` gives the reading the examples and the test suite fix; the theorems in `Examples`
compare the two.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleLiteral

open Owl2Verify.SemWeb.Full.Rdf12Syntax
open Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleSyntax

/-- The global state: TurtleEval's items plus the five current-term items of 7.1. -/
structure LState where
  g : TurtleEval.PState
  curSubject : Option Term
  curPredicate : Option Term
  curObject : Option Term
  curReifier : Option Term
  curTripleTerm : Option Term

abbrev LM := StateT LState (Except Err)

def lift {α : Type} (m : TurtleEval.M α) : LM α := fun st =>
  match m st.g with
  | .ok (a, g') => .ok (a, { st with g := g' })
  | .error e => .error e

def fail {α : Type} (e : Err) : LM α := fun _ => .error e

def get' : LM LState := fun st => .ok (st, st)
def set' (st : LState) : LM Unit := fun _ => .ok ((), st)
def setSubject (t : Term) : LM Unit := modify fun st => { st with curSubject := some t }
def setPredicate (t : Term) : LM Unit := modify fun st => { st with curPredicate := some t }
def setObject (t : Term) : LM Unit := modify fun st => { st with curObject := some t }

/-- "Each object N in the document produces an RDF triple: curSubject curPredicate N". -/
def produce (n : Term) : LM Unit := do
  let st ← get'
  match st.curSubject, st.curPredicate with
  | some s, some p => lift (TurtleEval.emit s p n)
  | _, _ => fail .internal

/-- "yield the RDF triple curReifier rdf:reifies curTripleTerm". -/
def yieldReifies : LM Unit := do
  let st ← get'
  match st.curReifier, st.curTripleTerm with
  | some r, some t => lift (TurtleEval.emit r (.iri rdfReifies) t)
  | _, _ => fail .internal

/-- The verb production "sets the curPredicate". -/
def lVerb (P : Params) (v : Verb) : LM Term := do
  let p ← lift (TurtleEval.evalVerb P v)
  setPredicate p
  pure p

mutual
/-- A node, with the side effects of the productions it consists of.  `pos` is the position;
subject-like positions bind `curSubject`, object-like ones `curObject` (7.1). -/
def lNode (P : Params) : Nat → Pos → Obj → LM Term
  | 0, _, _ => fail .internal
  | n + 1, pos, o => do
    let t ← match o with
      | .iri i => Term.iri <$> lift (TurtleEval.evalIri P i)
      | .bnode b => lift (TurtleEval.evalBNode b)
      | .lit l => lift (TurtleEval.evalLiteral P l)
      | .coll items => lColl P n items
      | .bnpl pol => do
          -- 7.3.5: "records the curSubject and curPredicate, and sets the curSubject to a novel
          -- blank node B.  Finishing ... restores the curSubject and curPredicate."
          let saved ← get'
          let b ← lift TurtleEval.fresh
          setSubject b
          lPOL P n pol
          modify fun st => { st with curSubject := saved.curSubject, curPredicate := saved.curPredicate }
          pure b
      | .tt s p o => do
          -- tripleTerm: composed of the terms of ttSubject, predicate (verb), ttObject; those
          -- productions bind curSubject, curPredicate, curObject.
          let s' ← lNode P n .ttSubject s
          let p' ← lVerb P p
          let o' ← lNode P n .ttObject o
          pure (.tt s' p' o')
      | .rt s p o r => do
          -- 7.3.2: "Beginning the reifiedTriple production records the curTripleTerm.  A new
          -- tripleTerm instance curTripleTerm is created using the rtSubject, verb, and rtObject
          -- productions.  Finishing the reifiedTriple production, if the curReifier is not set,
          -- it is assigned a fresh RDF blank node; it next yields the RDF triple curReifier
          -- rdf:reifies curTripleTerm, and then restores the recorded value of the
          -- curTripleTerm.  The node produced by matching reifiedTriple is the curReifier."
          let saved ← get'
          let s' ← lNode P n .rtSubject s
          let p' ← lVerb P p
          let o' ← lNode P n .rtObject o
          modify fun st => { st with curTripleTerm := some (.tt s' p' o') }
          match r with
          | some i => lReifier P i
          | none => pure ()
          let st ← get'
          let rid ← match st.curReifier with
            | some x => pure x
            | none => do
                let x ← lift TurtleEval.fresh
                modify fun st => { st with curReifier := some x }
                pure x
          yieldReifies
          modify fun st => { st with curTripleTerm := saved.curTripleTerm }
          pure rid
    match pos with
    | .subject | .rtSubject | .ttSubject => setSubject t
    | .object | .rtObject | .ttObject => setObject t
    pure t

/-- 7.3.1: "Beginning the reifier production, the curReifier is taken from the reifier term
constructor.  Then yield the RDF triple curReifier rdf:reifies curTripleTerm." -/
def lReifier (P : Params) : Option RId → LM Unit
  | some i => do
      let x ← lift (TurtleEval.evalRId P i)
      modify fun st => { st with curReifier := some x }
      yieldReifies
  | none => do
      let x ← lift TurtleEval.fresh
      modify fun st => { st with curReifier := some x }
      yieldReifies

/-- 7.3.6: "Beginning the collection production records the curSubject and curPredicate.  Each
object in the collection production has curSubject set to a novel blank node B and
curPredicate set to rdf:first. ... Finishing the collection production creates an additional
triple curSubject rdf:rest rdf:nil . and restores the curSubject and curPredicate". -/
def lColl (P : Params) : Nat → List Obj → LM Term
  | 0, _ => fail .internal
  | _ + 1, [] => pure (.iri rdfNil)
  | n + 1, items => do
      let saved ← get'
      let nodes ← lItems P n none items
      modify fun st => { st with curSubject := saved.curSubject, curPredicate := saved.curPredicate }
      match nodes with
      | some b => pure b
      | none => fail .internal

/-- The objects of a collection; `prev` is the previous list node.  Returns the first node. -/
def lItems (P : Params) : Nat → Option Term → List Obj → LM (Option Term)
  | 0, _, _ => fail .internal
  | _ + 1, prev, [] => do
      match prev with
      | some b => lift (TurtleEval.emit b (.iri rdfRest) (.iri rdfNil))
      | none => pure ()
      pure none
  | n + 1, prev, o :: os => do
      let b ← lift TurtleEval.fresh
      match prev with
      | some p => lift (TurtleEval.emit p (.iri rdfRest) b)
      | none => pure ()
      setSubject b
      setPredicate (.iri rdfFirst)
      let v ← lNode P n .object o
      produce v
      let _ ← lItems P n (some b) os
      pure (some b)

/-- `predicateObjectList`. -/
def lPOL (P : Params) : Nat → List PO → LM Unit
  | 0, _ => fail .internal
  | _ + 1, [] => pure ()
  | n + 1, .mk v objs :: rest => do
      let _ ← lVerb P v
      lObjs P n objs
      lPOL P n rest

/-- `objectList`: each object produces "curSubject curPredicate N", then its annotation. -/
def lObjs (P : Params) : Nat → List AnnObj → LM Unit
  | 0, _ => fail .internal
  | _ + 1, [] => pure ()
  | n + 1, .mk o ann :: rest => do
      let v ← lNode P n .object o
      produce v
      lAnnotation P n ann
      lObjs P n rest

/-- 7.3.3: "Beginning the annotation production records the curSubject and curPredicate.  A new
tripleTerm instance curTripleTerm is created using the curSubject curPredicate curObject, and the
value of the curReifier is cleared.  Finishing the annotation production restores the recorded
values of the curSubject and curPredicate." -/
def lAnnotation (P : Params) : Nat → List AnnItem → LM Unit
  | 0, _ => fail .internal
  | n + 1, items => do
      let saved ← get'
      match saved.curSubject, saved.curPredicate, saved.curObject with
      | some s, some p, some o =>
          modify fun st => { st with curTripleTerm := some (.tt s p o), curReifier := none }
      | _, _, _ => fail .internal
      lAnnItems P n items
      modify fun st => { st with curSubject := saved.curSubject, curPredicate := saved.curPredicate }

/-- The items of an annotation.  7.3.4: "Beginning the annotationBlock production records the
curTripleTerm.  If the curReifier is not set, then it is assigned a fresh RDF blank node and the
production yields the RDF triple curReifier rdf:reifies curTripleTerm.  The curSubject is taken
from the curReifier Finishing the annotationBlock production clears the value of the curReifier
and restores the curTripleTerm." -/
def lAnnItems (P : Params) : Nat → List AnnItem → LM Unit
  | 0, _ => fail .internal
  | _ + 1, [] => pure ()
  | n + 1, .reifier r :: rest => do
      lReifier P r
      lAnnItems P n rest
  | n + 1, .block pol :: rest => do
      let saved ← get'
      match saved.curReifier with
      | some _ => pure ()
      | none => do
          let x ← lift TurtleEval.fresh
          modify fun st => { st with curReifier := some x }
          yieldReifies
      let st ← get'
      match st.curReifier with
      | some r => setSubject r
      | none => fail .internal
      lPOL P n pol
      modify fun st => { st with curReifier := none, curTripleTerm := saved.curTripleTerm }
      lAnnItems P n rest
end

/-- `triples`: the node of the first part becomes `curSubject` (charitable reading, see the
module comment), then the predicate-object list. -/
def lTriples (P : Params) (n : Nat) (t : Triples) : LM Unit := do
  let s ← lNode P n .subject t.subj
  setSubject s
  lPOL P n t.pol

def lStatement (P : Params) (n : Nat) : Statement → LM Unit
  | .dir d => lift (TurtleEval.evalDirective P d)
  | .triples t => lTriples P n t

/-- The graph the word-for-word reading of 7.3 assigns to a Turtle document. -/
def parseTurtleLiteral (P : Params) (d : Text) : Except Err (List Triple) :=
  match TurtleSyntax.parseTurtle d with
  | .error e => .error e
  | .ok ss =>
      let init : LState := ⟨TurtleEval.PState.init P, none, none, none, none, none⟩
      match (ss.mapM (lStatement P (TurtleEval.fuelFor d))).run init with
      | .ok (_, st) => .ok (st.g.out.reverse.map Quad.t)
      | .error e => .error e

end Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleLiteral
