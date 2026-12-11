import Owl2Verify.SemWeb.Full.WebAnnotation.Context
/-!
# RDF graphs and the mapping from the JSON shape to RDF

The Vocabulary (Section 1.2 and the exit criteria of Appendix E) says that the context
"can be used to convert JSON-LD serialized Annotations into RDF triples". `toGraph` is that
conversion for the fragment of JSON-LD the model uses: term definitions with `@id`/`@vocab`/datatype
coercion and `@container: @list`, compact IRIs with the context prefixes, nested objects as
nodes, `id` as subject, `type` as `rdf:type`. It is not a JSON-LD processor (no remote contexts,
no `@language`, no `@graph`, no nested contexts; unknown keys are dropped as JSON-LD does when
no `@vocab` is set). The graph type here is local to this module.

Modelling notes: blank nodes are named after their path in the JSON tree, so the conversion is
deterministic; `nodeFuel` bounds the depth of nesting.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- RDF terms (RDF 1.1 Concepts; literals carry a datatype IRI, plain strings `xsd:string`). -/
inductive Term where
  | iri (s : String)
  | bnode (s : String)
  | lit (lex : String) (dt : String) (lang : Option String)
  deriving DecidableEq, Repr

/-- An RDF triple; the predicate is an IRI. -/
structure Triple where
  s : Term
  p : String
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph as a list of triples. -/
abbrev Graph := List Triple

def rdfType : String := rdfv "type"
def rdfFirst : String := rdfv "first"
def rdfRest : String := rdfv "rest"
def rdfNil : String := rdfv "nil"
def rdfValue : String := rdfv "value"

/-- A plain string literal. -/
def Term.str (x : String) : Term := .lit x (xsd "string") none

/-- The RDF term for a JSON scalar under a term definition (type coercion of the context). -/
def valueTerm (e : Option CtxEntry) (v : Json) : Option Term :=
  let c := match e with | some e => e.coerce | none => Coerce.none
  match v with
  | .str s =>
    match c with
    | .id => some (.iri (expandIri s))
    | .vocab => some (.iri (typeIri s))
    | .dtype d => some (.lit s (expandIri d) none)
    | .none => some (.lit s (xsd "string") none)
  | .num n =>
    match c with
    | .dtype d => some (.lit (toString n) (expandIri d) none)
    | .none => some (.lit (toString n) (xsd "integer") none)
    | _ => none
  | .bool b => some (.lit (if b then "true" else "false") (xsd "boolean") none)
  | _ => none

/-- The cells of an RDF list over `ts`, with labels derived from `base`; returns the triples and
the head. -/
def listCells (base : String) : Nat → List Term → Graph × Term
  | _, [] => ([], .iri rdfNil)
  | i, t :: ts =>
    let cell := Term.bnode (base ++ "/L" ++ toString i)
    let r := listCells base (i + 1) ts
    (⟨cell, rdfFirst, t⟩ :: ⟨cell, rdfRest, r.2⟩ :: r.1, cell)

/-- Depth bound of the conversion (modelling note). -/
def nodeFuel : Nat := 16

/-- Convert a JSON node to RDF: its term and its triples. -/
def nodeGraph : Nat → String → Json → Term × Graph
  | 0, path, _ => (.bnode path, [])
  | n + 1, path, j =>
    match j with
    | .str s => (.iri (expandIri s), [])
    | .obj kvs =>
      let subj : Term := match j.vals "id" with
        | .str s :: _ => .iri (expandIri s)
        | _ => .bnode path
      let step (acc : Graph) (ikv : Nat × (String × Json)) : Graph :=
        let k := ikv.2.1
        let v := ikv.2.2
        let p := path ++ "/" ++ toString ikv.1
        if k == "@context" || k == "id" then acc
        else if k == "type" then
          acc ++ (flat v).filterMap (fun t => match t with
            | .str s => some ⟨subj, rdfType, .iri (typeIri s)⟩
            | _ => none)
        else match keyPred k with
          | none => acc
          | some pr =>
            let e := ctxLookup k
            let isList := match e with | some e => e.list | none => false
            let conv : List (Term × Graph) := (enumFrom' 0 (flat v)).filterMap (fun jx =>
              match jx.2 with
              | .obj _ => some (nodeGraph n (p ++ "/" ++ toString jx.1) jx.2)
              | .arr _ => none
              | x => (valueTerm e x).map (fun t => (t, [])))
            if isList then
              let r := listCells p 0 (conv.map (·.1))
              acc ++ (⟨subj, pr, r.2⟩ :: (r.1 ++ conv.flatMap (·.2)))
            else
              acc ++ conv.flatMap (fun c => ⟨subj, pr, c.1⟩ :: c.2)
      (subj, (enumFrom' 0 kvs).foldl step [])
    | _ => (.bnode path, [])

/-- The RDF graph of a JSON-LD document that uses the Web Annotation context. -/
def toGraph (j : Json) : Graph := (nodeGraph nodeFuel "_:b" j).2

/-! ### Graph access -/

/-- Objects of the triples `(s, p, _)`. -/
def Graph.objs (g : Graph) (s : Term) (p : String) : List Term :=
  g.filterMap (fun t => if t.s == s && t.p == p then some t.o else none)

/-- Subjects with a triple `(_, p, o)`. -/
def Graph.subjectsWith (g : Graph) (p : String) (o : Term) : List Term :=
  (g.filterMap (fun t => if t.p == p && t.o == o then some t.s else none)).eraseDups

/-- Asserted types (IRIs) of a node. -/
def Graph.types (g : Graph) (s : Term) : List String :=
  (g.objs s rdfType).filterMap (fun o => match o with | .iri c => some c | _ => none)

/-- Members of an RDF list starting at `head`, with a step bound. -/
def Graph.listMembers (g : Graph) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, h =>
    if h == .iri rdfNil then []
    else match g.objs h rdfFirst with
      | x :: _ => x :: g.listMembers n (match g.objs h rdfRest with | r :: _ => r | [] => .iri rdfNil)
      | [] => []

/-- All subjects of the graph. -/
def Graph.subjects (g : Graph) : List Term := (g.map (·.s)).eraseDups

end Owl2Verify.SemWeb.Full.WebAnnotation
