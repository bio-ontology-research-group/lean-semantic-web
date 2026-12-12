import Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleSyntax

/-!
# RDF 1.2 Turtle and TriG: parser state, term constructors, triple constructors

Turtle 7.1-7.3 and TriG 5.1-5.3.  The parser state has the items of Turtle 7.1 (`baseURI`,
`namespaces`, `bnodeLabels`, `curVersion`) plus TriG's `curGraph`; the remaining items
(`curSubject`, `curPredicate`, `curObject`, `curReifier`, `curTripleTerm`), which the text
saves and restores on stacks, are the arguments of the recursive functions below: the subject
and predicate of the enclosing `predicateObjectList`, the node returned by an `object`, the
reifier of the current annotation, and the triple term of the current annotation.

This is the reading the documents' examples (Examples 23-34) and the test suite fix.  A
transcription of the 7.3 actions word for word, with one global state, is in `TurtleLiteral`;
it differs on reified triples and triple terms (see the coverage file, Observations).
-/

namespace Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval

open Owl2Verify.SemWeb.Full.Rdf12Syntax
open Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleSyntax

/-- Turtle 7.1 / TriG 5.1 parser state (the global items) and the output. -/
structure PState where
  /-- "IRI baseURI — When the base production is reached, the second rule argument, IRIREF, is
  the base URI used for relative IRI resolution." -/
  baseURI : Text
  /-- "Map[prefix -> IRI] namespaces". -/
  namespaces : List (Text × Text)
  /-- "Map[string -> blank node] bnodeLabels". -/
  bnodeLabels : List (Text × Nat)
  /-- Allocator for fresh blank nodes. -/
  next : Nat
  /-- "xsd:string curVersion". -/
  curVersion : Option Text
  /-- TriG "RDF_Term curGraph"; `none` = the default graph. -/
  curGraph : Option Term
  /-- Triples produced so far (most recent first), with their graph. -/
  out : List Quad
  /-- Every version announced, most recent first. -/
  versions : List Text

def PState.init (P : Params) : PState :=
  ⟨P.initialBase, [], [], 0, P.mediaVersion, none, [], []⟩

abbrev M := StateT PState (Except Err)

def fail {α : Type} (e : Err) : M α := fun _ => .error e

/-- A fresh RDF blank node. -/
def fresh : M Term := fun st => .ok (.bnode st.next, { st with next := st.next + 1 })

/-- `BLANK_NODE_LABEL`: "The string matching the second argument, PN_LOCAL, is a key in
bnodeLabels.  If there is no corresponding blank node in the map, one is allocated." -/
def labelNode (l : Text) : M Term := fun st =>
  match st.bnodeLabels.lookup l with
  | some n => .ok (.bnode n, st)
  | none => .ok (.bnode st.next, { st with bnodeLabels := (l, st.next) :: st.bnodeLabels,
                                           next := st.next + 1 })

/-- TriG 5.3.2: "Each RDF triple produced is added to curGraph, or the default graph if curGraph
is not set"; in Turtle `curGraph` stays unset. -/
def emit (s p o : Term) : M Unit := fun st =>
  .ok ((), { st with out := ⟨st.curGraph, ⟨s, p, o⟩⟩ :: st.out })

/-- `IRIREF`: "The characters between < and > are taken, with the numeric escape sequences
unescaped, to form the IRI.  Relative IRI reference resolution is performed per Section 6.3.
The resulting IRI MUST comply with the syntactic restrictions of generic IRI syntax". -/
def iriRef (P : Params) (raw : Text) : M Text := fun st =>
  match unescapeIri raw with
  | none => .error .badEscape
  | some v =>
      let r := P.resolve st.baseURI v
      if P.isIri r then .ok (r, st) else .error (.badIri r)

/-- `PNAME_LN` / `PNAME_NS` used in `PrefixedName`: "The namespaces map MUST have a
corresponding namespace.  The RDF string of the IRI is formed by unescaping the reserved
characters in the second argument, PN_LOCAL, and concatenating this onto the namespace." -/
def pname (P : Params) (pfx loc : Text) : M Text := fun st =>
  match st.namespaces.lookup pfx with
  | none => .error (.undefinedPrefix pfx)
  | some ns => match unescapeLocal loc with
    | none => .error .badEscape
    | some l => if P.isIri (ns ++ l) then .ok (ns ++ l, st) else .error (.badIri (ns ++ l))

def evalIri (P : Params) : Iri → M Text
  | .ref raw => iriRef P raw
  | .pname p l => pname P p l

/-- `ANON`: "A blank node is generated." -/
def evalBNode : BNode → M Term
  | .label l => labelNode l
  | .anon => fresh

/-- String terminals: "The characters between the outermost ... are taken, with numeric and
string escape sequences unescaped, to form the RDF string of a lexical form." -/
def lexical (raw : Text) : M Text := fun st =>
  match unescapeString raw with
  | none => .error .badEscape
  | some v => .ok (v, st)

/-- Literal constructors: `RDFLiteral` ("If the '^^' iri rule is matched, the datatype IRI is
derived from the iri ... If the LANG_DIR rule is matched, the language tag and initial text
direction are taken from LANG_DIR.  If there is no initial text direction, the datatype is
rdf:langString.  If there is a initial text direction, the datatype is rdf:dirLangString.  If
neither matched, the datatype is xsd:string"), `INTEGER`, `DECIMAL`, `DOUBLE` ("a lexical form of
the input string, and a datatype of xsd:integer / xsd:decimal / xsd:double"), `BooleanLiteral`.
A `^^` datatype making the literal ill-formed in RDF 1.2 Concepts (`rdf:langString`,
`rdf:dirLangString`) is rejected. -/
def evalLiteral (P : Params) : Literal → M Term
  | .rdf _ raw sfx => do
      let lex ← lexical raw
      match sfx with
      | .none => pure (.lit lex xsdString none none)
      | .langDir t =>
          match langDirOf P t with
          | .error e => fail e
          | .ok (tag, none) => pure (.lit lex rdfLangString (some tag) none)
          | .ok (tag, some d) => pure (.lit lex rdfDirLangString (some tag) (some d))
      | .dt i => do
          let dt ← evalIri P i
          if litWf dt none none then pure (.lit lex dt none none) else fail .badLiteral
  | .integer t => pure (.lit t xsdInteger none none)
  | .decimal t => pure (.lit t xsdDecimal none none)
  | .double t => pure (.lit t xsdDouble none none)
  | .boolean true => pure (.lit (cps! "true") xsdBoolean none none)
  | .boolean false => pure (.lit (cps! "false") xsdBoolean none none)

/-- `verb`: "If token matched was a, curPredicate is bound to the IRI
http://www.w3.org/1999/02/22-rdf-syntax-ns#type." -/
def evalVerb (P : Params) : Verb → M Term
  | .a => pure (.iri rdfType)
  | .iri i => Term.iri <$> evalIri P i

/-- The identifier of a reifier. -/
def evalRId (P : Params) : RId → M Term
  | .iri i => Term.iri <$> evalIri P i
  | .bnode b => evalBNode b

mutual
/-- The node produced by an `object` (or `subject`, `rtSubject`, ... ) alternative, emitting the
triples of nested constructs.
* `collection` (7.3.6): "For non-empty lists, a blank node is generated ... For empty lists, the
  resulting IRI is rdf:nil"; each object gets a novel blank node B with `B rdf:first object`,
  consecutive nodes are linked by `rdf:rest`, the last one to `rdf:nil`;
* `blankNodePropertyList` (7.3.5): a novel blank node B is the subject of the enclosed
  predicate-object list, and "The node produced by matching blankNodePropertyList is the blank
  node B";
* `tripleTerm`: "The triple term is composed of the terms constructed from the ttSubject,
  predicate, and ttObject productions";
* `reifiedTriple` (7.3.2): a new triple term from `rtSubject verb rtObject`; the reifier is the
  matched one or a fresh blank node; "it next yields the RDF triple curReifier rdf:reifies
  curTripleTerm"; "The node produced by matching reifiedTriple is the curReifier". -/
def evalObj (P : Params) : Nat → Obj → M Term
  | 0, _ => fail .internal
  | _ + 1, .iri i => Term.iri <$> evalIri P i
  | _ + 1, .bnode b => evalBNode b
  | _ + 1, .lit l => evalLiteral P l
  | n + 1, .coll items => evalColl P n items
  | n + 1, .bnpl pol => do
      let b ← fresh
      evalPOL P n b pol
      pure b
  | n + 1, .tt s p o => do
      let s' ← evalObj P n s
      let p' ← evalVerb P p
      let o' ← evalObj P n o
      pure (.tt s' p' o')
  | n + 1, .rt s p o r => do
      let s' ← evalObj P n s
      let p' ← evalVerb P p
      let o' ← evalObj P n o
      let rid ← match r with
        | some (some i) => evalRId P i
        | _ => fresh
      emit rid (.iri rdfReifies) (.tt s' p' o')
      pure rid

/-- 7.3.6 Collections. -/
def evalColl (P : Params) : Nat → List Obj → M Term
  | 0, _ => fail .internal
  | _ + 1, [] => pure (.iri rdfNil)
  | n + 1, o :: os => do
      let b ← fresh
      let v ← evalObj P n o
      emit b (.iri rdfFirst) v
      let r ← evalColl P n os
      emit b (.iri rdfRest) r
      pure b

/-- `predicateObjectList` with subject `s` (7.3: "The verb production sets the curPredicate"). -/
def evalPOL (P : Params) : Nat → Term → List PO → M Unit
  | 0, _, _ => fail .internal
  | _ + 1, _, [] => pure ()
  | n + 1, s, .mk v objs :: rest => do
      let p ← evalVerb P v
      evalObjs P n s p objs
      evalPOL P n s rest

/-- `objectList`: "Each object N in the document produces an RDF triple: curSubject curPredicate
N", followed by its `annotation` (7.3.3: "A new tripleTerm instance curTripleTerm is created
using the curSubject curPredicate curObject, and the value of the curReifier is cleared"). -/
def evalObjs (P : Params) : Nat → Term → Term → List AnnObj → M Unit
  | 0, _, _, _ => fail .internal
  | _ + 1, _, _, [] => pure ()
  | n + 1, s, p, .mk o ann :: rest => do
      let v ← evalObj P n o
      emit s p v
      evalAnn P n (.tt s p v) none ann
      evalObjs P n s p rest

/-- `annotation` items with the current triple term `t` and current reifier `cur`.
* `reifier` (7.3.1): "the curReifier is taken from the reifier term constructor.  Then yield the
  RDF triple curReifier rdf:reifies curTripleTerm"; the constructor takes "the matched iri
  production or BlankNode production, if any.  If no such production is matched, term is taken
  from a fresh RDF blank node";
* `annotationBlock` (7.3.4): "If the curReifier is not set, then it is assigned a fresh RDF blank
  node and the production yields the RDF triple curReifier rdf:reifies curTripleTerm.  The
  curSubject is taken from the curReifier.  Finishing the annotationBlock production clears the
  value of the curReifier". -/
def evalAnn (P : Params) : Nat → Term → Option Term → List AnnItem → M Unit
  | 0, _, _, _ => fail .internal
  | _ + 1, _, _, [] => pure ()
  | n + 1, t, _, .reifier r :: rest => do
      let rid ← match r with
        | some i => evalRId P i
        | none => fresh
      emit rid (.iri rdfReifies) t
      evalAnn P n t (some rid) rest
  | n + 1, t, cur, .block pol :: rest => do
      let rid ← match cur with
        | some r => pure r
        | none => do
            let r ← fresh
            emit r (.iri rdfReifies) t
            pure r
      evalPOL P n rid pol
      evalAnn P n t none rest
end

/-- `triples`: the subject production "sets the curSubject"; for the `blankNodePropertyList` and
`reifiedTriple` alternatives the subject is the node they produce. -/
def evalTriples (P : Params) (n : Nat) (t : Triples) : M Unit := do
  let s ← evalObj P n t.subj
  evalPOL P n s t.pol

/-- Directives: `prefixID` / `sparqlPrefix` ("assign a namespace name (IRIREF) for the prefix
(PNAME_NS)", the IRIREF being resolved like every IRIREF), `base` / `sparqlBase` ("Each @base or
BASE directive sets a new In-Scope Base URI, relative to the previous one"), `version` /
`sparqlVersion` ("The curVersion is taken from a literal using the matched RDF string lexical
form and xsd:string datatype"). -/
def evalDirective (P : Params) : Directive → M Unit
  | .pfx _ p raw => do
      let i ← iriRef P raw
      modify fun st => { st with namespaces := (p, i) :: st.namespaces }
  | .base _ raw => do
      let i ← iriRef P raw
      modify fun st => { st with baseURI := i }
  | .version _ _ raw => do
      let v ← lexical raw
      modify fun st => { st with curVersion := some v, versions := v :: st.versions }

def evalStatement (P : Params) (n : Nat) : Statement → M Unit
  | .dir d => evalDirective P d
  | .triples t => evalTriples P n t

/-- 7.3: "A Turtle document defines an RDF graph composed of set of RDF triples."  Returns the
triples in the order produced (duplicates kept; read as a set) and the final state. -/
def runTurtle (P : Params) (fuel : Nat) (ss : List Statement) : Except Err PState :=
  ((ss.mapM fun s => evalStatement P fuel s).run (PState.init P)).map Prod.snd

/-- Fuel for the evaluator: every call on a chain of nested calls corresponds to a different
element of the document, each at least one code point long, at most four calls per element. -/
def fuelFor (d : Text) : Nat := 4 * d.length + 8

/-- Parse a Turtle document to its RDF graph. -/
def parseTurtle (P : Params) (d : Text) : Except Err (List Triple) :=
  match TurtleSyntax.parseTurtle d with
  | .error e => .error e
  | .ok ss => (runTurtle P (fuelFor d) ss).map fun st => st.out.reverse.map Quad.t

/-- Turtle 5: "A conforming Turtle document is an RDF string that conforms to the grammar and
additional constraints defined in 6. Turtle Grammar, starting with the turtleDoc production". -/
def conformsTurtle (P : Params) (d : Text) : Bool := (parseTurtle P d).toBool

/-- The version announcements of a Turtle document, in order. -/
def turtleVersions (P : Params) (d : Text) : Option (List Text) :=
  match TurtleSyntax.parseTurtle d with
  | .error _ => none
  | .ok ss => (runTurtle P (fuelFor d) ss).toOption.map fun st => st.versions.reverse

/-! ### TriG (5.3) -/

/-- TriG 5.3.1: "The rule labelOrSubject sets both curGraph and curSubject"; "The grammar
production clauses set curGraph to be undefined, indicating the default graph: The grammar
production clause wrappedGraph in rule block; The grammar production in rule triples2"; "The
grammar production labelOrSubject predicateObjectList '.' unsets curGraph". -/
def setGraph (g : Option Term) : M Unit := modify fun st => { st with curGraph := g }

def evalTrigStatement (P : Params) (n : Nat) : TrigStatement → M Unit
  | .dir d => evalDirective P d
  | .triples t => do setGraph none; evalTriples P n t
  | .graph none body => do
      setGraph none
      body.forM (evalTriples P n)
  | .graph (some l) body => do
      let g ← evalObj P n l
      setGraph (some g)
      body.forM (evalTriples P n)
      setGraph none

def runTrig (P : Params) (fuel : Nat) (ss : List TrigStatement) : Except Err PState :=
  ((ss.mapM fun s => evalTrigStatement P fuel s).run (PState.init P)).map Prod.snd

/-- Parse a TriG document to its dataset, as quads (TriG 5.3: "A TriG document defines an RDF
Dataset composed of one default graph and zero or more named graphs"). -/
def parseTrig (P : Params) (d : Text) : Except Err (List Quad) :=
  match TurtleSyntax.parseTrig d with
  | .error e => .error e
  | .ok ss => (runTrig P (fuelFor d) ss).map fun st => st.out.reverse

/-- TriG 3: conforming TriG document. -/
def conformsTrig (P : Params) (d : Text) : Bool := (parseTrig P d).toBool

/-- Turtle 5 / TriG 3: identifying IRIs and media types (Appendix D / C). -/
def turtleLanguageIri : Text := cps! "http://www.w3.org/ns/formats/Turtle"
def trigLanguageIri : Text := cps! "http://www.w3.org/ns/formats/TriG"
def turtleMediaType : String := "text/turtle"
def trigMediaType : String := "application/trig"

/-- Turtle 5.2 / TriG 3.2 future-proofness: a future format reusing the media type "will
require the use of a version directive (either @version or VERSION) with a version label
greater than 1.2, for any document that is not strictly compliant with Turtle 1.2". -/
def FutureProof (P : Params) (accepts' : Text → Bool) (versionsOf : Text → List Text)
    (greater : Text → Bool) : Prop :=
  ∀ d, accepts' d = true → conformsTurtle P d = false → ∃ v ∈ versionsOf d, greater v = true

end Owl2Verify.SemWeb.Full.Rdf12Syntax.TurtleEval
