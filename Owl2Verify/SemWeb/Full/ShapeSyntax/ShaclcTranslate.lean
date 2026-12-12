import Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcSyntax

/-!
  Owl2Verify.SemWeb.Full.ShapeSyntax.ShaclcTranslate

  SHACL Compact Syntax (CG draft, 9 January 2018), "Grammar and Production Rules": the
  production rules that turn a parsed SHACLC document into an RDF graph of SHACL triples, one
  Lean function per rule, in the order of the document (baseDecl, importsDecl, prefixDecl, the
  final ontology triples, nodeShape, shapeClass, targetClass, nodeShapeBody, constraint,
  nodeOr, nodeNot, nodeValue, propertyShape, propertyCount, propertyOr, propertyNot,
  propertyAtom, propertyType, nodeKind, shapeRef, propertyValue, path, pathSequence,
  pathEltOrInverse, pathElt, pathPrimary, iriOrLiteralOrArray, iriOrLiteral, iri, IRIREF).

  Parameters (`Params`), for what the document delegates:
  * `resolve`: "turning relative IRIs into absolute IRIs using the current ?baseURI" (RFC 3986
    reference resolution; Turtle 6.3).  Assumed: an IRI with a scheme is returned unchanged
    (`Params.WF`).
  * `isSparqlDatatype`: "one of the RDF datatypes supported by SPARQL 1.1 (such as
    xsd:string)" — the document gives no list (Observation 12).
  * `wellFormed`: "produce no ill-formed nodes" — the document does not define ill-formed.
  * `initialBase`: "an optional base URI which is used as initial value for the variable
    ?baseURI".
  `dflt` is one instance, used by the checks: absolute-IRI test by `:`, concatenation for
  relative references, SPARQL 1.1 Sec. 17.1 operand datatypes, every node well-formed.

  Modelling notes
  * A triple is recorded with its predicate as a value of `Pred`, the closed set of
    predicates the rules can produce; the graph is the image under `Pred.iri`.  This makes the
    document's "subset of SHACL Core" limit a theorem (`translate_preds`).
  * The recursive rules take a fuel argument (structural recursion on `Nat`); `toRdf` gives
    eight times the number of tokens plus eight, enough because every call descends into a
    syntax node or moves along a list, and each node and list element covers at least one
    token.  Running out of fuel is an error ("fuel").  (Structural recursion directly on the
    nested syntax types makes kernel evaluation of the checks exhaust memory.)
  * "a new blank node" is `Term.gen n` with a counter; RDF lists use `rdf:first`,
    `rdf:rest`, `rdf:nil` (RDF 1.1 Semantics / Turtle collections).
  * Errors ("Report an error") are `Except.error` with a message.
-/

namespace Owl2Verify.SemWeb.Full.ShapeSyntax
namespace Shaclc

/-! ## Parameters -/

/-- What the production rules delegate. -/
structure Params where
  resolve : Option String → String → String
  isSparqlDatatype : String → Bool
  wellFormed : Term → Bool
  initialBase : Option String

def hasScheme (s : String) : Bool := s.toList.contains ':'

/-- Assumption the rules rely on: resolution leaves absolute IRIs alone. -/
def Params.WF (P : Params) : Prop := ∀ b s, hasScheme s = true → P.resolve b s = s

/-- SPARQL 1.1 Query, Sec. 17.1 "Operand Data Types": xsd:integer, xsd:decimal, xsd:float,
    xsd:double, xsd:string, xsd:boolean, xsd:dateTime, and the types derived from xsd:decimal
    (17.1 "numeric" includes the derived integer types). -/
def sparqlDatatypes : List String :=
  ["integer", "decimal", "float", "double", "string", "boolean", "dateTime",
   "nonPositiveInteger", "negativeInteger", "long", "int", "short", "byte",
   "nonNegativeInteger", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
   "positiveInteger"].map xsd

/-- Default parameters for the checks. -/
def dflt : Params where
  resolve b s := if hasScheme s then s else match b with
    | some b => b ++ s
    | none => s
  isSparqlDatatype s := sparqlDatatypes.contains s
  wellFormed _ := true
  initialBase := none

theorem dflt_WF : dflt.WF := by
  intro b s h; simp [dflt, h]

/-! ## Predicates the rules can produce -/

inductive Pred where
  | rdfType | rdfFirst | rdfRest | owlImports
  | targetClass | property | path | or_ | not_ | node
  | minCount | maxCount | datatype | class_ | nodeKind
  | alternativePath | inversePath | zeroOrOnePath | oneOrMorePath | zeroOrMorePath
  | nodeParam (p : NodeParam)
  | propertyParam (p : PropertyParam)
  deriving DecidableEq, Repr

def Pred.iri : Pred → String
  | .rdfType => rdfNs "type" | .rdfFirst => rdfNs "first" | .rdfRest => rdfNs "rest"
  | .owlImports => owlNs "imports"
  | .targetClass => shNs "targetClass" | .property => shNs "property" | .path => shNs "path"
  | .or_ => shNs "or" | .not_ => shNs "not" | .node => shNs "node"
  | .minCount => shNs "minCount" | .maxCount => shNs "maxCount"
  | .datatype => shNs "datatype" | .class_ => shNs "class" | .nodeKind => shNs "nodeKind"
  | .alternativePath => shNs "alternativePath" | .inversePath => shNs "inversePath"
  | .zeroOrOnePath => shNs "zeroOrOnePath" | .oneOrMorePath => shNs "oneOrMorePath"
  | .zeroOrMorePath => shNs "zeroOrMorePath"
  -- "the IRI produced by concatenating the sh namespace with string value of nodeParam"
  | .nodeParam p => shNs p.name
  | .propertyParam p => shNs p.name

/-- Every predicate the rules can produce. -/
def Pred.all : List Pred :=
  [.rdfType, .rdfFirst, .rdfRest, .owlImports, .targetClass, .property, .path, .or_, .not_,
   .node, .minCount, .maxCount, .datatype, .class_, .nodeKind, .alternativePath, .inversePath,
   .zeroOrOnePath, .oneOrMorePath, .zeroOrMorePath] ++
  NodeParam.all.map .nodeParam ++ PropertyParam.all.map .propertyParam

theorem Pred.mem_all (p : Pred) : p ∈ Pred.all := by
  cases p with
  | nodeParam q =>
    simp only [Pred.all, List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨q, NodeParam.mem_all q, rfl⟩)
  | propertyParam q =>
    simp only [Pred.all, List.mem_append, List.mem_map]
    exact Or.inr ⟨q, PropertyParam.mem_all q, rfl⟩
  | _ => decide

/-- The predicate IRIs a SHACLC document can produce. -/
def predIris : List String := Pred.all.map Pred.iri

/-! ## The translation state -/

/-- A produced triple, predicate as `Pred`. -/
structure RTriple where
  s : Term
  p : Pred
  o : Term
  deriving DecidableEq, Repr

def RTriple.toTriple (t : RTriple) : Triple := ⟨t.s, .iri t.p.iri, t.o⟩

/-- Environment of the rules: the (final) base IRI and the prefix mapping (newest first). -/
structure Env where
  base : Option String
  prefixes : List (String × String)

/-- Translator state: next fresh blank node, produced triples (newest first). -/
structure St where
  next : Nat
  out : List RTriple

abbrev M (α : Type) := St → Except String (α × St)

@[inline] def M.pure {α} (a : α) : M α := fun s => .ok (a, s)
@[inline] def M.bind {α β} (m : M α) (f : α → M β) : M β := fun s =>
  match m s with
  | .ok (a, s') => f a s'
  | .error e => .error e

instance : Monad M where
  pure := M.pure
  bind := M.bind

def fail {α} (msg : String) : M α := fun _ => .error msg

/-- "a new blank node". -/
def fresh : M Term := fun s => .ok (.gen s.next, { s with next := s.next + 1 })

/-- "produce a triple". -/
def emit (s : Term) (p : Pred) (o : Term) : M Unit :=
  fun st => .ok ((), { st with out := ⟨s, p, o⟩ :: st.out })

/-- An RDF list of the given members: `rdf:nil` if empty, else new blank nodes linked by
    `rdf:first` / `rdf:rest`. -/
def mkList : List Term → M Term
  | [] => pure (.iri (rdfNs "nil"))
  | x :: xs => do
    let l ← fresh
    let rest ← mkList xs
    emit l .rdfFirst x
    emit l .rdfRest rest
    pure l

/-! ## Terminal-level rules -/

/-- IRIREF: "Return the IRI consisting of the substring of IRIREF between the leading < and the
    trailing >, turning relative IRIs into absolute IRIs using the current ?baseURI." -/
def iriRef (P : Params) (base : Option String) (s : String) : String := P.resolve base s

/-- iri: "If there is a IRIREF, return the result of IRIREF. Otherwise, return an IRI applying
    the current prefix mapping on prefixedName. Report an error if there is no matching
    prefix." -/
def iri (P : Params) (e : Env) : Iri → M Term
  | .ref s => pure (.iri (iriRef P e.base s))
  | .pname pre loc => match e.prefixes.lookup pre with
    | some ns => pure (.iri (ns ++ loc))
    | none => fail ("no matching prefix: " ++ pre)

/-- iriOrLiteral: "If there is an iri, return the node derived from iri. Otherwise, apply
    Turtle's parsing rules to turn the string literal into an RDF literal." (Turtle 7.2:
    language-tagged strings are rdf:langString, plain strings xsd:string, numbers
    xsd:integer / xsd:decimal / xsd:double, booleans xsd:boolean.) -/
def iriOrLiteral (P : Params) (e : Env) : IriOrLit → M Term
  | .iri i => iri P e i
  | .lit (.rdf s (some t) _) => pure (.lit s (rdfNs "langString") (some t))
  | .lit (.rdf s none (some d)) => do
    let dt ← iri P e d
    match dt with
    | .iri d' => pure (.lit s d' none)
    | _ => fail "datatype"
  | .lit (.rdf s none none) => pure (strLit s)
  | .lit (.num k l) => pure (.lit l k.dt none)
  | .lit (.bool b) => pure (.lit (if b then "true" else "false") (xsd "boolean") none)

def iriOrLiterals (P : Params) (e : Env) : List IriOrLit → M (List Term)
  | [] => pure []
  | x :: xs => do let t ← iriOrLiteral P e x; let ts ← iriOrLiterals P e xs; pure (t :: ts)

/-- iriOrLiteralOrArray: "If there is an array, produce and return an RDF list where each
    iriOrLiteral is a member. Otherwise, return iriOrLiteral for iriOrLiteral." -/
def iriOrLiteralOrArray (P : Params) (e : Env) : Value → M Term
  | .one x => iriOrLiteral P e x
  | .array xs => do let ts ← iriOrLiterals P e xs; mkList ts

/-! ## Paths -/

def PathMod.pred : PathMod → Pred
  | .opt => .zeroOrOnePath
  | .plus => .oneOrMorePath
  | .star => .zeroOrMorePath

mutual
/-- path: "If there is more than one pathSequence, produce a new RDF list ?list where there is
    one list member for the paths derived from each pathSequence. Then produce a triple ?alt
    sh:alternativePath ?list where ?alt is a new blank node, and return ?alt. If there is only
    one pathSequence, return the path derived from pathSequence." -/
def trPath (P : Params) (e : Env) : Nat → List PathSeq → M Term
  | 0, _ => fail "fuel"
  | n + 1, [s] => trSeq P e n s
  | n + 1, ss => do
    let ts ← trSeqs P e n ss
    let l ← mkList ts
    let alt ← fresh
    emit alt .alternativePath l
    pure alt
def trSeqs (P : Params) (e : Env) : Nat → List PathSeq → M (List Term)
  | 0, _ => fail "fuel"
  | _ + 1, [] => pure []
  | n + 1, s :: ss => do let t ← trSeq P e n s; let ts ← trSeqs P e n ss; pure (t :: ts)
/-- pathSequence: "If there is more than one pathEltOrInverse, produce a new blank node RDF list
    ?list where there is one list member for the path derived from each pathEltOrInverse.
    Return ?list. If there is only one pathEltOrInverse, return the path derived from
    pathEltOrInverse." -/
def trSeq (P : Params) (e : Env) : Nat → PathSeq → M Term
  | 0, _ => fail "fuel"
  | n + 1, .mk [x] => trElt P e n x
  | n + 1, .mk xs => do let ts ← trElts P e n xs; mkList ts
def trElts (P : Params) (e : Env) : Nat → List PathElt → M (List Term)
  | 0, _ => fail "fuel"
  | _ + 1, [] => pure []
  | n + 1, x :: xs => do let t ← trElt P e n x; let ts ← trElts P e n xs; pure (t :: ts)
/-- pathEltOrInverse: "If there is a pathInverse, produce a triple ?path sh:inversePath ?inverse
    where ?path is a new blank node and ?inverse is the path derived from pathElt. Return
    ?path. ..."; pathElt: "Let ?primary be the path derived from pathPrimary. If pathMod does
    not exist, return ?primary. Otherwise, produce and return a new blank node ?path with one
    of the following triples: ... "?" sh:zeroOrOnePath ... "+" sh:oneOrMorePath ... "*"
    sh:zeroOrMorePath ?primary." -/
def trElt (P : Params) (e : Env) : Nat → PathElt → M Term
  | 0, _ => fail "fuel"
  | n + 1, .mk inv prim mod => do
    let primary ← trPrimary P e n prim
    let elt ← match mod with
      | none => pure primary
      | some m => do let p ← fresh; emit p m.pred primary; pure p
    if inv then do
      let p ← fresh
      emit p .inversePath elt
      pure p
    else pure elt
/-- pathPrimary: "If iri exists, return the predicate derived from that IRI. Otherwise, return
    the path derived from path." -/
def trPrimary (P : Params) (e : Env) : Nat → PathPrimary → M Term
  | 0, _ => fail "fuel"
  | _ + 1, .iri i => iri P e i
  | n + 1, .group alts => trPath P e n alts
end

/-! ## Node constraints -/

/-- nodeValue: "Produce a triple ?shape ?predicate ?object where ?predicate is the IRI produced
    by concatenating the sh namespace with string value of nodeParam ..., and ?object is
    derived from the iriOrLiteralOrArray." -/
def trNodeValue (P : Params) (e : Env) (shape : Term) (p : NodeParam) (v : Value) : M Unit := do
  let o ← iriOrLiteralOrArray P e v
  emit shape (.nodeParam p) o

/-- nodeNot: "If there is a negation, produce a new blank node ?not and produce a triple ?shape
    sh:not ?not. Then handle the nodeValue using ?not as context shape. If there is no
    negation, handle the nodeValue using the context shape ?shape." -/
def trNodeNot (P : Params) (e : Env) (shape : Term) (n : NodeNot) : M Unit :=
  if n.neg then do
    let nt ← fresh
    emit shape .not_ nt
    trNodeValue P e nt n.param n.value
  else trNodeValue P e shape n.param n.value

def trNodeNotsFresh (P : Params) (e : Env) : List NodeNot → M (List Term)
  | [] => pure []
  | n :: ns => do
    let b ← fresh
    trNodeNot P e b n
    let bs ← trNodeNotsFresh P e ns
    pure (b :: bs)

/-- nodeOr: "If there is more than one nodeNot, then produce an RDF list ?or where for each
    nodeNot, there is a new blank node, and that blank node is used as context shape for the
    nodeNot. Then produce a triple ?shape sh:or ?or. If there is only one nodeNot, handle the
    nodeNot using the context shape ?shape." -/
def trNodeOr (P : Params) (e : Env) (shape : Term) : NodeOr → M Unit
  | [n] => trNodeNot P e shape n
  | ns => do
    let bs ← trNodeNotsFresh P e ns
    let l ← mkList bs
    emit shape .or_ l

def trNodeOrs (P : Params) (e : Env) (shape : Term) : List NodeOr → M Unit
  | [] => pure ()
  | o :: os => do trNodeOr P e shape o; trNodeOrs P e shape os

/-! ## Property shapes -/

/-- propertyCount: "If propertyMinCount is not "0", produce a triple ?property sh:minCount
    ?minCount using the xsd:integer derived from propertyMinCount as ?minCount. If
    propertyMaxCount is not "*", produce a triple ?property sh:maxCount ?maxCount ..." -/
def trCount (property : Term) (lo : String) (hi : Option String) : M Unit := do
  if lo != "0" then emit property .minCount (.lit lo (xsd "integer") none)
  match hi with
  | some h => emit property .maxCount (.lit h (xsd "integer") none)
  | none => pure ()

/-- nodeKind: "Produce a triple ?property sh:nodeKind ?nodeKind where ?nodeKind is the IRI
    produced by concatenating the sh namespace with the text value of nodeKind". -/
def trNodeKind (property : Term) (k : NodeKindKw) : M Unit :=
  emit property .nodeKind (.iri (shNs k.name))

/-- propertyType: "Let ?iri be the IRI derived from the propertyType using iri. If ?iri is one
    of the RDF datatypes supported by SPARQL 1.1 (such as xsd:string) then produce a triple
    ?property sh:datatype ?iri, otherwise ?property sh:class ?iri." -/
def trPropertyType (P : Params) (e : Env) (property : Term) (i : Iri) : M Unit := do
  let t ← iri P e i
  match t with
  | .iri s => if P.isSparqlDatatype s then emit property .datatype t else emit property .class_ t
  | _ => emit property .class_ t

/-- shapeRef: "Produce a triple ?property sh:node ?node where ?node is the IRI derived from the
    substring of shapeRef after the '@' character using iri." -/
def trShapeRef (P : Params) (e : Env) (property : Term) (i : Iri) : M Unit := do
  let t ← iri P e i
  emit property .node t

/-- propertyValue: "Produce a triple ?property ?predicate ?object where ?predicate is the IRI
    produced by concatenating the sh namespace with the string value of propertyParam, and
    ?object is derived from the iriOrLiteralOrArray." -/
def trPropertyValue (P : Params) (e : Env) (property : Term) (p : PropertyParam) (v : Value) :
    M Unit := do
  let o ← iriOrLiteralOrArray P e v
  emit property (.propertyParam p) o

mutual
/-- nodeShapeBody: "Handle each constraint using the context shape ?shape." -/
def trBody (P : Params) (e : Env) (shape : Term) : Nat → List Constraint → M Unit
  | 0, _ => fail "fuel"
  | _ + 1, [] => pure ()
  | n + 1, c :: cs => do trConstraint P e shape n c; trBody P e shape n cs
/-- constraint: "Handle each nodeOr or propertyShape using the context shape ?shape."
    propertyShape: "Using a new blank node ?property, produce a triple ?shape sh:property
    ?property. Produce a triple ?property sh:path ?path where ?path is the result of path. Use
    ?property as context shape for propertyCount and propertyOr." -/
def trConstraint (P : Params) (e : Env) (shape : Term) : Nat → Constraint → M Unit
  | 0, _ => fail "fuel"
  | _ + 1, .nodeOrs ors => trNodeOrs P e shape ors
  | n + 1, .property path items => do
    let property ← fresh
    emit shape .property property
    let pth ← trPath P e n path
    emit property .path pth
    trItems P e property n items
def trItems (P : Params) (e : Env) (property : Term) : Nat → List PropItem → M Unit
  | 0, _ => fail "fuel"
  | _ + 1, [] => pure ()
  | n + 1, i :: is => do trItem P e property n i; trItems P e property n is
/-- propertyOr: "If there is more than one propertyNot, then produce an RDF list ?or where for
    each propertyNot, there is a new blank node, and that blank node is used as context shape
    for the propertyNot. Then produce a triple ?property sh:or ?or. If there is only one
    propertyNot, handle the propertyNot using the context shape ?property." -/
def trItem (P : Params) (e : Env) (property : Term) : Nat → PropItem → M Unit
  | 0, _ => fail "fuel"
  | _ + 1, .count lo hi => trCount property lo hi
  | n + 1, .or [x] => trPropNot P e property n x
  | n + 1, .or ns => do
    let bs ← trPropNotsFresh P e n ns
    let l ← mkList bs
    emit property .or_ l
def trPropNotsFresh (P : Params) (e : Env) : Nat → List PropNot → M (List Term)
  | 0, _ => fail "fuel"
  | _ + 1, [] => pure []
  | n + 1, x :: ns => do
    let b ← fresh
    trPropNot P e b n x
    let bs ← trPropNotsFresh P e n ns
    pure (b :: bs)
/-- propertyNot: "If there is a negation, produce a new blank node ?not and produce a triple
    ?property sh:not ?not. Then handle the propertyAtom using ?not as context shape. If there is
    no negation, handle the propertyAtom using the context shape ?property." -/
def trPropNot (P : Params) (e : Env) (property : Term) : Nat → PropNot → M Unit
  | 0, _ => fail "fuel"
  | n + 1, .mk true a => do
    let nt ← fresh
    emit property .not_ nt
    trAtom P e nt n a
  | n + 1, .mk false a => trAtom P e property n a
/-- propertyAtom: "Use ?property as context shape for any of the child elements. For a nested
    nodeShapeBody, produce a new blank node ?node and use that as the context shape ?shape.
    Then produce a triple ?property sh:node ?node." -/
def trAtom (P : Params) (e : Env) (property : Term) : Nat → PropAtom → M Unit
  | 0, _ => fail "fuel"
  | _ + 1, .type i => trPropertyType P e property i
  | _ + 1, .nodeKind k => trNodeKind property k
  | _ + 1, .shapeRef i => trShapeRef P e property i
  | _ + 1, .value p v => trPropertyValue P e property p v
  | n + 1, .body cs => do
    let node ← fresh
    trBody P e node n cs
    emit property .node node
end

/-! ## Shapes and directives -/

/-- targetClass: "For each iri, produce a triple ?shape sh:targetClass ?iri". -/
def trTargets (P : Params) (e : Env) (shape : Term) : List Iri → M Unit
  | [] => pure ()
  | i :: is => do let t ← iri P e i; emit shape .targetClass t; trTargets P e shape is

/-- nodeShape: "Produce a triple ?shape rdf:type sh:NodeShape where ?shape is derived from the
    iri using iri. Use ?shape as context shape for the targetClass and nodeShapeBody."
    shapeClass: "Produce the triples ?shape rdf:type sh:NodeShape and ?shape rdf:type
    rdfs:Class ... Use ?shape as context shape for the nodeShapeBody." -/
def trShapeDecl (P : Params) (e : Env) (fuel : Nat) : ShapeDecl → M Unit
  | .nodeShape i ts body => do
    let shape ← iri P e i
    emit shape .rdfType (.iri (shNs "NodeShape"))
    trTargets P e shape ts
    trBody P e shape fuel body
  | .shapeClass i body => do
    let shape ← iri P e i
    emit shape .rdfType (.iri (shNs "NodeShape"))
    emit shape .rdfType (.iri (rdfsNs "Class"))
    trBody P e shape fuel body

def trShapeDecls (P : Params) (e : Env) (fuel : Nat) : List ShapeDecl → M Unit
  | [] => pure ()
  | s :: ss => do trShapeDecl P e fuel s; trShapeDecls P e fuel ss

/-- The parser's initial prefix mapping: rdf, rdfs, sh, xsd. -/
def initialPrefixes : List (String × String) :=
  [("rdf", rdfNs ""), ("rdfs", rdfsNs ""), ("sh", shNs ""), ("xsd", xsd "")]

/-- Directive state: ?baseURI, ?imports, prefix mapping. -/
structure DState where
  base : Option String
  imports : List String
  prefixes : List (String × String)

/-- baseDecl: "set ?baseURI to the IRI specified by IRIREF."  importsDecl: "add the IRI specified
    by IRIREF into a set ?imports."  prefixDecl: "add to the prefix mapping a mapping from the
    prefix PNAME_NS (without the ':') to the namespace specified by IRIREF."  Each IRIREF is
    resolved against the current base (rule IRIREF). -/
def trDirective (P : Params) (d : DState) : Directive → DState
  | .base s => { d with base := some (iriRef P d.base s) }
  | .imports s =>
    let i := iriRef P d.base s
    { d with imports := if d.imports.contains i then d.imports else d.imports ++ [i] }
  | .prefix p s => { d with prefixes := (p, iriRef P d.base s) :: d.prefixes }

def trDirectives (P : Params) (d : DState) : List Directive → DState
  | [] => d
  | x :: xs => trDirectives P (trDirective P d x) xs

/-- "Once the whole document has been completed, produce a triple ?baseURI rdf:type owl:Ontology
    using the final value of baseURI. Report an error if baseURI has no value but imports is
    not empty. For each iri in imports, produce a triple ?baseURI owl:imports ?iri." -/
def trOntology (d : DState) : M Unit :=
  match d.base with
  | some b => do
    emit (.iri b) .rdfType (.iri (owlNs "Ontology"))
    d.imports.forM fun i => emit (.iri b) .owlImports (.iri i)
  | none => if d.imports.isEmpty then pure () else fail "imports without base"

/-- The whole document: directives, shapes, then the ontology triples. -/
def trDoc (P : Params) (fuel : Nat) (doc : ShaclDoc) : M Unit := do
  let d := trDirectives P { base := P.initialBase, imports := [], prefixes := initialPrefixes }
    doc.directives
  trShapeDecls P { base := d.base, prefixes := d.prefixes } fuel doc.shapes
  trOntology d

/-- The produced triples (predicates as `Pred`). -/
def translateR (P : Params) (fuel : Nat) (doc : ShaclDoc) : Except String (List RTriple) :=
  match trDoc P fuel doc { next := 0, out := [] } with
  | .ok (_, st) => .ok st.out.reverse
  | .error e => .error e

/-- "furthermore produce no ill-formed nodes". -/
def noIllFormed (P : Params) (g : Graph) : Bool :=
  g.all fun t => P.wellFormed t.s && P.wellFormed t.p && P.wellFormed t.o

/-- The graph of a parsed document, or an error. -/
def translate (P : Params) (fuel : Nat) (doc : ShaclDoc) : Except String Graph :=
  match translateR P fuel doc with
  | .ok ts =>
    if noIllFormed P (ts.map RTriple.toTriple) then .ok (ts.map RTriple.toTriple)
    else .error "ill-formed node"
  | .error e => .error e

/-- A SHACLC text to its RDF graph: parse, then apply the production rules. -/
def toRdf (P : Params) (s : String) : Except String Graph :=
  match lex s with
  | some ts => match parseTokens ts with
    | some doc => translate P (8 * ts.length + 8) doc
    | none => .error "syntax error"
  | none => .error "syntax error"

/-- "Valid SHACL Compact Syntax documents must be parseable against this grammar, must not cause
    any errors during the application of the production rules and furthermore produce no
    ill-formed nodes." -/
def isValidDoc (P : Params) (s : String) : Bool :=
  match toRdf P s with
  | .ok _ => true
  | .error _ => false

/-! ## The stated limit: "a subset of SHACL Core" -/

/-- Every triple produced by the rules has a predicate from `predIris`, the closed list of
    predicates named by the rules and by nodeParam / propertyParam. -/
theorem translate_preds (P : Params) (fuel : Nat) (doc : ShaclDoc) (g : Graph)
    (h : translate P fuel doc = .ok g) : ∀ t ∈ g, ∃ s ∈ predIris, t.p = .iri s := by
  unfold translate at h
  split at h
  · rename_i ts _
    split at h
    · cases h
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨r, -, rfl⟩ := ht
      exact ⟨r.p.iri, List.mem_map.mpr ⟨r.p, Pred.mem_all _, rfl⟩, rfl⟩
    · cases h
  · cases h

theorem toRdf_preds (P : Params) (s : String) (g : Graph) (h : toRdf P s = .ok g) :
    ∀ t ∈ g, ∃ s ∈ predIris, t.p = .iri s := by
  unfold toRdf at h
  split at h
  · split at h
    · exact translate_preds P _ _ g h
    · cases h
  · cases h

end Shaclc
end Owl2Verify.SemWeb.Full.ShapeSyntax
