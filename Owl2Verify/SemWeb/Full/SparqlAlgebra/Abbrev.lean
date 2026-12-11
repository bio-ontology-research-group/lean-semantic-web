import Owl2Verify.SemWeb.Full.SparqlAlgebra.Syntax

/-!
  Owl2Verify.SemWeb.Full.SparqlAlgebra.Abbrev

  SPARQL 1.1 Query Language, 18.2.2.1 "Expand Syntax Forms": "Expand abbreviations for
  IRIs and triple patterns given in section 4" (18.2 also: "the abbreviations for IRIs and
  triple patterns given in section 4 are applied"; the summary of 18.2.2 says "Expand
  syntax forms for IRIs, literals and triple patterns").  Added in the completion pass
  (December 2026); the earlier `expandPropertyList` (`;`, `,`, `a` only) is kept.

  Every abbreviation of section 4 is transcribed:
  * 4.1.1.1 prefixed names ("mapped to an IRI by concatenating the IRI associated with the
    prefix and the local part"; local-name backslash escapes removed);
  * 4.1.1.2 relative IRIs, resolved against the BASE IRI: the RFC 3986 section 5.2
    algorithm is a PARAMETER (`Prologue.resolve`);
  * 4.1.2 literal abbreviations (INTEGER, DECIMAL, DOUBLE, true/false, and the datatype
    written as a prefixed name);
  * 4.1.4 blank nodes: labels `_:abc`, `[]`, and the `[ :p :v ]` construct;
  * 4.2.1 predicate-object lists (`;`), 4.2.2 object lists (`,`);
  * 4.2.3 RDF collections `( ... )` and `()` = rdf:nil;
  * 4.2.4 the keyword `a` (rdf:type).

  The input is the token-level tree after parsing (the grammar of section 19 is not part
  of Section 18). Blank nodes, labelled or allocated, are numbered from one counter, so
  allocated blank nodes never clash with labelled ones ("The blank nodes allocated by the
  collection syntax do not occur elsewhere in the query").
-/

namespace Owl2Verify.SemWeb.Full.SparqlAlgebra

/-! ## Syntax before expansion -/

/-- An IRI as written: an IRI reference `<...>` (absolute or relative) or a prefixed name
`prefix:local` (4.1.1). -/
inductive IriS where
  | ref (s : String)
  | pname (pfx loc : String)
  deriving DecidableEq, Repr

/-- A literal as written (4.1.2): a string with optional language tag or datatype, or one of
the abbreviated forms INTEGER, DECIMAL, DOUBLE, BooleanLiteral (the token is kept). -/
inductive LitS where
  | str (lex : String)
  | lang (lex tag : String)
  | typed (lex : String) (dt : IriS)
  | integer (tok : String)
  | decimal (tok : String)
  | double (tok : String)
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- Property path expressions with IRIs as written (prefixed names allowed). -/
inductive PathSS where
  | iri (i : IriS)
  | inv (p : PathSS)
  | seq (p q : PathSS)
  | alt (p q : PathSS)
  | star (p : PathSS)
  | plus (p : PathSS)
  | opt (p : PathSS)
  | negSet (fwd bwd : List IriS)
  deriving DecidableEq, Repr

/-- A verb as written: the keyword `a` (4.2.4), a variable, or a property path. -/
inductive VerbS where
  | a
  | var (v : Var)
  | path (p : PathSS)
  deriving DecidableEq, Repr

mutual
/-- A node (subject or object) as written. -/
inductive NodeS where
  | var (v : Var)
  | iri (i : IriS)
  | lit (l : LitS)
  /-- "_:abc" (4.1.4). -/
  | bnodeLabel (label : String)
  /-- "[]" (4.1.4). -/
  | anon
  /-- "[ :p :v ; ... ]" (4.1.4). -/
  | bnodePL (pl : List POS)
  /-- "(element1 element2 ...)"; "()" is rdf:nil (4.2.3). -/
  | coll (items : List NodeS)

/-- One predicate with its object list: "verb o1 , o2 , ..." (4.2.2). -/
inductive POS where
  | mk (verb : VerbS) (objs : List NodeS)
end

/-- A TriplesSameSubject: a subject and its predicate-object list ("s p1 o1 ; p2 o2"),
4.2.1. The list may be empty when the subject is `[ ... ]` or a collection. -/
abbrev TriplesS := NodeS × List POS

/-! ## Parameters of the expansion -/

/-- The prologue of a query (BASE and PREFIX declarations) and the IRI resolution
algorithm of RFC 3986 section 5.2, which section 4.1.1.2 delegates to ("Relative IRIs are
combined with base IRIs as per ... [RFC3986] using only the basic algorithm in section
5.2"): a PARAMETER `resolve base ref`. -/
structure Prologue where
  base : IRI
  prefixes : List (String × IRI)
  resolve : IRI → String → IRI

/-- rdf: and xsd: IRIs used by the abbreviations. -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"

/-- 4.1.1.1 "SPARQL local names also allow the non-alphanumeric characters allowed in IRIs
via backslash character escapes (e.g. ns:id\=123)": the backslash is dropped. -/
def unescapeLocal : List Char → List Char
  | [] => []
  | '\\' :: c :: r => c :: unescapeLocal r
  | c :: r => c :: unescapeLocal r

/-- Expansion monad: counter for blank nodes, the label table, and errors (an undeclared
prefix). -/
abbrev XM := StateT (Nat × List (String × Nat)) (Except String)

/-- Allocate a fresh blank node ("allocate a unique blank node label"). -/
def freshBNode : XM Nat := do
  let (n, tbl) ← get
  set (n + 1, tbl)
  return n

/-- The blank node of a label: the same label gives the same blank node. -/
def labelBNode (l : String) : XM Nat := do
  let (n, tbl) ← get
  match tbl.lookup l with
  | some b => return b
  | none =>
    set (n + 1, tbl ++ [(l, n)])
    return n

section Expand
variable (pro : Prologue)

/-- 4.1.1 IRI of an IRI reference or prefixed name. "A prefixed name is mapped to an IRI by
concatenating the IRI associated with the prefix and the local part." An IRI reference is
resolved against the base (4.1.1.2; for an absolute reference RFC 3986 returns it). -/
def expandIri : IriS → XM IRI
  | .ref s => pure (pro.resolve pro.base s)
  | .pname p l =>
    match pro.prefixes.lookup p with
    | some ns => pure (ns ++ String.ofList (unescapeLocal l.toList))
    | none => throw s!"undeclared prefix {p}"

/-- 4.1.2 literals. "Tokens matching the productions INTEGER, DECIMAL, DOUBLE and
BooleanLiteral are equivalent to a typed literal with the lexical value of the token and the
corresponding datatype (xsd:integer, xsd:decimal, xsd:double, xsd:boolean)." -/
def expandLit : LitS → XM Literal
  | .str s => pure ⟨s, none, none⟩
  | .lang s t => pure ⟨s, none, some t⟩
  | .typed s dt => do return ⟨s, some (← expandIri pro dt), none⟩
  | .integer t => pure ⟨t, some (xsdNS ++ "integer"), none⟩
  | .decimal t => pure ⟨t, some (xsdNS ++ "decimal"), none⟩
  | .double t => pure ⟨t, some (xsdNS ++ "double"), none⟩
  | .bool b => pure ⟨if b then "true" else "false", some (xsdNS ++ "boolean"), none⟩

/-- IRIs of a list. -/
def expandIris : List IriS → XM (List IRI)
  | [] => pure []
  | i :: r => do return (← expandIri pro i) :: (← expandIris r)

/-- Paths: every IRI expanded. -/
def expandPath : PathSS → XM PathS
  | .iri i => do return .iri (← expandIri pro i)
  | .inv p => do return .inv (← expandPath p)
  | .seq p q => do return .seq (← expandPath p) (← expandPath q)
  | .alt p q => do return .alt (← expandPath p) (← expandPath q)
  | .star p => do return .star (← expandPath p)
  | .plus p => do return .plus (← expandPath p)
  | .opt p => do return .opt (← expandPath p)
  | .negSet f b => do return .negSet (← expandIris pro f) (← expandIris pro b)

/-- 4.2.4 "The keyword "a" can be used as a predicate in a triple pattern and is an
alternative for the IRI http://www.w3.org/1999/02/22-rdf-syntax-ns#type." -/
def expandVerb : VerbS → XM Verb
  | .a => pure (.path (.iri (rdfNS ++ "type")))
  | .var v => pure (.var v)
  | .path p => do return .path (← expandPath pro p)

mutual
/-- Expand a node: its term and the triple patterns it generates.
* "[ :p "v" ] ... allocate a unique blank node label ... and are equivalent to writing
  _:b57 :p "v"" (4.1.4);
* "(1 ?x 3 4) ... triple patterns with blank nodes are allocated for the collection. The
  blank node at the head of the collection can be used as a subject or object in other
  triple patterns" (4.2.3); "The form "()" is an alternative for the IRI
  http://www.w3.org/1999/02/22-rdf-syntax-ns#nil". -/
def expandNode : NodeS → XM (TV × List SynTriple)
  | .var v => pure (.var v, [])
  | .iri i => do return (.term (.iri (← expandIri pro i)), [])
  | .lit l => do return (.term (.lit (← expandLit pro l)), [])
  | .bnodeLabel l => do return (.term (.bnode (← labelBNode l)), [])
  | .anon => do return (.term (.bnode (← freshBNode)), [])
  | .bnodePL pl => do
    let b : TV := .term (.bnode (← freshBNode))
    return (b, ← expandPOs b pl)
  | .coll [] => pure (.term (.iri (rdfNS ++ "nil")), [])
  | .coll items@(_ :: _) => do
    let b : TV := .term (.bnode (← freshBNode))
    return (b, ← expandCells b items)

/-- The cells of a collection: "_:b0 rdf:first 1 ; rdf:rest _:b1 ." ... "_:b3 rdf:first 4 ;
rdf:rest rdf:nil". Each cell: its rdf:first triple, the item's own triples, its rdf:rest
triple, then the following cells (the order of the nested example of 4.2.3). `b` is the
cell's blank node, already allocated. -/
def expandCells (b : TV) : List NodeS → XM (List SynTriple)
  | [] => pure []
  | [x] => do
    let (t, tx) ← expandNode x
    return [(b, .path (.iri (rdfNS ++ "first")), t)] ++ tx ++
      [(b, .path (.iri (rdfNS ++ "rest")), .term (.iri (rdfNS ++ "nil")))]
  | x :: y :: r => do
    let (t, tx) ← expandNode x
    let b' : TV := .term (.bnode (← freshBNode))
    let rest ← expandCells b' (y :: r)
    return [(b, .path (.iri (rdfNS ++ "first")), t)] ++ tx ++
      [(b, .path (.iri (rdfNS ++ "rest")), b')] ++ rest

/-- 4.2.1 "Triple patterns with a common subject can be written so that the subject is only
written once and is used for more than one triple pattern by employing the ";" notation." -/
def expandPOs (s : TV) : List POS → XM (List SynTriple)
  | [] => pure []
  | .mk vb os :: r => do
    let v ← expandVerb pro vb
    let t1 ← expandObjs s v os
    let t2 ← expandPOs s r
    return t1 ++ t2

/-- 4.2.2 "If triple patterns share both subject and predicate, the objects may be separated
by ","."  An object's own triples follow the triple that uses it (":x :q [ :p "v" ] . is
equivalent to the two triples :x :q _:b57 . _:b57 :p "v" ."). -/
def expandObjs (s : TV) (v : Verb) : List NodeS → XM (List SynTriple)
  | [] => pure []
  | o :: r => do
    let (t, to) ← expandNode o
    let rest ← expandObjs s v r
    return [(s, v, t)] ++ to ++ rest
end

/-- A TriplesSameSubject: the subject's own triples first ("[ :p "v" ] :q "w" . which is
equivalent to the two triples _:b57 :p "v" . _:b57 :q "w" ."), then the property list. -/
def expandTSS (ts : TriplesS) : XM (List SynTriple) := do
  let (s, st) ← expandNode pro ts.1
  return st ++ (← expandPOs pro s ts.2)

/-- A triples block: a sequence of TriplesSameSubject. -/
def expandBlock : List TriplesS → XM (List SynTriple)
  | [] => pure []
  | t :: r => do return (← expandTSS pro t) ++ (← expandBlock r)

/-- Expand one triples block with a fresh state (blank node numbering from `start`). -/
def expandBlockFrom (start : Nat) (blk : List TriplesS) : Except String (List SynTriple) :=
  (expandBlock pro blk).run' (start, [])

end Expand

end Owl2Verify.SemWeb.Full.SparqlAlgebra
