/-!
  Owl2Verify.SemWeb.Full.Shacl12.Rdf

  Lean translation of SHACL 1.2 Core (W3C Working Draft 4 December 2026,
  https://www.w3.org/TR/shacl12-core/), part 1: the RDF 1.2 layer of Sec. 1.1 Terminology and
  1.2 Document Conventions, as changed relative to SHACL 1.0 (2017).

  Changes relative to SHACL 1.0 covered here:
  * RDF terms now include TRIPLE TERMS (RDF 1.2), and literals carry a BASE DIRECTION
    (rdf:dirLangString); "reifier" is a basic term (1.1 "Basic RDF Terminology").
  * The new notion "Deep Copy" (1.1).
  * SHACL type / instance may take rdfs:subClassOf triples from the shapes graph as well
    (1.1 note and 6.4 "subClassOfInShapesGraph").

  Some definitions (dedup, fixpoint rounds, SHACL lists, SHACL subclass/type/instance,
  VARNAME and NCName character classes) are copied, adapted to RDF 1.2 terms, from
  `Owl2Verify/SemWeb/Full/ShaclFull/Rdf.lean` (which is not imported).

  Everything is executable and structurally recursive (fuel where a loop is needed).
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-! ## 1.1 Basic RDF terminology (RDF 1.2) -/

/-- RDF 1.2 literal: lexical form, datatype IRI, language tag ("" = none) and base direction
    ("" = none, otherwise "ltr" or "rtl"; RDF 1.2 Concepts 3.3).  Language tags are stored in
    lower case: RDF 1.2 "The value space of language tags is always in lower case." -/
structure Literal where
  lex : String
  dt : String
  lang : String := ""
  dir : String := ""
deriving DecidableEq, Repr

/-- 1.1 "RDF term": IRI, blank node, literal or triple term (RDF 1.2 Concepts 3.1). -/
inductive Term where
  | iri (s : String)
  | bnode (label : String)
  | lit (l : Literal)
  | triple (s p o : Term)
deriving DecidableEq, Repr

/-- 1.1 "RDF triple". -/
structure Triple where
  s : Term
  p : Term
  o : Term
deriving DecidableEq, Repr

/-- 1.1 "RDF graph": a set of triples, represented as a finite list. -/
abbrev Graph := List Triple

namespace Term
def isIRI : Term → Bool | .iri _ => true | _ => false
def isBlank : Term → Bool | .bnode _ => true | _ => false
def isLiteral : Term → Bool | .lit _ => true | _ => false
def isTripleTerm : Term → Bool | .triple _ _ _ => true | _ => false
/-- "IRI or blank node" -/
def isResource (t : Term) : Bool := t.isIRI || t.isBlank
def iriStr : Term → Option String | .iri s => some s | _ => none
end Term

/-! ## 1.2 Document conventions -/

def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
def shNS : String := "http://www.w3.org/ns/shacl#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def owlNS : String := "http://www.w3.org/2002/07/owl#"
def exNS : String := "http://example.com/ns#"
/-- SHACL 1.2 Node Expressions 1.2: shnex: namespace. -/
def shnexNS : String := "http://www.w3.org/ns/shacl-node-expr#"
/-- SHACL 1.2 Node Expressions 1.2: sparql: namespace. -/
def sparqlNS : String := "http://www.w3.org/ns/sparql#"

def rdf (l : String) : Term := .iri (rdfNS ++ l)
def rdfs (l : String) : Term := .iri (rdfsNS ++ l)
def sh (l : String) : Term := .iri (shNS ++ l)
def xsd (l : String) : String := xsdNS ++ l
def owl (l : String) : Term := .iri (owlNS ++ l)
def ex (l : String) : Term := .iri (exNS ++ l)
def shnex (l : String) : Term := .iri (shnexNS ++ l)
def sparqlFn (l : String) : Term := .iri (sparqlNS ++ l)

/-- 1.2 "true denotes the RDF term "true"^^xsd:boolean." -/
def trueT : Term := .lit { lex := "true", dt := xsd "boolean" }
/-- 1.2 "false denotes the RDF term "false"^^xsd:boolean." -/
def falseT : Term := .lit { lex := "false", dt := xsd "boolean" }

def strLit (s : String) : Term := .lit { lex := s, dt := xsd "string" }
def langLit (s tag : String) : Term := .lit { lex := s, dt := rdfNS ++ "langString", lang := tag }
/-- RDF 1.2 directional language-tagged string (datatype rdf:dirLangString). -/
def dirLangLit (s tag d : String) : Term :=
  .lit { lex := s, dt := rdfNS ++ "dirLangString", lang := tag, dir := d }
def intLit (i : Int) : Term := .lit { lex := toString i, dt := xsd "integer" }
def typedLit (s dt : String) : Term := .lit { lex := s, dt := dt }

/-! ## Executable list helpers -/

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

/-- Duplicate removal keeping the FIRST occurrence (node-expression "distinct", 4.2.1). -/
def dedupFirst {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | seen, x :: xs => if x ∈ seen then dedupFirst seen xs else x :: dedupFirst (x :: seen) xs

def setEq {α : Type} [DecidableEq α] (a b : List α) : Bool :=
  a.all (fun x => decide (x ∈ b)) && b.all (fun x => decide (x ∈ a))

/-- Reachability by breadth-first rounds; with `rounds` at least the number of distinct
    reachable elements plus one the result is the full closure. -/
def reachRounds {α : Type} [DecidableEq α] (step : α → List α) : Nat → List α → List α
  | 0, acc => acc
  | n + 1, acc =>
    let nxt := dedup (acc ++ acc.flatMap step)
    if nxt.length = acc.length then acc else reachRounds step n nxt

/-! ## 1.1 Property value -/

/-- 1.1 "An RDF term n has a value v for property p in an RDF graph if there is an RDF triple
    in the graph with subject n, predicate p, and object v." -/
def values (G : Graph) (n p : Term) : List Term :=
  dedup ((G.filter (fun t => t.s = n ∧ t.p = p)).map (·.o))

def subjectsOf (G : Graph) (p o : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = p ∧ t.o = o)).map (·.s))

def allValuesOf (G : Graph) (p : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = p)).map (·.o))

def allSubjectsOf (G : Graph) (p : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = p)).map (·.s))

/-- Predicates of the triples with subject `n`. -/
def predicatesOf (G : Graph) (n : Term) : List Term :=
  dedup ((G.filter (fun t => t.s = n)).map (·.p))

/-- RDF 1.2 "node of an RDF graph": subjects and objects of its triples. -/
def nodes (G : Graph) : List Term := dedup (G.flatMap (fun t => [t.s, t.o]))

/-- Number of triples with subject `n`. -/
def tripleCountOf (G : Graph) (n : Term) : Nat := (G.filter (fun t => t.s = n)).length

/-! ## 1.1 SHACL lists (unchanged from SHACL 1.0) -/

/-- 1.1 "SHACL list" with its members.  `some members` iff `l` is a SHACL list.
    Fuel: number of triples of G plus one. -/
def listMembersAux (G : Graph) : Nat → List Term → Term → Option (List Term)
  | 0, _, _ => none
  | fuel + 1, seen, l =>
    if !l.isResource then none
    else if l ∈ seen then none
    else if l = rdf "nil" then
      (if values G l (rdf "first") = [] ∧ values G l (rdf "rest") = [] then some [] else none)
    else
      match values G l (rdf "first"), values G l (rdf "rest") with
      | [f], [r] =>
        match listMembersAux G fuel (l :: seen) r with
        | some ms => some (f :: ms)
        | none => none
      | _, _ => none

def listMembers (G : Graph) (l : Term) : Option (List Term) :=
  listMembersAux G (G.length + 1) [] l

def isShaclList (G : Graph) (l : Term) : Bool := (listMembers G l).isSome

def members (G : Graph) (l : Term) : List Term := (listMembers G l).getD []

/-! ## 1.1 SHACL subclass, type, instance (changed: 6.4 graph for rdfs:subClassOf triples) -/

def subClassStep (G : Graph) (c : Term) : List Term := values G c (rdfs "subClassOf")

/-- 1.1 SHACL superclasses of `c` in `G` (chains of length at least one). -/
def shaclSuperclasses (G : Graph) (c : Term) : List Term :=
  reachRounds (subClassStep G) (G.length + 1) (subClassStep G c)

def isShaclSubclass (G : Graph) (sub sup : Term) : Bool := decide (sup ∈ shaclSuperclasses G sub)

/-- 1.1 SHACL types, generalised by 6.4: rdf:type triples come from `typeG`, rdfs:subClassOf
    triples from `subG` ("subClassOfInShapesGraph": the data graph plus, if set, the shapes
    graph).  "The rdf:type triples are always expected to be in the data graph." -/
def shaclTypesIn (typeG subG : Graph) (n : Term) : List Term :=
  let ts := values typeG n (rdf "type")
  dedup (ts ++ ts.flatMap (shaclSuperclasses subG))

/-- 1.1 SHACL types within one graph. -/
def shaclTypes (G : Graph) (n : Term) : List Term := shaclTypesIn G G n

/-- 1.1 "A node n in an RDF graph G is a SHACL instance of a SHACL class C in G if one of the
    SHACL types of n in G is C." -/
def isShaclInstance (G : Graph) (n c : Term) : Bool := decide (c ∈ shaclTypes G n)

def isShaclInstanceIn (typeG subG : Graph) (n c : Term) : Bool := decide (c ∈ shaclTypesIn typeG subG n)

/-- The SHACL instances of `c` (only subjects of rdf:type triples have SHACL types). -/
def shaclInstancesIn (typeG subG : Graph) (c : Term) : List Term :=
  (allSubjectsOf typeG (rdf "type")).filter (fun n => isShaclInstanceIn typeG subG n c)

/-- 1.1 "SHACL class": subclass, superclass or type of a node in the graph. -/
def isShaclClass (G : Graph) (c : Term) : Bool :=
  (nodes G).any (fun n => isShaclSubclass G c n || isShaclSubclass G n c || decide (c ∈ shaclTypes G n))

/-! ## 1.1 Deep copy (new in SHACL 1.2) -/

/-- 1.1 "For a node n in a graph sourceGraph, the deep copy of n in a graph targetGraph is n in
    targetGraph plus, if n is a blank node, any triples from sourceGraph that can be reached by
    transitively traversing the blank nodes that appear in the object position of a triple that
    can be reached starting with n as the subject."  Returns the triples to be added to the
    target graph (the copy keeps the blank node labels).  Fuel: |sourceGraph| + 1 rounds. -/
def deepCopyTriples (src : Graph) (n : Term) : Graph :=
  if !n.isBlank then [] else
  let step := fun (b : Term) => (src.filter (fun t => t.s = b)).map (·.o) |>.filter Term.isBlank
  let bs := reachRounds step (src.length + 1) [n]
  src.filter (fun t => t.s ∈ bs)

/-! ## Strings and characters -/

def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

def pnCharsBase (c : Char) : Bool :=
  inRange c 0x41 0x5A || inRange c 0x61 0x7A || inRange c 0xC0 0xD6 || inRange c 0xD8 0xF6 ||
  inRange c 0xF8 0x2FF || inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF ||
  inRange c 0x200C 0x200D || inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF ||
  inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD ||
  inRange c 0x10000 0xEFFFF

def pnCharsU (c : Char) : Bool := pnCharsBase c || c = '_'
def isDigitC (c : Char) : Bool := inRange c 0x30 0x39

/-- SPARQL 1.2 grammar VARNAME. -/
def isVarname (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (pnCharsU c || isDigitC c) &&
      cs.all (fun d => pnCharsU d || isDigitC d || d.toNat = 0xB7 || inRange d 0x300 0x36F ||
                       inRange d 0x203F 0x2040)

def ncNameStartChar (c : Char) : Bool :=
  inRange c 0x41 0x5A || c = '_' || inRange c 0x61 0x7A || inRange c 0xC0 0xD6 ||
  inRange c 0xD8 0xF6 || inRange c 0xF8 0x2FF || inRange c 0x370 0x37D ||
  inRange c 0x37F 0x1FFF || inRange c 0x200C 0x200D || inRange c 0x2070 0x218F ||
  inRange c 0x2C00 0x2FEF || inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF ||
  inRange c 0xFDF0 0xFFFD || inRange c 0x10000 0xEFFFF

def ncNameChar (c : Char) : Bool :=
  ncNameStartChar c || c = '-' || c = '.' || isDigitC c || c.toNat = 0xB7 ||
  inRange c 0x300 0x36F || inRange c 0x203F 0x2040

/-- ASCII lower-casing (language tags are case-insensitive, BCP47; RDF 1.2 stores them in
    lower case). -/
def lowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- `isPrefixOf` on character lists. -/
def charsPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && charsPrefix as bs

def strPrefix (p s : String) : Bool := charsPrefix p.toList s.toList

/-! ## Numbers in lexical form (xsd:integer and xsd:decimal), used by sh:order and sh:layer -/

/-- Digits to a natural number. -/
def digitsVal : List Char → Option Nat
  | [] => some 0
  | cs => cs.foldl (fun acc c => acc.bind (fun a => if isDigitC c then some (a * 10 + (c.toNat - 48)) else none)) (some 0)

/-- Parse an xsd:integer / xsd:decimal lexical form "[+-]d*[.d*]" as mantissa and scale
    (value = mantissa / 10^scale). -/
def parseDecimal (s : String) : Option (Int × Nat) :=
  let cs := s.toList
  let (neg, cs) := match cs with
    | '-' :: r => (true, r) | '+' :: r => (false, r) | r => (false, r)
  let ip := cs.takeWhile (· ≠ '.')
  let fp := (cs.dropWhile (· ≠ '.')).drop 1
  if ip.isEmpty && fp.isEmpty then none else
  match digitsVal ip, digitsVal fp with
  | some a, some b =>
    let m : Int := (a * 10 ^ fp.length + b : Nat)
    some (if neg then -m else m, fp.length)
  | _, _ => none

/-- Numeric comparison of two decimals: `cmpDec a b = some o`. -/
def decLe (a b : Int × Nat) : Bool := a.1 * (10 : Int) ^ b.2 ≤ b.1 * (10 : Int) ^ a.2
def decEq (a b : Int × Nat) : Bool := a.1 * (10 : Int) ^ b.2 == b.1 * (10 : Int) ^ a.2

/-- Numeric value of an xsd:integer or xsd:decimal literal. -/
def numVal : Term → Option (Int × Nat)
  | .lit l => if l.dt = xsd "integer" ∨ l.dt = xsd "decimal" then parseDecimal l.lex else none
  | _ => none

/-- Integer value of an xsd:integer literal. -/
def intVal : Term → Option Int
  | .lit l => if l.dt = xsd "integer" then
      (match parseDecimal l.lex with | some (m, 0) => some m | _ => none) else none
  | _ => none

/-- 1.1 "Binding, Solution" (SHACL-SPARQL 1.1): variable names without the marker. -/
abbrev Solution := List (String × Term)

def Solution.get (μ : Solution) (v : String) : Option Term := (μ.find? (fun b => b.1 = v)).map (·.2)

/-- Outcomes: `Except` with a failure message (6.7.1 "Failures are signalled through
    implementation-specific channels"). -/
abbrev Outcome := Except String

/-- Map a function returning an outcome over a list. -/
def mapM' {α β : Type} (f : α → Outcome β) : List α → Outcome (List β)
  | [] => .ok []
  | x :: xs => do let y ← f x; let ys ← mapM' f xs; pure (y :: ys)

/-- Is the outcome `.ok a` with `a = b`? (Boolean test used by the checks.) -/
def okIs {α : Type} [DecidableEq α] : Outcome α → α → Bool
  | .ok a, b => decide (a = b)
  | .error _, _ => false

/-- Is the outcome a failure? -/
def isFail {α : Type} : Outcome α → Bool
  | .ok _ => false
  | .error _ => true

end Owl2Verify.SemWeb.Full.Shacl12
