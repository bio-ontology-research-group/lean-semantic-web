/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Rdf

  Translation of "SHACL Advanced Features", W3C Working Group Note 08 June 2017,
  https://www.w3.org/TR/shacl-af/ : part 0, the RDF and SHACL Core layer that the document
  takes from SHACL [shacl] ("The terminology used throughout this document is consistent with
  the definitions in the main SHACL specification").

  The declarations below are COPIED (not imported) from the SHACL translation
  `Owl2Verify.SemWeb.Full.ShaclFull` (parts `Rdf`, `Paths`, `Shapes`), so that this module
  does not depend on files other agents edit.  Copied: RDF terms, graphs, values, SHACL lists,
  SHACL types and instances, bindings and solutions, local names, integers, SHACL property
  paths (syntax rules, path mapping, SPARQL 1.1 18.4 evaluation), the five Core target kinds
  and the 5.2.1 prefix-declaration mechanism.  Added here: decimal numbers (for sh:order).
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-! ## 1.1 Basic RDF terminology -/

/-- RDF 1.1 literal: lexical form, datatype IRI, language tag ("" = none). -/
structure Literal where
  lex : String
  dt : String
  lang : String := ""
deriving DecidableEq, Repr

/-- 1.1 "RDF term": IRI, blank node or literal (RDF 1.1 Concepts 3.1). -/
inductive Term where
  | iri (s : String)
  | bnode (label : String)
  | lit (l : Literal)
deriving DecidableEq, Repr

/-- 1.1 "RDF triple" with subject, predicate, object. -/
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
/-- "IRI or blank node" -/
def isResource (t : Term) : Bool := t.isIRI || t.isBlank
end Term

/-! ## 1.2 Document conventions: namespace prefixes -/

def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
def shNS : String := "http://www.w3.org/ns/shacl#"
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
def owlNS : String := "http://www.w3.org/2002/07/owl#"
def exNS : String := "http://example.com/ns#"

def rdf (l : String) : Term := .iri (rdfNS ++ l)
def rdfs (l : String) : Term := .iri (rdfsNS ++ l)
def sh (l : String) : Term := .iri (shNS ++ l)
def xsd (l : String) : String := xsdNS ++ l
def owl (l : String) : Term := .iri (owlNS ++ l)
def ex (l : String) : Term := .iri (exNS ++ l)

/-- 1.2 "true denotes the RDF term "true"^^xsd:boolean." -/
def trueT : Term := .lit { lex := "true", dt := xsd "boolean" }
/-- 1.2 "false denotes the RDF term "false"^^xsd:boolean." -/
def falseT : Term := .lit { lex := "false", dt := xsd "boolean" }

/-- Literal constructors used by the examples. -/
def strLit (s : String) : Term := .lit { lex := s, dt := xsd "string" }
def langLit (s tag : String) : Term := .lit { lex := s, dt := rdfNS ++ "langString", lang := tag }
def intLit (i : Int) : Term := .lit { lex := toString i, dt := xsd "integer" }
def typedLit (s dt : String) : Term := .lit { lex := s, dt := dt }

/-! ## Small executable list helpers (structural, so `decide` can run them) -/

/-- Duplicate-free copy of a list (keeps first occurrences). -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => let r := dedup xs; if x ∈ r then r else x :: r

/-- Set equality of two lists. -/
def setEq {α : Type} [DecidableEq α] (a b : List α) : Bool :=
  a.all (fun x => decide (x ∈ b)) && b.all (fun x => decide (x ∈ a))

/-- Reflexive-transitive reachability: `rounds` breadth-first rounds from `start`.
    Modelling note: with `rounds` at least the number of nodes of the graph plus one the
    result is the full closure (each round adds a new node or reaches the fixpoint). -/
def reachRounds {α : Type} [DecidableEq α] (step : α → List α) : Nat → List α → List α
  | 0, acc => acc
  | n + 1, acc =>
    let nxt := dedup (acc ++ acc.flatMap step)
    if nxt.length = acc.length then acc else reachRounds step n nxt

/-! ## 1.1 Property value and path -/

/-- 1.1 "An RDF term n has a value v for property p in an RDF graph if there is an RDF
    triple in the graph with subject n, predicate p, and object v."  The values of `n` for
    `p` in `G` (duplicate-free). -/
def values (G : Graph) (n p : Term) : List Term :=
  dedup ((G.filter (fun t => t.s = n ∧ t.p = p)).map (·.o))

/-- Subjects of triples with predicate `p` and object `o`. -/
def subjectsOf (G : Graph) (p o : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = p ∧ t.o = o)).map (·.s))

/-- 1.1 "Every value of P in graph G": every object of a triple in G with predicate P. -/
def allValuesOf (G : Graph) (p : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = p)).map (·.o))

/-- Subjects of triples with predicate `p`. -/
def allSubjectsOf (G : Graph) (p : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = p)).map (·.s))

/-- RDF 1.1 "node of an RDF graph": the set of subjects and objects of its triples. -/
def nodes (G : Graph) : List Term := dedup (G.flatMap (fun t => [t.s, t.o]))

/-- All terms occurring in a graph, predicates included (used to bound loops). -/
def allTerms (G : Graph) : List Term := dedup (G.flatMap (fun t => [t.s, t.p, t.o]))

/-! ## 1.1 SHACL lists -/

/-- 1.1 "SHACL list" with its members.  "A SHACL list in an RDF graph G is an IRI or a blank
    node that is either rdf:nil (provided that rdf:nil has no value for either rdf:first or
    rdf:rest), or has exactly one value for the property rdf:first in G and exactly one value
    for the property rdf:rest in G that is also a SHACL list in G, and the list does not have
    itself as a value of the property path rdf:rest+ in G.  The members of any SHACL list
    except rdf:nil ... consist of its value for rdf:first in G followed by the members in G of
    its value for rdf:rest in G.  The SHACL list rdf:nil has no members."
    `listMembersAux G fuel seen l` returns `some members` iff `l` is a SHACL list.  The list
    `seen` holds the list nodes already passed: meeting one again means some node has itself
    as a value of rdf:rest+, so neither it nor anything before it is a SHACL list.
    Fuel: the number of triples of G plus one suffices (every step consumes an rdf:rest
    triple of a fresh node). -/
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

/-- Members of `l` if `l` is a SHACL list in `G`. -/
def listMembers (G : Graph) (l : Term) : Option (List Term) :=
  listMembersAux G (G.length + 1) [] l

/-- 1.1 "SHACL list" as a predicate. -/
def isShaclList (G : Graph) (l : Term) : Bool := (listMembers G l).isSome

/-- Members of a SHACL list, or the empty list when `l` is not a SHACL list. -/
def members (G : Graph) (l : Term) : List Term := (listMembers G l).getD []

/-! ## 1.1 SHACL subclass, superclass, type, class, instance -/

/-- One rdfs:subClassOf step. -/
def subClassStep (G : Graph) (c : Term) : List Term := values G c (rdfs "subClassOf")

/-- 1.1 "A node Sub in an RDF graph is a SHACL subclass of another node Super in the graph if
    there is a sequence of triples in the graph each with predicate rdfs:subClassOf such that
    the subject of the first triple is Sub, the object of the last triple is Super, and the
    object of each triple except the last is the subject of the next."  The SHACL
    superclasses of `c` (sequences of length at least one). -/
def shaclSuperclasses (G : Graph) (c : Term) : List Term :=
  reachRounds (subClassStep G) (G.length + 1) (subClassStep G c)

/-- 1.1 SHACL subclass relation. -/
def isShaclSubclass (G : Graph) (sub sup : Term) : Bool := decide (sup ∈ shaclSuperclasses G sub)

/-- 1.1 "The SHACL types of an RDF term in an RDF graph is the set of its values for rdf:type
    in the graph as well as the SHACL superclasses of these values in the graph." -/
def shaclTypes (G : Graph) (n : Term) : List Term :=
  let ts := values G n (rdf "type")
  dedup (ts ++ ts.flatMap (shaclSuperclasses G))

/-- 1.1 "Nodes in an RDF graph that are subclasses, superclasses, or types of nodes in the
    graph are referred to as SHACL class." -/
def isShaclClass (G : Graph) (c : Term) : Bool :=
  (nodes G).any (fun n => isShaclSubclass G c n || isShaclSubclass G n c || decide (c ∈ shaclTypes G n))

/-- 1.1 "A node n in an RDF graph G is a SHACL instance of a SHACL class C in G if one of the
    SHACL types of n in G is C." -/
def isShaclInstance (G : Graph) (n c : Term) : Bool := decide (c ∈ shaclTypes G n)

/-- The SHACL instances of `c` among the nodes of `G` (used by class-based targets).  Only
    subjects of rdf:type triples can have SHACL types, so this enumeration is complete. -/
def shaclInstances (G : Graph) (c : Term) : List Term :=
  (allSubjectsOf G (rdf "type")).filter (fun n => isShaclInstance G n c)

/-! ## 1.1 Binding, solution -/

/-- 1.1 "A binding is a pair (variable, RDF term) ... A solution is a set of bindings ...
    Variables are not required to be bound in a solution."  Variables are named by strings
    without the `?`/`$` marker. -/
abbrev Binding := String × Term
abbrev Solution := List Binding

/-- Value of a variable in a solution. -/
def Solution.get (μ : Solution) (v : String) : Option Term := (μ.find? (fun b => b.1 = v)).map (·.2)

/-! ## Character classes used by the document's syntax rules (taken from the grammars SHACL
    cites: SPARQL 1.1 VARNAME / PN_CHARS_BASE, Namespaces in XML NCName) -/

def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- SPARQL 1.1 grammar [164] PN_CHARS_BASE. -/
def pnCharsBase (c : Char) : Bool :=
  inRange c 0x41 0x5A || inRange c 0x61 0x7A || inRange c 0xC0 0xD6 || inRange c 0xD8 0xF6 ||
  inRange c 0xF8 0x2FF || inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF ||
  inRange c 0x200C 0x200D || inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF ||
  inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD ||
  inRange c 0x10000 0xEFFFF

/-- SPARQL 1.1 grammar [165] PN_CHARS_U ::= PN_CHARS_BASE | '_'. -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c = '_'

def isDigit (c : Char) : Bool := inRange c 0x30 0x39

/-- SPARQL 1.1 grammar [166] VARNAME ::= ( PN_CHARS_U | [0-9] ) ( PN_CHARS_U | [0-9] |
    #x00B7 | [#x0300-#x036F] | [#x203F-#x2040] )*. -/
def isVarname (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (pnCharsU c || isDigit c) &&
      cs.all (fun d => pnCharsU d || isDigit d || d.toNat = 0xB7 || inRange d 0x300 0x36F ||
                       inRange d 0x203F 0x2040)

/-- XML 1.0 (5th ed.) [4] NameStartChar, without ':' (Namespaces in XML, NCName). -/
def ncNameStartChar (c : Char) : Bool :=
  inRange c 0x41 0x5A || c = '_' || inRange c 0x61 0x7A || inRange c 0xC0 0xD6 ||
  inRange c 0xD8 0xF6 || inRange c 0xF8 0x2FF || inRange c 0x370 0x37D ||
  inRange c 0x37F 0x1FFF || inRange c 0x200C 0x200D || inRange c 0x2070 0x218F ||
  inRange c 0x2C00 0x2FEF || inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF ||
  inRange c 0xFDF0 0xFFFD || inRange c 0x10000 0xEFFFF

/-- XML 1.0 [4a] NameChar without ':'. -/
def ncNameChar (c : Char) : Bool :=
  ncNameStartChar c || c = '-' || c = '.' || isDigit c || c.toNat = 0xB7 ||
  inRange c 0x300 0x36F || inRange c 0x203F 0x2040

/-- Namespaces in XML 1.0 [4] NCName ::= Name - (Char* ':' Char*). -/
def isNCNameChars : List Char → Bool
  | [] => false
  | c :: cs => ncNameStartChar c && cs.all ncNameChar

/-- Index of the first colon in a character list. -/
def firstColon (cs : List Char) : Option Nat := cs.findIdx? (· = ':')

/-- 6.2.1 "The local name of an IRI is defined as the longest NCNAME at the end of the IRI,
    not immediately preceded by the first colon in the IRI."  Read literally: among the
    non-empty suffixes that are NCNames and whose preceding character is not the first colon
    of the IRI, the longest one. -/
def localName (iri : String) : Option String :=
  let cs := iri.toList
  let n := cs.length
  let fc := firstColon cs
  let cands := (List.range n).filterMap (fun i =>
    let suf := cs.drop i
    if isNCNameChars suf && !(i > 0 && fc = some (i - 1)) then some (String.ofList suf) else none)
  cands.head?

/-! ## Strings and language tags (SPARQL 1.1 functions used by Sec. 4) -/

/-- SPARQL 1.1 `str`: the lexical form of a literal, the codepoint representation of an IRI;
    undefined (none) for blank nodes. -/
def strOf : Term → Option String
  | .iri s => some s
  | .lit l => some l.lex
  | .bnode _ => none

/-- SPARQL 1.1 `STRLEN`: number of characters (code points). -/
def strlen (s : String) : Nat := s.length

/-- SPARQL 1.1 `lang`: the language tag, "" if none (blank nodes / IRIs have none). -/
def langOf : Term → Option String
  | .lit l => some l.lang
  | _ => none

/-- ASCII case folding used by RFC 4647 matching. -/
def lowerChars (s : String) : List Char := s.toList.map Char.toLower

/-- SPARQL 1.1 `langMatches` = RFC 4647 Sec. 3.3.1 basic filtering: "*" matches any
    non-empty tag; otherwise the tag equals the range or starts with the range followed by
    "-", compared case-insensitively. -/
def langMatches (tag range : String) : Bool :=
  if range = "*" then tag ≠ ""
  else
    let t := lowerChars tag
    let r := lowerChars range
    decide (t = r) || (r.isPrefixOf t && decide ((t.drop r.length).head? = some '-'))

/-! ## Integers (the only numeric type the translation evaluates itself) -/

/-- Parse `[+-]?[0-9]+` (the XSD integer lexical space). -/
def parseNatChars : List Char → Option Nat
  | [] => none
  | cs => if cs.all isDigit then some (cs.foldl (fun a c => 10 * a + (c.toNat - 48)) 0) else none

def parseIntLex (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => (parseNatChars cs).map (fun n => -(n : Int))
  | '+' :: cs => (parseNatChars cs).map (fun n => (n : Int))
  | cs => (parseNatChars cs).map (fun n => (n : Int))

/-- XSD integer datatype and its derived integer types, with value ranges (XSD 1.1 Part 2,
    3.4.13-3.4.25).  `none` bound = unbounded. -/
def integerTypes : List (String × Option Int × Option Int) :=
  [ (xsd "integer", none, none),
    (xsd "nonPositiveInteger", none, some 0), (xsd "negativeInteger", none, some (-1)),
    (xsd "long", some (-9223372036854775808), some 9223372036854775807),
    (xsd "int", some (-2147483648), some 2147483647),
    (xsd "short", some (-32768), some 32767), (xsd "byte", some (-128), some 127),
    (xsd "nonNegativeInteger", some 0, none), (xsd "unsignedLong", some 0, some 18446744073709551615),
    (xsd "unsignedInt", some 0, some 4294967295), (xsd "unsignedShort", some 0, some 65535),
    (xsd "unsignedByte", some 0, some 255), (xsd "positiveInteger", some 1, none) ]

def isIntegerType (dt : String) : Bool := integerTypes.any (fun e => e.1 = dt)

/-- Integer value of a well-typed integer-family literal. -/
def intValue (l : Literal) : Option Int :=
  match integerTypes.find? (fun e => e.1 = l.dt) with
  | none => none
  | some (_, lo, hi) =>
    match parseIntLex l.lex with
    | none => none
    | some i =>
      if (match lo with | some b => decide (b ≤ i) | none => true) &&
         (match hi with | some b => decide (i ≤ b) | none => true) then some i else none

/-- Integer value of a term that is an xsd:integer-family literal. -/
def termInt : Term → Option Int
  | .lit l => intValue l
  | _ => none

/-- A literal is a (simple or xsd:string) string in the sense of SPARQL 1.1 (RDF 1.1 simple
    literals have datatype xsd:string). -/
def isStringLit (l : Literal) : Bool := l.dt = xsd "string" && l.lang = ""


/-! ## SHACL 2.3.1 property paths (copied from ShaclFull.Paths) -/

/-- The subset of SPARQL 1.1 property paths that SHACL represents (2.3.1): "PredicatePath,
    InversePath, SequencePath, AlternativePath, ZeroOrMorePath, OneOrMorePath and
    ZeroOrOnePath". -/
inductive SPath where
  | pred (iri : Term)
  | inv (elt : SPath)
  | seq (elt1 elt2 : SPath)
  | alt (elt1 elt2 : SPath)
  | zeroOrMore (elt : SPath)
  | oneOrMore (elt : SPath)
  | zeroOrOne (elt : SPath)
deriving DecidableEq, Repr

/-- Triples of `G` with subject `p` (duplicate-free). -/
def triplesFrom (G : Graph) (p : Term) : List Triple := dedup (G.filter (fun t => t.s = p))

/-- The six single-triple path rules (2.3.1.3 - 2.3.1.7) by their predicate. -/
def pathPredicates : List String :=
  ["alternativePath", "inversePath", "zeroOrMorePath", "oneOrMorePath", "zeroOrOnePath"]

/-- Fuel for path syntax checks: the number of terms of the graph plus two (each nested
    check is on a blank node not yet on the current branch, or on an IRI, which stops). -/
def pathFuel (G : Graph) : Nat := (allTerms G).length + 2

/-- 2.3.1 "A node in an RDF graph is a well-formed SHACL property path p if it satisfies
    exactly one of the syntax rules in the following sub-sections.  A node p is not a
    well-formed SHACL property path if p is a blank node and any path mappings of p directly
    or transitively reference p."  `stk` holds the blank nodes on the current branch.
    The rules counted are:
    2.3.1.1 "A predicate path is an IRI."
    2.3.1.2 "A sequence path is a blank node that is a SHACL list with at least two members
            and each member is a well-formed SHACL property path."
    2.3.1.3 "An alternative path is a blank node that is the subject of exactly one triple in
            G. This triple has sh:alternativePath as predicate, L as object, and L is a SHACL
            list with at least two members and each member of L is a well-formed SHACL
            property path."
    2.3.1.4-7 "An inverse (zero-or-more, one-or-more, zero-or-one) path is a blank node that
            is the subject of exactly one triple in G. This triple has sh:inversePath
            (sh:zeroOrMorePath, sh:oneOrMorePath, sh:zeroOrOnePath) as predicate, and the
            object v is a well-formed SHACL property path." -/
def wfPathAux (G : Graph) : Nat → List Term → Term → Bool
  | 0, _, _ => false
  | f + 1, stk, p =>
    if p.isBlank && decide (p ∈ stk) then false else
    let sub := wfPathAux G f (p :: stk)
    let isPredicate := p.isIRI
    let isSequence := p.isBlank &&
      (match listMembers G p with
       | some ms => decide (ms.length ≥ 2) && ms.all sub
       | none => false)
    let single (q : String) (objOk : Term → Bool) : Bool := p.isBlank &&
      (match triplesFrom G p with
       | [t] => decide (t.p = sh q) && objOk t.o
       | _ => false)
    let isAlternative := single "alternativePath" (fun l =>
      match listMembers G l with
      | some ms => decide (ms.length ≥ 2) && ms.all sub
      | none => false)
    let rules := [isPredicate, isSequence, isAlternative, single "inversePath" sub,
                  single "zeroOrMorePath" sub, single "oneOrMorePath" sub, single "zeroOrOnePath" sub]
    (rules.filter id).length = 1

/-- 2.3.1 well-formed SHACL property path in `G`. -/
def wfPath (G : Graph) (p : Term) : Bool := wfPathAux G (pathFuel G) [] p

/-- Right-nested sequence of a non-empty list of mapped members: SequencePath with elt1 the
    first member and elt2 the mapping of the rest. -/
def seqOf : List SPath → Option SPath
  | [] => none
  | [x] => some x
  | x :: xs => (seqOf xs).map (SPath.seq x)

/-- Right-nested alternative: "AlternativePath with path(v1,G) as elt1 followed by an
    AlternativePath for v2 as elt2, ..., up to path(vn,G)". -/
def altOf : List SPath → Option SPath
  | [] => none
  | [x] => some x
  | x :: xs => (altOf xs).map (SPath.alt x)

/-- All-or-nothing map over a list. -/
def mapAll {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x, mapAll f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- 2.3.1.1-2.3.1.7 path mapping path(p,G), with the base case of sequences read as the
    evident intent: path(p,G) for a sequence with members v1..vn is the SequencePath of
    path(v1,G) and the mapping of the remaining members (for n = 2 just path(v2,G)).
    Defined only on well-formed paths (`pathOf`). -/
def pathMapAux (G : Graph) : Nat → Term → Option SPath
  | 0, _ => none
  | f + 1, p =>
    if p.isIRI then some (.pred p)
    else match listMembers G p with
      | some ms =>
        if ms.length ≥ 2 then (mapAll (pathMapAux G f) ms).bind seqOf else none
      | none =>
        match triplesFrom G p with
        | [t] =>
          if t.p = sh "alternativePath" then
            match listMembers G t.o with
            | some ms => (mapAll (pathMapAux G f) ms).bind altOf
            | none => none
          else if t.p = sh "inversePath" then (pathMapAux G f t.o).map .inv
          else if t.p = sh "zeroOrMorePath" then (pathMapAux G f t.o).map .zeroOrMore
          else if t.p = sh "oneOrMorePath" then (pathMapAux G f t.o).map .oneOrMore
          else if t.p = sh "zeroOrOnePath" then (pathMapAux G f t.o).map .zeroOrOne
          else none
        | _ => none

/-- path(p,G) for a well-formed SHACL property path, `none` otherwise. -/
def pathOf (G : Graph) (p : Term) : Option SPath :=
  if wfPath G p then pathMapAux G (pathFuel G) p else none

/-- 2.3.1 "Two SHACL property paths are considered equivalent paths when they map to the exact
    same SPARQL property paths." -/
def equivalentPaths (G₁ : Graph) (p₁ : Term) (G₂ : Graph) (p₂ : Term) : Bool :=
  match pathOf G₁ p₁, pathOf G₂ p₂ with
  | some a, some b => decide (a = b)
  | _, _ => false

/-- SPARQL 1.1 surface syntax of a property path (used for $PATH substitution, 5.3 / 6.3:
    "a valid SPARQL surface syntax string of the SHACL property path"). -/
def SPath.toSparql : SPath → String
  | .pred (.iri s) => "<" ++ s ++ ">"
  | .pred _ => "<>"
  | .inv e => "^(" ++ e.toSparql ++ ")"
  | .seq a b => "(" ++ a.toSparql ++ "/" ++ b.toSparql ++ ")"
  | .alt a b => "(" ++ a.toSparql ++ "|" ++ b.toSparql ++ ")"
  | .zeroOrMore e => "(" ++ e.toSparql ++ ")*"
  | .oneOrMore e => "(" ++ e.toSparql ++ ")+"
  | .zeroOrOne e => "(" ++ e.toSparql ++ ")?"

/-! ## Evaluation of SPARQL property paths (SPARQL 1.1 Query 18.4) -/

/-- Rounds for closure computations: number of graph nodes plus two. -/
def closureRounds (G : Graph) : Nat := (nodes G).length + 2

mutual
/-- SPARQL 1.1 18.4 eval(Path(x:term, P, ?y)): objects reachable from a constant start. -/
def evalFrom (G : Graph) : SPath → Term → List Term
  | .pred p, x => values G x p
  | .inv e, x => evalTo G e x
  | .seq a b, x => dedup ((evalFrom G a x).flatMap (evalFrom G b))
  | .alt a b, x => dedup (evalFrom G a x ++ evalFrom G b x)
  | .zeroOrMore e, x => reachRounds (evalFrom G e) (closureRounds G) [x]
  | .oneOrMore e, x => reachRounds (evalFrom G e) (closureRounds G) (evalFrom G e x)
  | .zeroOrOne e, x => dedup (x :: evalFrom G e x)
/-- SPARQL 1.1 18.4 eval(Path(?x, P, y:term)): subjects reaching a constant end. -/
def evalTo (G : Graph) : SPath → Term → List Term
  | .pred p, y => subjectsOf G p y
  | .inv e, y => evalFrom G e y
  | .seq a b, y => dedup ((evalTo G b y).flatMap (evalTo G a))
  | .alt a b, y => dedup (evalTo G a y ++ evalTo G b y)
  | .zeroOrMore e, y => reachRounds (evalTo G e) (closureRounds G) [y]
  | .oneOrMore e, y => reachRounds (evalTo G e) (closureRounds G) (evalTo G e y)
  | .zeroOrOne e, y => dedup (y :: evalTo G e y)
end

/-- SPARQL 1.1 18.4 with both ends variables, eval(Path(?x, P, ?y)): the solution pairs.
    Zero-length paths range over "xn in nodes(G)" (the subjects and objects of G):
    ZeroOrMorePath: { (xn, yn) | xn in nodes(G), yn in ALP(xn, P) };
    OneOrMorePath: one or more steps; ZeroOrOnePath: { (xn, xn) | xn in nodes(G) } ∪
    eval(?x, P, ?y). -/
def evalPairs (G : Graph) : SPath → List (Term × Term)
  | .pred p => dedup ((G.filter (fun t => t.p = p)).map (fun t => (t.s, t.o)))
  | .inv e => (evalPairs G e).map (fun q => (q.2, q.1))
  | .seq a b =>
    let A := evalPairs G a
    let B := evalPairs G b
    dedup (A.flatMap (fun q => (B.filter (fun r => r.1 = q.2)).map (fun r => (q.1, r.2))))
  | .alt a b => dedup (evalPairs G a ++ evalPairs G b)
  | .zeroOrMore e => (nodes G).flatMap (fun t => (evalFrom G (.zeroOrMore e) t).map (fun y => (t, y)))
  | .oneOrMore e => (nodes G).flatMap (fun t => (evalFrom G (.oneOrMore e) t).map (fun y => (t, y)))
  | .zeroOrOne e => dedup ((nodes G).map (fun t => (t, t)) ++ evalPairs G e)

/-- 1.1 "An RDF term n has value v for SPARQL property path expression p in an RDF graph G if
    there is a solution mapping in the result of the SPARQL query SELECT ?s ?o WHERE { ?s p'
    ?o } on G that binds ?s to n and ?o to v."  The values of `n` for path `P`. -/
def pathValues (G : Graph) (P : SPath) (n : Term) : List Term :=
  dedup (((evalPairs G P).filter (fun q => q.1 = n)).map (·.2))


end Owl2Verify.SemWeb.Full.ShaclAf
