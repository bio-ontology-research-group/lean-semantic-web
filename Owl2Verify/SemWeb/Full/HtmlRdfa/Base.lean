/-
HTML+RDFa 1.1 - Second Edition (W3C Recommendation 17 March 2015), with RDFa Lite 1.1,
XHTML+RDFa 1.1 and Microdata to RDF (W3C Interest Group Note 16 December 2014):
Lean translation, part 1 (shared notions).

This part holds what all four documents take from elsewhere: the RDF data model (RDF 1.1
Concepts), the HTML DOM as a tree datatype, white-space tokenisation, absolute-IRI recognition
and a stand-in for IRI resolution (RFC 3986 is a parameter), the language of a node (HTML5),
and the lexical forms of the XML Schema datatypes that HTML+RDFa §3.1 (`@datetime`) and
Microdata to RDF §6.1 (`time`, `data`, `meter`) name.

Character strings are `List Char` (`Str`), written `hs% "..."`, because the kernel evaluates
character lists cheaply (the same choice as the RDFa Core translation, from which the XSD
recognisers below are copied).
-/

namespace Owl2Verify.SemWeb.Full.HtmlRdfa

/-- Character strings of the model. -/
abbrev Str := List Char

/-- `hs% "abc"` is the character list `['a', 'b', 'c']` (expanded at elaboration time). -/
syntax "hs%" str : term

open Lean in
macro_rules
  | `(hs% $s:str) => do
    let elems : Array (TSyntax `term) := s.getString.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
    `(([$elems,*] : List Char))

/-! ## Characters and white space -/

def inRange (c : Char) (lo hi : Nat) : Bool := decide (lo ≤ c.toNat) && decide (c.toNat ≤ hi)

/-- RDFa Core §5.2 / HTML "space characters": SPACE, TAB, CR, LF (and FF for HTML). -/
def isWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\x0c'

/-- ASCII lower-casing ("converted to lower case"; full Unicode case mapping is delegated to
Unicode and is not modelled: only ASCII letters change). -/
def lowerC (c : Char) : Char := if inRange c 0x41 0x5A then Char.ofNat (c.toNat + 32) else c
def lower (s : Str) : Str := s.map lowerC

/-- Split on white space, dropping empty tokens ("space separated list", HTML5 "split a string
on spaces"). -/
def tokensAux : Str → Str → List Str
  | [], acc => if acc.isEmpty then [] else [acc.reverse]
  | c :: cs, acc =>
    if isWS c then (if acc.isEmpty then tokensAux cs [] else acc.reverse :: tokensAux cs [])
    else tokensAux cs (c :: acc)

def tokens (s : Str) : List Str := tokensAux s []

/-- Strip leading and trailing white space. -/
def trim (s : Str) : Str := ((s.dropWhile isWS).reverse.dropWhile isWS).reverse

/-- Split at the first colon. -/
def splitColon : Str → Option (Str × Str)
  | [] => none
  | ':' :: r => some ([], r)
  | c :: r => match splitColon r with | some (a, b) => some (c :: a, b) | none => none

def isAlpha (c : Char) : Bool := inRange c 0x41 0x5A || inRange c 0x61 0x7A
def isDigitC (c : Char) : Bool := inRange c 0x30 0x39

/-- RFC 3986 `scheme ":"` prefix: `ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"`. A string
with such a prefix is taken to be an absolute IRI (the full RFC 3987 grammar is a parameter of
the specifications; the RDFa Core translation transcribes it). -/
def hasScheme (s : Str) : Bool :=
  match s with
  | c :: r =>
    isAlpha c &&
      (match r.dropWhile (fun d => isAlpha d || isDigitC d || d == '+' || d == '-' || d == '.') with
       | ':' :: _ => true
       | _ => false)
  | [] => false

/-- "absolute URL" (HTML5) / "absolute IRI" (RDFa Core): modelled as "has a scheme". -/
def isAbsIRI (s : Str) : Bool := hasScheme s

/-! ## RDF 1.1 data model -/

abbrev IRI := Str

/-- Blank nodes: generated ones (`gen n`) and, for RDFa, ones named in a CURIE (`_:x`). -/
inductive BNode where
  | gen (n : Nat)
  | named (label : Str)
  deriving DecidableEq, Repr

inductive Resource where
  | iri (i : IRI)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

/-- RDF 1.1 literals: simple / language-tagged strings (`plain`) and typed literals. -/
inductive Literal where
  | plain (lex : Str) (lang : Option Str)
  | typed (lex : Str) (datatype : IRI)
  deriving DecidableEq, Repr

inductive Term where
  | res (r : Resource)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- A triple. Predicates are IRIs (a blank-node predicate written `_:p` in RDFa is dropped by
the stand-in core processor, see the coverage file). -/
structure Triple where
  s : Resource
  p : IRI
  o : Term
  deriving DecidableEq, Repr

/-- A graph, read as a set. -/
abbrev Graph := List Triple

def Graph.subset (g h : Graph) : Bool := g.all (fun t => h.contains t)
def Graph.sameSet (g h : Graph) : Bool := g.subset h && h.subset g

def dedupT (g : Graph) : Graph := g.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) []

/-! ### Graph isomorphism for small graphs (used by the checks only)

Expected outputs are written with the blank-node labels of the specification's Turtle; the
processor numbers its blank nodes. Two graphs are compared up to a bijective renaming of
blank nodes, found by trying every bijection (the example graphs have at most five). -/

def bnodesR : Resource → List BNode
  | .bnode b => [b]
  | .iri _ => []

def bnodesT (t : Triple) : List BNode :=
  bnodesR t.s ++ (match t.o with | .res r => bnodesR r | .lit _ => [])

def nub {α : Type} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

def Graph.bnodes (g : Graph) : List BNode := nub (g.flatMap bnodesT)

/-- All permutations (a list of lists). -/
def perms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (fun p => (List.range (p.length + 1)).map (fun i => p.take i ++ x :: p.drop i))

def renR (m : List (BNode × BNode)) : Resource → Resource
  | .bnode b => match m.find? (fun p => p.1 == b) with | some p => .bnode p.2 | none => .bnode b
  | r => r

def renT (m : List (BNode × BNode)) (t : Triple) : Triple :=
  { s := renR m t.s, p := t.p, o := match t.o with | .res r => .res (renR m r) | l => l }

/-- `g` and `h` are equal as sets up to a bijective renaming of blank nodes. -/
def Graph.iso (g h : Graph) : Bool :=
  let bg := g.bnodes
  let bh := h.bnodes
  bg.length == bh.length &&
    (perms bh).any (fun p => Graph.sameSet ((dedupT g).map (renT (bg.zip p))) (dedupT h))

/-! ### Vocabulary IRIs -/

def rdfNS : IRI := hs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfaNS : IRI := hs% "http://www.w3.org/ns/rdfa#"
def xsdNS : IRI := hs% "http://www.w3.org/2001/XMLSchema#"
def xhvNS : IRI := hs% "http://www.w3.org/1999/xhtml/vocab#"
def rdfType : IRI := rdfNS ++ hs% "type"
def rdfXMLLiteral : IRI := rdfNS ++ hs% "XMLLiteral"
/-- HTML+RDFa §3.1 item 11: "http://www.w3.org/1999/02/22-rdf-syntax-ns#HTML". -/
def rdfHTML : IRI := rdfNS ++ hs% "HTML"
def rdfaUsesVocabulary : IRI := rdfaNS ++ hs% "usesVocabulary"
/-- HTML+RDFa §3.5: `rdfa:copy` and `rdfa:Pattern`. -/
def rdfaCopy : IRI := rdfaNS ++ hs% "copy"
def rdfaPattern : IRI := rdfaNS ++ hs% "Pattern"
def xsdName (n : Str) : IRI := xsdNS ++ n

/-! ## The HTML DOM as a tree datatype

HTML+RDFa §3.2: "Any mechanism that generates a data structure equivalent to the HTML5 or XHTML5
DOM ... MAY be used as the mechanism to construct the tree-based model". Parsing is therefore a
parameter (`HtmlParser`); the processors work on the tree. Attribute names are as the parser
delivers them (the HTML parser lower-cases them in non-XML mode); `xmlns:p` and `xml:lang`
are kept as qualified names. -/

abbrev Attrs := List (Str × Str)

def Attrs.get? (as : Attrs) (n : Str) : Option Str :=
  match as.find? (fun p => p.1 == n) with
  | some p => some p.2
  | none => none

def Attrs.has (as : Attrs) (n : Str) : Bool := (as.get? n).isSome

/-- A DOM node: an element (local or qualified name, attributes, children) or a text node.
Comments and processing instructions carry no data for these specifications. -/
inductive Node where
  | element (name : Str) (attrs : Attrs) (children : List Node)
  | text (s : Str)
  deriving Repr

mutual
/-- DOM `textContent`: "concatenating the value of all descendant text nodes ... in turn". -/
def Node.textContent : Node → Str
  | .text s => s
  | .element _ _ cs => Node.textContentList cs

def Node.textContentList : List Node → Str
  | [] => []
  | n :: ns => Node.textContent n ++ Node.textContentList ns
end

/-- An HTML document as handed to a processor: the tree, the media type it was served with,
the public identifier of its DOCTYPE (if any), its address, and the language given by the
transport (the `Content-Language` header or pragma; HTML5 language determination). -/
structure Document where
  root : Node
  mediaType : Str := hs% "text/html"
  doctype : Option Str := none
  address : IRI
  transportLanguage : Option Str := none

/-- HTML+RDFa §3.2 / Microdata to RDF §6: "the HTML DOM is a tree datatype, HTML parsing is a
parameter". A parser maps source text to a tree, or fails. The specifications assume it yields
"a data structure equivalent to the HTML5 or XHTML5 DOM" and that it preserves attributes whose
names start with `xmlns:` (HTML+RDFa §5.2: "MUST be preserved in the DOM"). -/
structure HtmlParser where
  parse : Str → Option Node

/-- HTML+RDFa §5.2: "any attribute starting with a case-insensitive match on the text string
'@xmlns:' MUST be preserved in the DOM or other tree-like model that is passed to the RDFa
Processor": the source attribute list and the DOM attribute list agree on these attributes. -/
def preservesXmlns (src dom : Attrs) : Prop :=
  ∀ kv, kv ∈ src → (lower kv.1).take 6 = hs% "xmlns:" → (lower kv.1, kv.2) ∈ dom ∨ kv ∈ dom

/-! ## IRI resolution (RFC 3986 §5.2, a parameter)

All four documents resolve relative references "according to RFC 3986" / the HTML5 URL
rules. The processors take a resolver `IRI → Str → IRI` as a parameter. `simpleResolve` is the
stand-in used by the checks: it handles absolute references, empty references, fragments,
queries, network-path, absolute-path and relative-path references, without removing dot
segments. -/

def stripFragment (s : Str) : Str := s.takeWhile (· != '#')
def stripQuery (s : Str) : Str := (stripFragment s).takeWhile (· != '?')

/-- Scheme and authority of an absolute IRI (`http://example.org`). -/
def schemeAuthority (s : Str) : Str :=
  match splitColon s with
  | some (sch, '/' :: '/' :: rest) => sch ++ hs% "://" ++ rest.takeWhile (fun c => c != '/' && c != '?' && c != '#')
  | some (sch, _) => sch ++ [':']
  | none => []

/-- The base up to and including its last `/` (the directory of the path). -/
def baseDir (s : Str) : Str :=
  let p := stripQuery s
  let r := (p.reverse.dropWhile (· != '/')).reverse
  if r.length ≤ (schemeAuthority s).length then schemeAuthority s ++ ['/'] else r

def simpleResolve (base : IRI) (ref : Str) : IRI :=
  if isAbsIRI ref then ref
  else match ref with
    | [] => stripFragment base
    | '#' :: _ => stripFragment base ++ ref
    | '?' :: _ => stripQuery base ++ ref
    | '/' :: '/' :: _ =>
      (match splitColon base with | some (sch, _) => sch ++ [':'] ++ ref | none => ref)
    | '/' :: _ => schemeAuthority base ++ ref
    | _ => baseDir base ++ ref

/-! ## Language of a node (HTML5 "The lang and xml:lang attributes")

HTML+RDFa §3.3: "RDFa processors MUST use the mechanism described in The lang and xml:lang
attributes section of the [html5] specification to determine the language of a node." HTML5:
the nearest ancestor-or-self with `xml:lang` (in the XML namespace) or `lang` (no namespace)
gives the language, `xml:lang` taking precedence on the same element; if none has one, the
pragma-set default language / transport-level language applies; the empty string means
"unknown". Language tags are not validated (BCP 47 is delegated). -/

/-- The language set by an element's own attributes: `some v` when `xml:lang` or `lang` is
present (`xml:lang` first). -/
def ownLanguage (as : Attrs) : Option Str :=
  match as.get? (hs% "xml:lang") with
  | some v => some v
  | none => as.get? (hs% "lang")

/-- Language after entering an element, given the inherited one; the empty value means "no
language" (`none`). -/
def enterLanguage (inherited : Option Str) (as : Attrs) : Option Str :=
  match ownLanguage as with
  | some v => if v.isEmpty then none else some v
  | none => inherited

/-! ## XML Schema 1.1 lexical forms (copied from the RDFa Core translation, `Rdfa/Xsd.lean`)

The lexical mappings of XSD 1.1 Part 2 for the date and time datatypes, `xsd:duration`, and
(added here, for Microdata to RDF) `xsd:integer` and `xsd:double`. -/

def takeDigitsN : Nat → List Char → Option (Nat × List Char)
  | 0, l => some (0, l)
  | n + 1, c :: cs =>
    if isDigitC c then
      match takeDigitsN n cs with
      | some (v, rest) => some ((c.toNat - 0x30) * 10 ^ n + v, rest)
      | none => none
    else none
  | _ + 1, [] => none

def spanDigits : List Char → List Char × List Char
  | c :: cs => if isDigitC c then (let r := spanDigits cs; (c :: r.1, r.2)) else ([], c :: cs)
  | [] => ([], [])

def digitsVal (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0

/-- `yearFrag ::= '-'? (([1-9] digit digit digit+) | ('0' digit digit digit))`. -/
def yearFrag (l : List Char) : Option (Nat × List Char) :=
  let l := match l with | '-' :: r => r | r => r
  let (ds, rest) := spanDigits l
  if ds.length ≥ 4 && (ds.head? != some '0' || ds.length == 4) then some (digitsVal ds, rest) else none

def monthFrag (l : List Char) : Option (Nat × List Char) :=
  match takeDigitsN 2 l with
  | some (v, rest) => if 1 ≤ v && v ≤ 12 then some (v, rest) else none
  | none => none

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def dayFrag (y m : Nat) (l : List Char) : Option (Nat × List Char) :=
  match takeDigitsN 2 l with
  | some (v, rest) => if 1 ≤ v && v ≤ daysInMonth y m then some (v, rest) else none
  | none => none

/-- `timezoneFrag?` consuming the rest of the input. -/
def tzOk : List Char → Bool
  | [] => true
  | ['Z'] => true
  | s :: rest =>
    if s == '+' || s == '-' then
      match takeDigitsN 2 rest with
      | some (h, ':' :: m) =>
        match takeDigitsN 2 m with
        | some (mi, []) => (h ≤ 13 && mi ≤ 59) || (h == 14 && mi == 0)
        | _ => false
      | _ => false
    else false

def timeOfDayOk (l : List Char) : Bool :=
  match takeDigitsN 2 l with
  | some (h, ':' :: l1) =>
    match takeDigitsN 2 l1 with
    | some (mi, ':' :: l2) =>
      match takeDigitsN 2 l2 with
      | some (sec, l3) =>
        let (frac, tz) :=
          match l3 with
          | '.' :: r => let p := spanDigits r; (some p.1, p.2)
          | r => (none, r)
        let fracOk := match frac with | some d => !d.isEmpty | none => true
        let fracZero := match frac with | some d => d.all (· == '0') | none => true
        fracOk && tzOk tz &&
          ((h ≤ 23 && mi ≤ 59 && sec ≤ 59) || (h == 24 && mi == 0 && sec == 0 && fracZero))
      | none => false
    | _ => false
  | _ => false

def isGYear (l : List Char) : Bool :=
  match yearFrag l with | some (_, rest) => tzOk rest | none => false

def isGYearMonth (l : List Char) : Bool :=
  match yearFrag l with
  | some (_, '-' :: r) => match monthFrag r with | some (_, rest) => tzOk rest | none => false
  | _ => false

def dateFrag (l : List Char) : Option (List Char) :=
  match yearFrag l with
  | some (y, '-' :: r1) =>
    match monthFrag r1 with
    | some (m, '-' :: r2) =>
      match dayFrag y m r2 with | some (_, rest) => some rest | none => none
    | _ => none
  | _ => none

def isDate (l : List Char) : Bool := match dateFrag l with | some rest => tzOk rest | none => false
def isTime (l : List Char) : Bool := timeOfDayOk l
def isDateTime (l : List Char) : Bool :=
  match dateFrag l with | some ('T' :: rest) => timeOfDayOk rest | _ => false

def durComp (frac : Bool) (d : Char) (l : List Char) : Option (List Char) :=
  let (ds, r) := spanDigits l
  if ds.isEmpty then none
  else match r with
    | '.' :: r2 =>
      if frac then
        let (fs, r3) := spanDigits r2
        match r3 with | c :: r4 => if !fs.isEmpty && c == d then some r4 else none | [] => none
      else none
    | c :: r2 => if c == d then some r2 else none
    | [] => none

def durTimePart (l : List Char) : Option (List Char × Bool) :=
  let (l1, h) := match durComp false 'H' l with | some r => (r, true) | none => (l, false)
  let (l2, m) := match durComp false 'M' l1 with | some r => (r, true) | none => (l1, false)
  let (l3, s) := match durComp true 'S' l2 with | some r => (r, true) | none => (l2, false)
  if h || m || s then some (l3, true) else none

def isDuration (l : List Char) : Bool :=
  let l := match l with | '-' :: r => r | r => r
  match l with
  | 'P' :: r0 =>
    let (r1, y) := match durComp false 'Y' r0 with | some r => (r, true) | none => (r0, false)
    let (r2, mo) := match durComp false 'M' r1 with | some r => (r, true) | none => (r1, false)
    let (r3, d) := match durComp false 'D' r2 with | some r => (r, true) | none => (r2, false)
    match r3 with
    | [] => y || mo || d
    | 'T' :: r4 => match durTimePart r4 with | some ([], _) => true | _ => false
    | _ => false
  | _ => false

/-- `xsd:integer`: `[\-+]?[0-9]+`. -/
def isInteger (l : List Char) : Bool :=
  let l := match l with | '-' :: r => r | '+' :: r => r | r => r
  !l.isEmpty && l.all isDigitC

/-- `xsd:double`: `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)([Ee](\+|-)?[0-9]+)?|(\+|-)?INF|NaN`. -/
def isDouble (l : List Char) : Bool :=
  if l == hs% "NaN" then true
  else
    let l := match l with | '-' :: r => r | '+' :: r => r | r => r
    if l == hs% "INF" then true
    else
      let (ip, r1) := spanDigits l
      let (fp, hadDot, r2) := match r1 with
        | '.' :: r => let p := spanDigits r; (p.1, true, p.2)
        | r => ([], false, r)
      let mantOk := !ip.isEmpty || (hadDot && !fp.isEmpty)
      let expOk := match r2 with
        | [] => true
        | e :: r => (e == 'e' || e == 'E') &&
            (let r := match r with | '-' :: x => x | '+' :: x => x | x => x
             !r.isEmpty && r.all isDigitC)
      mantOk && expOk

end Owl2Verify.SemWeb.Full.HtmlRdfa
