/-
RDFa Core 1.1 / HTML+RDFa 1.1, validation support: a small HTML reader and a graph matcher.

The RDFa specifications do not define how a document becomes a tree: "Any mechanism that
generates a data structure equivalent to the HTML5 or XHTML5 DOM ... MAY be used" (HTML+RDFa
§3.2). The processor in `Sequence.lean` takes the tree. To state the official test-suite documents
in their original markup, this file gives a reader for the well-formed subset of HTML that the
test documents use: tags, attributes (quoted or not), void elements, comments, the doctype and the
character references `&amp; &lt; &gt; &quot; &apos; &nbsp; &#N; &#xH;`. It is NOT the HTML5 parsing
algorithm: it does not insert missing `html`/`head`/`body` elements or close elements implicitly
(except by a matching end tag), and only test documents whose markup it reads like an HTML5
parser would are used.

The matcher decides the `ASK` queries of the test suite: a conjunction of triple patterns with
variables for blank nodes, and negative patterns.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Html

namespace Owl2Verify.SemWeb.Full.Rdfa

inductive Tok where
  | open_ (name : Str) (attrs : Attrs) (selfClose : Bool)
  | close (name : Str)
  | text (s : Str)
  deriving Repr

def isNameStopC (c : Char) : Bool := isWS c || c == '/' || c == '>' || c == '='

/-- Decode the character references of a text or attribute value. -/
def decodeEntitiesAux : Nat → List Char → List Char
  | 0, l => l
  | n + 1, [] => []
  | n + 1, '&' :: rest =>
    let (name, after) := takeWhileNot (fun c => c == ';' || isWS c || c == '&' || c == '<') rest
    match after with
    | ';' :: tail =>
      let dec : Option Char :=
        if name == cs% "amp" then some '&' else if name == cs% "lt" then some '<'
        else if name == cs% "gt" then some '>' else if name == cs% "quot" then some '"'
        else if name == cs% "apos" then some '\'' else if name == cs% "nbsp" then some (Char.ofNat 0xA0)
        else match name with
          | '#' :: 'x' :: hs => if hs.isEmpty || !hs.all isHexDigit then none
              else some (Char.ofNat (hs.foldl (fun a c =>
                a * 16 + (if inRange c 0x30 0x39 then c.toNat - 0x30 else if inRange c 0x61 0x66 then c.toNat - 0x57 else c.toNat - 0x37)) 0))
          | '#' :: ds => if ds.isEmpty || !ds.all isDigitC then none else some (Char.ofNat (digitsVal ds))
          | _ => none
      match dec with
      | some c => c :: decodeEntitiesAux n tail
      | none => '&' :: decodeEntitiesAux n rest
    | _ => '&' :: decodeEntitiesAux n rest
  | n + 1, c :: rest => c :: decodeEntitiesAux n rest

def decodeEntities (l : List Char) : List Char := decodeEntitiesAux (l.length + 1) l

/-- Skip to just after the first occurrence of `-->`. -/
def skipComment : List Char → List Char
  | '-' :: '-' :: '>' :: r => r
  | _ :: r => skipComment r
  | [] => []

/-- Skip to just after the next `>` (doctype, processing instruction). -/
def skipToGt : List Char → List Char
  | '>' :: r => r
  | _ :: r => skipToGt r
  | [] => []

def skipWS : List Char → List Char
  | c :: r => if isWS c then skipWS r else c :: r
  | [] => []

/-- Read the attributes of a start tag up to `>`; returns the attributes, whether the tag was
self-closed with `/>`, and the rest. -/
def readAttrs : Nat → List Char → Attrs × Bool × List Char
  | 0, l => ([], false, l)
  | n + 1, l =>
    match skipWS l with
    | '>' :: r => ([], false, r)
    | '/' :: '>' :: r => ([], true, r)
    | '/' :: r => readAttrs n r
    | [] => ([], false, [])
    | l1 =>
      let (nm, r1) := takeWhileNot isNameStopC l1
      let nm := nm.map Char.toLower
      match skipWS r1 with
      | '=' :: r2 =>
        let (v, r3) :=
          match skipWS r2 with
          | '"' :: r => takeWhileNot (· == '"') r |> fun p => (p.1, p.2.drop 1)
          | '\'' :: r => takeWhileNot (· == '\'') r |> fun p => (p.1, p.2.drop 1)
          | r => takeWhileNot (fun c => isWS c || c == '>') r
        let rest := readAttrs n r3
        ((nm, decodeEntities v) :: rest.1, rest.2.1, rest.2.2)
      | r2 =>
        let rest := readAttrs n r2
        ((nm, []) :: rest.1, rest.2.1, rest.2.2)

/-- Tokenise (fuel: the input length). -/
def tokenizeAux : Nat → List Char → List Tok
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, '<' :: '!' :: '-' :: '-' :: r => tokenizeAux n (skipComment r)
  | n + 1, '<' :: '!' :: r => tokenizeAux n (skipToGt r)
  | n + 1, '<' :: '?' :: r => tokenizeAux n (skipToGt r)
  | n + 1, '<' :: '/' :: r =>
    let (nm, r1) := takeWhileNot (· == '>') r
    Tok.close (nm.map Char.toLower |> (fun x => (wsTokens x).headD [])) :: tokenizeAux n (r1.drop 1)
  | n + 1, '<' :: c :: r =>
    if isAlphaC c then
      let (nm, r1) := takeWhileNot isNameStopC (c :: r)
      let (as, sc, r2) := readAttrs (r1.length + 1) r1
      Tok.open_ (nm.map Char.toLower) as sc :: tokenizeAux n r2
    else Tok.text ['<'] :: tokenizeAux n (c :: r)
  | n + 1, l =>
    let (t, r) := takeWhileNot (· == '<') l
    if t.isEmpty then Tok.text ['<'] :: tokenizeAux n (l.drop 1)
    else Tok.text (decodeEntities t) :: tokenizeAux n r

/-- An open element under construction: name, attributes, children in reverse. -/
structure Frame where
  name : Str
  attrs : Attrs
  kids : List Node

def closeFrame (f : Frame) : Node := .element f.name f.attrs f.kids.reverse

/-- Add a finished node to the innermost open frame (or to the top-level list). -/
def addNode (stack : List Frame) (top : List Node) (n : Node) : List Frame × List Node :=
  match stack with
  | [] => ([], n :: top)
  | f :: fs => ({ f with kids := n :: f.kids } :: fs, top)

/-- Close frames up to and including the innermost one named `nm`; ignored if none is open.
(`fuel` is the number of open frames.) -/
def closeTo (nm : Str) : Nat → List Frame → List Node → List Frame × List Node
  | 0, st, top => (st, top)
  | n + 1, st, top =>
    match st with
    | [] => ([], top)
    | f :: fs =>
      if (f :: fs).any (·.name == nm) then
        let (stack', top') := addNode fs top (closeFrame f)
        if f.name == nm then (stack', top') else closeTo nm n stack' top'
      else (f :: fs, top)

/-- Close every open frame. -/
def flushFrames : Nat → List Frame → List Node → List Node
  | 0, _, top => top
  | n + 1, st, top =>
    match st with
    | [] => top
    | f :: fs => let (s, t) := addNode fs top (closeFrame f); flushFrames n s t

def buildTree : List Tok → List Frame → List Node → List Node
  | [], stack, top => (flushFrames (stack.length + 1) stack top).reverse
  | .text s :: ts, stack, top =>
    let (s', t') := addNode stack top (.text s)
    buildTree ts s' t'
  | .open_ nm as sc :: ts, stack, top =>
    if sc || voidElements.contains nm then
      let (s', t') := addNode stack top (.element nm as [])
      buildTree ts s' t'
    else buildTree ts ({ name := nm, attrs := as, kids := [] } :: stack) top
  | .close nm :: ts, stack, top =>
    let (s', t') := closeTo nm (stack.length + 1) stack top
    buildTree ts s' t'

/-- Read an HTML document (the subset described above): the first element (the `html` element)
of the tree, text outside it dropped. -/
def parseHtml (s : Str) : Option Node :=
  match (buildTree (tokenizeAux (s.length + 1) s) [] []).filter (fun n => match n with | .element .. => true | _ => false) with
  | n :: _ => some n
  | [] => none

/-! ## Matching of `ASK` queries -/

/-- A term pattern: a constant or a variable (a blank node of the output graph). -/
inductive PT where
  | c (t : Term)
  | v (x : Str)
  /-- a wildcard (a SPARQL variable that is used once and may bind to anything) -/
  | any

def pIri (s : Str) : PT := .c (.res (.iri s))
def pLit (s : Str) : PT := .c (.lit (.plain s none))
def pLitL (s l : Str) : PT := .c (.lit (.plain s (some l)))
def pTyped (s d : Str) : PT := .c (.lit (.typed s d))

abbrev Env := List (Str × Term)

def unifyPT (e : Env) (p : PT) (t : Term) : Option Env :=
  match p with
  | .any => some e
  | .c c => if c == t then some e else none
  | .v x => match e.lookup x with
    | some t' => if t' == t then some e else none
    | none => match t with
      | .res (.bnode _) => some ((x, t) :: e)
      | _ => none

/-- Variables range over blank nodes only (the test suite's `FILTER (isBlank(?x))`); a variable
used in predicate position is not needed. -/
def unifyTriple (e : Env) (p : PT × PT × PT) (t : Triple) : Option Env :=
  match unifyPT e p.1 (.res t.s) with
  | none => none
  | some e1 => match unifyPT e1 p.2.1 (.res t.p) with
    | none => none
    | some e2 => unifyPT e2 p.2.2 t.o

/-- Does the graph contain a match of all patterns (a basic graph pattern)? -/
def askAux (g : Graph) : Env → List (PT × PT × PT) → Bool
  | _, [] => true
  | e, p :: ps => g.any (fun t => match unifyTriple e p t with | some e' => askAux g e' ps | none => false)

/-- `ASK { pos }` together with `FILTER NOT EXISTS { neg }`-style absence conditions. -/
def ask (g : Graph) (pos : List (PT × PT × PT)) (neg : List (PT × PT × PT) := []) : Bool :=
  askAux g [] pos && neg.all (fun n => !askAux g [] [n])

end Owl2Verify.SemWeb.Full.Rdfa
