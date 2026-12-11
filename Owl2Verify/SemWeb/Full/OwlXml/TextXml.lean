import Owl2Verify.SemWeb.Full.OwlXml.Unparse

/-!
# XML text: the parser parameter, with a small sample instance (Section 4)

Part 6 of `Owl2Verify.SemWeb.Full.OwlXml`.  Section 4: "An OWL 2 XML serialization ontology
document is a sequence of Unicode characters ... that can be parsed into an XML document that
conforms to the XML schema".  XML parsing is a PARAMETER (`XmlParser`).  So that the examples of
the document can be checked from their text, this file also gives a small sample instance
`miniXml`: namespaces (`xmlns`, `xmlns:p`, the predefined `xml` prefix), attributes, character
data with the five predefined entities and numeric character references, comments, processing
instructions (skipped), self-closing tags.  It is NOT a conforming XML parser (no DTD, no CDATA
sections, no well-formedness checks beyond matching tags and the shape accepted below); the
properties of a parser that the mapping relies on are hypotheses of the theorems that mention
it.  The attribute loop takes the tag text as fuel; the rest is structural.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-- XML parsing as a parameter: text to element tree (`none` if not well formed). -/
structure XmlParser where
  parse : String → Option XNode

/-! ## Serialization (tree to text) -/

/-- Escape character data. -/
def escText : List Char → List Char
  | [] => []
  | c :: cs =>
      (if c == '&' then "&amp;".toList else if c == '<' then "&lt;".toList
       else if c == '>' then "&gt;".toList else [c]) ++ escText cs

/-- Escape an attribute value (delimited by `"`). -/
def escAttr : List Char → List Char
  | [] => []
  | c :: cs =>
      (if c == '&' then "&amp;".toList else if c == '<' then "&lt;".toList
       else if c == '"' then "&quot;".toList else if c == '\n' then "&#10;".toList
       else if c == '\t' then "&#9;".toList else if c == '\r' then "&#13;".toList else [c]) ++
      escAttr cs

/-- Attribute name as written: unqualified, or `xml:`-prefixed (`xsi:` is written with the
prefix `xsi`, declared at the root). -/
def attrText (q : QName) : String :=
  if q.ns == "" then q.loc else if q.ns == xmlNs then "xml:" ++ q.loc else "xsi:" ++ q.loc

mutual
/-- Serialize an element of the OWL namespace (default namespace declared at the root; the
`xsi` prefix is declared there too). -/
def serializeNode (root : Bool) : XNode → List Char
  | .text s => escText s.toList
  | .elem q attrs ks =>
      let nsDecl : List Char :=
        if root then (" xmlns=\"" ++ owlNs ++ "\" xmlns:xsi=\"" ++ xsiNs ++ "\"").toList else []
      let as := attrs.flatMap fun (a, v) =>
        (" " ++ attrText a ++ "=\"").toList ++ escAttr v.toList ++ ['"']
      ("<" ++ q.loc).toList ++ nsDecl ++ as ++ ['>'] ++ serializeKids ks ++ ("</" ++ q.loc ++ ">").toList

/-- Serialize a list of nodes. -/
def serializeKids : XNodes → List Char
  | .nil => []
  | .cons h t => serializeNode false h ++ serializeKids t
end

/-- Serialize a tree as an XML document (no XML declaration). -/
def serialize (n : XNode) : String := String.ofList (serializeNode true n)

/-! ## The sample parser -/

/-- Characters allowed in a name (permissive: everything except delimiters). -/
def isNameChar (c : Char) : Bool :=
  !(isXmlSpace c || c == '<' || c == '>' || c == '/' || c == '=' || c == '"' || c == '\'')

/-- Is `pre` a prefix of `cs`? -/
def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

/-- Drop up to and including the first occurrence of `pat`. -/
def skipPast (pat : List Char) : List Char → Option (List Char)
  | [] => none
  | c :: cs => if isPrefixL pat (c :: cs) then some ((c :: cs).drop pat.length) else skipPast pat cs

/-- Decode an entity reference after `&` (up to `;`). -/
def decodeEntity (name : List Char) : Option (List Char) :=
  if name == "lt".toList then some ['<']
  else if name == "gt".toList then some ['>']
  else if name == "amp".toList then some ['&']
  else if name == "quot".toList then some ['"']
  else if name == "apos".toList then some ['\'']
  else match name with
    | '#' :: 'x' :: hex =>
        if hex.isEmpty || !hex.all Char.isAlphanum then none
        else some [Char.ofNat (hex.foldl (fun a d =>
          16 * a + (if d.isDigit then d.toNat - 48 else (d.toLower.toNat - 97 + 10))) 0)]
    | '#' :: dec =>
        if dec.isEmpty || !dec.all Char.isDigit then none
        else some [Char.ofNat (dec.foldl (fun a d => 10 * a + (d.toNat - 48)) 0)]
    | _ => none

/-- Decode character data / attribute values: entity references replaced.  `buf` is the
reversed text of the entity reference being read (after `&`), if any. -/
def decodeGo (buf : Option (List Char)) : List Char → Option (List Char)
  | [] => match buf with | none => some [] | some _ => none
  | c :: cs =>
      match buf with
      | none => if c == '&' then decodeGo (some []) cs else (decodeGo none cs).map (c :: ·)
      | some b =>
          if c == ';' then
            match decodeEntity b.reverse with
            | some r => (decodeGo none cs).map (r ++ ·)
            | none => none
          else decodeGo (some (c :: b)) cs

/-- Decode character data / attribute values. -/
def decodeText (cs : List Char) : Option (List Char) := decodeGo none cs

/-- A single attribute: `name = "value"` or `'value'`. -/
def pAttr (cs : List Char) : Option ((String × String) × List Char) :=
  let nm := cs.takeWhile isNameChar
  match cs.drop nm.length |>.dropWhile isXmlSpace with
  | '=' :: r =>
      match r.dropWhile isXmlSpace with
      | q :: v =>
          if q == '"' || q == '\'' then
            let val := (v.takeWhile (· != q)).map (fun c => if isXmlSpace c then ' ' else c)
            match decodeText val with
            | some d => some ((String.ofList nm, String.ofList d), v.drop (val.length + 1))
            | none => none
          else none
      | [] => none
  | _ => none

/-- Attributes up to `>` or `/>`: returns the attributes and the rest starting at `>` or `/>`. -/
def pAttrs : List Char → List Char → List (String × String) → Option (List (String × String) × List Char)
  | [], _, _ => none
  | _ :: f, cs, acc =>
      match cs.dropWhile isXmlSpace with
      | [] => some (acc.reverse, [])
      | '>' :: r => some (acc.reverse, '>' :: r)
      | '/' :: '>' :: r => some (acc.reverse, '/' :: '>' :: r)
      | rest =>
          match pAttr rest with
          | some (a, r) => pAttrs f r (a :: acc)
          | none => none

/-- Split `p:l`. -/
def splitQ (s : String) : String × String :=
  let l := s.toList
  let p := l.takeWhile (· != ':')
  if p.length == l.length then ("", s) else (String.ofList p, String.ofList (l.drop (p.length + 1)))

/-- Namespace scope: prefix to namespace IRI; `""` is the default namespace. -/
abbrev Scope := List (String × String)

def lookupNs (sc : Scope) (p : String) : Option String := (sc.find? (fun e => e.1 == p)).map (·.2)

/-- Extend the scope by the `xmlns` / `xmlns:p` attributes. -/
def extendScope (sc : Scope) (raw : List (String × String)) : Scope :=
  raw.foldl (fun sc a =>
    if a.1 == "xmlns" then ("", a.2) :: sc
    else if isPrefixL "xmlns:".toList a.1.toList then (String.ofList (a.1.toList.drop 6), a.2) :: sc
    else sc) sc

/-- Resolve the attributes: `xmlns*` dropped, unprefixed attributes have no namespace. -/
def resolveAttrs (sc : Scope) (raw : List (String × String)) : Option (List (QName × String)) :=
  (raw.filter (fun a => !(a.1 == "xmlns" || isPrefixL "xmlns:".toList a.1.toList))).mapM fun a =>
    let (p, l) := splitQ a.1
    if p == "" then some (attrName l, a.2)
    else (lookupNs sc p).map fun ns => (⟨ns, l⟩, a.2)

/-! The parser proper is a two-stage linear machine: a tokenizer (one pass over the characters)
and a tree builder with an explicit stack (one pass over the tokens).  Both are structural
recursions, with no fuel and no nested recursion on results. -/

/-- Tokens: character data, the body of a start tag (between `<` and `>`, with a trailing `/`
removed and flagged), the name of an end tag. -/
inductive Tok where
  | text (s : List Char)
  | start (body : List Char) (selfClose : Bool)
  | stop (name : List Char)
  deriving DecidableEq, Repr

/-- Interpret the body of a tag. -/
def tagTok (b : List Char) : Tok :=
  match b with
  | '/' :: r => .stop (r.takeWhile isNameChar)
  | _ =>
      match b.reverse with
      | '/' :: r => .start r.reverse true
      | _ => .start b false

/-- End-of-construct test for comments and processing instructions: `buf` is the reversed text
after `<`; `c` is a `>`. `!--...--` ends a comment, `?...?` a processing instruction; other
`<!...>` (DOCTYPE without internal subset) ends at the first `>`. -/
def specialEnds (buf : List Char) : Bool :=
  match buf.reverse with
  | '!' :: '-' :: '-' :: _ => isPrefixL "--".toList buf
  | '?' :: _ => isPrefixL "?".toList buf
  | _ => true

/-- Tokenizer.  `mode`: 0 text, 1 just after `<`, 2 inside an element tag, 3 inside a comment /
processing instruction / declaration; `q` the open quote in a tag; `buf` the reversed current
buffer. -/
def tokGo (mode : Nat) (q : Option Char) (buf : List Char) (acc : List Tok) :
    List Char → Option (List Tok)
  | [] => if mode == 0 then some ((if buf.isEmpty then acc else .text buf.reverse :: acc).reverse) else none
  | c :: cs =>
      if mode == 0 then
        if c == '<' then tokGo 1 none [] (if buf.isEmpty then acc else .text buf.reverse :: acc) cs
        else tokGo 0 none (c :: buf) acc cs
      else if mode == 1 then
        if c == '!' || c == '?' then tokGo 3 none [c] acc cs else tokGo 2 none [c] acc cs
      else if mode == 2 then
        match q with
        | some qc => tokGo 2 (if c == qc then none else some qc) (c :: buf) acc cs
        | none =>
            if c == '>' then tokGo 0 none [] (tagTok buf.reverse :: acc) cs
            else if c == '"' || c == '\'' then tokGo 2 (some c) (c :: buf) acc cs
            else tokGo 2 none (c :: buf) acc cs
      else
        if c == '>' && specialEnds buf then tokGo 0 none [] acc cs
        else tokGo 3 none (c :: buf) acc cs

/-- An open element during tree building. -/
structure Frame where
  rawName : List Char
  name : QName
  attrs : List (QName × String)
  scope : Scope
  kids : List XNode

/-- Parse the body of a start tag: raw name, raw attributes. -/
def pStart (body : List Char) : Option (List Char × List (String × String)) :=
  let nm := body.takeWhile isNameChar
  if nm.isEmpty then none
  else (pAttrs body (body.drop nm.length) []).map fun (as, _) => (nm, as)

/-- Attach a finished node to the top frame, or make it the root. -/
def attach (n : XNode) : List Frame → Option XNode → Option (List Frame × Option XNode)
  | [], none => some ([], some n)
  | [], some _ => none
  | f :: fs, r => some ({ f with kids := n :: f.kids } :: fs, r)

/-- Tree builder over the token list. -/
def buildGo : List Tok → List Frame → Option XNode → Option XNode
  | [], [], r => r
  | [], _ :: _, _ => none
  | .text s :: ts, st, r =>
      match decodeText s with
      | none => none
      | some d =>
          match st with
          | [] => if s.all isXmlSpace then buildGo ts st r else none
          | _ =>
              match attach (XNode.text (String.ofList d)) st r with
              | some (st', r') => buildGo ts st' r'
              | none => none
  | .start body sc :: ts, st, r =>
      match pStart body with
      | none => none
      | some (nm, raw) =>
          let scope := extendScope (match st with | f :: _ => f.scope | [] => [("xml", xmlNs)]) raw
          let (p, l) := splitQ (String.ofList nm)
          match lookupNs scope p, resolveAttrs scope raw with
          | some ns, some attrs =>
              if sc then
                match attach (XNode.mk ⟨ns, l⟩ attrs []) st r with
                | some (st', r') => buildGo ts st' r'
                | none => none
              else buildGo ts (⟨nm, ⟨ns, l⟩, attrs, scope, []⟩ :: st) r
          | _, _ => none
  | .stop nm :: ts, st, r =>
      match st with
      | [] => none
      | f :: fs =>
          if f.rawName == nm then
            match attach (XNode.mk f.name f.attrs f.kids.reverse) fs r with
            | some (st', r') => buildGo ts st' r'
            | none => none
          else none

/-- The sample XML parser: tokenize, then build the tree (an XML declaration, comments and
processing instructions before and after the root are skipped by the tokenizer). -/
def miniXml : XmlParser where
  parse s :=
    match tokGo 0 none [] [] s.toList with
    | some ts => buildGo ts [] none
    | none => none

end Owl2Verify.SemWeb.Full.OwlXml
