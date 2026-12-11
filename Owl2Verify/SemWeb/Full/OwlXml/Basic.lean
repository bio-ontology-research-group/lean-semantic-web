/-!
# OWL 2 XML Serialization (Second Edition): basic machinery

Part 1 of `Owl2Verify.SemWeb.Full.OwlXml`.  Self-contained (core Lean only; it imports no other
module of the library).  Specification: OWL 2 Web Ontology Language XML Serialization (Second
Edition), W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-xml-serialization/ .

Contents
* XSD-style regular expressions (derivative matcher), used for the `pattern` facets of the schema
  (the entities `PN_CHARS_BASE` ... `PrefixedName` of Section 3.4, copied literally).
* XML element trees (the "XML parsing is a parameter" interface): qualified names, nodes.
* The parameters of the specification: IRI resolution against a base (Section 3.1, XML Base),
  the `xsd:anyURI` lexical space, with a small sample instance used by the examples.
-/

namespace Owl2Verify.SemWeb.Full.OwlXml

/-! ## Regular expressions with the semantics of XSD `pattern` (implicitly anchored) -/

/-- Regular expressions over Unicode code points.  A character class is a list of code point
ranges.  The XSD pattern facet is anchored: the whole string must match. -/
inductive Rx where
  | eps
  | fail
  | cls (ranges : List (Nat × Nat))
  | seq (a b : Rx)
  | alt (a b : Rx)
  | star (a : Rx)
  deriving DecidableEq, Repr

namespace Rx

/-- Smart sequence: prunes failing and empty parts (language preserving). -/
def mkSeq : Rx → Rx → Rx
  | .fail, _ => .fail
  | _, .fail => .fail
  | .eps, b => b
  | a, .eps => a
  | a, b => .seq a b

/-- Smart alternative: prunes failing branches (language preserving). -/
def mkAlt : Rx → Rx → Rx
  | .fail, b => b
  | a, .fail => a
  | a, b => .alt a b

/-- A single code point. -/
def lit (c : Nat) : Rx := .cls [(c, c)]

/-- `a?` -/
def opt (a : Rx) : Rx := .alt a .eps

/-- Does the language contain the empty word? -/
def nullable : Rx → Bool
  | .eps => true
  | .fail => false
  | .cls _ => false
  | .seq a b => a.nullable && b.nullable
  | .alt a b => a.nullable || b.nullable
  | .star _ => true

/-- Brzozowski derivative with respect to a code point. -/
def deriv (c : Nat) : Rx → Rx
  | .eps => .fail
  | .fail => .fail
  | .cls rs => if rs.any (fun r => decide (r.1 ≤ c ∧ c ≤ r.2)) then .eps else .fail
  | .seq a b =>
      if a.nullable then mkAlt (mkSeq (a.deriv c) b) (b.deriv c) else mkSeq (a.deriv c) b
  | .alt a b => mkAlt (a.deriv c) (b.deriv c)
  | .star a => mkSeq (a.deriv c) (.star a)

/-- Match a list of code points (the whole word). -/
def accepts (r : Rx) (w : List Char) : Bool :=
  (w.foldl (fun r ch => r.deriv ch.toNat) r).nullable

/-- Match a string (the whole string, as the XSD `pattern` facet does). -/
def test (r : Rx) (s : String) : Bool := r.accepts s.toList

end Rx

/-- XSD `[0-9]` -/
def rxDigit : Rx := .cls [(0x30, 0x39)]

/-! ### The entities of the schema (Section 3.4)

The schema file begins with the DOCTYPE

    <!ENTITY PN_CHARS_BASE "[A-Z]|[a-z]|[&#x00C0;-&#x00D6;]|...|[&#x10000;-&#xEFFFF;]">
    <!ENTITY PN_CHARS_U    "&PN_CHARS_BASE;|_">
    <!ENTITY PN_CHARS      "&PN_CHARS_U;|\-|[0-9]|&#x00B7;|[&#x0300;-&#x036F;]|[&#x203F;-&#x2040;]">
    <!ENTITY PN_PREFIX     "(&PN_CHARS_BASE;)((&PN_CHARS;|\.)*(&PN_CHARS;  ))?">
    <!ENTITY PN_LOCAL      "(&PN_CHARS_U;|[0-9])((&PN_CHARS;|\.)*(&PN_CHARS;))?">
    <!ENTITY PNAME_NS      "(&PN_PREFIX;)?:">
    <!ENTITY PNAME_LN      "(&PNAME_NS;)(&PN_LOCAL;)">
    <!ENTITY PrefixedName  "(&PNAME_LN;)|(&PNAME_NS;)">

XSD regular expressions have no free-spacing mode, so the two spaces inside
`(&PN_CHARS;  )` of `PN_PREFIX` are literal characters; they attach to the LAST alternative of
`PN_CHARS` (the range U+203F-U+2040).  We transcribe that literally in `PN_CHARS_last`. -/

/-- Entity `PN_CHARS_BASE` (the 14 ranges, as one character class: same language as the
alternation of 14 one-range classes). -/
def PN_CHARS_BASE : Rx :=
  .cls [(0x41, 0x5A), (0x61, 0x7A), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF), (0x370, 0x37D),
        (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF), (0x3001, 0xD7FF),
        (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]

/-- Entity `PN_CHARS_U` = `PN_CHARS_BASE|_`. -/
def PN_CHARS_U : Rx := .alt PN_CHARS_BASE (Rx.lit 0x5F)

/-- Entity `PN_CHARS` = `PN_CHARS_U|\-|[0-9]|·|[U+0300-U+036F]|[U+203F-U+2040]`. -/
def PN_CHARS : Rx :=
  .alt PN_CHARS_U (.alt (Rx.lit 0x2D) (.alt rxDigit (.alt (Rx.lit 0xB7)
    (.alt (.cls [(0x300, 0x36F)]) (.cls [(0x203F, 0x2040)])))))

/-- `PN_CHARS` as it occurs in `(&PN_CHARS;  )` inside `PN_PREFIX`: two literal spaces follow
the last alternative. -/
def PN_CHARS_last : Rx :=
  .alt PN_CHARS_U (.alt (Rx.lit 0x2D) (.alt rxDigit (.alt (Rx.lit 0xB7)
    (.alt (.cls [(0x300, 0x36F)]) (.seq (.cls [(0x203F, 0x2040)]) (.seq (Rx.lit 0x20) (Rx.lit 0x20)))))))

/-- Entity `PN_PREFIX` = `(PN_CHARS_BASE)((PN_CHARS|\.)*(PN_CHARS  ))?`. -/
def PN_PREFIX : Rx :=
  .seq PN_CHARS_BASE (Rx.opt (.seq (.star (.alt PN_CHARS (Rx.lit 0x2E))) PN_CHARS_last))

/-- Entity `PN_LOCAL` = `(PN_CHARS_U|[0-9])((PN_CHARS|\.)*(PN_CHARS))?`. -/
def PN_LOCAL : Rx :=
  .seq (.alt PN_CHARS_U rxDigit) (Rx.opt (.seq (.star (.alt PN_CHARS (Rx.lit 0x2E))) PN_CHARS))

/-- Entity `PNAME_NS` = `(PN_PREFIX)?:`. -/
def PNAME_NS : Rx := .seq (Rx.opt PN_PREFIX) (Rx.lit 0x3A)

/-- Entity `PNAME_LN` = `(PNAME_NS)(PN_LOCAL)`. -/
def PNAME_LN : Rx := .seq PNAME_NS PN_LOCAL

/-- Entity `PrefixedName` = `(PNAME_LN)|(PNAME_NS)`. -/
def PrefixedName : Rx := .alt PNAME_LN PNAME_NS

/-- The pattern of the `name` attribute of `Prefix`: `&PN_PREFIX;|` (an alternation with the
empty string). -/
def prefixNamePattern : Rx := .alt PN_PREFIX .eps

/-- XML 1.0 (Fifth Edition) `NameStartChar` without `:` (so `NCName` start characters). -/
def ncNameStart : Rx :=
  .cls [(0x41, 0x5A), (0x5F, 0x5F), (0x61, 0x7A), (0xC0, 0xD6), (0xD8, 0xF6), (0xF8, 0x2FF),
        (0x370, 0x37D), (0x37F, 0x1FFF), (0x200C, 0x200D), (0x2070, 0x218F), (0x2C00, 0x2FEF),
        (0x3001, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFFD), (0x10000, 0xEFFFF)]

/-- `NCName` (XSD datatype used for `nodeID` and `xml:id`): XML `Name` without `:`. -/
def ncName : Rx :=
  .seq ncNameStart (.star (.alt ncNameStart
    (.cls [(0x2D, 0x2E), (0x30, 0x39), (0xB7, 0xB7), (0x300, 0x36F), (0x203F, 0x2040)])))

/-- `xs:language` (RFC 3066 shape): `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`; the bound on the
length of the groups is not enforced here (XSD pattern `[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*`
is abbreviated to its unbounded variant). -/
def xsLanguage : Rx :=
  let al := Rx.cls [(0x41, 0x5A), (0x61, 0x7A)]
  let an := Rx.cls [(0x30, 0x39), (0x41, 0x5A), (0x61, 0x7A)]
  .seq (.seq al (.star al)) (.star (.seq (Rx.lit 0x2D) (.seq an (.star an))))

/-! ## Strings: whitespace -/

/-- XML whitespace characters (space, tab, line feed, carriage return). -/
def isXmlSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- All characters are whitespace. -/
def isBlank (s : String) : Bool := s.toList.all isXmlSpace

/-- XSD `whiteSpace = collapse`: replace tab, line feed and carriage return by space, collapse
runs of spaces to one, and strip leading and trailing spaces (list level).  `started`: some
character has been output; `pend`: whitespace has been seen since the last output character. -/
def collapseGo (started pend : Bool) : List Char → List Char
  | [] => []
  | c :: cs =>
      if isXmlSpace c then collapseGo started true cs
      else if pend && started then ' ' :: c :: collapseGo true false cs
      else c :: collapseGo true false cs

/-- `collapse` as a function on strings. -/
def collapse (s : String) : String := String.ofList (collapseGo false false s.toList)

/-! ## XML element trees

"XML parsing is a parameter": the specification starts from an XML document; we start from an
element tree, i.e. from the output of any XML parser that is namespace aware.  Comments and
processing instructions are not part of the tree; namespace declarations (`xmlns`) have been
processed into the qualified names. -/

/-- Expanded name: namespace IRI (empty string for no namespace) and local part. -/
structure QName where
  ns : String
  loc : String
  deriving DecidableEq, Repr

mutual
/-- XML infoset subset: element (name, attributes, children) or character data. -/
inductive XNode where
  | elem (name : QName) (attrs : List (QName × String)) (kids : XNodes)
  | text (s : String)
  deriving DecidableEq, Repr

/-- Lists of nodes (a non-nested list type, so that equality is derivable). -/
inductive XNodes where
  | nil
  | cons (h : XNode) (t : XNodes)
  deriving DecidableEq, Repr
end

/-- Convert to a `List`. -/
def XNodes.toList : XNodes → List XNode
  | .nil => []
  | .cons h t => h :: t.toList

/-- Convert from a `List`. -/
def XNodes.ofList : List XNode → XNodes
  | [] => .nil
  | h :: t => .cons h (XNodes.ofList t)

theorem XNodes.toList_ofList (l : List XNode) : (XNodes.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons h t ih => simp [XNodes.ofList, XNodes.toList, ih]

theorem XNodes.ofList_toList : ∀ l : XNodes, XNodes.ofList l.toList = l
  | .nil => rfl
  | .cons h t => by simp [XNodes.ofList, XNodes.toList, XNodes.ofList_toList t]

/-- Convenience constructor with a `List` of children. -/
def XNode.mk (name : QName) (attrs : List (QName × String)) (kids : List XNode) : XNode :=
  .elem name attrs (XNodes.ofList kids)

/-- Children of a node as a list (empty for text). -/
def XNode.children : XNode → List XNode
  | .elem _ _ ks => ks.toList
  | .text _ => []

mutual
/-- Number of nodes; used as the fuel of the recursive mapping functions (the depth of a tree
is at most its size). -/
def XNode.size : XNode → Nat
  | .elem _ _ ks => 1 + ks.size
  | .text _ => 1
def XNodes.size : XNodes → Nat
  | .nil => 0
  | .cons h t => h.size + t.size
end

/-- The OWL namespace: the elements of the schema belong to it. -/
def owlNs : String := "http://www.w3.org/2002/07/owl#"
/-- The XML namespace of `xml:base`, `xml:lang`, `xml:space`, `xml:id`. -/
def xmlNs : String := "http://www.w3.org/XML/1998/namespace"
/-- The namespace of `xsi:schemaLocation` etc. (attributes the schema validator does not
interpret structurally). -/
def xsiNs : String := "http://www.w3.org/2001/XMLSchema-instance"

/-- An element of the OWL namespace. -/
def owlName (l : String) : QName := ⟨owlNs, l⟩
/-- An attribute in no namespace (all attributes of the schema are unqualified:
`attributeFormDefault="unqualified"`). -/
def attrName (l : String) : QName := ⟨"", l⟩
/-- One of the four attributes of `xml:specialAttrs`. -/
def xmlAttr (l : String) : QName := ⟨xmlNs, l⟩

/-- Attribute lookup. -/
def lookupAttr (attrs : List (QName × String)) (q : QName) : Option String :=
  (attrs.find? (fun p => p.1 == q)).map (·.2)

/-- Concatenated character data directly below a node. -/
def XNode.textContent : XNode → String
  | .elem _ _ ks => String.join (ks.toList.filterMap (fun
      | .text s => some s
      | _ => none))
  | .text s => s

/-! ## Errors and the parameters of the specification -/

/-- A reason why a tree is rejected (schema validation or mapping).  `kind` is a short
machine-readable tag, `detail` names the offending element or value. -/
structure Err where
  kind : String
  detail : String
  deriving DecidableEq, Repr

/-- Result type of the (total) mapping functions. -/
abbrev R (α : Type) := Except Err α

/-- The things the specification delegates to other documents.

* `resolve base ref`: resolution of a (possibly relative) IRI reference against a base IRI,
  "as specified in the XML Base specification" (Section 3.1); XML Base delegates to RFC 3986/3987
  Section 5.
* `isAbsolute`: the IRI is absolute (has a scheme), RFC 3987.
* `isAnyURI`: the lexical space of `xsd:anyURI` (XSD 1.1 Part 2, 3.3.17).
* The only property of `resolve` the specification relies on is that an absolute reference
  resolves to itself (RFC 3986 5.2.2). -/
structure Params where
  resolve : String → String → String
  isAbsolute : String → Bool
  isAnyURI : String → Bool
  resolve_absolute : ∀ b r, isAbsolute r = true → resolve b r = r

/-! ### A sample instance, used by the examples only

`resolve` implements the cases RFC 3986 5.2.2 needs for the examples of the document (absolute
reference, empty reference, fragment-only, network-path, absolute-path, relative-path without
dot-segment removal and without query handling).  `isAnyURI` is the XSD 1.1 reading: every
string. -/

/-- A scheme: ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":" at the start. -/
def schemeEnd : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
      if c.isAlpha then
        let rec go : List Char → List Char → Option (List Char × List Char)
          | _, [] => none
          | acc, d :: ds =>
              if d == ':' then some ((c :: acc.reverse) ++ [':'], ds)
              else if d.isAlphanum || d == '+' || d == '-' || d == '.' then go (d :: acc) ds
              else none
        go [] cs
      else none

/-- The sample `isAbsolute`. -/
def sampleIsAbsolute (s : String) : Bool := (schemeEnd s.toList).isSome

def dropFragment : List Char → List Char
  | [] => []
  | c :: cs => if c == '#' then [] else c :: dropFragment cs

/-- Everything up to and including the last `/`. -/
def dirOf (l : List Char) : List Char :=
  match l.reverse.dropWhile (· != '/') with
  | [] => l
  | r => r.reverse

/-- `scheme://authority` of an absolute IRI (without the path). -/
def authorityOf (l : List Char) : List Char :=
  match schemeEnd l with
  | none => []
  | some (sch, rest) =>
      match rest with
      | '/' :: '/' :: r => sch ++ ['/', '/'] ++ r.takeWhile (fun c => c != '/' && c != '?' && c != '#')
      | _ => sch

def sampleResolveL (base ref : List Char) : List Char :=
  if (schemeEnd ref).isSome then ref
  else match ref with
    | [] => dropFragment base
    | '#' :: _ => dropFragment base ++ ref
    | '/' :: '/' :: _ => (match schemeEnd base with | some (s, _) => s | none => []) ++ ref
    | '/' :: _ => authorityOf base ++ ref
    | _ => dirOf (dropFragment base) ++ ref

/-- The sample parameter instance. -/
def sampleParams : Params where
  resolve b r := String.ofList (sampleResolveL b.toList r.toList)
  isAbsolute := sampleIsAbsolute
  isAnyURI := fun _ => true
  resolve_absolute := by
    intro b r h
    have h' : (schemeEnd r.toList).isSome = true := h
    simp [sampleResolveL, h']

end Owl2Verify.SemWeb.Full.OwlXml
