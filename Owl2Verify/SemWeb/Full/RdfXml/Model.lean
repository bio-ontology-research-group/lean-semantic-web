/-!
# RDF 1.1 XML Syntax: global issues (section 5) and syntax data model (section 6)

Source: "RDF 1.1 XML Syntax", W3C Recommendation 25 February 2014,
<https://www.w3.org/TR/rdf-syntax-grammar/> (saved copy:
`semweb-audit-scratch/full/rdf-xml/src/rdf-syntax-grammar.html`).

This file holds the shared notions the grammar needs, defined locally (no other
`SemWeb.Full` module is imported):

* character-list helpers (the kernel cannot evaluate most `String` library functions, so all
  string processing goes through `List Char`);
* section 5.1 (RDF namespace and vocabulary), 5.2 (identifiers: RDF terms, blank node
  identifiers), 5.3 (resolving IRIs, with RFC 3986 resolution as a parameter and a sample
  implementation for the tests), 5.4 (constraint-id, as a data definition);
* section 6 (the XML Information Set as input, the nine kinds of event, the Infoset-to-event
  mapping of 6.2, and the N-Triples `string-value` accessors).

The grammar of section 7 is in `RdfXml/Grammar.lean`.
-/

namespace Owl2Verify.SemWeb.Full.RdfXml

/-! ## Character-list helpers -/

/-- Prefix test on character lists (kernel-evaluable replacement for `String.startsWith`). -/
def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

/-- `String` prefix test through character lists. -/
def startsWithS (s p : String) : Bool := isPrefixL p.toList s.toList

/-- ASCII lower-casing of one character (used for the case-independent `xml` comparisons of
section 6). -/
def asciiLower (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Case-independent test "begins with xml" (section 6: "[prefix] beginning with xml (case
independent comparison)"). -/
def beginsWithXmlCI (s : String) : Bool :=
  isPrefixL ['x', 'm', 'l'] (s.toList.map asciiLower)

/-- Upper-case hexadecimal digit. -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- `n` as exactly `w` upper-case hex digits (most significant first). -/
def hexPad : Nat → Nat → List Char
  | 0, _ => []
  | w + 1, n => hexPad w (n / 16) ++ [hexDigit (n % 16)]

/-! ## Section 3: strings

"All use of string without further qualification refers to a Unicode [UNICODE] character
string; a sequence of characters represented by a code point in Unicode."  Lean's `String` is
exactly such a sequence of Unicode scalar values. -/

/-! ## Section 5.1: the RDF namespace and vocabulary -/

/-- §5.1 "The RDF namespace IRI (or namespace name) is
http://www.w3.org/1999/02/22-rdf-syntax-ns#". -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

/-- The XML namespace (bound to the prefix `xml`, used for `xml:lang` and `xml:base`). -/
def xmlNS : String := "http://www.w3.org/XML/1998/namespace"

/-- The XML Schema namespace (for `xsd:string`, the datatype of RDF 1.1 simple literals). -/
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"

/-- §5.1 "the terminology rdf:name will be used to indicate name is from the RDF vocabulary
and it has a IRI of the concatenation of the ·RDF namespace IRI· and name". -/
def rdf (name : String) : String := rdfNS ++ name

/-- §5.1 "Syntax names — not concepts: RDF Description ID about parseType resource li nodeID
datatype". -/
def syntaxNames : List String :=
  ["RDF", "Description", "ID", "about", "parseType", "resource", "li", "nodeID", "datatype"]

/-- §5.1 "Class names: Seq Bag Alt Statement Property XMLLiteral List". -/
def classNames : List String :=
  ["Seq", "Bag", "Alt", "Statement", "Property", "XMLLiteral", "List"]

/-- §5.1 "Property names: subject predicate object type value first rest _n" (without `_n`,
which is `isMembershipName`). -/
def propertyNames : List String :=
  ["subject", "predicate", "object", "type", "value", "first", "rest"]

/-- §5.1 "Resource names: nil". -/
def resourceNames : List String := ["nil"]

/-- Decimal digit test. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- §5.1 "_n where n is a decimal integer greater than zero with no leading zeros". -/
def isMembershipName (s : String) : Bool :=
  match s.toList with
  | '_' :: d :: ds => isDigit d && d != '0' && ds.all isDigit
  | _ => false

/-- §5.1 "The RDF Vocabulary ... consists of the following names only". -/
def isRdfVocabularyName (s : String) : Bool :=
  syntaxNames.contains s || classNames.contains s || propertyNames.contains s ||
  resourceNames.contains s || isMembershipName s

/-- §5.1 "Any other names are not defined and SHOULD generate a warning when encountered":
the local name of an IRI in the RDF namespace, if that local name is not in the vocabulary.
The names of `oldTerms` (7.2.4) are rejected by the grammar before this matters. -/
def rdfNameNeedsWarning (iri : String) : Option String :=
  if startsWithS iri rdfNS then
    let nm := String.ofList (iri.toList.drop rdfNS.length)
    if isRdfVocabularyName nm then none else some nm
  else none

/-- §5.1 "Within RDF/XML documents it is not permitted to use XML namespaces whose namespace
name is the ·RDF namespace IRI· concatenated with additional characters." -/
def isForbiddenNamespace (ns : String) : Bool :=
  startsWithS ns rdfNS && ns.length != rdfNS.length

/-! ## Section 5.2: identifiers (RDF terms)

The grammar actions build IRI events (6.1.6), blank node identifier events (6.1.7), plain
literal events (6.1.8) and typed literal events (6.1.9); the four constructors of `Term`
are those events, and `Term.stringValue` is their `string-value` accessor. -/

/-- §5.2 Blank node identifiers: either one taken from an `rdf:nodeID` attribute value, or a
generated one (`generated-blank-node-id()`, §6.3.3).  The two constructors realise the
requirement "generated blank node identifiers must not clash with any blank node identifiers
derived from rdf:nodeID attribute values" (§5.2), by the method the text suggests ("add a
constant prefix ...", here a constructor tag). -/
inductive BNodeId where
  | named (s : String)
  | gen (n : Nat)
  deriving DecidableEq, Repr

/-- §5.2 "The RDF Concepts document defines the three types of RDF data that can act as node
and/or predicate": IRIs, literals, blank nodes.  Literals are kept in the two event forms of
§6.1.8 (plain: value and language, the empty language meaning none) and §6.1.9 (typed). -/
inductive Term where
  /-- §6.1.6 IRI event, accessor `identifier`. -/
  | iri (identifier : String)
  /-- §6.1.7 blank node identifier event, accessor `identifier`. -/
  | bnode (identifier : BNodeId)
  /-- §6.1.8 plain literal event: `literal-value`, `literal-language` (empty = no tag). -/
  | plain (value language : String)
  /-- §6.1.9 typed literal event: `literal-value`, `literal-datatype`. -/
  | typed (value datatype : String)
  deriving DecidableEq, Repr

/-- §5.2 "Literals always have a datatype. Language-tagged strings get the datatype
rdf:langString. When there is no language tag or datatype specified the literal is assumed to
have the datatype xsd:string."  (The RDF 1.1 reading of the plain literal events, §6.1.8
Note.) -/
def Term.datatype? : Term → Option String
  | .plain _ "" => some (xsdNS ++ "string")
  | .plain _ _ => some (rdf "langString")
  | .typed _ d => some d
  | _ => none

/-- §5.2 "Literals can only act as object nodes"; "Blank nodes can act as subject node and as
object node"; IRIs as node and predicate. -/
def Term.isSubjectTerm : Term → Bool
  | .iri _ | .bnode _ => true
  | _ => false

/-- An RDF triple as produced by the grammar actions; predicates are always IRIs. -/
structure Triple where
  s : Term
  p : String
  o : Term
  deriving DecidableEq, Repr

/-! ### N-Triples escapes (used by every `string-value` accessor of section 6.1) -/

/-- Characters that may not appear unescaped in an N-Triples IRIREF:
`[^#x00-#x20<>"{}|^`\]` is the allowed set. -/
def iriNeedsEscape (c : Char) : Bool :=
  c.toNat ≤ 0x20 || "<>\"{}|^`\\".toList.contains c

/-- N-Triples UCHAR escape `\uXXXX` or `\UXXXXXXXX`. -/
def uchar (c : Char) : List Char :=
  if c.toNat ≤ 0xFFFF then '\\' :: 'u' :: hexPad 4 c.toNat
  else '\\' :: 'U' :: hexPad 8 c.toNat

/-- "The escaping of the ·URI· accessor uses the N-Triples escapes for IRIs". -/
def escapeIri (s : String) : String :=
  String.ofList (s.toList.flatMap fun c => if iriNeedsEscape c then uchar c else [c])

/-- "The escaping of the ·literal-value· accessor value uses the N-Triples escapes for
strings ... for escaping certain characters such as \"" (ECHAR for `"`, `\`, LF, CR, the
characters STRING_LITERAL_QUOTE excludes). -/
def escapeString (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if c == '"' then ['\\', '"']
    else if c == '\\' then ['\\', '\\']
    else if c == '\n' then ['\\', 'n']
    else if c == '\r' then ['\\', 'r']
    else [c])

/-- The blank node label function of §6.1.7: "The value begins with "_:" and the entire value
MUST match the N-Triples BLANK_NODE_LABEL production. The function MUST preserve distinct
blank node identity".  Named identifiers (NCNames) get the prefix `n` and the suffix `_` (an
NCName may end in `.`, which BLANK_NODE_LABEL forbids); generated ones are `g` followed by the
counter. -/
def BNodeId.label : BNodeId → String
  | .named s => "n" ++ s ++ "_"
  | .gen n => "g" ++ Nat.repr n

/-- The `string-value` accessors of §6.1.6 – §6.1.9:
* IRI event: "the concatenation of "<", the escaped value of the ·identifier· accessor and ">"";
* blank node identifier event: "_:" followed by the label;
* plain literal event: `"value"` or `"value"@language`;
* typed literal event: `"value"^^<datatype>`. -/
def Term.stringValue : Term → String
  | .iri i => "<" ++ escapeIri i ++ ">"
  | .bnode b => "_:" ++ b.label
  | .plain v "" => "\"" ++ escapeString v ++ "\""
  | .plain v l => "\"" ++ escapeString v ++ "\"@" ++ l
  | .typed v d => "\"" ++ escapeString v ++ "\"^^<" ++ escapeIri d ++ ">"

/-- An N-Triples statement line, as written in the grammar actions
(`s.string-value p.string-value o.string-value .`). -/
def Triple.toNTriples (t : Triple) : String :=
  t.s.stringValue ++ " " ++ (Term.iri t.p).stringValue ++ " " ++ t.o.stringValue ++ " ."

/-- Distinct blank node identifiers get distinct labels (§5.2, §6.1.7 "MUST preserve distinct
blank node identity"), shown for the two constructor classes: a named label never equals a
generated one, because they start with different characters. -/
theorem label_named_ne_gen (s : String) (n : Nat) :
    (BNodeId.named s).label ≠ (BNodeId.gen n).label := by
  intro h
  have h2 := congrArg (fun x => x.toList.head?) h
  simp [BNodeId.label] at h2

/-! ## Section 5.3: resolving IRIs -/

/-- Parameters the document delegates elsewhere.
* `resolveRef base ref`: relative IRI resolution "according to the algorithm specified in
  [XMLBASE] (and RFC 2396)" (§5.3), used both for XML Base (computing [base URI]) and for
  `resolve(e, s)` (§6.3.3).
* `isIriRef s`: the production URI-reference / IRI (7.2.32 "An IRI"), applied to the
  string-values of `rdf:about`, `rdf:resource`, `rdf:datatype`.
* `serializeLiteral inScope content`: steps 1–2 of the algorithm in 7.2.17, "Use l to
  construct an XPath sequence" and "Apply ... fn:serialize ... to this sequence to give an
  xsd:string x"; `inScope` are the in-scope namespaces of the property element (part of the
  XPath data model of the content). -/
structure Params (Item : Type) where
  resolveRef : String → String → String
  isIriRef : String → Bool
  serializeLiteral : List (Option String × String) → List Item → String

/-- Remove the fragment part of an IRI (everything from the first `#`). -/
def stripFragment (s : String) : String :=
  String.ofList (s.toList.takeWhile (· != '#'))

/-- §5.3: "In RDF/XML, a fragment identifier is transformed into an IRI by appending the
fragment identifier to the in-scope base URI. The empty string is transformed into an IRI by
substituting the in-scope base URI." together with the Note "An empty same document reference
"" resolves against the URI part of the base URI; any fragment part is ignored."  Both cases
use the base without its fragment (choice recorded as observation RDFXML-3); everything else
goes to the RFC resolver parameter. -/
def resolve53 (resolveRef : String → String → String) (base s : String) : String :=
  match s.toList with
  | [] => stripFragment base
  | '#' :: _ => stripFragment base ++ s
  | _ => resolveRef base s

/-! ### A sample RFC 3986 §5.2 resolver (test instance of the parameter, not part of the
specification) -/

/-- RFC 3986 scheme characters after the first letter. -/
def isSchemeChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || isDigit c || c == '+' || c == '-' || c == '.'

/-- Components of an IRI reference (RFC 3986 §3): scheme, authority, path, query, fragment. -/
structure RefParts where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving Repr

/-- Split off a scheme `ALPHA *( ALPHA / DIGIT / "+" / "-" / "." ) ":"`. -/
def splitScheme (s : List Char) : Option (List Char) × List Char :=
  let sc := s.takeWhile isSchemeChar
  match s.drop sc.length, sc with
  | ':' :: rest, c :: _ =>
      if ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') then (some sc, rest) else (none, s)
  | _, _ => (none, s)

/-- Parse an IRI reference into its five components. -/
def parseRef (s : List Char) : RefParts :=
  let (sch, r1) := splitScheme s
  let (auth, r2) := match r1 with
    | '/' :: '/' :: r =>
        let a := r.takeWhile fun c => c != '/' && c != '?' && c != '#'
        (some a, r.drop a.length)
    | _ => (none, r1)
  let p := r2.takeWhile fun c => c != '?' && c != '#'
  let r3 := r2.drop p.length
  let (q, r4) := match r3 with
    | '?' :: r => let q := r.takeWhile (· != '#'); (some q, r.drop q.length)
    | _ => (none, r3)
  let frag := match r4 with
    | '#' :: r => some r
    | _ => none
  ⟨sch, auth, p, q, frag⟩

/-- Remove the last segment and its preceding `/` from an output buffer (RFC 3986 5.2.4 C). -/
def dropLastSegment (out : List Char) : List Char :=
  let r := out.reverse
  let seg := r.takeWhile (· != '/')
  (r.drop (seg.length + 1)).reverse

/-- RFC 3986 §5.2.4 remove_dot_segments, with fuel (each step shortens the input, so
`length + 1` suffices). -/
def removeDots : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | f + 1, inp, out =>
    match inp with
    | '.' :: '.' :: '/' :: r => removeDots f r out
    | '.' :: '/' :: r => removeDots f r out
    | '/' :: '.' :: '/' :: r => removeDots f ('/' :: r) out
    | ['/', '.'] => removeDots f ['/'] out
    | '/' :: '.' :: '.' :: '/' :: r => removeDots f ('/' :: r) (dropLastSegment out)
    | ['/', '.', '.'] => removeDots f ['/'] (dropLastSegment out)
    | ['.'] => out
    | ['.', '.'] => out
    | [] => out
    | c :: r =>
      let seg := r.takeWhile (· != '/')
      removeDots f (r.drop seg.length) (out ++ c :: seg)

/-- remove_dot_segments with sufficient fuel. -/
def removeDotSegments (p : List Char) : List Char := removeDots (p.length + 1) p []

/-- RFC 3986 §5.2.3 merge. -/
def mergePaths (base : RefParts) (rp : List Char) : List Char :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rp
  else
    let r := base.path.reverse
    let lastSeg := r.takeWhile (· != '/')
    (r.drop lastSeg.length).reverse ++ rp

/-- RFC 3986 §5.3 recomposition. -/
def recompose (t : RefParts) : List Char :=
  (match t.scheme with | some s => s ++ [':'] | none => []) ++
  (match t.authority with | some a => '/' :: '/' :: a | none => []) ++ t.path ++
  (match t.query with | some q => '?' :: q | none => []) ++
  (match t.fragment with | some f => '#' :: f | none => [])

/-- RFC 3986 §5.2.2 strict reference resolution (sample instance of `Params.resolveRef`). -/
def rfc3986Resolve (base ref : String) : String :=
  let b := parseRef base.toList
  let r := parseRef ref.toList
  let t : RefParts :=
    if r.scheme.isSome then { r with path := removeDotSegments r.path }
    else if r.authority.isSome then
      { r with scheme := b.scheme, path := removeDotSegments r.path }
    else if r.path.isEmpty then
      { scheme := b.scheme, authority := b.authority, path := b.path,
        query := if r.query.isSome then r.query else b.query, fragment := r.fragment }
    else if r.path.head? == some '/' then
      { scheme := b.scheme, authority := b.authority, path := removeDotSegments r.path,
        query := r.query, fragment := r.fragment }
    else
      { scheme := b.scheme, authority := b.authority,
        path := removeDotSegments (mergePaths b r.path), query := r.query,
        fragment := r.fragment }
  String.ofList (recompose t)

example : rfc3986Resolve "http://example.org/here/" "fruit/apple" =
    "http://example.org/here/fruit/apple" := by decide
example : rfc3986Resolve "http://example.org" "relfile" = "http://example.org/relfile" := by
  decide
example : rfc3986Resolve "http://a/b/c/d;p?q" "../../g" = "http://a/g" := by decide
example : rfc3986Resolve "http://a/b/c/d;p?q" "./g" = "http://a/b/c/g" := by decide
example : rfc3986Resolve "http://a/b/c/d;p?q" "?y" = "http://a/b/c/d;p?y" := by decide
example : rfc3986Resolve "http://a/b/c/d;p?q" "g:h" = "g:h" := by decide

/-- §5.3 on the sample resolver: the fragment of the base is dropped for `""` and `#foo`. -/
example : resolve53 rfc3986Resolve "http://example.org/dir/file#frag" "" =
    "http://example.org/dir/file" := by decide
example : resolve53 rfc3986Resolve "http://example.org/dir/file#frag" "#foo" =
    "http://example.org/dir/file#foo" := by decide

/-! ## Section 6: the XML Information Set (input of the syntax data model)

"This specification requires an XML Information Set [XML-INFOSET] which supports at least the
following information items and properties" — document: [document element], [children],
[base URI]; element: [local name], [namespace name], [children], [attributes], [parent],
[base URI]; attribute: [local name], [namespace name], [normalized value]; character:
[character code].  We also keep [prefix] (section 6 tests the prefix of reserved names) and
the element's [namespace attributes] (needed for the XPath data model of XML literals,
7.2.17).  [parent] is implicit in the tree.  XML parsing itself (characters to Infoset) is
outside the model: the input is the Infoset. -/

/-- An attribute information item. -/
structure AttrII where
  pfx : Option String
  localName : String
  namespaceName : Option String
  normalizedValue : String
  deriving DecidableEq, Repr

/-- The information items that can occur as children of an element or of the document.
`chars s` stands for a run of character information items with character codes `s`;
consecutive `chars` items count as one run (§6.1.5). -/
inductive Item where
  /-- element information item: [prefix], [local name], [namespace name], namespace
  declarations ([namespace attributes], as prefix/namespace-name pairs), [attributes],
  [base URI], [children]. -/
  | element (pfx : Option String) (localName : String) (namespaceName : Option String)
      (nsDecls : List (Option String × String)) (attrs : List AttrII) (baseURI : String)
      (children : List Item)
  /-- character information items -/
  | chars (s : String)
  /-- processing instruction information item -/
  | pi (target content : String)
  /-- comment information item -/
  | comment (content : String)
  /-- the other items of §6 without mapping (unexpanded entity reference, document type
  declaration, unparsed entity, notation) -/
  | other
  deriving Repr

/-- A document information item: [children] (the document element among them) and
[base URI]. -/
structure DocumentII where
  children : List Item
  baseURI : String

/-- [document element]: the element child of the document. -/
def DocumentII.documentElement (d : DocumentII) : Option Item :=
  d.children.find? fun | .element .. => true | _ => false

/-! ### XML Base: computing the [base URI] property

"The Infoset requires support for XML Base [XMLBASE]" (§6).  XML Base: the base URI of an
element is the value of its `xml:base` attribute resolved against the base URI of its parent,
or the parent's base URI if there is none.  The test documents are written with empty base
fields and completed by `Item.withBase`. -/

/-- The value of an `xml:base` attribute, if present. -/
def xmlBaseAttr (as : List AttrII) : Option String :=
  (as.find? fun a => a.namespaceName == some xmlNS && a.localName == "base").map
    (·.normalizedValue)

mutual
/-- Set the [base URI] of every element per XML Base, given the parent's base. -/
def Item.withBase (R : String → String → String) (parent : String) : Item → Item
  | .element p l n d as _ cs =>
    let b := match xmlBaseAttr as with
      | some v => R parent v
      | none => parent
    .element p l n d as b (Items.withBase R b cs)
  | i => i
/-- List version of `Item.withBase`. -/
def Items.withBase (R : String → String → String) (parent : String) : List Item → List Item
  | [] => []
  | i :: is => Item.withBase R parent i :: Items.withBase R parent is
end

/-- A document whose element bases are computed from `xml:base` attributes and the document
base URI. -/
def DocumentII.mk' (R : String → String → String) (base : String) (cs : List Item) :
    DocumentII :=
  ⟨Items.withBase R base cs, base⟩

/-! ## Section 6.1: events -/

/-- §6 "Element information items with reserved XML Names ... are not mapped to data model
element events. These are all those with property [prefix] beginning with xml (case
independent comparison) and all those with [prefix] property having no value and which have
[local name] beginning with xml (case independent comparison)."  The same test is used for
attributes in §6.1.2. -/
def isReservedXmlName (pfx : Option String) (localName : String) : Bool :=
  match pfx with
  | some p => beginsWithXmlCI p
  | none => beginsWithXmlCI localName

/-- §6.1.4 Attribute Event: accessors `local-name`, `namespace-name`, `string-value`
("Set to the value of the attribute information item property [normalized value]"). -/
structure AttributeEvent where
  localName : String
  namespaceName : Option String
  stringValue : String
  deriving DecidableEq, Repr

/-- §6.1.4 Attribute Event constructor. -/
def AttributeEvent.ofII (a : AttrII) : AttributeEvent :=
  ⟨a.localName, a.namespaceName, a.normalizedValue⟩

/-- §6.1.4 `URI` accessor: "If ·namespace-name· is present, set to a string value of the
concatenation of the value of the ·namespace-name· accessor and the value of the ·local-name·
accessor. Otherwise if ·local-name· is ID, about, resource, parseType or type, set to a string
value of the concatenation of the ·RDF namespace IRI· and the value of the ·local-name·
accessor. Other non-namespaced ·local-name· accessor values are forbidden."  `none` = forbidden. -/
def AttributeEvent.uri? (a : AttributeEvent) : Option String :=
  match a.namespaceName with
  | some ns => some (ns ++ a.localName)
  | none =>
    if ["ID", "about", "resource", "parseType", "type"].contains a.localName then
      some (rdfNS ++ a.localName)
    else none

/-- §6.1.4 "applications MAY choose to warn when the unqualified form is seen". -/
def AttributeEvent.isUnqualified (a : AttributeEvent) : Bool := a.namespaceName.isNone

/-- §6.1.4 `URI-string-value`: "<", the escaped URI, ">". -/
def AttributeEvent.uriStringValue (a : AttributeEvent) : Option String :=
  a.uri?.map fun u => (Term.iri u).stringValue

/-- §6.1.2 attributes accessor, step 1: the `xml:lang` attribute, if any ("[namespace name]
property with the value "http://www.w3.org/XML/1998/namespace" and [local name] property value
"lang""). -/
def xmlLangOf (as : List AttrII) : Option String :=
  (as.find? fun a => a.namespaceName == some xmlNS && a.localName == "lang").map
    (·.normalizedValue)

/-- §6.1.2 attributes accessor, steps 2–3: remove `xml:lang`, then "All remaining reserved XML
Names", and turn the remaining attribute information items into Attribute Events. -/
def attributeEvents (as : List AttrII) : List AttributeEvent :=
  ((as.filter fun a => !(a.namespaceName == some xmlNS && a.localName == "lang")).filter
    fun a => !isReservedXmlName a.pfx a.localName).map AttributeEvent.ofII

/-- §6.1.2 Element Event, with accessors `local-name`, `namespace-name`, `children`,
`base-uri`, `attributes`, `language`, `li-counter` (initially 1) and `subject` (no initial
value).  `parent` is represented by the processing context (the parent's subject and
language are passed down).  `inScope` holds the in-scope namespaces, used only for XML
literals (7.2.17). -/
structure ElementEvent where
  localName : String
  namespaceName : Option String
  children : List Item
  baseUri : String
  attributes : List AttributeEvent
  language : String
  liCounter : Nat := 1
  subject : Option Term := none
  inScope : List (Option String × String) := []

/-- §6.1.2 `URI`: "the concatenation of the value of the namespace-name accessor and the value
of the local-name accessor" (an absent namespace name contributes the empty string). -/
def ElementEvent.uri (e : ElementEvent) : String :=
  e.namespaceName.getD "" ++ e.localName

/-- §6.1.2 `URI-string-value`. -/
def ElementEvent.uriStringValue (e : ElementEvent) : String := (Term.iri e.uri).stringValue

/-- Update in-scope namespaces with an element's declarations. -/
def updateInScope (parent : List (Option String × String)) (decls : List (Option String × String)) :
    List (Option String × String) :=
  decls ++ parent.filter fun p => !(decls.any fun d => d.1 == p.1)

/-- §6.1.2 Element Event constructor from an element information item, given the parent
event's `language` and in-scope namespaces. "language: Set from the ·attributes· as described
above. If no value is given from the attributes, the value is set to the value of the language
accessor on the parent event (either a Root Event or an Element Event), which may be the empty
string." -/
def ElementEvent.ofII (parentLang : String) (parentNs : List (Option String × String))
    (localName : String) (ns : Option String) (decls : List (Option String × String))
    (as : List AttrII) (base : String) (cs : List Item) : ElementEvent :=
  { localName := localName, namespaceName := ns, children := cs, baseUri := base,
    attributes := attributeEvents as, language := (xmlLangOf as).getD parentLang,
    inScope := updateInScope parentNs decls }

/-- §6.1.1 Root Event: `document-element`, `children`, `base-uri`, and `language` "Set to the
empty string". -/
structure RootEvent where
  documentElement : Option Item
  children : List Item
  baseUri : String
  language : String := ""

/-- §6.1.1 Root Event constructor. -/
def RootEvent.ofII (d : DocumentII) : RootEvent :=
  ⟨d.documentElement, d.children, d.baseURI, ""⟩

/-- Children of an element or document after the Infoset mapping (§6, §6.1.5): element
information items (not yet turned into events, so that the parent's language and the XML
literal case can be handled by the grammar) and text events. -/
inductive Child where
  | elem (pfx : Option String) (localName : String) (ns : Option String)
      (decls : List (Option String × String)) (attrs : List AttrII) (base : String)
      (children : List Item)
  /-- §6.1.5 Text Event, accessor `string-value`. -/
  | text (stringValue : String)

/-- §6 / §6.1.5 mapping of a [children] list to events: consecutive character items form one
Text Event; processing instructions, comments and the other unmapped items produce nothing;
elements with reserved XML names produce nothing.  "Consecutive" is read on the Infoset
[children] list, so a comment between two character runs separates two Text Events
(observation RDFXML-6). -/
def mapChildren : List Item → List Child
  | [] => []
  | .chars s :: rest =>
    match mapChildren rest with
    | .text t :: more =>
      -- merge only if the next mapped child came from directly adjacent characters
      match rest with
      | .chars _ :: _ => .text (s ++ t) :: more
      | _ => .text s :: .text t :: more
    | cs => .text s :: cs
  | .element p l n d as b cs :: rest =>
    if isReservedXmlName p l then mapChildren rest
    else .elem p l n d as b cs :: mapChildren rest
  | _ :: rest => mapChildren rest

/-! ## Section 6.2: Information Set mapping to an event sequence

"each information item is transformed as described above to generate a tree of events ...
Each element event is then replaced ... 1. The original element event 2. The value of the
children accessor recursively transformed ... 3. An end element event".  The grammar of
section 7 is executed on the tree (`Child`) form; `EventSeq` is the flat form and
`flatten_element` states the replacement rule. -/

/-- One symbol of the flat event sequence (attributes travel inside the start event). -/
inductive Ev where
  | root (baseUri : String)
  | start (uri : String) (attributes : List AttributeEvent) (language : String)
  | endElement
  | text (s : String)
  deriving Repr

mutual
/-- Flat event sequence of one item (fields as in §6.1.2, language inherited). -/
def Item.events (lang : String) : Item → List Ev
  | .element p l n _ as _ cs =>
    if isReservedXmlName p l then []
    else
      let lang' := (xmlLangOf as).getD lang
      [.start (n.getD "" ++ l) (attributeEvents as) lang'] ++ Items.events lang' cs ++
        [.endElement]
  | .chars s => [.text s]
  | _ => []
/-- Flat event sequence of a children list. -/
def Items.events (lang : String) : List Item → List Ev
  | [] => []
  | i :: is => Item.events lang i ++ Items.events lang is
end

/-- §6.2 replacement rule: an element event followed by its transformed children and an end
element event. -/
theorem flatten_element (lang : String) (p : Option String) (l : String) (n : Option String)
    (d : List (Option String × String)) (as : List AttrII) (b : String) (cs : List Item)
    (h : isReservedXmlName p l = false) :
    Item.events lang (.element p l n d as b cs) =
      [.start (n.getD "" ++ l) (attributeEvents as) ((xmlLangOf as).getD lang)] ++
        Items.events ((xmlLangOf as).getD lang) cs ++ [.endElement] := by
  simp [Item.events, h]

/-- §6.2 for a whole document: the root event followed by the document's children. -/
def DocumentII.events (d : DocumentII) : List Ev := .root d.baseURI :: Items.events "" d.children

end Owl2Verify.SemWeb.Full.RdfXml
