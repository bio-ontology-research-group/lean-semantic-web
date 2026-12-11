/-
RDFa Core 1.1 - Third Edition (W3C Recommendation 17 March 2015),
https://www.w3.org/TR/rdfa-core/ : complete Lean translation, part 1.

This part covers: the RDF data model used by the processing rules (resources, literals,
triples), the abstract DOM tree the processor reads, the host-language parameters, the
attributes of section 5, white space (5.2), the CURIE syntax of section 6, the term syntax of
7.4.3, and the CURIE / IRI / term processing of section 7.4 (IRI, SafeCURIEorCURIEorIRI,
TERMorCURIEorAbsIRI(s)), together with the CURIE datatypes of appendix A.

Everything is executable. Character strings are `List Char` (`Str`): the kernel evaluates
operations on character lists cheaply, whereas every character of a `String` has to be decoded
from UTF-8 first, which made the example checks too expensive. String literals are written
`cs% "..."`, a macro that expands to a list of character literals.
-/

namespace Owl2Verify.SemWeb.Full.Rdfa

/-- Character strings of the model. -/
abbrev Str := List Char

/-- `cs% "abc"` is the character list `['a', 'b', 'c']` (expanded at elaboration time). -/
syntax "cs%" str : term

open Lean in
macro_rules
  | `(cs% $s:str) => do
    let elems : Array (TSyntax `term) := s.getString.toList.toArray.map fun c => ⟨Syntax.mkCharLit c⟩
    `(([$elems,*] : List Char))

/-! ## RDF data model (section 3, used throughout 7.5) -/

/-- §3.3 "IRI references". IRIs are represented by their character string. -/
abbrev IRI := Str

/-- §7.4.5 "Referencing Blank Nodes". Blank nodes named explicitly in a CURIE (`_:x`) and
blank nodes "created automatically (e.g., as a result of chaining)" live in disjoint
constructors, so the requirement "no bnode created automatically ... has a name that
collides with a bnode that is defined by explicit reference in a CURIE" holds by
construction. `named ""` is the bnode written `_:` ("As a special case, _: is also a valid
reference for one specific bnode"). -/
inductive BNode where
  | named (label : Str)
  | gen (n : Nat)
  deriving DecidableEq, Repr

/-- §7.5 Note: "In this section the term 'resource' is used to mean 'IRI or bnode'." -/
inductive Resource where
  | iri (i : IRI)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

/-- §3.4 "Plain Literals" (optionally with a language tag) and §3.5 "Typed Literals".
XML literals (§7.5 step 11) are typed literals with datatype `rdf:XMLLiteral`. -/
inductive Literal where
  | plain (lex : Str) (lang : Option Str)
  | typed (lex : Str) (datatype : IRI)
  deriving DecidableEq, Repr

/-- An RDF term: a resource or a literal (literals occur only in object position). -/
inductive Term where
  | res (r : Resource)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- §3.2 "Triples". The predicate is a `Resource`: the Sequence can produce a bnode
predicate when a CURIE such as `_:p` is used in `@rel`/`@rev`/`@property`
(see Observations in the coverage file). -/
structure Triple where
  s : Resource
  p : Resource
  o : Term
  deriving DecidableEq, Repr

/-- §3.7 "Graphs": a graph is represented as a list of triples, read as a set. -/
abbrev Graph := List Triple

def Resource.toTerm (r : Resource) : Term := .res r

/-- Set equality of two graphs (as finite sets of triples). -/
def Graph.sameSet (g h : Graph) : Bool := g.all (fun t => h.contains t) && h.all (fun t => g.contains t)

/-! ### Vocabulary IRIs used by the specification -/

def rdfNS : IRI := cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfaNS : IRI := (cs% "http://www.w3.org/ns/rdfa#")
def rdfType : IRI := (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")
def rdfFirst : IRI := (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#first")
def rdfRest : IRI := (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest")
def rdfNil : IRI := (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil")
/-- §7.5 step 11: "XMLLiteral in the vocabulary http://www.w3.org/1999/02/22-rdf-syntax-ns#". -/
def rdfXMLLiteral : IRI := (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral")
/-- §7.5 step 2: "http://www.w3.org/ns/rdfa#usesVocabulary". -/
def rdfaUsesVocabulary : IRI := (cs% "http://www.w3.org/ns/rdfa#usesVocabulary")
/-- §6: "in RDFa the 'default prefix' mapping is http://www.w3.org/1999/xhtml/vocab#". -/
def xhvNS : IRI := (cs% "http://www.w3.org/1999/xhtml/vocab#")

/-! ## Abstract DOM (section 7.1: "starting at the document object, and then visiting each of
its child elements in turn, in document order") -/

/-- The attributes of an element, in document order. Attribute names are qualified names as
written (`about`, `xml:lang`, `xmlns:foaf`, ...). -/
abbrev Attrs := List (Str × Str)

/-- Look up an attribute value (first occurrence). -/
def Attrs.get? (as : Attrs) (n : Str) : Option Str :=
  match as.find? (fun p => p.1 == n) with
  | some p => some p.2
  | none => none

/-- Attribute presence. -/
def Attrs.has (as : Attrs) (n : Str) : Bool := (as.get? n).isSome

/-- A DOM node: an element with attributes and children, or a text node. Other node kinds
(comments, processing instructions) carry no RDFa and are not modelled. -/
inductive Node where
  | element (name : Str) (attrs : Attrs) (children : List Node)
  | text (s : Str)
  deriving Repr

mutual
/-- §7.5 step 11: "a string created by concatenating the value of all descendant text nodes,
of the current element in turn" (document order). -/
def Node.textContent : Node → Str
  | .text s => s
  | .element _ _ cs => Node.textContentList cs

def Node.textContentList : List Node → Str
  | [] => []
  | n :: ns => Node.textContent n ++ Node.textContentList ns
end

/-! ## Characters, white space and names -/

/-- Membership of a character in a code point range. -/
def inRange (c : Char) (lo hi : Nat) : Bool := decide (lo ≤ c.toNat) && decide (c.toNat ≤ hi)

/-- §5.2: `whitespace ::= (#x20 | #x9 | #xD | #xA)+`. -/
def isWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Tokeniser for white space separated lists, accumulating the current token reversed. -/
def splitWSAux : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | c :: cs, cur =>
    if isWS c then (if cur.isEmpty then splitWSAux cs [] else cur.reverse :: splitWSAux cs [])
    else splitWSAux cs (c :: cur)

/-- §5.2: "When attributes accept a white space separated list of tokens, an RDFa Processor
MUST ignore any leading or trailing white space." -/
def wsTokens (s : Str) : List Str := splitWSAux s []

/-- XML 1.0 (Fifth Edition) production [4] `NameStartChar` (the default for the character
class parameter; RDFa cites XML 1.0 4th edition, whose class tables differ). -/
def xmlNameStartChar (c : Char) : Bool :=
  c == ':' || inRange c 0x41 0x5A || c == '_' || inRange c 0x61 0x7A ||
  inRange c 0xC0 0xD6 || inRange c 0xD8 0xF6 || inRange c 0xF8 0x2FF ||
  inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF || inRange c 0x200C 0x200D ||
  inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF || inRange c 0x3001 0xD7FF ||
  inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD || inRange c 0x10000 0xEFFFF

/-- XML 1.0 (Fifth Edition) production [4a] `NameChar`. -/
def xmlNameChar (c : Char) : Bool :=
  xmlNameStartChar c || c == '-' || c == '.' || inRange c 0x30 0x39 || c.toNat == 0xB7 ||
  inRange c 0x300 0x36F || inRange c 0x203F 0x2040

/-- RFC 3986/3987 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def isSchemeChars : List Char → Bool
  | [] => false
  | c :: cs => (inRange c 0x41 0x5A || inRange c 0x61 0x7A) &&
      cs.all (fun d => inRange d 0x41 0x5A || inRange d 0x61 0x7A || inRange d 0x30 0x39 ||
        d == '+' || d == '-' || d == '.')

/-- Split at the first colon: `(before, after)`. -/
def splitFirstColon : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == ':' then some ([], cs)
    else match splitFirstColon cs with
      | some (a, b) => some (c :: a, b)
      | none => none

/-- Default absolute-IRI test (a parameter of the model): a scheme followed by `:` and no
white space. RFC 3987 `absolute-IRI` in full is delegated (see `Host.isAbsIRI`). -/
def defaultIsAbsIRI (s : Str) : Bool :=
  match splitFirstColon s with
  | some (sch, rest) => isSchemeChars sch && !(rest.any isWS)
  | none => false

/-- Default test for the CURIE `reference` production (a parameter of the model). The
normative production is RFC 3987 `( ipath-absolute / ipath-rootless / ipath-empty )
[ "?" iquery ] [ "#" ifragment ]`; this default follows the informative XML Schema pattern of
appendix A.1, `(/[^\s/][^\s]*|[^\s/][^\s]*|[^\s]?)`: no white space, and not starting with `//`. -/
def defaultIsIReference (s : Str) : Bool :=
  match s with
  | [] => true
  | '/' :: '/' :: _ => false
  | l => !(l.any isWS)

/-- Default test for "syntactically valid IRI" (§6: "the result of expanding a CURIE MUST be a
syntactically valid IRI"), a parameter of the model. RFC 3987 `IRI-reference` is approximated by:
no control or space character and none of `<>"{}|\^` and the backquote, and every `%` is
followed by two hexadecimal digits. The full RFC 3987 grammar is delegated. -/
def isHexDigit (c : Char) : Bool := inRange c 0x30 0x39 || inRange c 0x41 0x46 || inRange c 0x61 0x66

def percentOk : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => isHexDigit a && isHexDigit b && percentOk rest
  | '%' :: _ => false
  | _ :: rest => percentOk rest

def iriBadChar (c : Char) : Bool :=
  c.toNat ≤ 0x20 || c.toNat == 0x7F || c == '<' || c == '>' || c == '"' || c == '{' || c == '}' ||
  c == '|' || c == '\\' || c == '^' || c == '`'

def defaultIsIRI (s : Str) : Bool := !(s.any iriBadChar) && percentOk s

/-! ## Host language parameters (sections 4.2, 4.3, 7.2, 7.5, 9) -/

/-- The Host Language extensions of HTML+RDFa 1.1 §3.1 and XHTML+RDFa 1.1 §3, as switches
read by the Sequence (all `false` for the generic XML+RDFa host of RDFa Core §4.3). -/
structure HostRules where
  /-- HTML+RDFa §3.1 / XHTML+RDFa §3, steps 5 and 6: "if no IRI is provided by a resource
  attribute ..., then first check to see if the element is the head or body element. If it is,
  then set new subject to parent object." -/
  headBody : Bool := false
  /-- HTML+RDFa §3.1, immediately after step 4: with @property and @rel/@rev on one element, the
  non-CURIE and non-URI @rel and @rev values are ignored; an emptied attribute counts as absent. -/
  relRevFilter : Bool := false
  /-- HTML+RDFa §3.1, step 11: the HTML5 @datetime attribute (and the `time` element's text). -/
  datetime : Bool := false
  /-- HTML+RDFa §3.1, step 11: `@datatype` evaluating to `rdf:HTML` gives an HTML literal. -/
  htmlLiteral : Bool := false
  /-- HTML+RDFa §3.1, step 3: the `rdfa:PrefixRedefinition` warning. -/
  prefixRedefinition : Bool := false
  /-- HTML+RDFa §5.1/§5.2: attribute names starting `xmlns:` are matched case-insensitively. -/
  xmlnsCaseInsensitive : Bool := false

/-- Everything the specification delegates to the Host Language or to other specifications.
Each field is a parameter of the translation; the defaults are documented choices, not
claims about the delegated specifications. -/
structure Host where
  /-- §7.4: "any relative IRIs MUST be resolved relative to the base IRI, using the algorithm
  defined in section 6.5 of RFC 3987". Arguments: base, reference. PARAMETER. -/
  resolve : IRI → Str → IRI
  /-- "absolute IRI" test for TERMorCURIEorAbsIRI (RFC 3987 `absolute-IRI`). PARAMETER. -/
  isAbsIRI : Str → Bool := defaultIsAbsIRI
  /-- The CURIE `reference` production (RFC 3987). PARAMETER. -/
  isIReference : Str → Bool := defaultIsIReference
  /-- XML `NameStartChar` class (Unicode table). PARAMETER. -/
  nameStartChar : Char → Bool := xmlNameStartChar
  /-- XML `NameChar` class (Unicode table). PARAMETER. -/
  nameChar : Char → Bool := xmlNameChar
  /-- Lower-casing used for prefixes (§7.5 step 3, §9) and case-insensitive comparisons
  (§6, §7.4.3). PARAMETER (default: ASCII `Char.toLower`). -/
  toLower : Char → Char := Char.toLower
  /-- §7.5 step 4: "The current element is also parsed for any language information"
  (Host Language mechanism, e.g. `@xml:lang`). `none`: no language information;
  `some none`: language reset (e.g. `xml:lang=""`); `some (some t)`: tag `t`. PARAMETER. -/
  language : Attrs → Option (Option Str) :=
    fun as => match as.get? (cs% "xml:lang") with
      | some v => some (if v.isEmpty then none else some v)
      | none => none
  /-- Language tag well-formedness check (BCP 47). PARAMETER. -/
  validLang : Str → Bool := fun _ => true
  /-- §7.5 step 11, XML literal: "serializing to text, all nodes that are descendants of the
  current element ... as defined in Exclusive XML Canonicalization Version 1.0". Arguments: the
  in-scope XML namespace declarations, the children. PARAMETER. -/
  xmlLiteral : Attrs → List Node → Str
  /-- §7.5 step 3: "RDFa Processors SHOULD also permit the definition of mappings via @xmlns". -/
  supportsXmlns : Bool := true
  /-- §7.5 initial context: "the list of IRI mappings is empty (or a list defined in the
  initial context of the Host Language)". -/
  initPrefixes : List (Str × IRI) := []
  /-- §7.5 initial context: "term mappings is set to null (or a list defined in the initial
  context of the Host Language)". -/
  initTerms : List (Str × IRI) := []
  /-- §7.5 initial context: "default vocabulary is set to null (or an IRI defined in the
  initial context of the Host Language)"; also the value `@vocab=""` resets to (step 2). -/
  initVocab : Option IRI := none
  /-- §6: "the mapping to use with the default prefix is the current default prefix mapping",
  which RDFa fixes to `http://www.w3.org/1999/xhtml/vocab#`. -/
  defaultPrefix : Option IRI := some xhvNS
  /-- Host-specific base change (e.g. §4.3 "The base can be set using the @xml:base
  attribute"). The Sequence itself never changes the base; this hook is applied when an
  element is entered. PARAMETER (default: no change). -/
  updateBase : IRI → Attrs → IRI := fun b _ => b
  /-- Host Language extensions (HTML+RDFa, XHTML+RDFa). PARAMETER (default: none). -/
  rules : HostRules := {}
  /-- HTML+RDFa §3.1: "serializing all child nodes to text" for an `rdf:HTML` literal (HTML
  fragment serialisation of another specification). PARAMETER. -/
  htmlSerialize : List Node → Str := fun _ => []
  /-- §6: "syntactically valid IRI" (RFC 3987). PARAMETER. -/
  isIRI : Str → Bool := defaultIsIRI
  /-- §4.2: "When a Host Language does not use the attributes in 'no namespace', they MUST be
  referenced via the XHTML Namespace". `true`: an attribute `p:name` whose prefix is bound to
  `http://www.w3.org/1999/xhtml` is read as `name`. PARAMETER. -/
  xhtmlNamespaceAttrs : Bool := false
  /-- §7.6: the host-language conformance check that yields `rdfa:DocumentError` ("MUST be
  generated when the document fails to be fully processed as a result of non-conformant Host
  Language markup"): descriptions of the problems found in the tree. PARAMETER (default: none). -/
  documentErrors : Node → List Str := fun _ => []

/-! ## Names: NCName, prefix and term (sections 5, 6, 7.4.3) -/

/-- `NCNameStartChar` = `NameStartChar - ':'`. -/
def Host.ncStart (h : Host) (c : Char) : Bool := h.nameStartChar c && c != ':'
/-- `NCNameChar` = `NameChar - ':'`. -/
def Host.ncChar (h : Host) (c : Char) : Bool := h.nameChar c && c != ':'

/-- XML Namespaces `NCName`; §6 `prefix ::= NCName`. -/
def Host.isNCName (h : Host) : List Char → Bool
  | [] => false
  | c :: cs => h.ncStart c && cs.all h.ncChar

/-- §7.4.3 `term ::= NCNameStartChar termChar*`, `termChar ::= ( NameChar - ':' ) | '/'`. -/
def Host.isTermChars (h : Host) : List Char → Bool
  | [] => false
  | c :: cs => h.ncStart c && cs.all (fun d => h.ncChar d || d == '/')

def Host.isTerm (h : Host) (s : Str) : Bool := h.isTermChars s

/-- Lower-case a string with the host's lower-casing. -/
def Host.lower (h : Host) (s : Str) : Str := s.map h.toLower

/-! ## Attributes (section 5) and roles (5.1) -/

/-- §5: the RDFa attributes. -/
inductive RdfaAttr where
  | about | content | datatype | href | inlist | prefix | property | rel | resource | rev
  | src | typeof | vocab
  deriving DecidableEq, Repr

/-- The attribute name as written in markup. -/
def RdfaAttr.name : RdfaAttr → Str
  | .about => (cs% "about") | .content => (cs% "content") | .datatype => (cs% "datatype") | .href => (cs% "href")
  | .inlist => (cs% "inlist") | .prefix => (cs% "prefix") | .property => (cs% "property") | .rel => (cs% "rel")
  | .resource => (cs% "resource") | .rev => (cs% "rev") | .src => (cs% "src") | .typeof => (cs% "typeof")
  | .vocab => (cs% "vocab")

/-- §5 / §7.4.4 / appendix A: the value datatypes of the attributes. -/
inductive ValueType where
  | safeCurieOrCurieOrIRI
  | cdata
  | termOrCurieOrAbsIRI
  | termOrCurieOrAbsIRIs
  | iri
  | ignored
  | prefixList
  deriving DecidableEq, Repr

/-- §5 and §7.4.4: the datatype of each attribute ("@about and @resource support the datatype
SafeCURIEorCURIEorIRI", "@href and @src ... support only an IRI", "@vocab supports an IRI",
"@datatype supports ... TERMorCURIEorAbsIRI", "@property, @typeof, @rel, and @rev support
... TERMorCURIEorAbsIRIs", "@content: a CDATA string", "@inlist: The value of this attribute
MUST be ignored", "@prefix: a white space separated list of prefix-name IRI pairs"). -/
def RdfaAttr.valueType : RdfaAttr → ValueType
  | .about => .safeCurieOrCurieOrIRI | .resource => .safeCurieOrCurieOrIRI
  | .content => .cdata | .datatype => .termOrCurieOrAbsIRI
  | .href => .iri | .src => .iri | .vocab => .iri
  | .inlist => .ignored | .prefix => .prefixList
  | .property => .termOrCurieOrAbsIRIs | .rel => .termOrCurieOrAbsIRIs
  | .rev => .termOrCurieOrAbsIRIs | .typeof => .termOrCurieOrAbsIRIs

/-- §5: "href (optional)", "src (optional)": attributes a Host Language need not support. -/
def RdfaAttr.optional : RdfaAttr → Bool
  | .href => true | .src => true | _ => false

/-- §5.1 Roles of attributes. -/
inductive Role where
  | syntax | subject | predicate | resource | literal | macro
  deriving DecidableEq, Repr

/-- §5.1: "Syntax attributes: @prefix, @vocab. Subject attributes: @about. Predicate
attributes: @property, @rel, @rev. Resource attributes: @resource, @href, @src. Literal
attributes: @datatype, @content, @xml:lang or @lang. Macro attributes: @typeof, @inlist."
(`@xml:lang`/`@lang` are Host Language attributes, see `Host.language`.) -/
def RdfaAttr.role : RdfaAttr → Role
  | .prefix => .syntax | .vocab => .syntax | .about => .subject
  | .property => .predicate | .rel => .predicate | .rev => .predicate
  | .resource => .resource | .href => .resource | .src => .resource
  | .datatype => .literal | .content => .literal
  | .typeof => .macro | .inlist => .macro

/-! ## Processor graph messages (section 7.6, appendix B.2) -/

/-- §7.6.2 / B.2: the processor graph classes defined by the RDFa Vocabulary. -/
inductive PGClass where
  | pgClass | Error | Warning | Info | DocumentError | VocabReferenceError | UnresolvedTerm
  | UnresolvedCURIE
  /-- HTML+RDFa §3.1 (and the live RDFa vocabulary): "a prefix ... is redefined" -/
  | PrefixRedefinition
  deriving DecidableEq, Repr

/-- The IRI of a processor graph class (`rdfa:` namespace). -/
def PGClass.iri : PGClass → IRI
  | .pgClass => rdfaNS ++ (cs% "PGClass") | .Error => rdfaNS ++ (cs% "Error")
  | .Warning => rdfaNS ++ (cs% "Warning") | .Info => rdfaNS ++ (cs% "Info")
  | .DocumentError => rdfaNS ++ (cs% "DocumentError")
  | .VocabReferenceError => rdfaNS ++ (cs% "VocabReferenceError")
  | .UnresolvedTerm => rdfaNS ++ (cs% "UnresolvedTerm")
  | .UnresolvedCURIE => rdfaNS ++ (cs% "UnresolvedCURIE")
  | .PrefixRedefinition => rdfaNS ++ (cs% "PrefixRedefinition")

/-- A processor status message: its class, a "short, human readable but implementation
dependent description", and the offending value (used as `rdfa:context` information). -/
structure Message where
  cls : PGClass
  description : Str
  context : Str
  deriving DecidableEq, Repr

/-! ## CURIE syntax (section 6) -/

/-- §6 `curie ::= [ [ prefix ] ':' ] reference`. `pfx = none`: neither prefix nor colon
(uses the 'no prefix' mapping); `pfx = some ""`: colon without prefix (default prefix). -/
structure CurieSyn where
  pfx : Option Str
  reference : Str
  deriving DecidableEq, Repr

/-- Parse the `curie` production. The grammar is ambiguous for values containing a colon
(an RFC 3987 `ipath-rootless` may itself contain `:`); the reading with a prefix is preferred
when the text before the first colon is empty or an NCName. -/
def parseCurie (h : Host) (s : Str) : Option CurieSyn :=
  match splitFirstColon s with
  | some (p, r) =>
    if (p.isEmpty || h.isNCName p) && h.isIReference r then
      some ⟨some p, r⟩
    else if h.isIReference s then some ⟨none, s⟩ else none
  | none => if h.isIReference s then some ⟨none, s⟩ else none

/-- §6 `safe_curie ::= '[' [ [ prefix ] ':' ] reference ']'`: the bracketed content. -/
def safeCurieInner (s : Str) : Option Str :=
  match s with
  | '[' :: rest =>
    match rest.reverse with
    | ']' :: midRev => some midRev.reverse
    | _ => none
  | _ => none

/-- §6 "In normal evaluation of CURIEs the following context information would need to be
provided": prefix mappings (the in-scope `@prefix` declarations; keys stored lower-case),
the default prefix mapping, (no 'no prefix' mapping in RDFa), and the base against which
results are resolved (§7.4). The `_` prefix is handled by `evalCurie`. -/
structure CurieEnv where
  mappings : List (Str × IRI)
  defaultPrefix : Option IRI
  base : IRI

/-- Result of evaluating a CURIE. -/
inductive CurieOutcome where
  | resolved (r : Resource)
  /-- non-empty prefix with no in-scope mapping: "the value is not a CURIE" -/
  | unboundPrefix (p : Str)
  /-- not a CURIE for any other reason (syntax, no prefix, no default prefix mapping) -/
  | notCurie
  deriving DecidableEq, Repr

/-- §6 "The rules for determining that IRI are":
- empty prefix: "the IRI is obtained by taking the current default prefix mapping and
  concatenating it with the reference. If there is no current default prefix mapping, then
  this is not a valid CURIE and MUST be ignored";
- `_` prefix: a blank node ("used to generate unique identifiers"; "A Conforming RDFa
  Processor MUST ignore any definition of a mapping for the '_' prefix");
- non-empty prefix with an in-scope mapping "(when compared case-insensitively)": the mapping
  concatenated with the reference;
- "Finally, if there is no in-scope mapping for prefix, then the value is not a CURIE";
- no prefix and no colon: "This specification does not define a 'no prefix' mapping".
Results that are relative IRIs are resolved against the base (§7.4: "all IRIs must be
resolved relative to base before being used to create triples"). §6: "The expansion of a CURIE
MUST be a syntactically valid IRI": an expansion that fails `Host.isIRI` makes the value not a
CURIE. -/
def evalCurie (h : Host) (env : CurieEnv) (s : Str) : CurieOutcome :=
  match parseCurie h s with
  | none => .notCurie
  | some ⟨none, _⟩ => .notCurie
  | some ⟨some p, r⟩ =>
    if p.isEmpty then
      match env.defaultPrefix with
      | some d => if h.isIRI (d ++ r) then .resolved (.iri (h.resolve env.base (d ++ r))) else .notCurie
      | none => .notCurie
    else if h.lower p == cs% "_" then .resolved (.bnode (.named r))
    else
      match env.mappings.lookup (h.lower p) with
      | some v => if h.isIRI (v ++ r) then .resolved (.iri (h.resolve env.base (v ++ r))) else .notCurie
      | none => .unboundPrefix p

/-- The warning of §7.6: "A rdfa:Warning MUST be generated when a CURIE prefix fails to be
resolved." -/
def warnCurie (s : Str) : Message :=
  ⟨.UnresolvedCURIE, (cs% "CURIE prefix could not be resolved"), s⟩

/-- The warning of §7.6: "A rdfa:Warning MUST be generated when a Term fails to be
resolved." -/
def warnTerm (s : Str) : Message :=
  ⟨.UnresolvedTerm, (cs% "Term could not be resolved"), s⟩

/-! ## CURIE and IRI processing (section 7.4) -/

/-- §7.4 datatype "IRI": "The content is an IRI, and is used as such" (resolved against the
base: "any relative IRIs MUST be resolved relative to the base IRI"). -/
def evalIRI (h : Host) (base : IRI) (s : Str) : Resource := .iri (h.resolve base s)

/-- §7.4 datatype SafeCURIEorCURIEorIRI:
- "When the value is surrounded by square brackets, then the content within the brackets is
  evaluated as a CURIE according to the CURIE Syntax Definition. If it is not a valid CURIE,
  the value MUST be ignored."
- "Otherwise, the value is evaluated as a CURIE. If it is a valid CURIE, the resulting IRI is
  used; otherwise, the value is processed as an IRI."
Returns the resource (or `none` when ignored) and any processor warnings. -/
def evalSafeCurieOrCurieOrIRI (h : Host) (env : CurieEnv) (s : Str) :
    Option Resource × List Message :=
  match safeCurieInner s with
  | some inner =>
    match evalCurie h env inner with
    | .resolved r => (some r, [])
    | .unboundPrefix _ => (none, [warnCurie s])
    | .notCurie => (none, [])
  | none =>
    match evalCurie h env s with
    | .resolved r => (some r, [])
    | _ => (some (evalIRI h env.base s), [])

/-- The term environment of §7.4.3: the local default vocabulary and the local term mappings. -/
structure TermEnv where
  vocab : Option IRI
  terms : List (Str × IRI)

/-- §7.4.3 "General Use of Terms in Attributes":
- "If there is a local default vocabulary the IRI is obtained by concatenating that value and
  the term."
- "Otherwise, check if the term matches an item in the list of local term mappings. First
  compare against the list case-sensitively, and if there is no match then compare
  case-insensitively. If there is a match, use the associated IRI."
- "Otherwise, the term has no associated IRI and MUST be ignored." -/
def evalTerm (h : Host) (te : TermEnv) (t : Str) : Option IRI :=
  match te.vocab with
  | some v => some (v ++ t)
  | none =>
    match te.terms.lookup t with
    | some i => some i
    | none =>
      match te.terms.find? (fun kv => h.lower kv.1 == h.lower t) with
      | some kv => some kv.2
      | none => none

/-- §7.4 datatype TERMorCURIEorAbsIRI:
- "If the value is a term then it is evaluated as a term according to General Use of Terms
  in Attributes. Note that this step may mean that the value is to be ignored."
- "If the value is a valid CURIE, then the resulting IRI is used."
- "If the value is an absolute IRI, that value is used."
- "Otherwise, the value is ignored." -/
def evalTermOrCurieOrAbsIRI (h : Host) (env : CurieEnv) (te : TermEnv) (s : Str) :
    Option Resource × List Message :=
  if h.isTerm s then
    match evalTerm h te s with
    | some i => (some (.iri i), [])
    | none => (none, [warnTerm s])
  else
    match evalCurie h env s with
    | .resolved r => (some r, [])
    | .unboundPrefix _ => if h.isAbsIRI s then (some (.iri s), []) else (none, [warnCurie s])
    | .notCurie => if h.isAbsIRI s then (some (.iri s), []) else (none, [])

/-- §7.4.4 datatype TERMorCURIEorAbsIRIs: a white space separated list of
TERMorCURIEorAbsIRI values; ignored values are dropped ("it is possible for all values in an
attribute to be ignored. When that happens, the attribute MUST be treated as if it were
empty"). -/
def evalTermOrCurieOrAbsIRIs (h : Host) (env : CurieEnv) (te : TermEnv) (s : Str) :
    List Resource × List Message :=
  (wsTokens s).foldl (fun acc tok =>
    let (r, ms) := evalTermOrCurieOrAbsIRI h env te tok
    (match r with | some x => acc.1 ++ [x] | none => acc.1, acc.2 ++ ms)) ([], [])

/-! ## Prefix mappings (section 5 `@prefix`, §7.5 step 3) -/

/-- §5 `@prefix`: "a white space separated list of prefix-name IRI pairs of the form
`NCName ':' ' '+ xsd:anyURI`", "evaluated from beginning to end". A token that is not of the
form `NCName:` followed by a further token is skipped. Prefixes are lower-cased ("the value
to be mapped MUST be converted to lower case"); the IRI is "not processed in any way". -/
def parsePrefixTokens (h : Host) : List Str → List (Str × IRI)
  | [] => []
  | [_] => []
  | t :: u :: rest =>
    match t.reverse with
    | ':' :: pRev =>
      if h.isNCName pRev.reverse then (h.lower pRev.reverse, u) :: parsePrefixTokens h rest
      else parsePrefixTokens h (u :: rest)
    | _ => parsePrefixTokens h (u :: rest)

def parsePrefixAttr (h : Host) (v : Str) : List (Str × IRI) := parsePrefixTokens h (wsTokens v)

/-- §7.5 step 3, `@xmlns`: "the value to be mapped is set by the XML namespace prefix, and
the value to map is the value of the attribute". Attributes named `xmlns:p`. -/
def xmlnsMappings (h : Host) (as : Attrs) : List (Str × IRI) :=
  as.filterMap (fun kv =>
    match splitFirstColon kv.1 with
    | some (x, p) => if (x == cs% "xmlns" || (h.rules.xmlnsCaseInsensitive && h.lower x == cs% "xmlns")) && h.isNCName p
        then some (h.lower p, kv.2) else none
    | none => none)

/-- Add one mapping: "an IRI mapping will simply overwrite any current mapping in the list
that has the same name"; §6: "MUST ignore any definition of a mapping for the '_' prefix". -/
def addMapping (ms : List (Str × IRI)) (kv : Str × IRI) : List (Str × IRI) :=
  if kv.1 == cs% "_" then ms else kv :: ms.filter (fun m => m.1 != kv.1)

/-! ## CURIE datatypes (appendix A): lexical membership tests -/

/-- Appendix A: "CURIE: A single curie". -/
def isCURIE (h : Host) (s : Str) : Bool := (parseCurie h s).isSome
/-- Appendix A: "SafeCURIE: A single safe_curie". -/
def isSafeCURIE (h : Host) (s : Str) : Bool :=
  match safeCurieInner s with | some i => isCURIE h i | none => false
/-- Appendix A: "CURIEorIRI: A CURIE or an IRI" (`isIRI` is the IRI-reference test, a parameter). -/
def isCURIEorIRI (h : Host) (isIRI : Str → Bool) (s : Str) : Bool := isCURIE h s || isIRI s
/-- Appendix A: "SafeCURIEorCURIEorIRI: A single SafeCURIE or CURIEorIRI". -/
def isSafeCURIEorCURIEorIRI (h : Host) (isIRI : Str → Bool) (s : Str) : Bool :=
  isSafeCURIE h s || isCURIEorIRI h isIRI s
/-- Appendix A: "TERM: A single term". -/
def isTERM (h : Host) (s : Str) : Bool := h.isTerm s
/-- Appendix A: "TERMorCURIEorAbsIRI: A TERM or a CURIEorIRI" (the informative schema has
AbsIRI instead of IRI; we follow §7.4: TERM, CURIE or absolute IRI). -/
def isTERMorCURIEorAbsIRI (h : Host) (s : Str) : Bool := isTERM h s || isCURIE h s || h.isAbsIRI s
/-- The list datatypes of appendix A: a white space separated list of items. -/
def isListOf (p : Str → Bool) (s : Str) : Bool := (wsTokens s).all p
def isCURIEs (h : Host) := isListOf (isCURIE h)
def isCURIEorIRIs (h : Host) (isIRI : Str → Bool) := isListOf (isCURIEorIRI h isIRI)
def isSafeCURIEorCURIEorIRIs (h : Host) (isIRI : Str → Bool) := isListOf (isSafeCURIEorCURIEorIRI h isIRI)
def isTERMorCURIEorAbsIRIs (h : Host) := isListOf (isTERMorCURIEorAbsIRI h)

end Owl2Verify.SemWeb.Full.Rdfa
