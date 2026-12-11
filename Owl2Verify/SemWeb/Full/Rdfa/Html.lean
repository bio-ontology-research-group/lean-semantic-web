/-
HTML+RDFa 1.1 (Second Edition, W3C Recommendation 17 March 2015,
https://www.w3.org/TR/html-rdfa/) and XHTML+RDFa 1.1 (Third Edition,
https://www.w3.org/TR/xhtml-rdfa/): the Host Language rules layered on RDFa Core.

Covered: §3.1 "Additional RDFa Processing Rules" (no default vocabulary, the additional initial
context, the `base` element and `@xml:base`, `@lang`/`@xml:lang`, selection of the processing
rules by media type, DOCTYPE and `@version`, the `rdfa:PrefixRedefinition` warning, the @rel/@rev
filter, the head/body rule, `@datetime` and the `time` element, `rdf:HTML` literals, property
copying), §3.3 (language), §3.4 (XML literals that preserve namespaces), §3.5 (property copying,
translated in `Expansion.lean`), §4 (the syntax extension rules that concern `link` and `meta`),
§5 (`@xmlns:` backward compatibility, including the DOM Level 2 and infoset extraction
algorithms), and the XHTML+RDFa 1.1 §2.1/§3/§5 facts.

The XML Schema and DTD modules of XHTML+RDFa (its Appendices A and B) and the HTML5 parsing
algorithm are other specifications and are not translated.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Expansion
import Owl2Verify.SemWeb.Full.Rdfa.Rfc3987

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## Serialisation of XML literals with namespace preservation (HTML+RDFa §3.4) -/

/-- Escape text content as in Canonical XML: `&`, `<`, `>` and CR. -/
def escText : Str → Str
  | [] => []
  | c :: cs =>
    (if c == '&' then cs% "&amp;" else if c == '<' then cs% "&lt;" else if c == '>' then cs% "&gt;"
     else if c == '\r' then cs% "&#xD;" else [c]) ++ escText cs

/-- Escape an attribute value as in Canonical XML: `&`, `<`, `"`, TAB, LF and CR. -/
def escAttr : Str → Str
  | [] => []
  | c :: cs =>
    (if c == '&' then cs% "&amp;" else if c == '<' then cs% "&lt;" else if c == '"' then cs% "&quot;"
     else if c == '\t' then cs% "&#x9;" else if c == '\n' then cs% "&#xA;"
     else if c == '\r' then cs% "&#xD;" else [c]) ++ escAttr cs

/-- Lexicographic order on character lists (by code point). -/
def lexLt : Str → Str → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a.toNat < b.toNat || (a == b && lexLt as bs)

def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) (l : List α) : List α := l.foldr (insertBy lt) []

/-- Is the attribute a namespace declaration (`xmlns` or `xmlns:p`)? -/
def isNsDecl (k : Str) : Bool :=
  k == cs% "xmlns" || (match splitFirstColon k with | some (x, _) => x == cs% "xmlns" | none => false)

/-- The prefix of a qualified name (`""` for none). -/
def qPrefix (n : Str) : Str := match splitFirstColon n with | some (p, _) => p | none => []
def qLocal (n : Str) : Str := match splitFirstColon n with | some (_, l) => l | none => n

/-- The key under which a prefix is declared in a namespace-declaration list. -/
def nsKey (p : Str) : Str := if p.isEmpty then cs% "xmlns" else (cs% "xmlns:") ++ p

mutual
/-- Prefixes used in a subtree: element prefixes (the empty prefix is the default namespace) and
the prefixes of attributes that are not namespace declarations (an unprefixed attribute is in no
namespace and uses nothing). -/
def usedPrefixes : Node → List Str
  | .text _ => []
  | .element n as cs =>
    qPrefix n :: (as.filterMap (fun kv => if isNsDecl kv.1 || (qPrefix kv.1).isEmpty then none else some (qPrefix kv.1)))
      ++ usedPrefixesList cs
def usedPrefixesList : List Node → List Str
  | [] => []
  | n :: ns => usedPrefixes n ++ usedPrefixesList ns
end

def dedup {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- The namespace declarations of an element's own attributes. -/
def ownDecls (as : Attrs) : Attrs := as.filter (fun kv => isNsDecl kv.1)

/-- Declarations to render on an element, given what the output ancestors already declare
(`outScope`: key, value) and what is in scope (`inScope`, innermost first): for each prefix in
`wanted` (default namespace first, then prefixes in code point order), render a declaration unless
the output scope already has the same value; the empty default namespace is rendered as
`xmlns=""` only when an output ancestor declared a non-empty default. Returns the text and the
extended output scope. -/
def renderDecls (wanted : List Str) (inScope : Attrs) (outScope : Attrs) : Str × Attrs :=
  let ws := sortBy lexLt (dedup wanted)
  ws.foldl (fun (acc : Str × Attrs) p =>
    let k := nsKey p
    let render (v : Str) : Str × Attrs :=
      (acc.1 ++ [' '] ++ k ++ (cs% "=\"") ++ escAttr v ++ (cs% "\""), (k, v) :: acc.2.filter (·.1 != k))
    match inScope.lookup k with
    | some v =>
      if acc.2.lookup k == some v || (p.isEmpty && v.isEmpty && (acc.2.lookup k).isNone) then acc
      else render v
    | none => if p.isEmpty && !((acc.2.lookup k).getD []).isEmpty then render [] else acc) ([], outScope)

/-- Order of attributes in canonical form: by namespace URI (unprefixed first), then local name. -/
def attrLt (inScope : Attrs) (a b : Str × Str) : Bool :=
  let ua := if (qPrefix a.1).isEmpty then [] else (inScope.lookup (nsKey (qPrefix a.1))).getD []
  let ub := if (qPrefix b.1).isEmpty then [] else (inScope.lookup (nsKey (qPrefix b.1))).getD []
  lexLt ua ub || (ua == ub && lexLt (qLocal a.1) (qLocal b.1))

mutual
/-- Serialise one node (Exclusive-Canonicalisation-like): text is escaped; an element is written
with its namespace declarations that are "visibly utilized" and not already declared by an output
ancestor, then its attributes in canonical order, then its children; empty elements get an end
tag. `top` lists the extra prefixes declared on a top-level element (see `xmlLiteralNs`). -/
def serNodeC (outScope : Attrs) (inScope : Attrs) (extra : List Str) : Node → Str
  | .text s => escText s
  | .element n as cs =>
    let inScope' := ownDecls as ++ inScope
    let attrs := as.filter (fun kv => !isNsDecl kv.1)
    let wanted := extra ++ qPrefix n :: attrs.filterMap (fun kv => if (qPrefix kv.1).isEmpty then none else some (qPrefix kv.1))
    let (decls, out') := renderDecls wanted inScope' outScope
    cs% "<" ++ n ++ decls ++
      (sortBy (attrLt inScope') attrs).foldr (fun kv acc => (cs% " ") ++ kv.1 ++ (cs% "=\"") ++ escAttr kv.2 ++ (cs% "\"") ++ acc) [] ++
      cs% ">" ++ serNodeListC out' inScope' [] cs ++ cs% "</" ++ n ++ cs% ">"
def serNodeListC (outScope : Attrs) (inScope : Attrs) (extra : List Str) : List Node → Str
  | [] => []
  | n :: ns => serNodeC outScope inScope extra n ++ serNodeListC outScope inScope extra ns
end

/-- HTML+RDFa §3.4 / RDFa Core §7.5 step 11, XML literals: "any children of the current node that
are elements MUST have the current XML namespace declarations (if any) declared on the serialized
element"; "All active namespaces declared via @xmlns, @xmlns:, and @prefix MUST be placed in each
top-level element in the generated XMLLiteral" while those not used in the content are not
preserved (Examples 4 and 6). Read as: each top-level element carries a declaration for every
namespace in scope that is used anywhere in its subtree (with the Exclusive Canonicalisation
treatment of attribute order, escaping and redeclaration below it). `nsDecls` are the in-scope
declarations, innermost first (the declarations of the current element included). -/
def xmlLiteralNs (nsDecls : Attrs) (children : List Node) : Str :=
  (children.map (fun n =>
    match n with
    | .text s => escText s
    | .element _ _ _ => serNodeC [] nsDecls (usedPrefixes n) n)).foldr (· ++ ·) []

/-! ## HTML fragment serialisation (the `rdf:HTML` literal; HTML5 "serializing HTML fragments") -/

def voidElements : List Str :=
  [(cs% "area"), (cs% "base"), (cs% "br"), (cs% "col"), (cs% "embed"), (cs% "hr"), (cs% "img"),
   (cs% "input"), (cs% "link"), (cs% "meta"), (cs% "param"), (cs% "source"), (cs% "track"), (cs% "wbr")]

/-- Escaping of the HTML fragment serialisation algorithm: `&`, no-break space, and (text) `<` `>`
or (attribute values) `"`. -/
def escHtml (attr : Bool) : Str → Str
  | [] => []
  | c :: cs =>
    (if c == '&' then cs% "&amp;" else if c.toNat == 0xA0 then cs% "&nbsp;"
     else if attr && c == '"' then cs% "&quot;"
     else if !attr && c == '<' then cs% "&lt;" else if !attr && c == '>' then cs% "&gt;" else [c]) ++ escHtml attr cs

mutual
def serHtmlNode : Node → Str
  | .text s => escHtml false s
  | .element n as cs =>
    cs% "<" ++ n ++ as.foldr (fun kv acc => (cs% " ") ++ kv.1 ++ (cs% "=\"") ++ escHtml true kv.2 ++ (cs% "\"") ++ acc) [] ++ cs% ">" ++
      (if voidElements.contains n then [] else serHtmlList cs ++ cs% "</" ++ n ++ cs% ">")
def serHtmlList : List Node → Str
  | [] => []
  | n :: ns => serHtmlNode n ++ serHtmlList ns
end

/-! ## HTML+RDFa 1.1 §3.1: language, base, version and host selection -/

/-- §3.1: "The current language can be set using either the @lang or @xml:lang attributes. When
the @lang attribute and the @xml:lang attribute are specified on the same element, the @xml:lang
attribute takes precedence." An empty value resets the language (HTML5: unknown). -/
def htmlLanguage (as : Attrs) : Option (Option Str) :=
  let pick (v : Str) : Option (Option Str) := some (if v.isEmpty then none else some v)
  match as.get? (cs% "xml:lang") with
  | some v => pick v
  | none => match as.get? (cs% "lang") with | some v => pick v | none => none

/-- §3.1: "When both @lang and @xml:lang are specified on the same element, they MUST have the same
value" (a document conformance requirement). -/
def langConsistent (as : Attrs) : Bool :=
  match as.get? (cs% "lang"), as.get? (cs% "xml:lang") with
  | some a, some b => a == b
  | _, _ => true

mutual
/-- The first `base` element carrying an `href`, in document order. -/
def findBase : Node → Option Str
  | .text _ => none
  | .element n as cs =>
    if n == cs% "base" then
      match as.get? (cs% "href") with
      | some v => some v
      | none => findBaseList cs
    else findBaseList cs
def findBaseList : List Node → Option Str
  | [] => none
  | n :: ns => match findBase n with | some v => some v | none => findBaseList ns
end

/-- §3.1: "The base can be set using the base element" (RDFa Core §7.5: "the base is set to the IRI
of the document (or another value specified in a language specific manner such as the HTML base
element)"); the `href` is resolved against the document IRI. -/
def htmlDocumentBase (resolve : IRI → Str → IRI) (docIRI : IRI) (root : Node) : IRI :=
  match findBase root with
  | some h => resolve docIRI h
  | none => docIRI

/-- The processing rule sets distinguished by §3.1 for documents of media type
`application/xhtml+xml`, plus the HTML5 and generic XML cases. -/
inductive RuleSet where
  | xhtml1Rdfa10 | xhtml1Rdfa11 | xhtml5Rdfa11 | html5Rdfa11 | xmlRdfa
  deriving DecidableEq, Repr

def doctypeRdfa10 : Str :=
  cs% "html PUBLIC \"-//W3C//DTD XHTML+RDFa 1.0//EN\" \"http://www.w3.org/MarkUp/DTD/xhtml-rdfa-1.dtd\""
def doctypeRdfa11 : Str :=
  cs% "html PUBLIC \"-//W3C//DTD XHTML+RDFa 1.1//EN\" \"http://www.w3.org/MarkUp/DTD/xhtml-rdfa-2.dtd\""

/-- §3.1: "When determining which set of RDFa processing rules to use for documents served with the
application/xhtml+xml media type, a conforming RDFa processor MUST look at the value in the DOCTYPE
declaration of the document. If a DOCTYPE declaration exists, then the processing rules are:
XHTML1+RDFa 1.0 for [the 1.0 public identifier], or XHTML1+RDFa 1.1 for [the 1.1 public
identifier], or XHTML5+RDFa 1.1 for all other values of DOCTYPE. Documents served as
application/xhtml+xml, that don't contain a DOCTYPE declaration, and don't specify a @version
attribute MUST be interpreted as XHTML5+RDFa 1.1 documents." For `text/html` the HTML5 rules; any
other media type: RDFa Core §4.1 ("as if it were media type application/xml"). `doctype` is the
text of the declaration after `<!DOCTYPE ` and before `>`, with white space as written; `version`
is the `@version` of the `html` element. -/
def selectRuleSet (mediaType : Str) (doctype : Option Str) (version : Option Str) : RuleSet :=
  if mediaType == cs% "application/xhtml+xml" then
    match doctype with
    | some d => if d == doctypeRdfa10 then .xhtml1Rdfa10 else if d == doctypeRdfa11 then .xhtml1Rdfa11 else .xhtml5Rdfa11
    | none =>
      match version with
      | some v => if v == cs% "XHTML+RDFa 1.0" then .xhtml1Rdfa10 else if v == cs% "XHTML+RDFa 1.1" then .xhtml1Rdfa11 else .xhtml5Rdfa11
      | none => .xhtml5Rdfa11
  else if mediaType == cs% "text/html" then
    match version with
    | some v => if v == cs% "XHTML+RDFa 1.0" then .xhtml1Rdfa10 else .html5Rdfa11
    | none => .html5Rdfa11
  else .xmlRdfa

/-! ## The Host Languages -/

/-- Namespace declarations of an element, for `xmlns` handling in HTML where attribute names are
case-insensitive: the lower-cased name is used. (HTML5 DOM attribute names are already lower-case;
the host rule `xmlnsCaseInsensitive` applies the same to hand-built trees.) -/
def htmlLowerAttrs (as : Attrs) : Attrs := as.map (fun kv => (kv.1.map Char.toLower, kv.2))

/-- The XHTML+RDFa 1.1 initial context (http://www.w3.org/2011/rdfa-context/xhtml-rdfa-1.1,
saved from the live document): 25 term mappings of the HTML link types, no prefixes, no default
vocabulary. Applied after the RDFa Core initial context. -/
def xhtmlRdfaTerms : List (Str × IRI) :=
  [(cs% "bookmark", xhvNS ++ cs% "bookmark"), (cs% "contents", xhvNS ++ cs% "contents"),
   (cs% "chapter", xhvNS ++ cs% "chapter"), (cs% "copyright", xhvNS ++ cs% "copyright"),
   (cs% "first", xhvNS ++ cs% "first"), (cs% "glossary", xhvNS ++ cs% "glossary"),
   (cs% "help", xhvNS ++ cs% "help"), (cs% "icon", xhvNS ++ cs% "icon"), (cs% "index", xhvNS ++ cs% "index"),
   (cs% "last", xhvNS ++ cs% "last"), (cs% "license", xhvNS ++ cs% "license"), (cs% "meta", xhvNS ++ cs% "meta"),
   (cs% "next", xhvNS ++ cs% "next"), (cs% "prev", xhvNS ++ cs% "prev"),
   (cs% "previous", xhvNS ++ cs% "previous"), (cs% "section", xhvNS ++ cs% "section"),
   (cs% "start", xhvNS ++ cs% "start"), (cs% "stylesheet", xhvNS ++ cs% "stylesheet"),
   (cs% "subsection", xhvNS ++ cs% "subsection"), (cs% "top", xhvNS ++ cs% "top"), (cs% "up", xhvNS ++ cs% "up"),
   (cs% "p3pv1", xhvNS ++ cs% "p3pv1"), (cs% "alternate", xhvNS ++ cs% "alternate"),
   (cs% "appendix", xhvNS ++ cs% "appendix"), (cs% "cite", xhvNS ++ cs% "cite")]

/-- The HTML+RDFa 1.1 initial context (http://www.w3.org/2011/rdfa-context/html-rdfa-1.1): "No
terms or prefixes are defined for the initial context of HTML5+RDFa"; applied after the RDFa Core
initial context, so it adds nothing. -/
def htmlRdfaTerms : List (Str × IRI) := []

/-- HTML+RDFa host rules: head/body, @rel/@rev filter, @datetime, `rdf:HTML`, prefix redefinition,
case-insensitive `xmlns:` attributes. -/
def htmlRules : HostRules :=
  { headBody := true, relRevFilter := true, datetime := true, htmlLiteral := true,
    prefixRedefinition := true, xmlnsCaseInsensitive := true }

/-- HTML+RDFa 1.1 (`text/html`, non-XML mode; and XHTML5 when `xml` is set, which also reads
`@xml:base`): the RDFa Core initial context followed by the HTML+RDFa one, no default vocabulary,
`@lang`/`@xml:lang`, RFC 3986 resolution and RFC 3987 grammar. `ic` is the RDFa Core 1.1 initial
context, typically `initialContextOf h rdfa11ContextGraph`. -/
def htmlHost (ic : InitialContextData) (xml : Bool := false) : Host :=
  { resolve := rfc3986Resolve, xmlLiteral := xmlLiteralNs, htmlSerialize := serHtmlList
    isAbsIRI := rfcIsAbsIRI, isIReference := rfcIsReference, isIRI := rfcIsIRIReference
    language := htmlLanguage
    initPrefixes := ic.prefixes, initTerms := ic.terms ++ htmlRdfaTerms, initVocab := none
    updateBase := fun b as => if xml then (match as.get? (cs% "xml:base") with | some v => rfc3986Resolve b v | none => b) else b
    rules := htmlRules }

/-- XHTML+RDFa 1.1 §3: the same rules, with the initial context of XHTML+RDFa applied after the
RDFa Core one ("must be applied after the initial context for [RDFA-CORE]"): the 25 terms of the
HTML link types are added. -/
def xhtmlHost (ic : InitialContextData) : Host :=
  { (htmlHost ic true) with initTerms := ic.terms ++ xhtmlRdfaTerms }

/-- The language of an XML+RDFa element: `xml:lang` only. -/
def xmlLangOnly (al : Attrs) : Option (Option Str) :=
  let key : Str := cs% "xml:lang"
  match al.lookup key with
  | some v => some (if v.isEmpty then none else some v)
  | none => none

/-- The host language of a rule set (`xhtml1Rdfa10`, the RDFa 1.0 rules, are another
specification and are not translated: the 1.1 host stands in). -/
def hostOfRuleSet (ic : InitialContextData) : RuleSet → Host
  | .html5Rdfa11 => htmlHost ic
  | .xhtml5Rdfa11 => htmlHost ic true
  | .xhtml1Rdfa11 => xhtmlHost ic
  | .xhtml1Rdfa10 => xhtmlHost ic
  | .xmlRdfa => { (htmlHost ic true) with rules := {}, language := xmlLangOnly }

/-! ## Processing an HTML document -/

/-- Process an HTML+RDFa document: the base is the document IRI or the `base` element, the Sequence
of RDFa Core runs with the Host rules, then (§3.1, last item) property copying is applied to the
output graph. -/
def processHtml (h : Host) (docIRI : IRI) (root : Node) (o : Options := {}) : Result :=
  let base := htmlDocumentBase h.resolve docIRI root
  let r := process h base root o
  { r with output := propertyCopying r.output }

/-! ## HTML+RDFa §4: Extensions to the HTML5 syntax (document conformance) -/

/-- §4: "If the RDFa @property attribute is present on the meta element, neither the @name,
@http-equiv, nor @charset attributes are required and the @content attribute MUST be specified." -/
def metaWithPropertyConforms (as : Attrs) : Bool := !as.has (cs% "property") || as.has (cs% "content")

/-- §4: "If the RDFa @property attribute is present on the link element, the @rel attribute is not
required. If the RDFa @resource attribute is present on the link element, the @href attribute is
not required": the content-model requirement a `link` element has to meet. -/
def linkConforms (as : Attrs) : Bool :=
  (as.has (cs% "rel") || as.has (cs% "property")) && (as.has (cs% "href") || as.has (cs% "resource"))

/-- §4: `link` and `meta` with `@property` "MUST be considered flow content" when used in the body
(they are allowed there). -/
def linkMetaFlowContent (name : Str) (as : Attrs) : Bool :=
  (name == cs% "link" || name == cs% "meta") && as.has (cs% "property")

/-- §5.2: "All attributes starting with a case insensitive prefix matching '@xmlns:' MUST conform
to the production rules outlined in Namespaces in XML, Section 3": the part after `xmlns:` is an
NCName (the default namespace declaration `xmlns` has no prefix). -/
def xmlnsAttrConforms (h : Host) (k : Str) : Bool :=
  match splitFirstColon (k.map Char.toLower) with
  | some (x, _) => if x == cs% "xmlns" then h.isNCName (k.drop 6) else true
  | none => true

/-- §5.2 and §3.1: the document conformance problems that make a document non-conforming. -/
def htmlDocumentErrorsAttrs (h : Host) (as : Attrs) : List Str :=
  (as.filter (fun kv => !xmlnsAttrConforms h kv.1)).map (fun kv => (cs% "non-conforming xmlns attribute: ") ++ kv.1) ++
  (if langConsistent as then [] else [cs% "@lang and @xml:lang differ"])

mutual
def htmlDocumentErrorsNode (h : Host) : Node → List Str
  | .text _ => []
  | .element n as cs =>
    htmlDocumentErrorsAttrs h as ++
      (if n == cs% "meta" && !metaWithPropertyConforms as then [cs% "meta with @property needs @content"] else []) ++
      htmlDocumentErrorsList h cs
def htmlDocumentErrorsList (h : Host) : List Node → List Str
  | [] => []
  | n :: ns => htmlDocumentErrorsNode h n ++ htmlDocumentErrorsList h ns
end

/-! ## HTML+RDFa §5.4 and §5.5: extracting `@xmlns:` mappings from infosets and DOM Level 2 -/

/-- An attribute as seen by a namespace-aware API: `[prefix]`, `[local name]`, `[normalized value]`. -/
structure QAttr where
  pfx : Option Str
  localName : Str
  value : Str
  deriving DecidableEq, Repr

/-- Split a qualified attribute name into the namespace-aware view. -/
def QAttr.ofName (kv : Str × Str) : QAttr :=
  match splitFirstColon kv.1 with
  | some (p, l) => ⟨some p, l, kv.2⟩
  | none => ⟨none, kv.1, kv.2⟩

/-- §5.4.1 (infoset) and §5.5.1 (DOM Level 2): "For each attribute in the [namespace attributes]
list that has a [prefix] value [of xmlns], create an IRI mapping by storing the [local name] as the
value to be mapped, and the value as the value to map"; and "For each attribute ... that has no
value for [prefix] and a [local name] that starts with @xmlns:, create an IRI mapping by storing
the [local name] part with the @xmlns: characters removed". -/
def extractMappings (qs : List QAttr) : List (Str × IRI) :=
  qs.filterMap (fun q =>
    match q.pfx with
    | some p => if p == cs% "xmlns" then some (q.localName, q.value) else none
    | none =>
      if (cs% "xmlns:").isPrefixOf q.localName then some (q.localName.drop 6, q.value) else none)

/-- §5.3 Example 12 `<div xmlns:com="https://w3id.org/commerce#">`, §5.4.1 Example 13 and §5.5.1
Example 14, as mappings. -/
def chk_xmlns_extraction : Bool :=
  extractMappings [QAttr.ofName (cs% "xmlns:com", cs% "https://w3id.org/commerce#")] ==
    [(cs% "com", cs% "https://w3id.org/commerce#")] &&
  extractMappings [QAttr.ofName (cs% "xmlns:ps", cs% "https://w3id.org/payswarm#")] ==
    [(cs% "ps", cs% "https://w3id.org/payswarm#")] &&
  -- a non-namespace-aware tree where the whole name is the local name
  extractMappings [⟨none, cs% "xmlns:ps", cs% "https://w3id.org/payswarm#"⟩] ==
    [(cs% "ps", cs% "https://w3id.org/payswarm#")] &&
  extractMappings [⟨none, cs% "about", cs% "x"⟩, ⟨some (cs% "xml"), cs% "lang", cs% "en"⟩] == []

theorem chk_xmlns_extraction_holds : chk_xmlns_extraction = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa
