/-
HTML+RDFa 1.1 - Second Edition (W3C Recommendation 17 March 2015),
https://www.w3.org/TR/html-rdfa/ : Lean translation, part 3 (the document itself).

Sections: 2 (conformance), 3.1 (the twelve additional processing rules and `@version`), 3.2
(input modification: parsing is a parameter), 3.3 (language), 3.4 (XML literals), 3.5 (property
copying), 4 (extensions to the HTML5 syntax), 5 (backwards compatibility: `@xmlns:`).
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Core

namespace Owl2Verify.SemWeb.Full.HtmlRdfa

/-! ## Initial contexts (§3.1 item 2; XHTML+RDFa §3)

Data from the context documents as served (they are live documents and newer than the
Recommendation): http://www.w3.org/2011/rdfa-context/rdfa-1.1 (46 prefixes, 3 terms),
http://www.w3.org/2011/rdfa-context/html-rdfa-1.1 (no prefix or term declarations) and
http://www.w3.org/2011/rdfa-context/xhtml-rdfa-1.1 (25 terms). -/

def rdfa11Prefixes : Mappings := [
  (hs% "as", hs% "https://www.w3.org/ns/activitystreams#"),
  (hs% "csvw", hs% "http://www.w3.org/ns/csvw#"),
  (hs% "dcat", hs% "http://www.w3.org/ns/dcat#"),
  (hs% "dqv", hs% "http://www.w3.org/ns/dqv#"),
  (hs% "duv", hs% "https://www.w3.org/ns/duv#"),
  (hs% "grddl", hs% "http://www.w3.org/2003/g/data-view#"),
  (hs% "jsonld", hs% "http://www.w3.org/ns/json-ld#"),
  (hs% "ldp", hs% "http://www.w3.org/ns/ldp#"),
  (hs% "ma", hs% "http://www.w3.org/ns/ma-ont#"),
  (hs% "oa", hs% "http://www.w3.org/ns/oa#"),
  (hs% "odrl", hs% "http://www.w3.org/ns/odrl/2/"),
  (hs% "org", hs% "http://www.w3.org/ns/org#"),
  (hs% "owl", hs% "http://www.w3.org/2002/07/owl#"),
  (hs% "prov", hs% "http://www.w3.org/ns/prov#"),
  (hs% "qb", hs% "http://purl.org/linked-data/cube#"),
  (hs% "rdf", hs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
  (hs% "rdfa", hs% "http://www.w3.org/ns/rdfa#"),
  (hs% "rdfs", hs% "http://www.w3.org/2000/01/rdf-schema#"),
  (hs% "rif", hs% "http://www.w3.org/2007/rif#"),
  (hs% "rr", hs% "http://www.w3.org/ns/r2rml#"),
  (hs% "sd", hs% "http://www.w3.org/ns/sparql-service-description#"),
  (hs% "skos", hs% "http://www.w3.org/2004/02/skos/core#"),
  (hs% "skosxl", hs% "http://www.w3.org/2008/05/skos-xl#"),
  (hs% "ssn", hs% "http://www.w3.org/ns/ssn/"),
  (hs% "sosa", hs% "http://www.w3.org/ns/sosa/"),
  (hs% "time", hs% "http://www.w3.org/2006/time#"),
  (hs% "void", hs% "http://rdfs.org/ns/void#"),
  (hs% "wdr", hs% "http://www.w3.org/2007/05/powder#"),
  (hs% "wdrs", hs% "http://www.w3.org/2007/05/powder-s#"),
  (hs% "xhv", hs% "http://www.w3.org/1999/xhtml/vocab#"),
  (hs% "xml", hs% "http://www.w3.org/XML/1998/namespace"),
  (hs% "xsd", hs% "http://www.w3.org/2001/XMLSchema#"),
  (hs% "cc", hs% "http://creativecommons.org/ns#"),
  (hs% "ctag", hs% "http://commontag.org/ns#"),
  (hs% "dc", hs% "http://purl.org/dc/terms/"),
  (hs% "dcterms", hs% "http://purl.org/dc/terms/"),
  (hs% "dc11", hs% "http://purl.org/dc/elements/1.1/"),
  (hs% "foaf", hs% "http://xmlns.com/foaf/0.1/"),
  (hs% "gr", hs% "http://purl.org/goodrelations/v1#"),
  (hs% "ical", hs% "http://www.w3.org/2002/12/cal/icaltzd#"),
  (hs% "og", hs% "http://ogp.me/ns#"),
  (hs% "rev", hs% "http://purl.org/stuff/rev#"),
  (hs% "sioc", hs% "http://rdfs.org/sioc/ns#"),
  (hs% "v", hs% "http://rdf.data-vocabulary.org/#"),
  (hs% "vcard", hs% "http://www.w3.org/2006/vcard/ns#"),
  (hs% "schema", hs% "http://schema.org/")]

def rdfa11Terms : Mappings := [
  (hs% "describedby", hs% "http://www.w3.org/2007/05/powder-s#describedby"),
  (hs% "license", hs% "http://www.w3.org/1999/xhtml/vocab#license"),
  (hs% "role", hs% "http://www.w3.org/1999/xhtml/vocab#role")]

/-- http://www.w3.org/2011/rdfa-context/html-rdfa-1.1: the document lists `@prefix` lines of a
Turtle serialisation and metadata, but no `rdfa:prefix` or `rdfa:term` declaration; as an RDFa
initial context it is empty. -/
def htmlRdfaPrefixes : Mappings := []
def htmlRdfaTerms : Mappings := []

/-- XHTML+RDFa 1.1 §3: http://www.w3.org/2011/rdfa-context/xhtml-rdfa-1.1 (25 link-type terms). -/
def xhtmlRdfaTerms : Mappings := [
  (hs% "alternate", hs% "http://www.w3.org/1999/xhtml/vocab#alternate"),
  (hs% "appendix", hs% "http://www.w3.org/1999/xhtml/vocab#appendix"),
  (hs% "bookmark", hs% "http://www.w3.org/1999/xhtml/vocab#bookmark"),
  (hs% "chapter", hs% "http://www.w3.org/1999/xhtml/vocab#chapter"),
  (hs% "cite", hs% "http://www.w3.org/1999/xhtml/vocab#cite"),
  (hs% "contents", hs% "http://www.w3.org/1999/xhtml/vocab#contents"),
  (hs% "copyright", hs% "http://www.w3.org/1999/xhtml/vocab#copyright"),
  (hs% "first", hs% "http://www.w3.org/1999/xhtml/vocab#first"),
  (hs% "glossary", hs% "http://www.w3.org/1999/xhtml/vocab#glossary"),
  (hs% "help", hs% "http://www.w3.org/1999/xhtml/vocab#help"),
  (hs% "icon", hs% "http://www.w3.org/1999/xhtml/vocab#icon"),
  (hs% "index", hs% "http://www.w3.org/1999/xhtml/vocab#index"),
  (hs% "last", hs% "http://www.w3.org/1999/xhtml/vocab#last"),
  (hs% "license", hs% "http://www.w3.org/1999/xhtml/vocab#license"),
  (hs% "meta", hs% "http://www.w3.org/1999/xhtml/vocab#meta"),
  (hs% "next", hs% "http://www.w3.org/1999/xhtml/vocab#next"),
  (hs% "p3pv1", hs% "http://www.w3.org/1999/xhtml/vocab#p3pv1"),
  (hs% "prev", hs% "http://www.w3.org/1999/xhtml/vocab#prev"),
  (hs% "previous", hs% "http://www.w3.org/1999/xhtml/vocab#previous"),
  (hs% "section", hs% "http://www.w3.org/1999/xhtml/vocab#section"),
  (hs% "start", hs% "http://www.w3.org/1999/xhtml/vocab#start"),
  (hs% "stylesheet", hs% "http://www.w3.org/1999/xhtml/vocab#stylesheet"),
  (hs% "subsection", hs% "http://www.w3.org/1999/xhtml/vocab#subsection"),
  (hs% "top", hs% "http://www.w3.org/1999/xhtml/vocab#top"),
  (hs% "up", hs% "http://www.w3.org/1999/xhtml/vocab#up")]

/-- §3.1 item 2: an additional initial context "must be applied after the initial context for
[rdfa-core]": its mappings override those of the first. -/
def applyAfter (first second : Mappings) : Mappings :=
  second.foldl (fun m kv => setM m kv.1 kv.2) first

/-! ## §3.4 XML literals: a stand-in for "Coercing an HTML DOM into an infoset" followed by
"Serializing XHTML Fragments" (both HTML5, parameters)

The stand-in serialises elements with their attributes in source order, writes an element
without children as `<x/>`, escapes text and attribute values, and on each top-level element
declares the namespaces that the element's subtree uses and that are in scope (the default
namespace for unprefixed element names, the IRI mappings for prefixes), without overwriting the
element's own declarations. A used prefix that is neither in scope nor declared inside the
fragment is an error: the fragment would not be namespace well-formed. -/

def escText (s : Str) : Str :=
  s.flatMap (fun c => if c == '&' then hs% "&amp;" else if c == '<' then hs% "&lt;"
    else if c == '>' then hs% "&gt;" else [c])

def escAttr (s : Str) : Str :=
  s.flatMap (fun c => if c == '&' then hs% "&amp;" else if c == '<' then hs% "&lt;"
    else if c == '"' then hs% "&quot;" else [c])

/-- Prefix of a qualified name (`""` for none). -/
def qPrefix (n : Str) : Str := match splitColon n with | some (p, _) => p | none => []

def isNsDeclName (k : Str) : Bool := k == hs% "xmlns" || (hs% "xmlns:").isPrefixOf k

/-- Prefix declared by a namespace-declaration attribute (`""` for `xmlns`). -/
def declaredPrefix (k : Str) : Str := if k == hs% "xmlns" then [] else k.drop 6

mutual
/-- Prefixes used by the element names and attribute names of a subtree (`""`: the default
namespace of an unprefixed element name). -/
def usedPfx : Node → List Str
  | .text _ => []
  | .element n as cs =>
    qPrefix n :: (as.filterMap (fun kv =>
      let p := qPrefix kv.1
      if p.isEmpty || p == hs% "xmlns" || p == hs% "xml" || isNsDeclName kv.1 then none else some p))
      ++ usedPfxList cs
def usedPfxList : List Node → List Str
  | [] => []
  | n :: ns => usedPfx n ++ usedPfxList ns
end

mutual
/-- Prefixes declared somewhere in a subtree. -/
def declPfx : Node → List Str
  | .text _ => []
  | .element _ as cs => (as.filter (fun kv => isNsDeclName kv.1)).map (fun kv => declaredPrefix kv.1) ++ declPfxList cs
def declPfxList : List Node → List Str
  | [] => []
  | n :: ns => declPfx n ++ declPfxList ns
end

def serAttrs (as : Attrs) : Str := as.flatMap (fun kv => [' '] ++ kv.1 ++ hs% "=\"" ++ escAttr kv.2 ++ ['"'])

mutual
def serXmlNode (extra : Attrs) : Node → Str
  | .text s => escText s
  | .element n as cs =>
    let body := serXmlList cs
    let open_ := ['<'] ++ n ++ serAttrs extra ++ serAttrs as
    if cs.isEmpty then open_ ++ hs% "/>" else open_ ++ ['>'] ++ body ++ hs% "</" ++ n ++ ['>']
def serXmlList : List Node → Str
  | [] => []
  | n :: ns => serXmlNode [] n ++ serXmlList ns
end

/-- The declarations injected on a top-level element: `none` if a used prefix is unbound. -/
def injectedDecls (mappings : Mappings) (defaultNs : Option IRI) (n : Node) : Option Attrs :=
  match n with
  | .text _ => some []
  | .element _ as _ =>
    let own := (as.filter (fun kv => isNsDeclName kv.1)).map (fun kv => declaredPrefix kv.1)
    let inner := declPfx n
    let wanted := (nub (usedPfx n)).filter (fun p => !own.contains p && p != hs% "xml")
    wanted.foldl (fun acc p =>
      match acc with
      | none => none
      | some ds =>
        if p.isEmpty then
          match defaultNs with
          | some ns => some (ds ++ [(hs% "xmlns", ns)])
          | none => some ds
        else match lookupM mappings p with
          | some ns => some (ds ++ [(hs% "xmlns:" ++ p, ns)])
          | none => if inner.contains p then some ds else none) (some [])

/-- §3.4: the XML literal of the child nodes, or `none` ("If an error or exception occurs at
any point during the transformation, the triple containing the XMLLiteral MUST NOT be
generated"). -/
def xmlLiteralStandIn (mappings : Mappings) (defaultNs : Option IRI) (cs : List Node) : Option Str :=
  cs.foldl (fun acc n =>
    match acc, injectedDecls mappings defaultNs n with
    | some s, some ds => some (s ++ serXmlNode ds n)
    | _, _ => none) (some [])

/-- §3.4 "namespace well-formed XML fragment", the namespace part: every prefix used in the
fragment is declared on the element or an ancestor inside the fragment (`xml` is predeclared). -/
def nsWellFormedNode (inScope : List Str) : Node → Bool
  | .text _ => true
  | .element n as cs =>
    let scope := inScope ++ (as.filter (fun kv => isNsDeclName kv.1)).map (fun kv => declaredPrefix kv.1)
    let ok := (qPrefix n).isEmpty || scope.contains (qPrefix n) || qPrefix n == hs% "xml"
    let attrsOk := as.all (fun kv =>
      let p := qPrefix kv.1
      p.isEmpty || isNsDeclName kv.1 || p == hs% "xml" || scope.contains p)
    ok && attrsOk && cs.attach.all (fun ⟨c, _⟩ => nsWellFormedNode scope c)

/-- §3.4: "The XML fragment, when placed inside of a single root element, MUST validate as
well-formed XML" (tree-level: attribute names unique on each element) "... MUST retain all active
namespace information" (namespace well-formedness). The serialised string is not re-parsed:
XML parsing is another specification. -/
def fragmentWellFormed (cs : List Node) : Bool :=
  cs.attach.all (fun ⟨c, _⟩ => nsWellFormedNode [] c)

/-! ## §3.1 item 11: HTML literals (stand-in for HTML5 "serializing HTML fragments") -/

def voidElements : List Str :=
  [hs% "area", hs% "base", hs% "br", hs% "col", hs% "embed", hs% "hr", hs% "img", hs% "input",
   hs% "link", hs% "meta", hs% "param", hs% "source", hs% "track", hs% "wbr"]

def escHtml (attr : Bool) (s : Str) : Str :=
  s.flatMap (fun c => if c == '&' then hs% "&amp;" else if c == ' ' then hs% "&nbsp;"
    else if attr && c == '"' then hs% "&quot;"
    else if !attr && c == '<' then hs% "&lt;" else if !attr && c == '>' then hs% "&gt;" else [c])

mutual
def serHtmlNode : Node → Str
  | .text s => escHtml false s
  | .element n as cs =>
    let open_ := ['<'] ++ n ++ as.flatMap (fun kv => [' '] ++ kv.1 ++ hs% "=\"" ++ escHtml true kv.2 ++ ['"']) ++ ['>']
    if voidElements.contains n then open_ else open_ ++ serHtmlList cs ++ hs% "</" ++ n ++ ['>']
def serHtmlList : List Node → Str
  | [] => []
  | n :: ns => serHtmlNode n ++ serHtmlList ns
end

/-! ## §5: `@xmlns:`-prefixed attributes in the tree -/

/-- §5.1/§5.2: an attribute whose name has "a case insensitive prefix matching '@xmlns:'". -/
def isXmlnsAttr (k : Str) : Bool := (hs% "xmlns:").isPrefixOf (lower k)

/-- RDFa Core step 3 with HTML+RDFa §5.1: the mappings of the `@xmlns:` attributes of an
element, in order (the prefix is lower-cased later by step 3: "the value to be mapped MUST be
converted to lower case"). In non-XML mode the attribute name is matched case-insensitively;
in XML mode exactly. -/
def xmlnsDecls (caseInsensitive : Bool) (as : Attrs) : Mappings :=
  as.filterMap (fun kv =>
    let k := if caseInsensitive then lower kv.1 else kv.1
    if (hs% "xmlns:").isPrefixOf k then some (k.drop 6, kv.2) else none)

/-! ## §3.1: the processing rule sets -/

def mediaTextHtml : Str := hs% "text/html"
def mediaXhtml : Str := hs% "application/xhtml+xml"
/-- §3.1 item 5: the public identifiers of the two DOCTYPEs. -/
def doctypeRdfa10 : Str := hs% "-//W3C//DTD XHTML+RDFa 1.0//EN"
def doctypeRdfa11 : Str := hs% "-//W3C//DTD XHTML+RDFa 1.1//EN"

/-- §3.1: "XHTML1+RDFa 1.0", "XHTML1+RDFa 1.1", "XHTML5+RDFa 1.1", and the HTML+RDFa 1.1 rules
for non-XML mode. -/
inductive RuleSet where
  | xhtml1Rdfa10
  | xhtml1Rdfa11
  | xhtml5Rdfa11
  | htmlRdfa11
  deriving DecidableEq, Repr

/-- The `@version` values naming a "defined version of RDFa" (the text gives no list; the values
used by the RDFa family are taken: see the Observations). -/
def versionRuleSet (v : Str) : Option RuleSet :=
  if v == hs% "XHTML+RDFa 1.0" then some .xhtml1Rdfa10
  else if v == hs% "XHTML+RDFa 1.1" then some .xhtml1Rdfa11
  else if v == hs% "HTML+RDFa 1.1" then some .htmlRdfa11
  else none

/-- §3.1 item 5 and the `@version` paragraph. For `application/xhtml+xml`: a DOCTYPE decides
("If a DOCTYPE declaration exists, then the processing rules are ..."); without one, `@version`
on `html` decides if it names a defined version; otherwise XHTML5+RDFa 1.1 ("Documents served as
application/xhtml+xml, that don't contain a DOCTYPE declaration, and don't specify a @version
attribute MUST be interpreted as XHTML5+RDFa 1.1 documents"). For other media types, `@version`
if it names a defined version, else "the most recent version of RDFa 1.1" (HTML+RDFa 1.1). -/
def selectRuleSet (mediaType : Str) (doctype : Option Str) (version : Option Str) : RuleSet :=
  let byVersion (dflt : RuleSet) : RuleSet :=
    match version with
    | some v => match versionRuleSet v with | some r => r | none => dflt
    | none => dflt
  if mediaType == mediaXhtml then
    match doctype with
    | some d => if d == doctypeRdfa10 then .xhtml1Rdfa10 else if d == doctypeRdfa11 then .xhtml1Rdfa11 else .xhtml5Rdfa11
    | none => byVersion .xhtml5Rdfa11
  else byVersion .htmlRdfa11

/-- The parameters an HTML+RDFa processor takes from other specifications. -/
structure Params where
  resolve : IRI → Str → IRI := simpleResolve
  serializeXml : Mappings → Option IRI → List Node → Option Str := xmlLiteralStandIn
  serializeHtml : List Node → Str := serHtmlList
  /-- XML parsing (another specification): whether a string is well-formed XML; §3.4 "The XML
  fragment, when placed inside of a single root element, MUST validate as well-formed XML". -/
  xmlWellFormed : Str → Bool := fun _ => true
  /-- HTML5 "The lang and xml:lang attributes": the language of the document before any element
  (the `Content-Language` header and the `meta` pragma). -/
  documentLanguage : Document → Option Str := fun d => d.transportLanguage
  /-- Whether skipped elements pass `@vocab` on (Observation; RDFa Core §7.5 step 13). -/
  skipPassesVocab : Bool := true

/-- §3.1 items 1-11 for non-XML mode (`xml = false`) and XHTML5 (`xml = true`, which adds
`@xml:base`, item 3, and matches `xmlns:` names exactly). -/
def htmlRules (p : Params) (xml : Bool) : Rules :=
  { initPrefixes := applyAfter rdfa11Prefixes htmlRdfaPrefixes,      -- item 2
    initTerms := applyAfter rdfa11Terms htmlRdfaTerms,               -- item 2
    defaultVocab := none,                                            -- item 1
    resolve := p.resolve,
    langOf := enterLanguage,                                         -- item 4
    xmlnsMappings := xmlnsDecls (!xml),                              -- §5.1
    xmlBase := xml,                                                  -- item 3
    prefixRedefinitionWarning := true,                               -- item 6
    relRevFilter := true,                                            -- item 7
    headBody := true,                                                -- item 8
    datetime := true,                                                -- item 9
    timeElement := true,                                             -- item 10
    htmlLiteral := true,                                             -- item 11
    skipPassesVocab := p.skipPassesVocab,
    serializeXml := fun m d cs => (p.serializeXml m d cs).filter fun x =>
      p.xmlWellFormed (hs% "<root>" ++ x ++ hs% "</root>"),
    serializeHtml := p.serializeHtml }

/-- XHTML+RDFa 1.1 §3 ("Additional RDFa Processing Rules"): default vocabulary undefined; the
initial context xhtml-rdfa-1.1 "applied after" rdfa-1.1; `base` element; `@lang`/`@xml:lang`;
the head/body rule in steps 5 and 6. None of HTML+RDFa items 6, 7, 9-12. -/
def xhtmlRules (p : Params) : Rules :=
  { initPrefixes := rdfa11Prefixes,
    initTerms := applyAfter rdfa11Terms xhtmlRdfaTerms,
    defaultVocab := none,
    resolve := p.resolve,
    langOf := enterLanguage,
    xmlnsMappings := xmlnsDecls false,
    headBody := true,
    skipPassesVocab := p.skipPassesVocab,
    serializeXml := fun m d cs => (p.serializeXml m d cs).filter fun x =>
      p.xmlWellFormed (hs% "<root>" ++ x ++ hs% "</root>"),
    serializeHtml := p.serializeHtml }

/-- The rules of a rule set; `none` for XHTML1+RDFa 1.0, whose rules are those of "RDFa in
XHTML: Syntax and Processing" (2008), another specification. -/
def rulesFor (p : Params) : RuleSet → Option Rules
  | .xhtml1Rdfa10 => none
  | .xhtml1Rdfa11 => some (xhtmlRules p)
  | .xhtml5Rdfa11 => some (htmlRules p true)
  | .htmlRdfa11 => some (htmlRules p false)

/-! ## §3.1 item 3: base -/

mutual
/-- The first `base` element with an `href`, in tree order (HTML5: "the first base element
with an href attribute"). -/
def findBase : Node → Option Str
  | .text _ => none
  | .element n as cs =>
    if n == hs% "base" && as.has (hs% "href") then as.get? (hs% "href") else findBaseList cs
def findBaseList : List Node → Option Str
  | [] => none
  | n :: ns => match findBase n with | some b => some b | none => findBaseList ns
end

/-- §3.1 item 3: "The base can be set using the base element" (resolved against the document's
address). -/
def documentBase (resolve : IRI → Str → IRI) (d : Document) : IRI :=
  match findBase d.root with
  | some h => resolve d.address h
  | none => d.address

/-- The `@version` attribute of the `html` element. -/
def rootVersion : Node → Option Str
  | .element n as _ => if n == hs% "html" then as.get? (hs% "version") else none
  | .text _ => none

/-! ## §3.5 Property copying -/

/-- The targets `?target` with `?subject rdfa:copy ?target` and `?target rdf:type rdfa:Pattern`
in the graph, paired with the subject. -/
def copyPairs (g : Graph) : List (Resource × Resource) :=
  g.filterMap (fun t =>
    match t.o with
    | .res tgt => if t.p == rdfaCopy && g.contains ⟨tgt, rdfType, .res (.iri rdfaPattern)⟩ then some (t.s, tgt) else none
    | .lit _ => none)

/-- One application of the pattern-copy rule to every match: "If output graph contains
?subject rdfa:copy ?target, ?target rdf:type rdfa:Pattern, ?target ?predicate ?object then add
?subject ?predicate ?object"; returns only the triples not yet in the graph. -/
def patternCopyNew (g : Graph) : Graph :=
  dedupT ((copyPairs g).flatMap (fun (s, tgt) =>
    (g.filter (fun t => t.s == tgt)).filterMap (fun t =>
      let n : Triple := ⟨s, t.p, t.o⟩
      if g.contains n then none else some n)))

/-- §3.5.1 step 1: "Run the following rule ... until no new triples are added to the output
graph" (with fuel; see `copyFuel`). -/
def patternCopyIter : Nat → Graph → Graph
  | 0, g => g
  | n + 1, g =>
    let new := patternCopyNew g
    if new.isEmpty then g else patternCopyIter n (g ++ new)

/-- Fuel for the iteration. Every triple pattern-copy adds has a subject of the graph and a
(predicate, object) pair of the graph, so the closure has at most |subjects| × |pairs| triples
and each round adds at least one: that many rounds plus one reach the fixpoint. (Argued, not
proved.) -/
def copyFuel (g : Graph) : Nat := (nub (g.map (·.s))).length * (nub (g.map (fun t => (t.p, t.o)))).length + 1

def patternCopy (g : Graph) : Graph := patternCopyIter (copyFuel g) g

/-- §3.5.1 step 2, pattern-clean: "If output graph contains ?subject rdfa:copy ?target,
?target rdf:type rdfa:Pattern, ?target ?predicate ?object then remove ?subject rdfa:copy
?target, ?subject rdf:type rdfa:Pattern, ?target ?predicate ?object". All matches are taken on
the graph before removal. -/
def patternCleanRemoved (g : Graph) : Graph :=
  (copyPairs g).flatMap (fun (s, tgt) =>
    [⟨s, rdfaCopy, .res tgt⟩, ⟨s, rdfType, .res (.iri rdfaPattern)⟩] ++ g.filter (fun t => t.s == tgt))

def patternClean (g : Graph) : Graph :=
  let rm := patternCleanRemoved g
  g.filter (fun t => !rm.contains t)

/-- §3.1 item 12 and §3.5.1: property copying on the output graph. -/
def propertyCopying (g : Graph) : Graph := patternClean (patternCopy g)

theorem patternCopyIter_mono (n : Nat) (g : Graph) (t : Triple) (h : t ∈ g) :
    t ∈ patternCopyIter n g := by
  induction n generalizing g with
  | zero => simpa [patternCopyIter] using h
  | succ n ih =>
    simp only [patternCopyIter]
    split
    · exact h
    · exact ih _ (List.mem_append_left _ h)

/-- pattern-copy only adds triples: the output graph before copying is contained in the graph
after the copy rule. -/
theorem patternCopy_mono (g : Graph) (t : Triple) (h : t ∈ g) : t ∈ patternCopy g :=
  patternCopyIter_mono _ g t h

/-- pattern-clean only removes triples. -/
theorem patternClean_subset (g : Graph) (t : Triple) (h : t ∈ patternClean g) : t ∈ g := by
  simp only [patternClean, List.mem_filter] at h
  exact h.1

/-! ## The HTML+RDFa processor -/

/-- The result of processing an HTML+RDFa document. -/
structure Result where
  ruleSet : RuleSet
  graph : Graph
  messages : List Msg

/-- §3: an HTML+RDFa processor. The rule set is chosen by §3.1 item 5 / `@version`; the base is
the document address or the `base` element (item 3); the language starts from the
transport-level language (§3.3); the RDFa Core Sequence runs with the extensions; then (item 12)
property copying runs on the output graph for the HTML rule sets. `none` for the RDFa 1.0
rules (not modelled). -/
def processHtml (p : Params) (d : Document) : Option Result :=
  let rs := selectRuleSet d.mediaType d.doctype (rootVersion d.root)
  match rulesFor p rs with
  | none => none
  | some r =>
    let out := runSequence r (documentBase r.resolve d) (p.documentLanguage d) d.root
    let g := if rs == .xhtml1Rdfa11 then out.graph else propertyCopying out.graph
    some { ruleSet := rs, graph := g, messages := out.messages }

/-- §3.2 with a parser: "Any mechanism that generates a data structure equivalent to the HTML5
or XHTML5 DOM ... MAY be used". -/
def processSource (parser : HtmlParser) (p : Params) (src : Str) (mediaType : Str)
    (doctype : Option Str) (address : IRI) : Option Result :=
  match parser.parse src with
  | some root => processHtml p { root, mediaType, doctype, address }
  | none => none

/-- §2.2: "An RDFa processor MUST implement all of the mandatory features specified in the RDFa
Core 1.1 specification" and "MUST support any mandatory features described in this
specification": a processor (a map from documents to graphs) conforms on the modelled rule sets
when its graph agrees, up to blank-node renaming, with `processHtml`. -/
def ConformingProcessor (p : Params) (proc : Document → Graph) : Prop :=
  ∀ d r, processHtml p d = some r → (proc d).iso r.graph = true

/-! ## §2.1 Document conformance -/

/-- The HTML5 facts the conformance criteria delegate (parameters). -/
structure Html5 where
  /-- "All document conformance requirements stated as mandatory in the HTML5 specification". -/
  conforming : Node → Bool
  /-- The HTML5 content model: may this attribute (e.g. `@href`, `@src`) occur on this element? -/
  attributeAllowed : Str → Str → Bool
  /-- HTML5 flow content (for elements other than `link`/`meta` with `@property`). -/
  flowContent : Str → Bool

inductive Severity where
  | error
  | warning
  deriving DecidableEq, Repr

structure Finding where
  severity : Severity
  text : Str
  deriving DecidableEq, Repr

/-- §2.1: "Non-XML mode HTML+RDFa 1.1 documents SHOULD be labeled with the Internet Media Type
text/html"; "XML mode XHTML5+RDFa 1.1 documents SHOULD be labeled with ... application/xhtml+xml
..., MUST NOT use a DOCTYPE declaration for XHTML+RDFa 1.0 or XHTML+RDFa 1.1, and SHOULD NOT use
the @version attribute". -/
def modeFindings (xmlMode : Bool) (d : Document) : List Finding :=
  if xmlMode then
    (if d.mediaType != mediaXhtml then [⟨.warning, hs% "XML mode document not labelled application/xhtml+xml"⟩] else []) ++
    (match d.doctype with
     | some dt => if dt == doctypeRdfa10 || dt == doctypeRdfa11 then [⟨.error, hs% "XHTML+RDFa DOCTYPE in an XHTML5 document"⟩] else []
     | none => []) ++
    (if (rootVersion d.root).isSome then [⟨.warning, hs% "@version used"⟩] else [])
  else
    if d.mediaType != mediaTextHtml then [⟨.warning, hs% "non-XML mode document not labelled text/html"⟩] else []

/-! ## §4 Extensions to the HTML5 syntax -/

/-- RDFa Lite 1.1 §2 attributes: "@vocab, @typeof, @property, @resource, and @prefix". -/
def liteAttributes : List Str := [hs% "vocab", hs% "typeof", hs% "property", hs% "resource", hs% "prefix"]

/-- §4: "@vocab, @typeof, @property, @resource, @prefix, @content, @about, @rel, @rev,
@datatype, and @inlist" (allowed on all elements for HTML+RDFa conformance). -/
def fullAttributes : List Str :=
  liteAttributes ++ [hs% "content", hs% "about", hs% "rel", hs% "rev", hs% "datatype", hs% "inlist"]

/-- The two conformance targets of §2.1: "HTML+RDFa and HTML+RDFa Lite". -/
inductive Profile where
  | lite
  | full
  deriving DecidableEq, Repr

def Profile.attributes : Profile → List Str
  | .lite => liteAttributes
  | .full => fullAttributes

/-- §4: the RDFa attributes of the profile "are allowed on all elements in the HTML5 content
model"; "All other attributes that RDFa may process, such as @href and @src, are only allowed
when consistent with the content model for that element"; `@xmlns:` attributes are conforming
(§5.2, checked separately). -/
def attributeConforms (h : Html5) (prof : Profile) (elem attr : Str) : Bool :=
  prof.attributes.contains attr || isXmlnsAttr attr || h.attributeAllowed elem attr

/-- §4: "when link or meta elements contain the RDFa @property attribute and are used in the body
of an HTML5 document, they MUST be considered flow content". -/
def isFlowContent (h : Html5) (elem : Str) (as : Attrs) : Bool :=
  ((elem == hs% "link" || elem == hs% "meta") && as.has (hs% "property")) || h.flowContent elem

/-- §4: "If the RDFa @property attribute is present on the link element, the @rel attribute is
not required. If the RDFa @resource attribute is present on the link element, the @href
attribute is not required." (HTML5 otherwise requires both `@rel`, or `@itemprop`, and `@href`.) -/
def linkConforms (as : Attrs) : Bool :=
  (as.has (hs% "rel") || as.has (hs% "property") || as.has (hs% "itemprop")) &&
  (as.has (hs% "href") || as.has (hs% "resource"))

/-- §4: "If the RDFa @property attribute is present on the meta element, neither the @name,
@http-equiv, nor @charset attributes are required and the @content attribute MUST be
specified." (HTML5 otherwise requires one of `@name`, `@http-equiv`, `@charset`, `@itemprop`.) -/
def metaConforms (as : Attrs) : Bool :=
  if as.has (hs% "property") then as.has (hs% "content")
  else as.has (hs% "name") || as.has (hs% "http-equiv") || as.has (hs% "charset") || as.has (hs% "itemprop")

/-- §3.1 item 4: "When both @lang and @xml:lang are specified on the same element, they MUST have
the same value." -/
def langConsistent (as : Attrs) : Bool :=
  match as.get? (hs% "lang"), as.get? (hs% "xml:lang") with
  | some a, some b => a == b
  | _, _ => true

/-! ## §5.2 Conformance of `@xmlns:` attributes (Namespaces in XML 1.1, §3) -/

/-- Namespaces in XML `NCName` (an XML `Name` without colons): `NameStartChar ::= [A-Z] | "_" | [a-z] |
[#xC0-#xD6] | [#xD8-#xF6] | [#xF8-#x2FF] | [#x370-#x37D] | [#x37F-#x1FFF] | [#x200C-#x200D] |
[#x2070-#x218F] | [#x2C00-#x2FEF] | [#x3001-#xD7FF] | [#xF900-#xFDCF] | [#xFDF0-#xFFFD] |
[#x10000-#xEFFFF]` and `NameChar ::= NameStartChar | "-" | "." | [0-9] | #xB7 | [#x0300-#x036F] |
[#x203F-#x2040]` (XML 1.1 Name characters without the colon, as in Namespaces in XML 1.1). -/
def isNCNameStart (c : Char) : Bool :=
  let n := c.toNat
  c == '_' || (0x41 ≤ n && n ≤ 0x5A) || (0x61 ≤ n && n ≤ 0x7A) ||
  (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) || (0xF8 ≤ n && n ≤ 0x2FF) ||
  (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) || (0x200C ≤ n && n ≤ 0x200D) ||
  (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) || (0x3001 ≤ n && n ≤ 0xD7FF) ||
  (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) || (0x10000 ≤ n && n ≤ 0xEFFFF)
def isNCNameChar (c : Char) : Bool :=
  let n := c.toNat
  isNCNameStart c || c == '-' || c == '.' || (0x30 ≤ n && n ≤ 0x39) || n == 0xB7 ||
  (0x300 ≤ n && n ≤ 0x36F) || (0x203F ≤ n && n ≤ 0x2040)
def isNCName (s : Str) : Bool :=
  match s with
  | c :: r => isNCNameStart c && r.all isNCNameChar
  | [] => false

def xmlNamespace : IRI := hs% "http://www.w3.org/XML/1998/namespace"
def xmlnsNamespace : IRI := hs% "http://www.w3.org/2000/xmlns/"

/-- §5.2: "All attributes starting with a case insensitive prefix matching '@xmlns:' MUST
conform to the production rules outlined in Namespaces in XML [xml-names11], Section 3":
`PrefixedAttName ::= 'xmlns:' NCName`; "The prefix xml ... MUST NOT be bound to any other
namespace name"; "The prefix xmlns MUST NOT be declared"; no other prefix may be bound to the
`xml` or `xmlns` namespace names. (An empty value undeclares a prefix in Namespaces in XML 1.1
and is allowed.) -/
def xmlnsAttrConforms (name value : Str) : Bool :=
  let p := (lower name).drop 6
  isNCName p &&
    (if p == hs% "xml" then value == xmlNamespace
     else if p == hs% "xmlns" then false
     else value != xmlNamespace && value != xmlnsNamespace)

/-- §5.2: "Conformance checkers SHOULD generate warnings noting that the use of @xmlns: is
deprecated"; non-conforming declarations "MUST NOT be accepted as conforming". -/
def xmlnsFindings (as : Attrs) : List Finding :=
  (as.filter (fun kv => isXmlnsAttr kv.1)).flatMap (fun kv =>
    ⟨.warning, hs% "@xmlns: is deprecated: " ++ kv.1⟩ ::
      (if xmlnsAttrConforms kv.1 kv.2 then [] else [⟨.error, hs% "non-conforming namespace declaration: " ++ kv.1⟩]))

/-- The §4, §5.2 and §3.1 item 4 findings for one element (`inBody`: inside `body`). -/
def elementFindings (h : Html5) (prof : Profile) (inBody : Bool) (n : Str) (as : Attrs) : List Finding :=
  (as.filter (fun kv => !attributeConforms h prof n kv.1)).map (fun kv => ⟨.error, hs% "attribute not allowed: " ++ kv.1⟩) ++
  (if n == hs% "link" && !linkConforms as then [⟨.error, hs% "link lacks @rel/@property or @href/@resource"⟩] else []) ++
  (if n == hs% "meta" && !metaConforms as then [⟨.error, hs% "meta with @property lacks @content"⟩] else []) ++
  (if inBody && (n == hs% "link" || n == hs% "meta") && !isFlowContent h n as && !as.has (hs% "itemprop")
   then [⟨.error, hs% "link/meta in body is not flow content"⟩] else []) ++
  (if langConsistent as then [] else [⟨.error, hs% "@lang and @xml:lang differ"⟩]) ++
  xmlnsFindings as

mutual
def treeFindings (h : Html5) (prof : Profile) (inBody : Bool) : Node → List Finding
  | .text _ => []
  | .element n as cs =>
    elementFindings h prof inBody n as ++ treeFindingsList h prof (inBody || n == hs% "body") cs
def treeFindingsList (h : Html5) (prof : Profile) (inBody : Bool) : List Node → List Finding
  | [] => []
  | c :: cs => treeFindings h prof inBody c ++ treeFindingsList h prof inBody cs
end

/-- §2.1: an HTML document "including RDFa markup" conforms to the profile when HTML5's mandatory
conformance requirements hold and no error-level finding remains (SHOULD-level findings are
warnings). -/
def documentConforms (h : Html5) (prof : Profile) (xmlMode : Bool) (d : Document) : Bool :=
  h.conforming d.root &&
    ((modeFindings xmlMode d ++ treeFindings h prof false d.root).all (fun f => f.severity != .error))

/-! ## §5.3-§5.5 Namespace-aware views of `@xmlns:` -/

/-- §5.3: "([namespace name], [local name], [normalized value]) namespace tuples". -/
structure NsTuple where
  namespaceName : Str
  localName : Str
  normalizedValue : Str
  deriving DecidableEq, Repr

/-- §5.3, the added coercion rule: "Given a standard @xmlns: definition,
xmlns:foo="http://example.org/bar#", the [namespace name] is http://www.w3.org/2000/xmlns/, the
[local name] is foo, and the [normalized value] is http://example.org/bar#". -/
def coerceXmlns (name value : Str) : Option NsTuple :=
  if isXmlnsAttr name then some ⟨xmlnsNamespace, (lower name).drop 6, value⟩ else none

/-- An attribute information item of the XML Infoset (the properties §5.4 uses). -/
structure InfosetAttr where
  pfx : Option Str
  localName : Str
  normalizedValue : Str
  deriving DecidableEq, Repr

/-- An element information item: its [namespace attributes] and [attributes]. -/
structure InfosetElement where
  namespaceAttributes : List InfosetAttr
  attributes : List InfosetAttr

/-- §5.4.1 step 1, as written: "For each attribute in the [namespace attributes] list that has a
[prefix] value, create an [IRI mapping] by storing the [prefix] as the value to be mapped".
For `xmlns:foo` the infoset [prefix] is `xmlns`, so this maps `xmlns` (see the Observations). -/
def infosetStep1Literal (e : InfosetElement) : Mappings :=
  e.namespaceAttributes.filterMap (fun a => a.pfx.map (fun p => (p, a.normalizedValue)))

/-- §5.4.1 step 1 as Example 13 requires (the [local name] is the prefix declared). -/
def infosetStep1 (e : InfosetElement) : Mappings :=
  e.namespaceAttributes.filterMap (fun a => a.pfx.map (fun _ => (a.localName, a.normalizedValue)))

/-- §5.4.1 step 2: "For each attribute in the [attributes] list that has no value for [prefix]
and a [local name] that starts with @xmlns:, create an [IRI mapping] by storing the [local name]
part with the @xmlns: characters removed". -/
def infosetStep2 (e : InfosetElement) : Mappings :=
  e.attributes.filterMap (fun a =>
    if a.pfx.isNone && (hs% "xmlns:").isPrefixOf a.localName then some (a.localName.drop 6, a.normalizedValue) else none)

def extractInfoset (e : InfosetElement) : Mappings := infosetStep1 e ++ infosetStep2 e

/-- §5.4.2: "For each Attribute Information Item specific to RDFa in the infoset [attributes]
list that has a [prefix] with no value, extract and use the [normalized value]". -/
def infosetRdfaAttr (e : InfosetElement) (name : Str) : Option Str :=
  match e.attributes.find? (fun a => a.pfx.isNone && a.localName == name) with
  | some a => some a.normalizedValue
  | none => none

/-- A DOM Level 2 `Attr`: namespace prefix, local name, node value. -/
structure DomAttr where
  namespacePrefix : Option Str
  localName : Str
  nodeValue : Str
  deriving DecidableEq, Repr

/-- §5.5 (DOM Level 1): "Each Attr.name that starts with the text string @xmlns: specifies a CURIE
prefix mapping. The value to be mapped is the string after the @xmlns: substring". -/
def extractDom1 (as : Attrs) : Mappings :=
  as.filterMap (fun kv => if (hs% "xmlns:").isPrefixOf kv.1 then some (kv.1.drop 6, kv.2) else none)

/-- §5.5.1 steps 1 and 2 (DOM Level 2): prefix `xmlns` gives (local name, value); null prefix
with a local name starting `xmlns:` gives (rest, value). -/
def extractDom2 (as : List DomAttr) : Mappings :=
  as.filterMap (fun a =>
    match a.namespacePrefix with
    | some p => if p == hs% "xmlns" then some (a.localName, a.nodeValue) else none
    | none => if (hs% "xmlns:").isPrefixOf a.localName then some (a.localName.drop 6, a.nodeValue) else none)

/-- §5.5.2: "For each RDFa attribute in the [Node.attributes] list that has a [namespace prefix]
that is null, extract and use [Node.nodeValue] as the value." -/
def domRdfaAttr (as : List DomAttr) (name : Str) : Option Str :=
  match as.find? (fun a => a.namespacePrefix.isNone && a.localName == name) with
  | some a => some a.nodeValue
  | none => none

end Owl2Verify.SemWeb.Full.HtmlRdfa
