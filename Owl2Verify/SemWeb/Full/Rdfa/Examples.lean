/-
RDFa Core 1.1 - Third Edition, part 5: validation. The document's own examples (sections 2.2,
6, 7.3, 7.4, 8, 9, 10, appendix B) are run through the executable model and compared with the
triples the document lists, by `decide +kernel` (kernel evaluation, no extra axioms).

Test parameters: `simpleResolve` is a simplified RFC 3986 §5.2 resolver (enough for the
examples: absolute references, empty, fragment-only, absolute-path and relative-path
references, without dot-segment removal); `serialize` is a naive XML serialiser standing in
for Exclusive XML Canonicalization. Both are instances of the parameters, used only here.
Example documents are given as abstract DOM trees; XHTML-specific `xmlns` attributes and
`base` elements are left out (the base is passed directly).
-/
import Owl2Verify.SemWeb.Full.Rdfa.Expansion

namespace Owl2Verify.SemWeb.Full.Rdfa.Examples
open Owl2Verify.SemWeb.Full.Rdfa

set_option maxRecDepth 200000

/-! ## Test parameters -/

def takeUntil (p : Char → Bool) : List Char → List Char
  | [] => []
  | c :: cs => if p c then [] else c :: takeUntil p cs

/-- Everything up to and including the last `/`. -/
def dirPart (l : List Char) : List Char :=
  (l.reverse.dropWhile (· != '/')).reverse

/-- `scheme://authority` of an absolute IRI. -/
def schemeAuthority (l : List Char) : List Char :=
  match splitFirstColon l with
  | some (sch, '/' :: '/' :: rest) => sch ++ [':', '/', '/'] ++ takeUntil (· == '/') rest
  | some (sch, _) => sch ++ [':']
  | none => []

/-- Simplified RFC 3986 §5.2 reference resolution (test instance of `Host.resolve`). -/
def simpleResolve (base ref : Str) : IRI :=
  let b := takeUntil (· == '#') base
  match ref with
  | [] => b
  | '#' :: _ => b ++ ref
  | '/' :: '/' :: _ => takeUntil (· == ':') b ++ [':'] ++ ref
  | '/' :: _ => schemeAuthority b ++ ref
  | l => if defaultIsAbsIRI ref then ref else dirPart (takeUntil (· == '?') b) ++ l

mutual
/-- Naive XML serialisation (test instance of `Host.xmlLiteral`; namespace declarations are
not added). -/
def serNode : Node → Str
  | .text s => s
  | .element n as cs => (cs% "<") ++ n ++ serAttrs as ++ (cs% ">") ++ serNodes cs ++ (cs% "</") ++ n ++ (cs% ">")
def serNodes : List Node → Str
  | [] => (cs% "")
  | n :: ns => serNode n ++ serNodes ns
def serAttrs : Attrs → Str
  | [] => (cs% "")
  | (k, v) :: as => (cs% " ") ++ k ++ (cs% "=\"") ++ v ++ (cs% "\"") ++ serAttrs as
end

def serialize (_ : Attrs) (cs : List Node) : Str := serNodes cs

/-- A bare host (no initial context). -/
def Hb : Host := { resolve := simpleResolve, xmlLiteral := serialize }

/-- The RDFa 1.1 initial context as computed by `initialContextOf` (checked below). -/
def rdfa11Context : InitialContextData :=
  { prefixes := [
  ((cs% "as"), (cs% "https://www.w3.org/ns/activitystreams#")),
  ((cs% "csvw"), (cs% "http://www.w3.org/ns/csvw#")),
  ((cs% "dcat"), (cs% "http://www.w3.org/ns/dcat#")),
  ((cs% "dqv"), (cs% "http://www.w3.org/ns/dqv#")),
  ((cs% "duv"), (cs% "https://www.w3.org/ns/duv#")),
  ((cs% "grddl"), (cs% "http://www.w3.org/2003/g/data-view#")),
  ((cs% "jsonld"), (cs% "http://www.w3.org/ns/json-ld#")),
  ((cs% "ldp"), (cs% "http://www.w3.org/ns/ldp#")),
  ((cs% "ma"), (cs% "http://www.w3.org/ns/ma-ont#")),
  ((cs% "oa"), (cs% "http://www.w3.org/ns/oa#")),
  ((cs% "odrl"), (cs% "http://www.w3.org/ns/odrl/2/")),
  ((cs% "org"), (cs% "http://www.w3.org/ns/org#")),
  ((cs% "owl"), (cs% "http://www.w3.org/2002/07/owl#")),
  ((cs% "prov"), (cs% "http://www.w3.org/ns/prov#")),
  ((cs% "qb"), (cs% "http://purl.org/linked-data/cube#")),
  ((cs% "rdf"), (cs% "http://www.w3.org/1999/02/22-rdf-syntax-ns#")),
  ((cs% "rdfa"), (cs% "http://www.w3.org/ns/rdfa#")),
  ((cs% "rdfs"), (cs% "http://www.w3.org/2000/01/rdf-schema#")),
  ((cs% "rif"), (cs% "http://www.w3.org/2007/rif#")),
  ((cs% "rr"), (cs% "http://www.w3.org/ns/r2rml#")),
  ((cs% "sd"), (cs% "http://www.w3.org/ns/sparql-service-description#")),
  ((cs% "skos"), (cs% "http://www.w3.org/2004/02/skos/core#")),
  ((cs% "skosxl"), (cs% "http://www.w3.org/2008/05/skos-xl#")),
  ((cs% "ssn"), (cs% "http://www.w3.org/ns/ssn/")),
  ((cs% "sosa"), (cs% "http://www.w3.org/ns/sosa/")),
  ((cs% "time"), (cs% "http://www.w3.org/2006/time#")),
  ((cs% "void"), (cs% "http://rdfs.org/ns/void#")),
  ((cs% "wdr"), (cs% "http://www.w3.org/2007/05/powder#")),
  ((cs% "wdrs"), (cs% "http://www.w3.org/2007/05/powder-s#")),
  ((cs% "xhv"), (cs% "http://www.w3.org/1999/xhtml/vocab#")),
  ((cs% "xml"), (cs% "http://www.w3.org/XML/1998/namespace")),
  ((cs% "xsd"), (cs% "http://www.w3.org/2001/XMLSchema#")),
  ((cs% "cc"), (cs% "http://creativecommons.org/ns#")),
  ((cs% "ctag"), (cs% "http://commontag.org/ns#")),
  ((cs% "dc"), (cs% "http://purl.org/dc/terms/")),
  ((cs% "dcterms"), (cs% "http://purl.org/dc/terms/")),
  ((cs% "dc11"), (cs% "http://purl.org/dc/elements/1.1/")),
  ((cs% "foaf"), (cs% "http://xmlns.com/foaf/0.1/")),
  ((cs% "gr"), (cs% "http://purl.org/goodrelations/v1#")),
  ((cs% "ical"), (cs% "http://www.w3.org/2002/12/cal/icaltzd#")),
  ((cs% "og"), (cs% "http://ogp.me/ns#")),
  ((cs% "rev"), (cs% "http://purl.org/stuff/rev#")),
  ((cs% "sioc"), (cs% "http://rdfs.org/sioc/ns#")),
  ((cs% "v"), (cs% "http://rdf.data-vocabulary.org/#")),
  ((cs% "vcard"), (cs% "http://www.w3.org/2006/vcard/ns#")),
  ((cs% "schema"), (cs% "http://schema.org/"))
    ]
    terms := [((cs% "describedby"), (cs% "http://www.w3.org/2007/05/powder-s#describedby")),
              ((cs% "license"), (cs% "http://www.w3.org/1999/xhtml/vocab#license")),
              ((cs% "role"), (cs% "http://www.w3.org/1999/xhtml/vocab#role"))]
    vocab := none }

/-- §9: the initial context document yields 46 prefix mappings, the three terms
describedby, license and role, and no default vocabulary. -/
theorem rdfa11Context_extracted : initialContextOf Hb rdfa11ContextGraph = rdfa11Context := by
  decide +kernel

/-- The XML+RDFa host of §4.3 with the RDFa 1.1 initial context. -/
def X : Host := xmlRdfaHost simpleResolve serialize rdfa11Context

/-! ## Helpers for writing expected graphs -/

def E (n : Str) (as : Attrs) (cs : List Node) : Node := .element n as cs
def T (s : Str) : Node := .text s
def iri (s : Str) : Resource := .iri s
def bn (s : Str) : Resource := .bnode (.named s)
def r (x : Resource) : Term := .res x
def lit (s : Str) : Term := .lit (.plain s none)
def litL (s l : Str) : Term := .lit (.plain s (some l))
def typed (s d : Str) : Term := .lit (.typed s d)
def tr (s p : Resource) (o : Term) : Triple := ⟨s, p, o⟩

def renB (m : List (Nat × Str)) : BNode → BNode
  | .gen n => match m.lookup n with | some s => .named s | none => .gen n
  | b => b
def renR (m : List (Nat × Str)) : Resource → Resource
  | .bnode b => .bnode (renB m b)
  | x => x
def renT (m : List (Nat × Str)) : Term → Term
  | .res x => .res (renR m x)
  | t => t
/-- Rename generated blank nodes `gen n` to the labels used in the document's examples. -/
def ren (m : List (Nat × Str)) (g : Graph) : Graph :=
  g.map (fun t => ⟨renR m t.s, renR m t.p, renT m t.o⟩)

def FOAF := (cs% "http://xmlns.com/foaf/0.1/")
def DC := (cs% "http://purl.org/dc/terms/")
def DBP := (cs% "http://dbpedia.org/property/")
def DBPO := (cs% "http://dbpedia.org/ontology/")
def DBR := (cs% "http://dbpedia.org/resource/")
def CAL := (cs% "http://www.w3.org/2002/12/cal/ical#")
def XSD := (cs% "http://www.w3.org/2001/XMLSchema#")
def BIBO := (cs% "http://purl.org/ontology/bibo/")
def EXNS := (cs% "http://www.example.com/ns/")
def SCHEMA := (cs% "http://schema.org/")

/-- Base IRI of the example documents ("<>" in the document's Turtle). -/
def B : IRI := (cs% "http://www.example.org/doc")

/-- Prefixes the examples use without declaring them, declared on the root element. -/
def P : Str := (cs% "dbp: http://dbpedia.org/property/ dbp-owl: http://dbpedia.org/ontology/ dbr: http://dbpedia.org/resource/ cal: http://www.w3.org/2002/12/cal/ical# bibo: http://purl.org/ontology/bibo/ ex: http://www.example.com/ns/")

/-- An example fragment placed in the body of a document. -/
def doc (cs : List Node) : Node := E (cs% "html") [((cs% "prefix"), P)] [E (cs% "body") [] cs]

/-- Output graph of a fragment with the XML+RDFa host. -/
def run (cs : List Node) (o : Options := {}) : Graph := outputGraph X B (doc cs) o

def einstein := iri (DBR ++ (cs% "Albert_Einstein"))
def germanEmpire := iri (DBR ++ (cs% "German_Empire"))
def spinoza := iri (DBR ++ (cs% "Baruch_Spinoza"))
def p_ (ns l : Str) : Resource := iri (ns ++ l)

/-! ## Section 6 and 7.4: CURIE, IRI and term processing -/

def envDbr : CurieEnv :=
  { mappings := [((cs% "dbr"), DBR), ((cs% "foaf"), FOAF)], defaultPrefix := some xhvNS, base := B }
def teNone : TermEnv := { vocab := none, terms := rdfa11Context.terms }

/-- Examples 36, 37, 38: a full IRI, a CURIE and a safe CURIE in @about denote the same IRI. -/
def chk_ex36_38 : Bool :=
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "http://dbpedia.org/resource/Albert_Einstein")).1 == some einstein &&
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "dbr:Albert_Einstein")).1 == some einstein &&
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "[dbr:Albert_Einstein]")).1 == some einstein

/-- Example 39: `@about="[Albert_Einstein]"` "would not set a new subject"; Example 40:
`@about="Albert_Einstein"` is "a valid relative IRI". -/
def chk_ex39_40 : Bool :=
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "[Albert_Einstein]")).1 == none &&
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "Albert_Einstein")).1 == some (iri (cs% "http://www.example.org/Albert_Einstein"))

/-- §7.4 Notes: `@about=""` resolves to the base; `@about="[]"` "does not result in an IRI";
§7.4.5: "_: is also a valid reference for one specific bnode"; §6: `:p` uses the default
prefix mapping; an unbound prefix in a safe CURIE is ignored with a warning. -/
def chk_74_notes : Bool :=
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "")).1 == some (iri B) &&
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "[]")).1 == none &&
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "_:")).1 == some (bn (cs% "")) &&
  (evalSafeCurieOrCurieOrIRI Hb envDbr (cs% ":next")).1 == some (iri (xhvNS ++ (cs% "next"))) &&
  evalSafeCurieOrCurieOrIRI Hb envDbr (cs% "[nope:x]") == (none, [warnCurie (cs% "[nope:x]")])

/-- §6 Note: a prefix 'mailto' mapped to http://www.example.com/addresses/ overshadows the
scheme: `mailto:user@example.com` becomes http://www.example.com/addresses/user@example.com. -/
def chk_mailto_overshadow : Bool :=
  (evalSafeCurieOrCurieOrIRI Hb { envDbr with mappings := [((cs% "mailto"), (cs% "http://www.example.com/addresses/"))] }
     (cs% "mailto:user@example.com")).1 == some (iri (cs% "http://www.example.com/addresses/user@example.com"))

/-- §6: prefixes are compared case-insensitively; §7.5 step 3: the prefix is lower-cased. -/
def chk_prefix_case : Bool :=
  parsePrefixAttr Hb (cs% "FOAF: http://xmlns.com/foaf/0.1/  dc: http://purl.org/dc/terms/") ==
    [((cs% "foaf"), FOAF), ((cs% "dc"), DC)] &&
  (evalCurie Hb envDbr (cs% "FOAF:name")) == .resolved (iri (FOAF ++ (cs% "name"))) &&
  -- "_" mappings are ignored; a prefix token without a following IRI is dropped
  ([((cs% "_"), (cs% "http://x/"))] : List (Str × IRI)).foldl addMapping [] == [] &&
  parsePrefixAttr Hb (cs% "a:b c: http://c/") == [((cs% "c"), (cs% "http://c/"))]

/-- Example 41/42 (term part): `license` is a term of the initial context and expands to
http://www.w3.org/1999/xhtml/vocab#license, as does the CURIE `xhv:license`; §7.4.3: terms are
first compared case-sensitively, then case-insensitively; a local default vocabulary takes
precedence; an unknown term is ignored with a warning; TERMorCURIEorAbsIRI accepts absolute
IRIs and rejects relative ones. -/
def chk_terms : Bool :=
  let env : CurieEnv := { mappings := rdfa11Context.prefixes, defaultPrefix := some xhvNS, base := B }
  (evalTermOrCurieOrAbsIRI Hb env teNone (cs% "license")).1 == some (iri (xhvNS ++ (cs% "license"))) &&
  (evalTermOrCurieOrAbsIRI Hb env teNone (cs% "xhv:license")).1 == some (iri (xhvNS ++ (cs% "license"))) &&
  (evalTermOrCurieOrAbsIRI Hb env teNone (cs% "LICENSE")).1 == some (iri (xhvNS ++ (cs% "license"))) &&
  (evalTermOrCurieOrAbsIRI Hb env { teNone with vocab := some FOAF } (cs% "license")).1 == some (iri (FOAF ++ (cs% "license"))) &&
  evalTermOrCurieOrAbsIRI Hb env teNone (cs% "name") == (none, [warnTerm (cs% "name")]) &&
  (evalTermOrCurieOrAbsIRI Hb env teNone (cs% "http://example.org/p")).1 == some (iri (cs% "http://example.org/p")) &&
  (evalTermOrCurieOrAbsIRI Hb env teNone (cs% "relative/path")).1 == none &&
  (evalTermOrCurieOrAbsIRIs Hb env teNone (cs% "  foaf:name  license bogus:x ")).1 ==
    [iri (FOAF ++ (cs% "name")), iri (xhvNS ++ (cs% "license")), iri (cs% "bogus:x")]

/-- §7.4.3 term production: "a 'term' in RDFa is an XML NCName that also permits slash as a
non-leading character". -/
def chk_term_syntax : Bool :=
  Hb.isTerm (cs% "license") && Hb.isTerm (cs% "a/b") && !Hb.isTerm (cs% "/a") && !Hb.isTerm (cs% "a:b") && !Hb.isTerm (cs% "") &&
  !Hb.isTerm (cs% "1a")

/-- Appendix A datatypes: lexical tests. -/
def chk_appA : Bool :=
  isCURIE Hb (cs% "dbr:Albert_Einstein") && isSafeCURIE Hb (cs% "[dbr:x]") && !isSafeCURIE Hb (cs% "dbr:x") &&
  isTERM Hb (cs% "license") && isTERMorCURIEorAbsIRIs Hb (cs% "license foaf:name http://x/y") &&
  isCURIE Hb (cs% "http://x")   -- `http://x` parses as a CURIE without prefix (see Observations)

/-! ## Section 2.2 examples -/

/-- Example 10 and its output, Example 11 (plus the `rdfa:usesVocabulary` triple of step 2,
which Example 11 does not show). -/
def ex10 : List Node :=
  [E (cs% "div") [((cs% "vocab"), FOAF), ((cs% "about"), (cs% "#me"))]
    [T (cs% "My name is "), E (cs% "span") [((cs% "property"), (cs% "name"))] [T (cs% "John Doe")], T (cs% " and my blog is called "),
     E (cs% "a") [((cs% "rel"), (cs% "homepage")), ((cs% "href"), (cs% "http://example.org/blog/"))] [T (cs% "Understanding Semantics")]]]
def ex11 : Graph :=
  [tr (iri (B ++ (cs% "#me"))) (p_ FOAF (cs% "name")) (lit (cs% "John Doe")),
   tr (iri (B ++ (cs% "#me"))) (p_ FOAF (cs% "homepage")) (r (iri (cs% "http://example.org/blog/"))),
   tr (iri B) (iri rdfaUsesVocabulary) (r (iri FOAF))]
def chk_ex10 : Bool := (run ex10).sameSet ex11

/-- Example 12: @property with @href instead of @rel gives the same triples. -/
def ex12 : List Node :=
  [E (cs% "div") [((cs% "vocab"), FOAF), ((cs% "about"), (cs% "#me"))]
    [T (cs% "My name is "), E (cs% "span") [((cs% "property"), (cs% "name"))] [T (cs% "John Doe")], T (cs% " and my blog is called "),
     E (cs% "a") [((cs% "property"), (cs% "homepage")), ((cs% "href"), (cs% "http://example.org/blog/"))] [T (cs% "Understanding Semantics")]]]
def chk_ex12 : Bool := (run ex12).sameSet ex11

/-! ## Section 7.3 chaining -/

/-- Example 24: an object resource becomes the subject of nested statements. -/
def ex24 : List Node :=
  [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))]
    [E (cs% "span") [((cs% "property"), (cs% "foaf:name"))] [T (cs% "Albert Einstein")],
     E (cs% "span") [((cs% "property"), (cs% "dbp:dateOfBirth")), ((cs% "datatype"), (cs% "xsd:date"))] [T (cs% "1879-03-14")],
     E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace")), ((cs% "resource"), DBR ++ (cs% "German_Empire"))]
       [E (cs% "span") [((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]]]]
def ex24out : Graph :=
  [tr einstein (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
   tr einstein (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1879-03-14") (XSD ++ (cs% "date"))),
   tr einstein (p_ DBP (cs% "birthPlace")) (r germanEmpire),
   tr germanEmpire (p_ DBP (cs% "conventionalLongName")) (lit (cs% "the German Empire"))]
def chk_ex24 : Bool := (run ex24).sameSet ex24out

/-- Example 30: with @property instead of @rel, "The subject for 'the German Empire' would
remain Albert Einstein". -/
def ex30 : List Node :=
  [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))]
    [E (cs% "div") [((cs% "property"), (cs% "dbp:birthPlace")), ((cs% "resource"), DBR ++ (cs% "German_Empire"))]
       [E (cs% "span") [((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]]]]
def chk_ex30 : Bool :=
  (run ex30).sameSet
    [tr einstein (p_ DBP (cs% "birthPlace")) (r germanEmpire),
     tr einstein (p_ DBP (cs% "conventionalLongName")) (lit (cs% "the German Empire"))]

/-! ## Section 7.4.1 and 7.4.4 -/

/-- Example 35: "the IRIs expressed by the following two CURIEs are different, despite the
common prefix, because the prefix mappings are locally scoped". -/
def ex35 : List Node :=
  [E (cs% "div") [((cs% "prefix"), (cs% "dbr: http://dbpedia.org/resource/"))]
     [E (cs% "div") [((cs% "about"), (cs% "dbr:Albert_Einstein")), ((cs% "property"), (cs% "foaf:name"))] [T (cs% "A")]],
   E (cs% "div") [((cs% "prefix"), (cs% "dbr: http://someotherdb.org/resource/"))]
     [E (cs% "div") [((cs% "about"), (cs% "dbr:Albert_Einstein")), ((cs% "property"), (cs% "foaf:name"))] [T (cs% "A")]]]
def chk_ex35 : Bool :=
  (run ex35).sameSet
    [tr einstein (p_ FOAF (cs% "name")) (lit (cs% "A")),
     tr (iri (cs% "http://someotherdb.org/resource/Albert_Einstein")) (p_ FOAF (cs% "name")) (lit (cs% "A"))]

/-- Examples 41/42: `rel="license"` and `rel="xhv:license"` "would each generate" the triple
`<> xhv:license <http://example.org/license.html>`. -/
def chk_ex41 : Bool :=
  (run [E (cs% "link") [((cs% "rel"), (cs% "license")), ((cs% "href"), (cs% "http://example.org/license.html"))] []]).sameSet
    [tr (iri B) (iri (xhvNS ++ (cs% "license"))) (r (iri (cs% "http://example.org/license.html")))] &&
  (run [E (cs% "link") [((cs% "rel"), (cs% "xhv:license")), ((cs% "href"), (cs% "http://example.org/license.html"))] []]).sameSet
    [tr (iri B) (iri (xhvNS ++ (cs% "license"))) (r (iri (cs% "http://example.org/license.html")))]

/-- Examples 43/44: explicitly named blank nodes. -/
def ex43 : List Node :=
  [E (cs% "link") [((cs% "about"), (cs% "_:john")), ((cs% "rel"), (cs% "foaf:mbox")), ((cs% "href"), (cs% "mailto:john@example.org"))] [],
   E (cs% "link") [((cs% "about"), (cs% "_:sue")), ((cs% "rel"), (cs% "foaf:mbox")), ((cs% "href"), (cs% "mailto:sue@example.org"))] [],
   E (cs% "link") [((cs% "about"), (cs% "_:john")), ((cs% "rel"), (cs% "foaf:knows")), ((cs% "resource"), (cs% "_:sue"))] []]
def chk_ex43 : Bool :=
  (run ex43).sameSet
    [tr (bn (cs% "john")) (p_ FOAF (cs% "mbox")) (r (iri (cs% "mailto:john@example.org"))),
     tr (bn (cs% "sue")) (p_ FOAF (cs% "mbox")) (r (iri (cs% "mailto:sue@example.org"))),
     tr (bn (cs% "john")) (p_ FOAF (cs% "knows")) (r (bn (cs% "sue")))]

/-! ## Section 8.1 setting the current subject -/

/-- Examples 47/48: metadata in the head concerns the document. -/
def ex47 : Node :=
  E (cs% "html") [] [E (cs% "head") []
    [E (cs% "title") [] [T (cs% "Jo's Friends and Family Blog")],
     E (cs% "link") [((cs% "rel"), (cs% "foaf:primaryTopic")), ((cs% "href"), (cs% "#bbq"))] [],
     E (cs% "meta") [((cs% "property"), (cs% "dc:creator")), ((cs% "content"), (cs% "Jo"))] []],
   E (cs% "body") [] [T (cs% "...")]]
def chk_ex47 : Bool :=
  (outputGraph X B ex47).sameSet
    [tr (iri B) (p_ FOAF (cs% "primaryTopic")) (r (iri (B ++ (cs% "#bbq")))), tr (iri B) (p_ DC (cs% "creator")) (lit (cs% "Jo"))]

/-- Examples 49/50. -/
def ex49 : Node :=
  E (cs% "html") [] [E (cs% "head") [] [E (cs% "title") [] [T (cs% "Jo's Blog")]],
    E (cs% "body") [] [E (cs% "h1") [] [E (cs% "span") [((cs% "property"), (cs% "dc:creator"))] [T (cs% "Jo")], T (cs% "'s blog")],
                 E (cs% "p") [] [T (cs% "Welcome to my blog.")]]]
def chk_ex49 : Bool := (outputGraph X B ex49).sameSet [tr (iri B) (p_ DC (cs% "creator")) (lit (cs% "Jo"))]

/-- Examples 53/54. The text node of the `cal:summary` span is kept as written, with its
surrounding white space (§4.1 "MUST preserve white space"); Example 54 prints it trimmed. -/
def summaryText : Str := (cs% "\n        one last summer barbecue\n      ")
def ex53 : Node :=
  E (cs% "html") [((cs% "prefix"), (cs% "cal: http://www.w3.org/2002/12/cal/ical#"))]
   [E (cs% "head") []
     [E (cs% "title") [] [T (cs% "Jo's Friends and Family Blog")],
      E (cs% "link") [((cs% "rel"), (cs% "foaf:primaryTopic")), ((cs% "href"), (cs% "#bbq"))] [],
      E (cs% "meta") [((cs% "property"), (cs% "dc:creator")), ((cs% "content"), (cs% "Jo"))] []],
    E (cs% "body") []
     [E (cs% "p") [((cs% "about"), (cs% "#bbq")), ((cs% "typeof"), (cs% "cal:Vevent"))]
       [T (cs% "I'm holding"), E (cs% "span") [((cs% "property"), (cs% "cal:summary"))] [T summaryText], T (cs% ", on "),
        E (cs% "span") [((cs% "property"), (cs% "cal:dtstart")), ((cs% "content"), (cs% "2015-09-16T16:00:00-05:00")),
                  ((cs% "datatype"), (cs% "xsd:dateTime"))] [T (cs% "September 16th at 4pm")], T (cs% ".")]]]
def ex54 (summary : Str) : Graph :=
  [tr (iri B) (p_ FOAF (cs% "primaryTopic")) (r (iri (B ++ (cs% "#bbq")))),
   tr (iri B) (p_ DC (cs% "creator")) (lit (cs% "Jo")),
   tr (iri (B ++ (cs% "#bbq"))) (iri rdfType) (r (p_ CAL (cs% "Vevent"))),
   tr (iri (B ++ (cs% "#bbq"))) (p_ CAL (cs% "summary")) (lit summary),
   tr (iri (B ++ (cs% "#bbq"))) (p_ CAL (cs% "dtstart")) (typed (cs% "2015-09-16T16:00:00-05:00") (XSD ++ (cs% "dateTime")))]
def chk_ex53 : Bool := (outputGraph X B ex53).sameSet (ex54 summaryText)
/-- The trimmed literal printed in Example 54 is not produced. -/
def chk_ex53_trim : Bool := !(outputGraph X B ex53).contains
  (tr (iri (B ++ (cs% "#bbq"))) (p_ CAL (cs% "summary")) (lit (cs% "one last summer barbecue")))

/-- Examples 55/56: mailto IRIs as subjects. -/
def chk_ex55 : Bool :=
  (run [T (cs% "John knows "), E (cs% "a") [((cs% "about"), (cs% "mailto:john@example.org")), ((cs% "rel"), (cs% "foaf:knows")), ((cs% "href"), (cs% "mailto:sue@example.org"))] [T (cs% "Sue")],
        T (cs% ". Sue knows "), E (cs% "a") [((cs% "about"), (cs% "mailto:sue@example.org")), ((cs% "rel"), (cs% "foaf:knows")), ((cs% "href"), (cs% "mailto:jim@example.org"))] [T (cs% "Jim")]]).sameSet
    [tr (iri (cs% "mailto:john@example.org")) (p_ FOAF (cs% "knows")) (r (iri (cs% "mailto:sue@example.org"))),
     tr (iri (cs% "mailto:sue@example.org")) (p_ FOAF (cs% "knows")) (r (iri (cs% "mailto:jim@example.org")))]

/-- Examples 57/58: a relative @about. -/
def chk_ex57 : Bool :=
  (run [E (cs% "div") [((cs% "about"), (cs% "photo1.jpg"))] [T (cs% "this photo was taken by "), E (cs% "span") [((cs% "property"), (cs% "dc:creator"))] [T (cs% "Mark Birbeck")]]]).sameSet
    [tr (iri (cs% "http://www.example.org/photo1.jpg")) (p_ DC (cs% "creator")) (lit (cs% "Mark Birbeck"))]

/-- Examples 59/60: @typeof with @about types the @about resource. -/
def chk_ex59 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein")), ((cs% "typeof"), (cs% "foaf:Person"))]
         [E (cs% "span") [((cs% "property"), (cs% "foaf:name"))] [T (cs% "Albert Einstein")],
          E (cs% "span") [((cs% "property"), (cs% "foaf:givenName"))] [T (cs% "Albert")]]]).sameSet
    [tr einstein (iri rdfType) (r (p_ FOAF (cs% "Person"))), tr einstein (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
     tr einstein (p_ FOAF (cs% "givenName")) (lit (cs% "Albert"))]

/-- Examples 61/62: with @rel and no @about, the object of @rel is typed. -/
def chk_ex61 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))]
         [E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace")), ((cs% "resource"), DBR ++ (cs% "German_Empire")), ((cs% "typeof"), SCHEMA ++ (cs% "Country"))] []]]).sameSet
    [tr einstein (p_ DBP (cs% "birthPlace")) (r germanEmpire), tr germanEmpire (iri rdfType) (r (p_ SCHEMA (cs% "Country")))]

/-- Examples 63/64: an isolated @typeof creates a bnode; Example 65 (`resource="_:a"`) gives the
same triples with an explicitly named bnode. -/
def personBody : List Node :=
  [E (cs% "span") [((cs% "property"), (cs% "foaf:name"))] [T (cs% "Albert Einstein")], E (cs% "span") [((cs% "property"), (cs% "foaf:givenName"))] [T (cs% "Albert")]]
def ex64 : Graph :=
  [tr (bn (cs% "a")) (iri rdfType) (r (p_ FOAF (cs% "Person"))), tr (bn (cs% "a")) (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
   tr (bn (cs% "a")) (p_ FOAF (cs% "givenName")) (lit (cs% "Albert"))]
def chk_ex63 : Bool := (ren [(0, (cs% "a"))] (run [E (cs% "div") [((cs% "typeof"), (cs% "foaf:Person"))] personBody])).sameSet ex64
def chk_ex65 : Bool := (run [E (cs% "div") [((cs% "resource"), (cs% "_:a")), ((cs% "typeof"), (cs% "foaf:Person"))] personBody]).sameSet ex64

/-- Examples 66/67 and 68: @rel (or @property) with @typeof and no resource creates a bnode
that is typed and becomes the subject of nested statements. Example 67 does not list the
`rdf:type` triple that step 7 generates. -/
def ex67 : Graph :=
  [tr einstein (p_ DBP (cs% "birthPlace")) (r (bn (cs% "b"))),
   tr (bn (cs% "b")) (iri rdfType) (r (p_ SCHEMA (cs% "Country"))),
   tr (bn (cs% "b")) (p_ DBP (cs% "conventionalLongName")) (lit (cs% "the German Empire"))]
def chk_ex66 : Bool :=
  (ren [(0, (cs% "b"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))]
     [E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace")), ((cs% "typeof"), SCHEMA ++ (cs% "Country"))]
        [E (cs% "span") [((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]]]])).sameSet ex67
def chk_ex68 : Bool :=
  (ren [(0, (cs% "b"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))]
     [E (cs% "div") [((cs% "property"), (cs% "dbp:birthPlace")), ((cs% "typeof"), SCHEMA ++ (cs% "Country"))]
        [E (cs% "span") [((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]]]])).sameSet ex67

/-- Example 72 and its output, Examples 73 and 74 (inheriting the subject from @resource). -/
def einsteinHead : List Node :=
  [E (cs% "span") [((cs% "property"), (cs% "foaf:name"))] [T (cs% "Albert Einstein")],
   E (cs% "span") [((cs% "property"), (cs% "dbp:dateOfBirth")), ((cs% "datatype"), (cs% "xsd:date"))] [T (cs% "1879-03-14")]]
def ex73 : Graph :=
  [tr einstein (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
   tr einstein (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1879-03-14") (XSD ++ (cs% "date"))),
   tr einstein (p_ DBP (cs% "birthPlace")) (r germanEmpire)]
def chk_ex72 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))] (einsteinHead ++
     [E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace")), ((cs% "resource"), DBR ++ (cs% "German_Empire"))]
        [E (cs% "span") [((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")],
         E (cs% "span") [((cs% "rel"), (cs% "dbp-owl:capital")), ((cs% "resource"), DBR ++ (cs% "Berlin"))] []]])]).sameSet
    (ex73 ++ [tr germanEmpire (p_ DBP (cs% "conventionalLongName")) (lit (cs% "the German Empire")),
              tr germanEmpire (p_ DBPO (cs% "capital")) (r (p_ DBR (cs% "Berlin")))])

/-- Examples 69, 70/84 (hanging rel completed by @about) and 71 all give Example 73 plus the
long name (Examples 86, 87). -/
def ex73plus : Graph := ex73 ++ [tr germanEmpire (p_ DBP (cs% "conventionalLongName")) (lit (cs% "the German Empire"))]
def chk_ex69 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))] (einsteinHead ++
     [E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace")), ((cs% "resource"), DBR ++ (cs% "German_Empire"))] [],
      E (cs% "span") [((cs% "about"), DBR ++ (cs% "German_Empire")), ((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]])]).sameSet ex73plus
def chk_ex70 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))] (einsteinHead ++
     [E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace"))]
        [E (cs% "span") [((cs% "about"), DBR ++ (cs% "German_Empire")), ((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]]])]).sameSet ex73plus
def chk_ex71 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))] (einsteinHead ++
     [E (cs% "div") [((cs% "rel"), (cs% "dbp:birthPlace")), ((cs% "resource"), DBR ++ (cs% "German_Empire"))]
        [E (cs% "span") [((cs% "property"), (cs% "dbp:conventionalLongName"))] [T (cs% "the German Empire")]]])]).sameSet ex73plus

/-- Examples 75/76: a nested @about completes the hanging rel. -/
def chk_ex75 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Baruch_Spinoza")), ((cs% "rel"), (cs% "dbp-owl:influenced"))]
     [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))] einsteinHead]]).sameSet
    [tr spinoza (p_ DBPO (cs% "influenced")) (r einstein),
     tr einstein (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
     tr einstein (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1879-03-14") (XSD ++ (cs% "date")))]

/-- Examples 77/78, 79 and 80: an anonymous intermediate subject. -/
def ex78 : Graph :=
  [tr spinoza (p_ DBPO (cs% "influenced")) (r (bn (cs% "a"))),
   tr (bn (cs% "a")) (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
   tr (bn (cs% "a")) (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1879-03-14") (XSD ++ (cs% "date")))]
def chk_ex77 : Bool :=
  (ren [(0, (cs% "a"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Baruch_Spinoza")), ((cs% "rel"), (cs% "dbp-owl:influenced"))]
     [E (cs% "div") [] einsteinHead]])).sameSet ex78
def chk_ex79 : Bool :=
  (ren [(0, (cs% "a"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Baruch_Spinoza")), ((cs% "rel"), (cs% "dbp-owl:influenced"))] einsteinHead])).sameSet ex78
def chk_ex80 : Bool :=
  (ren [(0, (cs% "a"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Baruch_Spinoza"))]
     [E (cs% "div") [((cs% "rel"), (cs% "dbp-owl:influenced"))] einsteinHead]])).sameSet ex78

/-! ## Section 8.2 completing incomplete triples -/

/-- Examples 88/90: one incomplete triple completed twice. -/
def chk_ex88 : Bool :=
  (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Albert_Einstein")), ((cs% "rel"), (cs% "dbp-owl:residence"))]
     [E (cs% "span") [((cs% "about"), DBR ++ (cs% "German_Empire"))] [], E (cs% "span") [((cs% "about"), DBR ++ (cs% "Switzerland"))] []]]).sameSet
    [tr einstein (p_ DBPO (cs% "residence")) (r germanEmpire), tr einstein (p_ DBPO (cs% "residence")) (r (p_ DBR (cs% "Switzerland")))]

/-- Examples 91/93: bnodes created by @typeof complete the incomplete triple. -/
def chk_ex91 : Bool :=
  (ren [(1, (cs% "a")), (2, (cs% "b"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Baruch_Spinoza"))]
     [E (cs% "div") [((cs% "rel"), (cs% "dbp-owl:influenced"))]
        [E (cs% "div") [((cs% "typeof"), (cs% "foaf:Person"))]
           [E (cs% "span") [((cs% "property"), (cs% "foaf:name"))] [T (cs% "Albert Einstein")],
            E (cs% "span") [((cs% "property"), (cs% "dbp:dateOfBirth")), ((cs% "datatype"), (cs% "xsd:date"))] [T (cs% "1879-03-14")]],
         E (cs% "div") [((cs% "typeof"), (cs% "foaf:Person"))]
           [E (cs% "span") [((cs% "property"), (cs% "foaf:name"))] [T (cs% "Arthur Schopenhauer")],
            E (cs% "span") [((cs% "property"), (cs% "dbp:dateOfBirth")), ((cs% "datatype"), (cs% "xsd:date"))] [T (cs% "1788-02-22")]]]]])).sameSet
    [tr spinoza (p_ DBPO (cs% "influenced")) (r (bn (cs% "a"))),
     tr (bn (cs% "a")) (iri rdfType) (r (p_ FOAF (cs% "Person"))),
     tr (bn (cs% "a")) (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
     tr (bn (cs% "a")) (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1879-03-14") (XSD ++ (cs% "date"))),
     tr spinoza (p_ DBPO (cs% "influenced")) (r (bn (cs% "b"))),
     tr (bn (cs% "b")) (iri rdfType) (r (p_ FOAF (cs% "Person"))),
     tr (bn (cs% "b")) (p_ FOAF (cs% "name")) (lit (cs% "Arthur Schopenhauer")),
     tr (bn (cs% "b")) (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1788-02-22") (XSD ++ (cs% "date")))]

/-- Examples 94/100: two hanging rels; all predicates attach to one bnode. -/
def chk_ex94 : Bool :=
  (ren [(0, (cs% "a"))] (run [E (cs% "div") [((cs% "about"), DBR ++ (cs% "Baruch_Spinoza")), ((cs% "rel"), (cs% "dbp-owl:influenced"))]
     (einsteinHead ++
      [E (cs% "div") [((cs% "rel"), (cs% "dbp-owl:residence"))]
        [E (cs% "span") [((cs% "about"), DBR ++ (cs% "German_Empire"))] [], E (cs% "span") [((cs% "about"), DBR ++ (cs% "Switzerland"))] []]])])).sameSet
    [tr spinoza (p_ DBPO (cs% "influenced")) (r (bn (cs% "a"))),
     tr (bn (cs% "a")) (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein")),
     tr (bn (cs% "a")) (p_ DBP (cs% "dateOfBirth")) (typed (cs% "1879-03-14") (XSD ++ (cs% "date"))),
     tr (bn (cs% "a")) (p_ DBPO (cs% "residence")) (r germanEmpire),
     tr (bn (cs% "a")) (p_ DBPO (cs% "residence")) (r (p_ DBR (cs% "Switzerland")))]

/-! ## Section 8.3 object resolution -/

def blog := iri (cs% "http://internet-apps.blogspot.com/")
/-- Examples 101, 102, 104 all give Example 103. -/
def chk_ex101 : Bool :=
  let ex103 := [tr blog (p_ DC (cs% "creator")) (lit (cs% "Mark Birbeck"))]
  (run [E (cs% "meta") [((cs% "about"), (cs% "http://internet-apps.blogspot.com/")), ((cs% "property"), (cs% "dc:creator")), ((cs% "content"), (cs% "Mark Birbeck"))] []]).sameSet ex103 &&
  (run [E (cs% "span") [((cs% "about"), (cs% "http://internet-apps.blogspot.com/")), ((cs% "property"), (cs% "dc:creator"))] [T (cs% "Mark Birbeck")]]).sameSet ex103 &&
  (run [E (cs% "span") [((cs% "about"), (cs% "http://internet-apps.blogspot.com/")), ((cs% "property"), (cs% "dc:creator")), ((cs% "content"), (cs% "Mark Birbeck"))] [T (cs% "John Doe")]]).sameSet ex103

/-- Examples 106 and 107: language tags from @xml:lang, inherited. -/
def chk_ex106 : Bool :=
  let ex105 := [tr (iri (cs% "http://example.org/node")) (p_ EXNS (cs% "property")) (litL (cs% "chat") (cs% "fr"))]
  (run [E (cs% "meta") [((cs% "about"), (cs% "http://example.org/node")), ((cs% "property"), (cs% "ex:property")), ((cs% "xml:lang"), (cs% "fr")), ((cs% "content"), (cs% "chat"))] []]).sameSet ex105 &&
  (outputGraph X B (E (cs% "html") [((cs% "prefix"), (cs% "ex: http://www.example.com/ns/")), ((cs% "xml:lang"), (cs% "fr"))]
    [E (cs% "head") [] [E (cs% "title") [((cs% "xml:lang"), (cs% "en"))] [T (cs% "Example")],
                  E (cs% "meta") [((cs% "about"), (cs% "http://example.org/node")), ((cs% "property"), (cs% "ex:property")), ((cs% "content"), (cs% "chat"))] []]])).sameSet ex105

/-- Examples 108/109: a typed literal. -/
def chk_ex108 : Bool :=
  (run [E (cs% "span") [((cs% "property"), (cs% "cal:dtstart")), ((cs% "content"), (cs% "2015-09-16T16:00:00-05:00")), ((cs% "datatype"), (cs% "xsd:dateTime"))]
     [T (cs% "September 16th at 4pm")]]).sameSet
    [tr (iri B) (p_ CAL (cs% "dtstart")) (typed (cs% "2015-09-16T16:00:00-05:00") (XSD ++ (cs% "dateTime")))]

/-- Examples 111/112: an XML literal (with the test serialiser). -/
def chk_ex111 : Bool :=
  (run [E (cs% "h2") [((cs% "property"), (cs% "dc:title")), ((cs% "datatype"), (cs% "rdf:XMLLiteral"))]
     [T (cs% "E = mc"), E (cs% "sup") [] [T (cs% "2")], T (cs% ": The Most Urgent Problem of Our Time")]]).sameSet
    [tr (iri B) (p_ DC (cs% "title")) (typed (cs% "E = mc<sup>2</sup>: The Most Urgent Problem of Our Time") rdfXMLLiteral)]

/-- Examples 113/114: an empty @datatype gives a plain literal of the text content. -/
def chk_ex113 : Bool :=
  (run [E (cs% "p") [] [T (cs% "You searched for "), E (cs% "strong") [] [T (cs% "Einstein")], T (cs% ":")],
        E (cs% "p") [((cs% "about"), DBR ++ (cs% "Albert_Einstein"))]
          [E (cs% "span") [((cs% "property"), (cs% "foaf:name")), ((cs% "datatype"), (cs% ""))] [T (cs% "Albert "), E (cs% "strong") [] [T (cs% "Einstein")]],
           T (cs% " (b. March 14, 1879, d. April 18, 1955) was a German-born theoretical physicist.")]]).sameSet
    [tr einstein (p_ FOAF (cs% "name")) (lit (cs% "Albert Einstein"))]

/-- Examples 115/116: @resource sets the object (base http://www.example.com/candp.xhtml). -/
def chk_ex115 : Bool :=
  (outputGraph X (cs% "http://www.example.com/candp.xhtml")
    (E (cs% "html") [] [E (cs% "head") [] [E (cs% "title") [] [T (cs% "On Crime and Punishment")]],
      E (cs% "body") [] [E (cs% "blockquote") [((cs% "about"), (cs% "#q1")), ((cs% "rel"), (cs% "dc:source")), ((cs% "resource"), (cs% "urn:ISBN:0140449132"))]
        [E (cs% "p") [((cs% "id"), (cs% "q1"))] [T (cs% "Rodion Romanovitch! ...")]]]])).sameSet
    [tr (iri (cs% "http://www.example.com/candp.xhtml#q1")) (p_ DC (cs% "source")) (r (iri (cs% "urn:ISBN:0140449132")))]

/-- Examples 118/119: @rel and @rev on one element. -/
def chk_ex118 : Bool :=
  (run [E (cs% "img") [((cs% "about"), (cs% "http://www.blogger.com/profile/1109404")), ((cs% "src"), (cs% "photo1.jpg")), ((cs% "rev"), (cs% "dc:creator")), ((cs% "rel"), (cs% "foaf:img"))] []]).sameSet
    [tr (iri (cs% "http://www.example.org/photo1.jpg")) (p_ DC (cs% "creator")) (r (iri (cs% "http://www.blogger.com/profile/1109404"))),
     tr (iri (cs% "http://www.blogger.com/profile/1109404")) (p_ FOAF (cs% "img")) (r (iri (cs% "http://www.example.org/photo1.jpg")))]

/-! ## Section 8.4 list generation -/

def ben := iri (cs% "http://ben.adida.net/#me")
def ivan := iri (cs% "http://www.ivan-herman.net/foaf#me")
def bibPrefix : Str := (cs% "bibo: http://purl.org/ontology/bibo/ dc: http://purl.org/dc/terms/")
def titleSpan : Node := E (cs% "span") [((cs% "property"), (cs% "dc:title"))] [T (cs% "Semantic Annotation and Retrieval")]

/-- The list of Example 125 / 128 with list nodes `l1 l2 l3`. -/
def chapterList (x y z : Term) : Graph :=
  [tr (bn (cs% "c")) (iri rdfType) (r (p_ BIBO (cs% "Chapter"))),
   tr (bn (cs% "c")) (p_ DC (cs% "title")) (lit (cs% "Semantic Annotation and Retrieval")),
   tr (bn (cs% "c")) (p_ DC (cs% "creator")) (r (bn (cs% "l1"))),
   tr (bn (cs% "l1")) (iri rdfFirst) x, tr (bn (cs% "l1")) (iri rdfRest) (r (bn (cs% "l2"))),
   tr (bn (cs% "l2")) (iri rdfFirst) y, tr (bn (cs% "l2")) (iri rdfRest) (r (bn (cs% "l3"))),
   tr (bn (cs% "l3")) (iri rdfFirst) z, tr (bn (cs% "l3")) (iri rdfRest) (r (iri rdfNil))]

/-- Examples 124/125: @inlist with @property. -/
def chk_ex124 : Bool :=
  (ren [(0, (cs% "c")), (1, (cs% "l1")), (2, (cs% "l2")), (3, (cs% "l3"))] (run [E (cs% "p") [((cs% "prefix"), bibPrefix), ((cs% "typeof"), (cs% "bibo:Chapter"))]
     [titleSpan, T (cs% ", by "),
      E (cs% "span") [((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "dc:creator")), ((cs% "resource"), (cs% "http://ben.adida.net/#me"))] [T (cs% "Ben Adida")],
      E (cs% "span") [((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "dc:creator"))] [T (cs% "Mark Birbeck")],
      E (cs% "span") [((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "dc:creator")), ((cs% "resource"), (cs% "http://www.ivan-herman.net/foaf#me"))] [T (cs% "Ivan Herman")]]])).sameSet
    (chapterList (r ben) (lit (cs% "Mark Birbeck")) (r ivan))

/-- Example 126: "@rel could have been used leading exactly to the same triples". -/
def chk_ex126 : Bool :=
  (ren [(0, (cs% "c")), (1, (cs% "l1")), (2, (cs% "l2")), (3, (cs% "l3"))] (run [E (cs% "p") [((cs% "prefix"), bibPrefix), ((cs% "typeof"), (cs% "bibo:Chapter"))]
     [titleSpan, T (cs% ", by "),
      E (cs% "span") [((cs% "inlist"), (cs% "")), ((cs% "rel"), (cs% "dc:creator")), ((cs% "resource"), (cs% "http://ben.adida.net/#me"))] [T (cs% "Ben Adida")],
      E (cs% "span") [((cs% "inlist"), (cs% "")), ((cs% "property"), (cs% "dc:creator"))] [T (cs% "Mark Birbeck")],
      E (cs% "span") [((cs% "inlist"), (cs% "")), ((cs% "rel"), (cs% "dc:creator")), ((cs% "resource"), (cs% "http://www.ivan-herman.net/foaf#me"))] [T (cs% "Ivan Herman")]]])).sameSet
    (chapterList (r ben) (lit (cs% "Mark Birbeck")) (r ivan))

/-- Examples 127/128: incomplete triples with lists. (bnode 1 is the unused current object
resource of the hanging @rel.) -/
def chk_ex127 : Bool :=
  (ren [(0, (cs% "c")), (2, (cs% "l1")), (3, (cs% "l2")), (4, (cs% "l3"))] (run [E (cs% "p") [((cs% "prefix"), bibPrefix), ((cs% "typeof"), (cs% "bibo:Chapter"))]
     [titleSpan, T (cs% ", by "),
      E (cs% "span") [((cs% "rel"), (cs% "dc:creator")), ((cs% "inlist"), (cs% ""))]
        [E (cs% "a") [((cs% "href"), (cs% "http://ben.adida.net/#me"))] [T (cs% "Ben Adida")],
         E (cs% "a") [((cs% "href"), (cs% "http://internet-apps.blogspot.com/2008/03/my-profile.html#me"))] [T (cs% "Mark Birbeck")],
         E (cs% "a") [((cs% "href"), (cs% "http://www.ivan-herman.net/foaf#me"))] [T (cs% "Ivan Herman")]]]])).sameSet
    (chapterList (r ben) (r (iri (cs% "http://internet-apps.blogspot.com/2008/03/my-profile.html#me"))) (r ivan))

/-- Example 129: an empty list written without @inlist (with the prefixed name `ex:prop`; the
example's bare `prop` is not a term of the initial context). -/
def chk_ex129 : Bool :=
  (run [E (cs% "span") [((cs% "rel"), (cs% "ex:prop")), ((cs% "resource"), (cs% "rdf:nil"))] []]).sameSet
    [tr (iri B) (p_ EXNS (cs% "prop")) (r (iri rdfNil))]

/-! ## Section 9: initial contexts, negative cases -/

/-- §9 conditions: two rdfa:uri on one subject, a prefix that is not an NCName, a relative
uri, and two rdfa:vocabulary triples each prevent the mapping; Example 136 defines `foaf`
("[] rdfa:uri "http://xmlns.com/foaf/0.1/name"; rdfa:prefix "foaf""). -/
def chk_sec9 : Bool :=
  let ok := ctxP (cs% "x") (cs% "FOAF") (cs% "http://xmlns.com/foaf/0.1/name")
  let twoUris := ctxP (cs% "y") (cs% "ex") (cs% "http://example.org/") ++
    [⟨bn (cs% "y"), iri rdfaUri, lit (cs% "http://example.com/")⟩]
  let badPrefix := ctxP (cs% "z") (cs% "1ex") (cs% "http://example.org/")
  let relUri := ctxT (cs% "w") (cs% "t") (cs% "relative")
  let voc1 := [tr (bn (cs% "v")) (iri rdfaVocabulary) (lit (cs% "http://schema.org/"))]
  let voc2 := voc1 ++ [tr (bn (cs% "v2")) (iri rdfaVocabulary) (lit (cs% "http://example.org/"))]
  (initialContextOf Hb (ok ++ twoUris ++ badPrefix ++ relUri ++ voc1)).prefixes ==
      [((cs% "foaf"), (cs% "http://xmlns.com/foaf/0.1/name"))] &&
  (initialContextOf Hb (ok ++ relUri)).terms == [] &&
  (initialContextOf Hb voc1).vocab == some (cs% "http://schema.org/") &&
  (initialContextOf Hb voc2).vocab == none

/-- Appendix B.1 says rdfa:vocabulary "can be any string; for documentation purposes it is
advised to use the string 'true' or 'True'", but §9 requires an absolute IRI: the value
"true" is rejected (Observations). -/
def chk_vocab_true : Bool :=
  (initialContextOf Hb [tr (bn (cs% "v")) (iri rdfaVocabulary) (lit (cs% "true"))]).vocab == none

/-! ## Appendix B integrity conditions -/

def chk_appB : Bool := pgClassesUnderPGClass && mandatoryWarningsAreWarnings && usedPropertiesDeclared

/-! ## Section 7.6: the processor graph -/

def pgRun : Result :=
  process X B (doc [E (cs% "div") [((cs% "about"), (cs% "[nope:x]")), ((cs% "property"), (cs% "unknownTerm"))] [T (cs% "v")]])

/-- An unresolved safe CURIE and an unresolved term produce the two mandatory warnings; the
processor graph types them; the output graph does not contain them (§4.1 "separate graphs");
retrieval defaults to the output graph (§7.6.1). -/
def chk_pg : Bool :=
  pgRun.messages == [warnCurie (cs% "[nope:x]"), warnTerm (cs% "unknownTerm")] &&
  pgRun.output == [] &&
  (pgRun.processorGraph).contains ⟨.bnode (.gen pgRun.bnodesUsed), iri rdfType, r (iri (rdfaNS ++ (cs% "UnresolvedCURIE")))⟩ &&
  pgRun.retrieve == pgRun.output &&
  parseRdfagraph (cs% "processor,output") == some [.processor, .output] &&
  parseRdfagraph (cs% "all") == none

/-! ## Section 10: vocabulary expansion (Examples 130-132) -/

def CC := (cs% "http://creativecommons.org/ns#")
def ccVocab : Graph := [tr (p_ CC (cs% "license")) (iri rdfsSubPropertyOf) (r (p_ DC (cs% "license")))]
def derefCC (v : IRI) : Option Graph := if v == CC then some ccVocab else none
def lic := iri (cs% "http://creativecommons.org/licenses/by-nc-nd/3.0/")
def ex130 : List Node :=
  [T (cs% "This document is licensed under the "),
   E (cs% "a") [((cs% "vocab"), CC), ((cs% "rel"), (cs% "license")), ((cs% "href"), (cs% "http://creativecommons.org/licenses/by-nc-nd/3.0/"))]
     [T (cs% "Creative Commons By-NC-ND License")], T (cs% ".")]
/-- Example 131: the output graph. -/
def ex131 : Graph := [tr (iri B) (p_ CC (cs% "license")) (r lic), tr (iri B) (iri rdfaUsesVocabulary) (r (iri CC))]
def chk_ex131 : Bool := (run ex130).sameSet ex131
/-- Example 132: after vocabulary expansion `dc:license` is added; the sub-property axiom of the
vocabulary graph is not. -/
def chk_ex132 : Bool :=
  (vocabExpand derefCC B (run ex130)).1.sameSet (ex131 ++ [tr (iri B) (p_ DC (cs% "license")) (r lic)]) &&
  (processWithOptions X B (doc ex130) derefCC true).output.sameSet (ex131 ++ [tr (iri B) (p_ DC (cs% "license")) (r lic)]) &&
  (processWithOptions X B (doc ex130) derefCC).output.sameSet ex131

/-- The class rules (cax-sco, cax-eqc1, cax-eqc2) and prp-eqp2, chained; an undereferenceable
vocabulary yields rdfa:VocabReferenceError. -/
def chk_rules : Bool :=
  let a := iri (cs% "http://e/A"); let b := iri (cs% "http://e/B"); let c := iri (cs% "http://e/C"); let x := iri (cs% "http://e/x")
  let p := iri (cs% "http://e/p"); let q := iri (cs% "http://e/q")
  let vg := [tr a (iri rdfsSubClassOf) (r b), tr b (iri owlEquivalentClass) (r c),
             tr p (iri owlEquivalentProperty) (r q)]
  let g := [tr (iri B) (iri rdfaUsesVocabulary) (r (iri (cs% "http://e/"))), tr x (iri rdfType) (r a), tr x q (r x)]
  let d := fun v => if v == (cs% "http://e/") then some vg else none
  (vocabExpand d B g).1.sameSet (g ++ [tr x (iri rdfType) (r b), tr x (iri rdfType) (r c), tr x p (r x)]) &&
  (vocabExpand (fun _ => none) B g).2 == [⟨.VocabReferenceError, (cs% "vocabulary could not be dereferenced"), (cs% "http://e/")⟩]

/-! ## Property copying (HTML+RDFa 1.1 §3.5, Examples 10 and 11 of that document) -/

def htmlEx10 : List Node :=
  [E (cs% "div") [((cs% "vocab"), SCHEMA)]
    [E (cs% "div") [((cs% "typeof"), (cs% "Person"))]
       [E (cs% "link") [((cs% "property"), (cs% "rdfa:copy")), ((cs% "href"), (cs% "#lennon"))] [],
        E (cs% "link") [((cs% "property"), (cs% "rdfa:copy")), ((cs% "href"), (cs% "#band"))] []],
     E (cs% "p") [((cs% "resource"), (cs% "#lennon")), ((cs% "typeof"), (cs% "rdfa:Pattern"))]
       [T (cs% "Name: "), E (cs% "span") [((cs% "property"), (cs% "name"))] [T (cs% "John Lennon")]],
     E (cs% "div") [((cs% "resource"), (cs% "#band")), ((cs% "typeof"), (cs% "rdfa:Pattern"))]
       [E (cs% "div") [((cs% "property"), (cs% "band")), ((cs% "typeof"), (cs% "MusicGroup"))]
          [E (cs% "link") [((cs% "property"), (cs% "rdfa:copy")), ((cs% "href"), (cs% "#beatles"))] []]],
     E (cs% "div") [((cs% "resource"), (cs% "#beatles")), ((cs% "typeof"), (cs% "rdfa:Pattern"))]
       [E (cs% "p") [] [T (cs% "Band: "), E (cs% "span") [((cs% "property"), (cs% "name"))] [T (cs% "The Beatles")]],
        E (cs% "p") [] [T (cs% "Size: "), E (cs% "span") [((cs% "property"), (cs% "size"))] [T (cs% "4")], T (cs% " players")]]]]

/-- HTML+RDFa Example 11 (property copying output). The vocabulary on the outer `div` reaches
the children only with `skipKeepsLocalVocab` (see `chk_skip_vocab`). -/
def chk_copy : Bool :=
  (ren [(0, (cs% "p")), (1, (cs% "g"))] (propertyCopying (run htmlEx10 { skipKeepsLocalVocab := true }))).sameSet
    [tr (bn (cs% "p")) (iri rdfType) (r (p_ SCHEMA (cs% "Person"))),
     tr (bn (cs% "p")) (p_ SCHEMA (cs% "name")) (lit (cs% "John Lennon")),
     tr (bn (cs% "p")) (p_ SCHEMA (cs% "band")) (r (bn (cs% "g"))),
     tr (bn (cs% "g")) (iri rdfType) (r (p_ SCHEMA (cs% "MusicGroup"))),
     tr (bn (cs% "g")) (p_ SCHEMA (cs% "name")) (lit (cs% "The Beatles")),
     tr (bn (cs% "g")) (p_ SCHEMA (cs% "size")) (lit (cs% "4")),
     tr (iri B) (iri rdfaUsesVocabulary) (r (iri SCHEMA))]

/-! ## Readings that matter (Observations) -/

/-- §7.5 step 13 read literally: a `div` carrying only @vocab is a skipped element, and the
skipped element's child context is "a copy of the current context ... with the language and
list of IRI mappings values replaced with the local values" -- the local default vocabulary
is not passed on. The terms `Person`, `name`, ... of HTML+RDFa Example 10 are then
unresolved; with the alternative reading they resolve. -/
def chk_skip_vocab : Bool :=
  let lit_ := process X B (doc htmlEx10)
  !(lit_.output.any (fun t => t.p == p_ SCHEMA (cs% "name"))) &&
  lit_.messages.contains (warnTerm (cs% "name")) &&
  (run htmlEx10 { skipKeepsLocalVocab := true }).any (fun t => t.p == p_ SCHEMA (cs% "name"))

/-- §7.5 "Processing begins by applying the processing rules below to the document object":
read literally, the root element's parent object is the base, the root and its document-level
descendants share the initial list mapping, and step 14 never finds a list "originally
instantiated" there, so a list about the document itself is never generated. Starting at the
root element instead yields `<> ex:prop ()`, i.e. `<> ex:prop rdf:nil`. -/
def emptyListDoc : List Node := [E (cs% "span") [((cs% "rel"), (cs% "ex:prop")), ((cs% "inlist"), (cs% ""))] []]
def chk_doc_object_lists : Bool :=
  (run emptyListDoc) == [] &&
  (run emptyListDoc { startAtDocumentObject := false }).sameSet [tr (iri B) (p_ EXNS (cs% "prop")) (r (iri rdfNil))]

/-- A CURIE naming a blank node in @rel produces a blank node predicate (no rule of §7.5 drops
it). -/
def chk_bnode_predicate : Bool :=
  (run [E (cs% "span") [((cs% "rel"), (cs% "_:p")), ((cs% "resource"), (cs% "http://e/o"))] []]).sameSet
    [tr (iri B) (bn (cs% "p")) (r (iri (cs% "http://e/o")))]


/-! ## The checks, proved by kernel evaluation -/

theorem chk_ex36_38_holds : chk_ex36_38 = true := by decide +kernel
theorem chk_ex39_40_holds : chk_ex39_40 = true := by decide +kernel
theorem chk_74_notes_holds : chk_74_notes = true := by decide +kernel
theorem chk_mailto_overshadow_holds : chk_mailto_overshadow = true := by decide +kernel
theorem chk_prefix_case_holds : chk_prefix_case = true := by decide +kernel
theorem chk_terms_holds : chk_terms = true := by decide +kernel
theorem chk_term_syntax_holds : chk_term_syntax = true := by decide +kernel
theorem chk_appA_holds : chk_appA = true := by decide +kernel
theorem chk_ex10_holds : chk_ex10 = true := by decide +kernel
theorem chk_ex12_holds : chk_ex12 = true := by decide +kernel
theorem chk_ex24_holds : chk_ex24 = true := by decide +kernel
theorem chk_ex30_holds : chk_ex30 = true := by decide +kernel
theorem chk_ex35_holds : chk_ex35 = true := by decide +kernel
theorem chk_ex41_holds : chk_ex41 = true := by decide +kernel
theorem chk_ex43_holds : chk_ex43 = true := by decide +kernel
theorem chk_ex47_holds : chk_ex47 = true := by decide +kernel
theorem chk_ex49_holds : chk_ex49 = true := by decide +kernel
theorem chk_ex53_holds : chk_ex53 = true := by decide +kernel
theorem chk_ex53_trim_holds : chk_ex53_trim = true := by decide +kernel
theorem chk_ex55_holds : chk_ex55 = true := by decide +kernel
theorem chk_ex57_holds : chk_ex57 = true := by decide +kernel
theorem chk_ex59_holds : chk_ex59 = true := by decide +kernel
theorem chk_ex61_holds : chk_ex61 = true := by decide +kernel
theorem chk_ex63_holds : chk_ex63 = true := by decide +kernel
theorem chk_ex65_holds : chk_ex65 = true := by decide +kernel
theorem chk_ex66_holds : chk_ex66 = true := by decide +kernel
theorem chk_ex68_holds : chk_ex68 = true := by decide +kernel
theorem chk_ex72_holds : chk_ex72 = true := by decide +kernel
theorem chk_ex69_holds : chk_ex69 = true := by decide +kernel
theorem chk_ex70_holds : chk_ex70 = true := by decide +kernel
theorem chk_ex71_holds : chk_ex71 = true := by decide +kernel
theorem chk_ex75_holds : chk_ex75 = true := by decide +kernel
theorem chk_ex77_holds : chk_ex77 = true := by decide +kernel
theorem chk_ex79_holds : chk_ex79 = true := by decide +kernel
theorem chk_ex80_holds : chk_ex80 = true := by decide +kernel
theorem chk_ex88_holds : chk_ex88 = true := by decide +kernel
theorem chk_ex91_holds : chk_ex91 = true := by decide +kernel
theorem chk_ex94_holds : chk_ex94 = true := by decide +kernel
theorem chk_ex101_holds : chk_ex101 = true := by decide +kernel
theorem chk_ex106_holds : chk_ex106 = true := by decide +kernel
theorem chk_ex108_holds : chk_ex108 = true := by decide +kernel
theorem chk_ex111_holds : chk_ex111 = true := by decide +kernel
theorem chk_ex113_holds : chk_ex113 = true := by decide +kernel
theorem chk_ex115_holds : chk_ex115 = true := by decide +kernel
theorem chk_ex118_holds : chk_ex118 = true := by decide +kernel
theorem chk_ex124_holds : chk_ex124 = true := by decide +kernel
theorem chk_ex126_holds : chk_ex126 = true := by decide +kernel
theorem chk_ex127_holds : chk_ex127 = true := by decide +kernel
theorem chk_ex129_holds : chk_ex129 = true := by decide +kernel
theorem chk_sec9_holds : chk_sec9 = true := by decide +kernel
theorem chk_vocab_true_holds : chk_vocab_true = true := by decide +kernel
theorem chk_appB_holds : chk_appB = true := by decide +kernel
theorem chk_pg_holds : chk_pg = true := by decide +kernel
theorem chk_ex131_holds : chk_ex131 = true := by decide +kernel
theorem chk_ex132_holds : chk_ex132 = true := by decide +kernel
theorem chk_rules_holds : chk_rules = true := by decide +kernel
theorem chk_copy_holds : chk_copy = true := by decide +kernel
theorem chk_skip_vocab_holds : chk_skip_vocab = true := by decide +kernel
theorem chk_doc_object_lists_holds : chk_doc_object_lists = true := by decide +kernel
theorem chk_bnode_predicate_holds : chk_bnode_predicate = true := by decide +kernel

end Owl2Verify.SemWeb.Full.Rdfa.Examples
