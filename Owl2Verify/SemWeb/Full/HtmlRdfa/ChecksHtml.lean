/-
HTML+RDFa 1.1 - Second Edition: the document's examples and the rules of §3-§5, checked by
kernel evaluation. Expected graphs are transcribed from the Turtle printed in the document
(blank-node labels chosen freely; graphs are compared up to blank-node renaming), with the
`rdfa:usesVocabulary` triple of RDFa Core §7.5 step 2 added where `@vocab` is used (the
examples omit it; see the Observations).

Documents are DOM trees as an HTML5 parser would build them from the printed markup; white-space
text nodes that do not end up in a literal are left out.
-/
import Owl2Verify.SemWeb.Full.HtmlRdfa.Html

namespace Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml

open Owl2Verify.SemWeb.Full.HtmlRdfa

/-- `hat% "k" "v"`: an attribute. -/
macro "hat%" k:str v:str : term => `((hs% $k, hs% $v))
/-- `htx% "s"`: a text node. -/
macro "htx%" s:str : term => `(Node.text (hs% $s))
/-- `hiri% "s"`: an IRI resource term. -/
macro "hiri%" s:str : term => `(Term.res (Resource.iri (hs% $s)))

def el (n : Str) (as : Attrs) (cs : List Node) : Node := .element n as cs
def bn (s : String) : Resource := .bnode (.named s.toList)
def ir (s : Str) : Resource := .iri s
def lit (s : Str) : Term := .lit (.plain s none)

def P : Params := {}
def schema (n : String) : IRI := hs% "http://schema.org/" ++ n.toList
def docIRI : IRI := hs% "http://example.org/doc"

/-- Run the HTML+RDFa processor on a `text/html` document at `docIRI`. -/
def run (root : Node) : Graph :=
  match processHtml P { root, address := docIRI } with
  | some r => r.graph
  | none => []

def usesSchema : Triple := ⟨ir docIRI, rdfaUsesVocabulary, hiri% "http://schema.org/"⟩

/-! ### §2.1 Examples 1 and 2 -/

def ex1 : Node :=
  el (hs% "html") [hat% "lang" "en"] [
    el (hs% "head") [] [el (hs% "title") [] [htx% "Example Document"]],
    el (hs% "body") [hat% "vocab" "http://schema.org/"] [
      el (hs% "p") [hat% "typeof" "Blog"] [
        htx% "Welcome to my ",
        el (hs% "a") [hat% "property" "url", hat% "href" "http://example.org/"] [htx% "blog"],
        htx% "."]]]

/-- Example 2: `[] a <http://schema.org/Blog>; <http://schema.org/url> <http://example.org/> .` -/
def ex2 : Graph :=
  [⟨bn "b", rdfType, .res (ir (schema "Blog"))⟩,
   ⟨bn "b", schema "url", hiri% "http://example.org/"⟩]

def chk_ex1 : Bool := (run ex1).iso (ex2 ++ [usesSchema])
theorem chk_ex1_holds : chk_ex1 = true := by decide +kernel

/-! ### §3.4 Examples 3-6 (XML literals) -/

def ex3 : Node :=
  el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "p") [hat% "xmlns:ex" "http://example.org/vocab#", hat% "xmlns:rdf" "http://www.w3.org/1999/02/22-rdf-syntax-ns#"] [
      htx% "Two rectangles (the example markup for them are stored in a triple):",
      el (hs% "svg") [hat% "xmlns" "http://www.w3.org/2000/svg", hat% "property" "ex:markup", hat% "datatype" "rdf:XMLLiteral"] [
        el (hs% "rect") [hat% "width" "300", hat% "height" "100", hat% "style" "fill:rgb(0,0,255);stroke-width:1; stroke:rgb(0,0,0)"] [],
        el (hs% "rect") [hat% "width" "50", hat% "height" "50", hat% "style" "fill:rgb(255,0,0);stroke-width:2;stroke:rgb(0,0,0)"] []]]]]

/-- Example 4, with the "→" continuations joined. -/
def ex4 : Graph :=
  [⟨ir docIRI, hs% "http://example.org/vocab#markup",
    .lit (.typed (hs% "<rect xmlns=\"http://www.w3.org/2000/svg\" width=\"300\" height=\"100\" style=\"fill:rgb(0,0,255);stroke-width:1; stroke:rgb(0,0,0)\"/><rect xmlns=\"http://www.w3.org/2000/svg\" width=\"50\" height=\"50\" style=\"fill:rgb(255,0,0);stroke-width:2;stroke:rgb(0,0,0)\"/>") rdfXMLLiteral)⟩]

def chk_ex3 : Bool := (run ex3).iso ex4
theorem chk_ex3_holds : chk_ex3 = true := by decide +kernel

def ex5 : Node :=
  el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "p") [hat% "xmlns:ex" "http://example.org/vocab#", hat% "xmlns:rdf" "http://www.w3.org/1999/02/22-rdf-syntax-ns#",
                  hat% "xmlns:fb" "http://www.facebook.com/2008/fbml"] [
      htx% "This is how you markup a user in FBML:",
      el (hs% "span") [hat% "property" "ex:markup", hat% "datatype" "rdf:XMLLiteral"] [
        el (hs% "span") [] [el (hs% "fb:user") [hat% "uid" "12345"] [htx% "The User"]]]]]]

/-- Example 6 as printed: `<span xmlns:fb="..."><fb:user uid="12345"></fb:user></span>`. -/
def ex6Printed : Str :=
  hs% "<span xmlns:fb=\"http://www.facebook.com/2008/fbml\"><fb:user uid=\"12345\"></fb:user></span>"

/-- Example 6 with the text content of `fb:user` kept (the printed triple drops "The User"; see
the Observations). -/
def ex6 : Graph :=
  [⟨ir docIRI, hs% "http://example.org/vocab#markup",
    .lit (.typed (hs% "<span xmlns:fb=\"http://www.facebook.com/2008/fbml\"><fb:user uid=\"12345\">The User</fb:user></span>") rdfXMLLiteral)⟩]

def chk_ex5 : Bool :=
  (run ex5).iso ex6 &&
  -- the printed literal is not what the serialisation of the input gives
  !(run ex5).contains ⟨ir docIRI, hs% "http://example.org/vocab#markup", .lit (.typed ex6Printed rdfXMLLiteral)⟩
theorem chk_ex5_holds : chk_ex5 = true := by decide +kernel

/-- §3.4: "If an error or exception occurs at any point during the transformation, the triple
containing the XMLLiteral MUST NOT be generated": an unbound prefix inside the literal. -/
def chk_xml_error : Bool :=
  run (el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "span") [hat% "property" "http://example.org/m", hat% "datatype" "rdf:XMLLiteral"] [
      el (hs% "zz:x") [] []]]]) == []
theorem chk_xml_error_holds : chk_xml_error = true := by decide +kernel

/-- §3.4: "The transformation requirement does not apply to plain text input data that are
text-only, such as literals that contain a @datatype attribute with an empty value". -/
def chk_empty_datatype : Bool :=
  run (el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "span") [hat% "property" "http://example.org/m", hat% "datatype" ""] [
      htx% "a ", el (hs% "b") [] [htx% "bold"]]]]) ==
    [⟨ir docIRI, hs% "http://example.org/m", lit (hs% "a bold")⟩]
theorem chk_empty_datatype_holds : chk_empty_datatype = true := by decide +kernel

/-! ### §3.5 Examples 7-11 (property copying) -/

def ex7Event (place : String) (date : String) (frag : String) : Node :=
  el (hs% "p") [hat% "typeof" "MusicEvent"] [
    el (hs% "link") [hat% "property" "image", hat% "href" "Muse1.jpg"] [],
    el (hs% "link") [hat% "property" "image", hat% "href" "Muse2.jpg"] [],
    el (hs% "link") [hat% "property" "image", hat% "href" "Muse3.jpg"] [],
    el (hs% "span") [hat% "property" "name"] [htx% "Muse"],
    .text (" at the " ++ place ++ ".").toList,
    el (hs% "time") [hat% "property" "startDate", (hs% "datetime", date.toList)] [htx% "March 2013"],
    el (hs% "a") [hat% "property" "location", (hs% "href", ("#" ++ frag).toList)] [htx% "Center"]]

def ex7 : Node :=
  el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "div") [hat% "vocab" "http://schema.org/"] [
      ex7Event "United Center" "2013-03-03" "united",
      ex7Event "Target Center" "2013-03-07" "target"]]]

/-- Example 9 (relative IRIs resolved against `http://example.org/doc`). -/
def ex9Event (b : String) (date : String) (frag : String) : Graph :=
  [⟨bn b, rdfType, .res (ir (schema "MusicEvent"))⟩,
   ⟨bn b, schema "image", hiri% "http://example.org/Muse1.jpg"⟩,
   ⟨bn b, schema "image", hiri% "http://example.org/Muse2.jpg"⟩,
   ⟨bn b, schema "image", hiri% "http://example.org/Muse3.jpg"⟩,
   ⟨bn b, schema "name", lit (hs% "Muse")⟩,
   ⟨bn b, schema "startDate", .lit (.typed date.toList (xsdName (hs% "date")))⟩,
   ⟨bn b, schema "location", .res (ir (docIRI ++ ("#" ++ frag).toList))⟩]

def ex9 : Graph := ex9Event "e1" "2013-03-03" "united" ++ ex9Event "e2" "2013-03-07" "target"

def chk_ex7 : Bool := (run ex7).iso (ex9 ++ [usesSchema])
theorem chk_ex7_holds : chk_ex7 = true := by decide +kernel

def ex8Event (place : String) (date : String) (frag : String) : Node :=
  el (hs% "p") [hat% "typeof" "MusicEvent"] [
    el (hs% "link") [hat% "property" "rdfa:copy", hat% "href" "#muse"] [],
    .text ("Muse at the " ++ place ++ ".").toList,
    el (hs% "time") [hat% "property" "startDate", (hs% "datetime", date.toList)] [htx% "March 2013"],
    el (hs% "a") [hat% "property" "location", (hs% "href", ("#" ++ frag).toList)] [htx% "Center"]]

def ex8 : Node :=
  el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "div") [hat% "vocab" "http://schema.org/"] [
      el (hs% "div") [hat% "resource" "#muse", hat% "typeof" "rdfa:Pattern"] [
        el (hs% "link") [hat% "property" "image", hat% "href" "Muse1.jpg"] [],
        el (hs% "link") [hat% "property" "image", hat% "href" "Muse2.jpg"] [],
        el (hs% "link") [hat% "property" "image", hat% "href" "Muse3.jpg"] [],
        el (hs% "span") [hat% "property" "name"] [htx% "Muse"]],
      ex8Event "United Center" "2013-03-03" "united",
      ex8Event "Target Center" "2013-03-07" "target"]]]

/-- "The output for the previous two examples is the same". -/
def chk_ex8 : Bool := (run ex8).iso (ex9 ++ [usesSchema])
theorem chk_ex8_holds : chk_ex8 = true := by decide +kernel

/-- Example 10 as parsed: the unclosed `<p>` after `#lennon` becomes an empty paragraph. -/
def ex10 : Node :=
  el (hs% "html") [] [el (hs% "body") [] [
    el (hs% "div") [hat% "vocab" "http://schema.org/"] [
      el (hs% "div") [hat% "typeof" "Person"] [
        el (hs% "link") [hat% "property" "rdfa:copy", hat% "href" "#lennon"] [],
        el (hs% "link") [hat% "property" "rdfa:copy", hat% "href" "#band"] []],
      el (hs% "p") [hat% "resource" "#lennon", hat% "typeof" "rdfa:Pattern"] [
        htx% "Name: ", el (hs% "span") [hat% "property" "name"] [htx% "John Lennon"]],
      el (hs% "p") [] [],
      el (hs% "div") [hat% "resource" "#band", hat% "typeof" "rdfa:Pattern"] [
        el (hs% "div") [hat% "property" "band", hat% "typeof" "MusicGroup"] [
          el (hs% "link") [hat% "property" "rdfa:copy", hat% "href" "#beatles"] []]],
      el (hs% "div") [hat% "resource" "#beatles", hat% "typeof" "rdfa:Pattern"] [
        el (hs% "p") [] [htx% "Band: ", el (hs% "span") [hat% "property" "name"] [htx% "The Beatles"]],
        el (hs% "p") [] [htx% "Size: ", el (hs% "span") [hat% "property" "size"] [htx% "4"], htx% " players"]]]]]

/-- Example 11. -/
def ex11 : Graph :=
  [⟨bn "p", rdfType, .res (ir (schema "Person"))⟩,
   ⟨bn "p", schema "name", lit (hs% "John Lennon")⟩,
   ⟨bn "p", schema "band", .res (bn "g")⟩,
   ⟨bn "g", rdfType, .res (ir (schema "MusicGroup"))⟩,
   ⟨bn "g", schema "name", lit (hs% "The Beatles")⟩,
   ⟨bn "g", schema "size", lit (hs% "4")⟩]

def chk_ex10 : Bool := (run ex10).iso (ex11 ++ [usesSchema])
theorem chk_ex10_holds : chk_ex10 = true := by decide +kernel

/-- §3.5.1 Note: "a simplistic implementation of the pattern-copy rule may lead to an infinite loop
when handling circular dependencies": two patterns copying each other reach a fixpoint. -/
def cyc : Graph :=
  let a := ir (hs% "http://e/a")
  let b := ir (hs% "http://e/b")
  [⟨a, rdfType, .res (.iri rdfaPattern)⟩, ⟨b, rdfType, .res (.iri rdfaPattern)⟩,
   ⟨a, rdfaCopy, .res b⟩, ⟨b, rdfaCopy, .res a⟩, ⟨a, hs% "http://e/p", lit (hs% "1")⟩]

def chk_cycle : Bool :=
  let g := patternCopy cyc
  patternCopyNew g == [] && g.contains ⟨ir (hs% "http://e/b"), hs% "http://e/p", lit (hs% "1")⟩
theorem chk_cycle_holds : chk_cycle = true := by decide +kernel

/-! ### §3.1 items 6-11 -/

def body1 (n : Node) : Node := el (hs% "html") [] [el (hs% "body") [] [n]]

/-- Item 9: `@datetime` typed by its lexical form, in the order duration, dateTime, date, time,
gYearMonth, gYear; otherwise a plain literal with the current language; `@content` wins. -/
def dtTriple (v : String) : Graph :=
  run (body1 (el (hs% "span") [hat% "property" "http://e/p", (hs% "datetime", v.toList)] [htx% "x"]))

def chk_datetime : Bool :=
  dtTriple "P1Y2M" == [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "P1Y2M") (xsdName (hs% "duration")))⟩] &&
  dtTriple "2012-03-18T00:00:00Z" == [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "2012-03-18T00:00:00Z") (xsdName (hs% "dateTime")))⟩] &&
  dtTriple "00:00:00Z" == [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "00:00:00Z") (xsdName (hs% "time")))⟩] &&
  dtTriple "2012-03" == [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "2012-03") (xsdName (hs% "gYearMonth")))⟩] &&
  dtTriple "2012" == [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "2012") (xsdName (hs% "gYear")))⟩] &&
  dtTriple "March 2012" == [⟨ir docIRI, hs% "http://e/p", lit (hs% "March 2012")⟩] &&
  -- "unless @content is also present on the same element"
  run (body1 (el (hs% "span") [hat% "property" "http://e/p", hat% "content" "c", hat% "datetime" "2012"] [])) ==
    [⟨ir docIRI, hs% "http://e/p", lit (hs% "c")⟩] &&
  -- "If @datatype is present, it is to be used as defined in the RDFa Core processing rules"
  run (body1 (el (hs% "span") [hat% "property" "http://e/p", hat% "datatype" "xsd:string", hat% "datetime" "2012"] [])) ==
    [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "2012") (xsdName (hs% "string")))⟩] &&
  -- plain literal "taking into account the current language"
  run (el (hs% "html") [hat% "lang" "en"] [el (hs% "body") [] [el (hs% "span") [hat% "property" "http://e/p", hat% "datetime" "soon"] []]]) ==
    [⟨ir docIRI, hs% "http://e/p", .lit (.plain (hs% "soon") (some (hs% "en")))⟩]
theorem chk_datetime_holds : chk_datetime = true := by decide +kernel

/-- Item 10: a `time` element without `@datetime`/`@content` acts as if `@datetime` held its text. -/
def chk_time : Bool :=
  run (body1 (el (hs% "time") [hat% "property" "http://e/p"] [htx% "2012-03-18"])) ==
    [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "2012-03-18") (xsdName (hs% "date")))⟩] &&
  -- not for other elements
  run (body1 (el (hs% "span") [hat% "property" "http://e/p"] [htx% "2012-03-18"])) ==
    [⟨ir docIRI, hs% "http://e/p", lit (hs% "2012-03-18")⟩]
theorem chk_time_holds : chk_time = true := by decide +kernel

/-- Item 11: `rdf:HTML` literals serialise the child nodes. -/
def chk_html_literal : Bool :=
  run (body1 (el (hs% "div") [hat% "property" "http://e/p", hat% "datatype" "rdf:HTML"] [
      htx% "a<", el (hs% "b") [] [htx% "x"], el (hs% "br") [] []])) ==
    [⟨ir docIRI, hs% "http://e/p", .lit (.typed (hs% "a&lt;<b>x</b><br>") rdfHTML)⟩]
theorem chk_html_literal_holds : chk_html_literal = true := by decide +kernel

/-- Item 7: with `@property`, the term `license` in `@rel` is ignored, and an `@rel` left empty
acts as absent (so `@href` gives the property value); a CURIE in `@rel` stays. -/
def chk_relrev : Bool :=
  run (body1 (el (hs% "a") [hat% "rel" "license", hat% "property" "http://e/p", hat% "href" "http://e/x"] [htx% "t"])) ==
    [⟨ir docIRI, hs% "http://e/p", hiri% "http://e/x"⟩] &&
  run (body1 (el (hs% "a") [hat% "rel" "license dc:license", hat% "property" "http://e/p", hat% "href" "http://e/x"] [htx% "t"])) ==
    [⟨ir docIRI, hs% "http://purl.org/dc/terms/license", hiri% "http://e/x"⟩,
     ⟨ir docIRI, hs% "http://e/p", lit (hs% "t")⟩] &&
  -- without @property the term is used (RDFa Core)
  run (body1 (el (hs% "a") [hat% "rel" "license", hat% "href" "http://e/x"] [htx% "t"])) ==
    [⟨ir docIRI, hs% "http://www.w3.org/1999/xhtml/vocab#license", hiri% "http://e/x"⟩]
theorem chk_relrev_holds : chk_relrev = true := by decide +kernel

/-- Item 8: `head`/`body` take the parent object as subject: `@typeof` on `body` types the
document, not a new blank node. -/
def chk_headbody : Bool :=
  run (el (hs% "html") [] [el (hs% "body") [hat% "typeof" "http://e/T"] []]) ==
    [⟨ir docIRI, rdfType, hiri% "http://e/T"⟩]
theorem chk_headbody_holds : chk_headbody = true := by decide +kernel

/-- Item 6: overwriting an existing mapping with a different value gives an
`rdfa:PrefixRedefinition` warning; the same value does not. -/
def warnings (root : Node) : List Msg :=
  match processHtml P { root, address := docIRI } with
  | some r => r.messages
  | none => []

def chk_prefix_redef : Bool :=
  (warnings (el (hs% "html") [hat% "prefix" "dc: http://example.org/dc#"] [])).map (·.cls) == [.prefixRedefinition] &&
  warnings (el (hs% "html") [hat% "prefix" "dc: http://purl.org/dc/terms/"] []) == [] &&
  -- @xmlns: is processed before @prefix on the same element
  (warnings (el (hs% "html") [hat% "xmlns:ex" "http://a/", hat% "prefix" "ex: http://b/"] [])).length == 1
theorem chk_prefix_redef_holds : chk_prefix_redef = true := by decide +kernel

/-- Items 3 and 4: the `base` element sets the base; `@xml:lang` takes precedence over `@lang`. -/
def chk_base_lang : Bool :=
  run (el (hs% "html") [] [
      el (hs% "head") [] [el (hs% "base") [hat% "href" "http://other.example/dir/"] []],
      el (hs% "body") [] [el (hs% "span") [hat% "property" "http://e/p", hat% "lang" "de", hat% "xml:lang" "fr"] [htx% "x"]]]) ==
    [⟨ir (hs% "http://other.example/dir/"), hs% "http://e/p", .lit (.plain (hs% "x") (some (hs% "fr")))⟩] &&
  langConsistent [hat% "lang" "de", hat% "xml:lang" "fr"] == false &&
  langConsistent [hat% "lang" "en", hat% "xml:lang" "en"]
theorem chk_base_lang_holds : chk_base_lang = true := by decide +kernel

/-- Item 1: "The default vocabulary URI is undefined": an unprefixed, undefined term is
ignored; item 2: no extra terms from html-rdfa-1.1, so the XHTML link types are not terms. -/
def chk_context : Bool :=
  run (body1 (el (hs% "span") [hat% "property" "name"] [htx% "x"])) == [] &&
  run (body1 (el (hs% "a") [hat% "rel" "next", hat% "href" "http://e/x"] [])) == [] &&
  run (body1 (el (hs% "a") [hat% "rel" "describedby", hat% "href" "http://e/x"] [])) ==
    [⟨ir docIRI, hs% "http://www.w3.org/2007/05/powder-s#describedby", hiri% "http://e/x"⟩]
theorem chk_context_holds : chk_context = true := by decide +kernel

/-- Item 5 and the `@version` paragraph. -/
def chk_ruleset : Bool :=
  selectRuleSet mediaXhtml (some doctypeRdfa10) none == .xhtml1Rdfa10 &&
  selectRuleSet mediaXhtml (some doctypeRdfa11) none == .xhtml1Rdfa11 &&
  selectRuleSet mediaXhtml (some (hs% "html")) none == .xhtml5Rdfa11 &&
  selectRuleSet mediaXhtml none none == .xhtml5Rdfa11 &&
  selectRuleSet mediaTextHtml none none == .htmlRdfa11 &&
  selectRuleSet mediaTextHtml none (some (hs% "XHTML+RDFa 1.0")) == .xhtml1Rdfa10 &&
  selectRuleSet mediaTextHtml none (some (hs% "RDFa 9")) == .htmlRdfa11 &&
  (processHtml P { root := el (hs% "html") [hat% "version" "XHTML+RDFa 1.0"] [], address := docIRI }).isNone
theorem chk_ruleset_holds : chk_ruleset = true := by decide +kernel

/-! ### §4 and §5 -/

def h5 : Html5 :=
  { conforming := fun _ => true,
    attributeAllowed := fun e a => (e == hs% "a" || e == hs% "link") && a == hs% "href" || a == hs% "lang",
    flowContent := fun e => e != hs% "link" && e != hs% "meta" }

def chk_syntax : Bool :=
  -- RDFa Lite allows @property but not @about on any element; full RDFa allows both
  attributeConforms h5 .lite (hs% "div") (hs% "property") &&
  !attributeConforms h5 .lite (hs% "div") (hs% "about") &&
  attributeConforms h5 .full (hs% "div") (hs% "about") &&
  -- @href only where the HTML5 content model allows it
  !attributeConforms h5 .full (hs% "div") (hs% "href") &&
  -- link with @property needs no @rel; link with @resource needs no @href
  linkConforms [hat% "property" "p", hat% "href" "x"] &&
  linkConforms [hat% "rel" "r", hat% "resource" "x"] &&
  !linkConforms [hat% "href" "x"] &&
  -- meta with @property needs @content and nothing else
  metaConforms [hat% "property" "p", hat% "content" "c"] &&
  !metaConforms [hat% "property" "p", hat% "name" "n"] &&
  -- link with @property in the body is flow content
  documentConforms h5 .lite false
    { root := el (hs% "html") [] [el (hs% "body") [] [el (hs% "link") [hat% "property" "p", hat% "href" "x"] []]], address := docIRI } &&
  !documentConforms h5 .lite false
    { root := el (hs% "html") [] [el (hs% "body") [] [el (hs% "link") [hat% "rel" "r", hat% "href" "x"] []]], address := docIRI } &&
  -- §2.1: XML mode MUST NOT use an XHTML+RDFa DOCTYPE
  !documentConforms h5 .full true { root := el (hs% "html") [] [], mediaType := mediaXhtml, doctype := some doctypeRdfa11, address := docIRI }
theorem chk_syntax_holds : chk_syntax = true := by decide +kernel

def chk_xmlns : Bool :=
  -- §5.2
  xmlnsAttrConforms (hs% "XMLNS:Foo") (hs% "http://e/") &&
  !xmlnsAttrConforms (hs% "xmlns:xmlns") (hs% "http://e/") &&
  !xmlnsAttrConforms (hs% "xmlns:xml") (hs% "http://e/") &&
  xmlnsAttrConforms (hs% "xmlns:xml") xmlNamespace &&
  !xmlnsAttrConforms (hs% "xmlns:1a") (hs% "http://e/") &&
  -- §5.1: case-insensitive names in HTML; RDFa Core lower-cases the prefix
  run (el (hs% "html") [hat% "XMLNS:EX" "http://e/"] [el (hs% "body") [] [el (hs% "span") [hat% "property" "ex:p"] [htx% "v"]]]) ==
    [⟨ir docIRI, hs% "http://e/p", lit (hs% "v")⟩] &&
  -- §5.3 Example 12
  coerceXmlns (hs% "xmlns:com") (hs% "https://w3id.org/commerce#") ==
    some ⟨hs% "http://www.w3.org/2000/xmlns/", hs% "com", hs% "https://w3id.org/commerce#"⟩ &&
  -- §5.4.1 Example 13 (infoset, namespace-aware and not)
  extractInfoset ⟨[⟨some (hs% "xmlns"), hs% "ps", hs% "https://w3id.org/payswarm#"⟩], []⟩ == [(hs% "ps", hs% "https://w3id.org/payswarm#")] &&
  extractInfoset ⟨[], [⟨none, hs% "xmlns:ps", hs% "https://w3id.org/payswarm#"⟩]⟩ == [(hs% "ps", hs% "https://w3id.org/payswarm#")] &&
  -- §5.4.1 step 1 as written maps the prefix `xmlns`, not `ps`
  infosetStep1Literal ⟨[⟨some (hs% "xmlns"), hs% "ps", hs% "https://w3id.org/payswarm#"⟩], []⟩ == [(hs% "xmlns", hs% "https://w3id.org/payswarm#")] &&
  -- §5.5.1 Example 14 (DOM Level 2) and §5.5 (DOM Level 1)
  extractDom2 [⟨some (hs% "xmlns"), hs% "com", hs% "https://w3id.org/commerce#"⟩] == [(hs% "com", hs% "https://w3id.org/commerce#")] &&
  extractDom2 [⟨none, hs% "xmlns:com", hs% "https://w3id.org/commerce#"⟩] == [(hs% "com", hs% "https://w3id.org/commerce#")] &&
  extractDom1 [hat% "xmlns:com" "https://w3id.org/commerce#"] == [(hs% "com", hs% "https://w3id.org/commerce#")] &&
  -- §5.4.2 / §5.5.2: only unprefixed attributes are RDFa attributes
  domRdfaAttr [⟨some (hs% "x"), hs% "about", hs% "a"⟩, ⟨none, hs% "about", hs% "b"⟩] (hs% "about") == some (hs% "b") &&
  infosetRdfaAttr ⟨[], [⟨some (hs% "x"), hs% "about", hs% "a"⟩]⟩ (hs% "about") == none
theorem chk_xmlns_holds : chk_xmlns = true := by decide +kernel

end Owl2Verify.SemWeb.Full.HtmlRdfa.ChecksHtml
