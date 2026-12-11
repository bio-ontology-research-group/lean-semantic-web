/-
RDFa 1.1 test suite (http://rdfa.info/test-suite/), HTML5 test cases: a sample of the official
test documents, run through the HTML+RDFa host of `Html.lean` and compared with the results the
suite specifies.

The test documents (`SuiteDocs.lean`) are verbatim copies of the files
`test-cases/rdfa1.1/html5/NNNN.html`, read by the HTML reader of `Parse.lean`. The expected
results are the SPARQL `ASK` queries of `NNNN.sparql`, translated by hand into graph patterns:
a conjunction of triple patterns, where `v% "x"` is a variable ranging over blank nodes (the
suite's `FILTER isBlank(?x)`), a wildcard stands for a variable used once, and negative
conditions are listed separately. Each document is processed with base
`http://rdfa.info/test-suite/test-cases/rdfa1.1/html5/NNNN.html`, the HTML+RDFa host rules, the
RDFa Core initial context and the options `Options.official` (processing starts at the root
element, a skipped element passes `@vocab` on, blank node predicates are dropped): the suite
cases 0140, 0188 and 0218 to 0225 show why the literal readings of Observations 1, 2 and 9
cannot be the intended ones (checked below with the default options).
-/
import Owl2Verify.SemWeb.Full.Rdfa.Examples
import Owl2Verify.SemWeb.Full.Rdfa.Parse
import Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

namespace Owl2Verify.SemWeb.Full.Rdfa.Suite
open Owl2Verify.SemWeb.Full.Rdfa Owl2Verify.SemWeb.Full.Rdfa.SuiteDocs

set_option maxRecDepth 200000

def TS : Str := cs% "http://rdfa.info/test-suite/test-cases/rdfa1.1/html5/"
def DCE : Str := cs% "http://purl.org/dc/elements/1.1/"
def FOAFN : Str := cs% "http://xmlns.com/foaf/0.1/"
def RDFSN : Str := cs% "http://www.w3.org/2000/01/rdf-schema#"
def CCN : Str := cs% "http://creativecommons.org/ns#"

/-- A resource under the test suite directory. -/
macro "t%" s:str : term => `(PT.c (Term.res (Resource.iri (TS ++ cs% $s))))
macro "u%" s:str : term => `(pIri (cs% $s))
macro "l%" s:str : term => `(pLit (cs% $s))
macro "v%" s:str : term => `(PT.v (cs% $s))
macro "dc%" s:str : term => `(pIri (DCE ++ cs% $s))
macro "foaf%" s:str : term => `(pIri (FOAFN ++ cs% $s))
macro "rdf%" s:str : term => `(pIri (rdfNS ++ cs% $s))
macro "xhv%" s:str : term => `(pIri (xhvNS ++ cs% $s))
macro "rdfs%" s:str : term => `(pIri (RDFSN ++ cs% $s))
macro "xsd%" s:str : term => `(xsdNS ++ cs% $s)

def HH : Host := htmlHost Examples.rdfa11Context

/-- Output graph of a test document `id` with the options `o`. -/
def run (id : Str) (d : Str) (o : Options := Options.official) : Graph :=
  match parseHtml d with
  | some r => (processHtml HH (TS ++ id ++ cs% ".html") r o).output
  | none => []

open Lean in
macro "run%" s:str : term => do
  let n := mkIdent (Name.mkSimple ("d" ++ s.getString))
  `(run (cs% $s) $n)

/-! ## Core attributes -/

def c0001 : Bool := ask (run% "0001") [(t% "photo1.jpg", dc% "creator", l% "Mark Birbeck")]
def c0006 : Bool := ask (run% "0006")
  [(u% "http://www.blogger.com/profile/1109404", foaf% "img", t% "photo1.jpg"),
   (t% "photo1.jpg", dc% "creator", u% "http://www.blogger.com/profile/1109404")]
def c0007 : Bool := ask (run% "0007")
  [(u% "http://www.blogger.com/profile/1109404", foaf% "img", t% "photo1.jpg"),
   (t% "photo1.jpg", dc% "title", l% "Portrait of Mark"),
   (t% "photo1.jpg", dc% "creator", u% "http://www.blogger.com/profile/1109404")]
def c0008 : Bool := ask (run% "0008")
  [(t% "0008.html", pIri (CCN ++ cs% "license"), u% "http://creativecommons.org/licenses/by-nc-nd/2.5/")]
def c0014 : Bool := ask (run% "0014")
  [(u% "http://example.org/foo", u% "http://example.org/bar", pTyped (cs% "10") (xsd% "integer"))]
def c0015 : Bool := ask (run% "0015")
  [(t% "0015.html", dc% "creator", l% "Fyodor Dostoevsky"), (t% "0015.html", dc% "source", u% "urn:isbn:0140449132")]
def c0017 : Bool := ask (run% "0017")
  [(v% "x", foaf% "name", l% "Manu Sporny"), (v% "x", foaf% "knows", v% "y"), (v% "y", foaf% "name", l% "Ralph Swick")]
def c0025 : Bool := ask (run% "0025")
  [(t% "0025.html", dc% "creator", t% "0025.html#me"), (t% "0025.html#me", foaf% "name", l% "Ben Adida")]
def c0026 : Bool := ask (run% "0026") [(u% "http://internet-apps.blogspot.com/", dc% "creator", l% "Mark Birbeck")]
def c0029 : Bool := ask (run% "0029")
  [(u% "http://example.org/foo", dc% "creator", pTyped (cs% "Mark Birbeck") (xsd% "string"))]
def c0030 : Bool := ask (run% "0030")
  [(t% "0030.html", pIri (CCN ++ cs% "license"), u% "http://creativecommons.org/licenses/by-nc-nd/2.5/")]
def c0031 : Bool := ask (run% "0031") [(t% "0031.html#wtw", dc% "identifier", u% "urn:ISBN:0752820907")]
def c0033 : Bool := ask (run% "0033") [(t% "0033.html", dc% "creator", v% "a"), (v% "a", foaf% "name", l% "Ben Adida")]
def c0034 : Bool := ask (run% "0034")
  [(u% "http://sw-app.org/mic.xhtml#i", foaf% "img", u% "http://sw-app.org/img/mic_2007_01.jpg")]
def c0036 : Bool := ask (run% "0036")
  [(u% "http://sw-app.org/mic.xhtml#i", foaf% "img", u% "http://sw-app.org/img/mic_2006_03.jpg")]
def c0038 : Bool := ask (run% "0038")
  [(u% "http://sw-app.org/img/mic_2007_01.jpg", foaf% "depicts", u% "http://sw-app.org/mic.xhtml#i")]
def c0048 : Bool := ask (run% "0048")
  [(u% "http://www.example.org/#me", rdf% "type", foaf% "Person"),
   (u% "http://www.example.org/#me", foaf% "knows", v% "a"), (v% "a", foaf% "name", l% "John Doe")]
def c0050 : Bool := ask (run% "0050") [(v% "a", foaf% "name", l% "John Doe"), (v% "a", rdf% "type", foaf% "Person")]
def c0051 : Bool := ask (run% "0051")
  [(t% "0051.html", rdf% "type", foaf% "Document"), (t% "0051.html", foaf% "topic", l% "John Doe")]
def c0052 : Bool := ask (run% "0052") [(u% "http://www.example.org/#me", rdf% "type", foaf% "Person")]
def c0054 : Bool := ask (run% "0054")
  [(t% "0054.html", dc% "creator", l% "Fabien Gandon"), (t% "0054.html", dc% "publisher", l% "Fabien Gandon")]
def c0056 : Bool := ask (run% "0056")
  [(u% "http://www.example.org/#ben", rdf% "type", foaf% "Person"),
   (u% "http://www.example.org/#ben", foaf% "knows", u% "http://www.example.org/#mark"),
   (u% "http://www.example.org/#mark", foaf% "name", l% "Mark Birbeck")]
def c0059 : Bool := ask (run% "0059")
  [(t% "0059.html", dc% "creator", u% "http://www.example.org/#manu"),
   (t% "0059.html", dc% "publisher", u% "http://www.example.org/#manu"),
   (t% "0059.html", dc% "creator", u% "http://www.example.org/#fabien"),
   (t% "0059.html", dc% "publisher", u% "http://www.example.org/#fabien"),
   (u% "http://www.example.org/#manu", foaf% "name", l% "Manu Sporny"),
   (u% "http://www.example.org/#fabien", foaf% "name", l% "Fabien Gandon")]
def c0060 : Bool := ask (run% "0060")
  [(u% "http://www.example.org/#matsumoto-kimiko", rdf% "type", foaf% "Person"),
   (u% "http://www.example.org/#matsumoto-kimiko", foaf% "name", l% "松本 后子")]
def c0063 : Bool := ask (run% "0063") [(t% "0063.html", xhv% "next", t% "0064.html")]
def c0064 : Bool := ask (run% "0064") [(v% "a", foaf% "knows", u% "http://digitalbazaar.com/people/manu")]
def c0065 : Bool := ask (run% "0065")
  [(v% "a", foaf% "mbox", u% "mailto:manu.sporny@digitalbazaar.com"),
   (v% "b", foaf% "mbox", u% "mailto:michael.hausenblas@joanneum.at"), (v% "a", foaf% "knows", v% "b")]
def c0066 : Bool := ask (run% "0066") [(t% "0066.html", rdf% "type", foaf% "Document")]
def c0067 : Bool := ask (run% "0067") [(t% "0067.html", foaf% "topic", l% "Test 0067")]
def c0068 : Bool := ask (run% "0068") [(t% "0067.html", dc% "title", l% "Test 0067")]
def c0069 : Bool := ask (run% "0069") [(t% "0069.html", xhv% "next", t% "0070.html")]
def c0072 : Bool := ask (run% "0072") [(u% "http://www.example.org/faq", dc% "title", l% "Example FAQ")]
def c0074 : Bool := ask (run% "0074") [(u% "http://www.example.org/", dc% "creator", u% "http://www.example.org/jane")]
def c0075 : Bool := ask (run% "0075")
  [(u% "http://www.example.org/", xhv% "license", u% "http://creativecommons.org/licenses/by-nd/3.0/")]
def c0083 : Bool := ask (run% "0083")
  [(u% "http://www.example.org/#somebody", foaf% "knows", v% "a"),
   (u% "http://www.example.org/#somebody", foaf% "knows", u% "http://danbri.org/foaf.rdf#danbri"),
   (v% "a", foaf% "name", l% "Ivan Herman"), (v% "a", foaf% "mailbox", u% "mailto:ivan@w3.org"),
   (u% "http://danbri.org/foaf.rdf#danbri", rdf% "type", foaf% "Person"),
   (u% "http://danbri.org/foaf.rdf#danbri", foaf% "name", l% "Dan Brickley")]
def c0084 : Bool := ask (run% "0084")
  [(u% "http://www.example.org/#somebody", foaf% "knows", v% "a"),
   (u% "http://www.example.org/#somebody", foaf% "knows", u% "http://danbri.org/foaf.rdf#danbri"),
   (v% "a", foaf% "knows", u% "http://www.example.org/#somebody"), (v% "a", foaf% "mailbox", u% "mailto:ivan@w3.org"),
   (v% "a", foaf% "name", l% "Ivan Herman"),
   (u% "http://danbri.org/foaf.rdf#danbri", rdf% "type", foaf% "Person"),
   (u% "http://danbri.org/foaf.rdf#danbri", foaf% "knows", u% "http://www.example.org/#somebody"),
   (u% "http://danbri.org/foaf.rdf#danbri", foaf% "name", l% "Dan Brickley")]
def c0089 : Bool := ask (run% "0089") [(u% "http://example.org/example.png", rdf% "type", foaf% "Image")]
def c0091 : Bool := ask (run% "0091")
  [(v% "a", xhv% "definition", l% "a bi-pedal primate"), (v% "a", xhv% "note", l% "confused animal"),
   (v% "a", xhv% "foo", l% "Milky Way")]
def c0093 : Bool := ask (run% "0093")
  [(t% "0093.html", dc% "creator", l% "Albert Einstein"),
   (t% "0093.html", dc% "title", pTyped (cs% "E = mc2: The Most Urgent Problem of Our Time") (cs% "http://www.example.org/XMLLiteral"))]
def c0099 : Bool := ask (run% "0099") [(u% "http://www.cwi.nl/~steven/", u% "http://www.example.org/likes", .any)]
def c0104 : Bool := ask (run% "0104")
  [(t% "0104.html#interfenestration", u% "http://www.example.org/size", v% "a"),
   (v% "a", rdf% "value", l% "17"), (v% "a", u% "http://www.example.org/unit", l% "character")]
def c0106 : Bool := ask (run% "0106") [(t% "0106.html", dc% "creator", v% "a")] && !ask (run% "0106") [(.any, .any, t% "manu.html")]
def c0107 : Bool := !ask (run% "0107") [(t% "0107.html", xhv% "next", .any)]
def c0110 : Bool := ask (run% "0110") [(t% "0110.html", xhv% "next", v% "a")]
def c0126 : Bool := ask (run% "0126")
  [(u% "http://www.example.org/#article", rdf% "type", foaf% "Document"),
   (u% "http://www.example.org/#article", rdf% "type", u% "http://rdfs.org/sioc/ns#Post"),
   (u% "http://www.example.org/#article", u% "http://purl.org/dc/terms/title", l% "My article")]
def c0134 : Bool := ask (run% "0134") [(t% "0134.html", xhv% "license", u% "http://example.org/test.css")]
/-- Blank node identifiers are not allowed as predicates: "no triples containing 'Test' should be
generated" (the suite expects the triple of Observation 9 to be dropped). -/
def c0140 : Bool := ask (run% "0140") [] [(.any, .any, l% "Test")]
def c0174 : Bool := ask (run% "0174")
  [(u% "http://example.org/jd", u% "http://www.w3.org/2006/vcard/ns#fn", l% "John Doe")]
def c0175 : Bool := ask (run% "0175") [(v% "a", foaf% "name", l% "Gregg Kellogg")]
def c0177 : Bool := ask (run% "0177") [(u% "http://example.org/#me", foaf% "name", l% "Ivan Herman")]
def c0181 : Bool := ask (run% "0181")
  [(u% "http://www.example.org/software", xhv% "license",
    u% "http://www.w3.org/Consortium/Legal/2002/copyright-software-20021231")]
def c0186 : Bool := ask (run% "0186") [(u% "http://example.org/#me", foaf% "name", l% "Ivan Herman")]
def c0188 : Bool := ask (run% "0188") [(u% "http://example.org/#me", foaf% "name", l% "Ivan Herman")]
def c0189 : Bool := ask (run% "0189")
  [(u% "http://www.example.org/software", u% "http://www.example.org/vocab#license",
    u% "http://www.w3.org/Consortium/Legal/2002/copyright-software-20021231")]
def c0190 : Bool := ask (run% "0190")
  [(u% "http://www.example.org/software", xhv% "license",
    u% "http://www.w3.org/Consortium/Legal/2002/copyright-software-20021231")]
def c0197 : Bool := ask (run% "0197")
  [(u% "http://www.example.org/me", u% "http://purl.org/dc/terms/language", l% "Ruby")]
def c0217 : Bool := ask (run% "0217")
  [(u% "http://example.org/#me", foaf% "name", l% "Gregg Kellogg"),
   (u% "http://example.org/", u% "http://www.w3.org/ns/rdfa#usesVocabulary", u% "http://xmlns.com/foaf/0.1/")]

/-! ## Lists (`@inlist`) -/

def c0218 : Bool := ask (run% "0218") [(t% "0218.html", rdf% "value", rdf% "nil")]
def c0219 : Bool := ask (run% "0219")
  [(t% "0219.html", rdf% "value", v% "l"), (v% "l", rdf% "first", l% "Foo"), (v% "l", rdf% "rest", rdf% "nil")]
def c0221 : Bool := ask (run% "0221")
  [(t% "0221.html", rdf% "value", v% "l1"), (v% "l1", rdf% "first", l% "Foo"), (v% "l1", rdf% "rest", v% "l2"),
   (v% "l2", rdf% "first", t% "foo"), (v% "l2", rdf% "rest", rdf% "nil")]
def c0224 : Bool := ask (run% "0224")
  [(t% "0224.html", rdf% "value", v% "l1"), (v% "l1", rdf% "first", t% "foo"), (v% "l1", rdf% "rest", v% "l2"),
   (v% "l2", rdf% "first", t% "bar"), (v% "l2", rdf% "rest", rdf% "nil")]
def c0225 : Bool := ask (run% "0225")
  [(t% "foo", rdf% "value", v% "l1"), (v% "l1", rdf% "first", l% "Foo"), (v% "l1", rdf% "rest", rdf% "nil"),
   (t% "foo", rdf% "value", v% "l2"), (v% "l2", rdf% "first", l% "Bar"), (v% "l2", rdf% "rest", rdf% "nil")]

/-! ## Language, head and body -/

def c0251 : Bool := ask (run% "0251") [(u% "http://example.org/node", u% "http://example.org/property", pLitL (cs% "chat") (cs% "fr"))]
def c0252 : Bool := ask (run% "0252") [(u% "http://example.org/node", u% "http://example.org/property", pLitL (cs% "chat") (cs% "fr"))]
def c0257 : Bool := ask (run% "0257") [(t% "0257.html#a", dc% "title", l% "")]
def c0263 : Bool := ask (run% "0263") [(t% "0263.html", rdfs% "seeAlso", u% "http://www.example.org")]
def c0264 : Bool := ask (run% "0264") [(t% "0264.html", rdfs% "seeAlso", u% "http://www.example.org")]
def c0265 : Bool := ask (run% "0265") [(u% "http://www.example.com", rdfs% "seeAlso", u% "http://www.example.org")]
def c0266 : Bool := ask (run% "0266")
  [(u% "http://www.w3.org/Person/Ivan#me", u% "http://www.w3.org/2002/07/owl#sameAs", u% "http://www.ivan-herman.net/foaf#me"),
   (u% "http://www.ivan-herman.net/foaf#me", rdf% "type", foaf% "Person")]
def c0269 : Bool := ask (run% "0269") [(t% "0269.html", rdfs% "comment", l% "This is an RDFa test")]
def c0271 : Bool := ask (run% "0271") [(u% "http://www.example.org/", rdfs% "comment", l% "This is an RDFa test")]

/-! ## `time` and `@datetime` -/

def c0272 : Bool := ask (run% "0272") [(.any, rdf% "value", pTyped (cs% "2012-03-18") (xsd% "date"))]
def c0273 : Bool := ask (run% "0273") [(.any, rdf% "value", pTyped (cs% "00:00:00") (xsd% "time"))]
def c0274 : Bool := ask (run% "0274") [(.any, rdf% "value", pTyped (cs% "2012-03-18T00:00:00Z") (xsd% "dateTime"))]
def c0275 : Bool := ask (run% "0275") [(.any, rdf% "value", pTyped (cs% "2012-03-18") (xsd% "date"))]
def c0276 : Bool := ask (run% "0276") [(.any, rdf% "value", pTyped (cs% "00:00:00") (xsd% "time"))]

/-! ## The literal readings fail the suite (Observations 1, 2 and 9) -/

/-- Literal reading (Observation 1): the document-level lists of cases 0218, 0219, 0221 and 0224
are not generated. -/
def lit1 : Bool :=
  !ask (run (cs% "0218") d0218 {}) [(t% "0218.html", rdf% "value", rdf% "nil")] &&
  !ask (run (cs% "0219") d0219 {}) [(t% "0219.html", rdf% "value", v% "l")]
/-- Literal reading (Observation 2): `@vocab` on a bare `div` is lost in case 0188. -/
def lit2 : Bool :=
  !ask (run (cs% "0188") d0188 {}) [(u% "http://example.org/#me", foaf% "name", l% "Ivan Herman")]
/-- Literal reading (Observation 9): the blank node predicate of case 0140 is kept. -/
def lit9 : Bool :=
  ask (run (cs% "0140") d0140 {}) [(.any, .any, l% "Test")]


end Owl2Verify.SemWeb.Full.Rdfa.Suite
