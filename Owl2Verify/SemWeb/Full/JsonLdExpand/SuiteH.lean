import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteH

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #ter49 "A relative IRI cannot be used as a prefix" (er49-in.jsonld). -/
def c_ter49 : SuiteCase where
  id := "#ter49"
  input := "expand/er49-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http:/example.org"), ("./something", .obj [("@type", .str "@id"), ("@prefix", .bool true)])]), ("./something", .str "something")]
  expected := .error "invalid term definition"
theorem ter49 : c_ter49.passes = true := by decide +kernel

/-- #ter50 "Invalid reverse id" (er50-in.jsonld). -/
def c_ter50 : SuiteCase where
  id := "#ter50"
  input := "expand/er50-in.jsonld"
  inputDoc := .obj [("@context", .obj [("rev", .obj [("@reverse", .str "not an IRI")])]), ("@id", .str "http://example.org/foo"), ("rev", .obj [("@id", .str "http://example.org/bar")])]
  expected := .error "invalid IRI mapping"
theorem ter50 : c_ter50.passes = true := by decide +kernel

/-- #ter51 "Invalid value object value using a value alias" (er51-in.jsonld). -/
def c_ter51 : SuiteCase where
  id := "#ter51"
  input := "expand/er51-in.jsonld"
  inputDoc := .obj [("@context", .obj [("value", .str "@value")]), ("http://example/prop", .obj [("value", .arr [.str "foo"])])]
  expected := .error "invalid value object value"
theorem ter51 : c_ter51.passes = true := by decide +kernel

/-- #ter52 "Definition for the empty term" (er52-in.jsonld). -/
def c_ter52 : SuiteCase where
  id := "#ter52"
  input := "expand/er52-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example.org/term")]), ("", .obj [("@id", .str "http://example.org/empty")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid term definition"
theorem ter52 : c_ter52.passes = true := by decide +kernel

/-- #ter53 "Invalid prefix value" (er53-in.jsonld). -/
def c_ter53 : SuiteCase where
  id := "#ter53"
  input := "expand/er53-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example.org/term"), ("@prefix", .num ⟨10, 0⟩)])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid @prefix value"
theorem ter53 : c_ter53.passes = true := by decide +kernel

/-- #ter54 "Invalid value object, multiple values for @type." (er54-in.jsonld). -/
def c_ter54 : SuiteCase where
  id := "#ter54"
  input := "expand/er54-in.jsonld"
  inputDoc := .obj [("ex:prop", .obj [("@value", .str "value"), ("@type", .arr [.str "ex:a", .str "ex:b"])])]
  expected := .error "invalid typed value"
theorem ter54 : c_ter54.passes = true := by decide +kernel

/-- #ter55 "Invalid term definition, multiple values for @type." (er55-in.jsonld). -/
def c_ter55 : SuiteCase where
  id := "#ter55"
  input := "expand/er55-in.jsonld"
  inputDoc := .obj [("@context", .obj [("prop", .obj [("@id", .str "ex:prop"), ("@type", .arr [.str "ex:a", .str "ex:b"])])]), ("prop", .str "value")]
  expected := .error "invalid type mapping"
theorem ter55 : c_ter55.passes = true := by decide +kernel

/-- #ter56 "Invalid redefinition of @context keyword." (er56-in.jsonld). -/
def c_ter56 : SuiteCase where
  id := "#ter56"
  input := "expand/er56-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@context", .obj [("p", .str "ex:p")])]), ("@id", .str "ex:1"), ("p", .str "value")]
  expected := .error "keyword redefinition"
theorem ter56 : c_ter56.passes = true := by decide +kernel

/-- #tes01 "Using an array value for @context is illegal in JSON-LD 1.0" (es01-in.jsonld). -/
def c_tes01 : SuiteCase where
  id := "#tes01"
  input := "expand/es01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@container", .arr [.str "@set"])])]), ("@id", .str "http://example/test#example"), ("term", .str "foo")]
  expected := .error "invalid container mapping"
  processingMode := .jsonLd10
theorem tes01 : c_tes01.passes = true := by decide +kernel

/-- #tes02 "Mapping @container: [@list, @set] is invalid" (es02-in.jsonld). -/
def c_tes02 : SuiteCase where
  id := "#tes02"
  input := "expand/es02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@container", .arr [.str "@list", .str "@set"])])]), ("@id", .str "http://example/test#example"), ("term", .str "foo")]
  expected := .error "invalid container mapping"
theorem tes02 : c_tes02.passes = true := by decide +kernel

/-- #tin01 "Basic Included array" (in01-in.jsonld). -/
def c_tin01 : SuiteCase where
  id := "#tin01"
  input := "expand/in01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("prop", .str "value"), ("@included", .arr [.obj [("prop", .str "value2")]])]
  expected := .output (.arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value")]]), ("@included", .arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value2")]])]])]])
theorem tin01 : c_tin01.passes = true := by decide +kernel

/-- #tin02 "Basic Included object" (in02-in.jsonld). -/
def c_tin02 : SuiteCase where
  id := "#tin02"
  input := "expand/in02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("prop", .str "value"), ("@included", .obj [("prop", .str "value2")])]
  expected := .output (.arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value")]]), ("@included", .arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value2")]])]])]])
theorem tin02 : c_tin02.passes = true := by decide +kernel

/-- #tin03 "Multiple properties mapping to @included are folded together" (in03-in.jsonld). -/
def c_tin03 : SuiteCase where
  id := "#tin03"
  input := "expand/in03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/"), ("included1", .str "@included"), ("included2", .str "@included")]), ("included1", .obj [("prop", .str "value1")]), ("included2", .obj [("prop", .str "value2")])]
  expected := .output (.arr [.obj [("@included", .arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value1")]])], .obj [("http://example.org/prop", .arr [.obj [("@value", .str "value2")]])]])]])
theorem tin03 : c_tin03.passes = true := by decide +kernel

/-- #tin04 "Included containing @included" (in04-in.jsonld). -/
def c_tin04 : SuiteCase where
  id := "#tin04"
  input := "expand/in04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("prop", .str "value"), ("@included", .obj [("prop", .str "value2"), ("@included", .obj [("prop", .str "value3")])])]
  expected := .output (.arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value")]]), ("@included", .arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value2")]]), ("@included", .arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "value3")]])]])]])]])
theorem tin04 : c_tin04.passes = true := by decide +kernel

/-- #tin05 "Property value with @included" (in05-in.jsonld). -/
def c_tin05 : SuiteCase where
  id := "#tin05"
  input := "expand/in05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("prop", .obj [("@type", .str "Foo"), ("@included", .obj [("@type", .str "Bar")])])]
  expected := .output (.arr [.obj [("http://example.org/prop", .arr [.obj [("@type", .arr [.str "http://example.org/Foo"]), ("@included", .arr [.obj [("@type", .arr [.str "http://example.org/Bar"])]])]])]])
theorem tin05 : c_tin05.passes = true := by decide +kernel

/-- #tin06 "json.api example" (in06-in.jsonld). -/
def c_tin06 : SuiteCase where
  id := "#tin06"
  input := "expand/in06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/vocab#"), ("@base", .str "http://example.org/base/"), ("id", .str "@id"), ("type", .str "@type"), ("data", .str "@nest"), ("attributes", .str "@nest"), ("links", .str "@nest"), ("relationships", .str "@nest"), ("included", .str "@included"), ("self", .obj [("@type", .str "@id")]), ("related", .obj [("@type", .str "@id")]), ("comments", .obj [("@context", .obj [("data", .null)])])]), ("data", .arr [.obj [("type", .str "articles"), ("id", .str "1"), ("attributes", .obj [("title", .str "JSON:API paints my bikeshed!")]), ("links", .obj [("self", .str "http://example.com/articles/1")]), ("relationships", .obj [("author", .obj [("links", .obj [("self", .str "http://example.com/articles/1/relationships/author"), ("related", .str "http://example.com/articles/1/author")]), ("data", .obj [("type", .str "people"), ("id", .str "9")])]), ("comments", .obj [("links", .obj [("self", .str "http://example.com/articles/1/relationships/comments"), ("related", .str "http://example.com/articles/1/comments")]), ("data", .arr [.obj [("type", .str "comments"), ("id", .str "5")], .obj [("type", .str "comments"), ("id", .str "12")]])])])]]), ("included", .arr [.obj [("type", .str "people"), ("id", .str "9"), ("attributes", .obj [("first-name", .str "Dan"), ("last-name", .str "Gebhardt"), ("twitter", .str "dgeb")]), ("links", .obj [("self", .str "http://example.com/people/9")])], .obj [("type", .str "comments"), ("id", .str "5"), ("attributes", .obj [("body", .str "First!")]), ("relationships", .obj [("author", .obj [("data", .obj [("type", .str "people"), ("id", .str "2")])])]), ("links", .obj [("self", .str "http://example.com/comments/5")])], .obj [("type", .str "comments"), ("id", .str "12"), ("attributes", .obj [("body", .str "I like XML better")]), ("relationships", .obj [("author", .obj [("data", .obj [("type", .str "people"), ("id", .str "9")])])]), ("links", .obj [("self", .str "http://example.com/comments/12")])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/base/1"), ("@type", .arr [.str "http://example.org/vocab#articles"]), ("http://example.org/vocab#title", .arr [.obj [("@value", .str "JSON:API paints my bikeshed!")]]), ("http://example.org/vocab#self", .arr [.obj [("@id", .str "http://example.com/articles/1")]]), ("http://example.org/vocab#author", .arr [.obj [("@id", .str "http://example.org/base/9"), ("@type", .arr [.str "http://example.org/vocab#people"]), ("http://example.org/vocab#self", .arr [.obj [("@id", .str "http://example.com/articles/1/relationships/author")]]), ("http://example.org/vocab#related", .arr [.obj [("@id", .str "http://example.com/articles/1/author")]])]]), ("http://example.org/vocab#comments", .arr [.obj [("http://example.org/vocab#self", .arr [.obj [("@id", .str "http://example.com/articles/1/relationships/comments")]]), ("http://example.org/vocab#related", .arr [.obj [("@id", .str "http://example.com/articles/1/comments")]])]]), ("@included", .arr [.obj [("@id", .str "http://example.org/base/9"), ("@type", .arr [.str "http://example.org/vocab#people"]), ("http://example.org/vocab#first-name", .arr [.obj [("@value", .str "Dan")]]), ("http://example.org/vocab#last-name", .arr [.obj [("@value", .str "Gebhardt")]]), ("http://example.org/vocab#twitter", .arr [.obj [("@value", .str "dgeb")]]), ("http://example.org/vocab#self", .arr [.obj [("@id", .str "http://example.com/people/9")]])], .obj [("@id", .str "http://example.org/base/5"), ("@type", .arr [.str "http://example.org/vocab#comments"]), ("http://example.org/vocab#body", .arr [.obj [("@value", .str "First!")]]), ("http://example.org/vocab#author", .arr [.obj [("@id", .str "http://example.org/base/2"), ("@type", .arr [.str "http://example.org/vocab#people"])]]), ("http://example.org/vocab#self", .arr [.obj [("@id", .str "http://example.com/comments/5")]])], .obj [("@id", .str "http://example.org/base/12"), ("@type", .arr [.str "http://example.org/vocab#comments"]), ("http://example.org/vocab#body", .arr [.obj [("@value", .str "I like XML better")]]), ("http://example.org/vocab#author", .arr [.obj [("@id", .str "http://example.org/base/9"), ("@type", .arr [.str "http://example.org/vocab#people"])]]), ("http://example.org/vocab#self", .arr [.obj [("@id", .str "http://example.com/comments/12")]])]])]])
theorem tin06 : c_tin06.passes = true := by decide +kernel

/-- #tjs01 "Expand JSON literal (boolean true)" (js01-in.jsonld). -/
def c_tjs01 : SuiteCase where
  id := "#tjs01"
  input := "expand/js01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#bool"), ("@type", .str "@json")])]), ("e", .bool true)]
  expected := .output (.arr [.obj [("http://example.org/vocab#bool", .arr [.obj [("@value", .bool true), ("@type", .str "@json")]])]])
theorem tjs01 : c_tjs01.passes = true := by decide +kernel

/-- #tjs02 "Expand JSON literal (boolean false)" (js02-in.jsonld). -/
def c_tjs02 : SuiteCase where
  id := "#tjs02"
  input := "expand/js02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#bool"), ("@type", .str "@json")])]), ("e", .bool false)]
  expected := .output (.arr [.obj [("http://example.org/vocab#bool", .arr [.obj [("@value", .bool false), ("@type", .str "@json")]])]])
theorem tjs02 : c_tjs02.passes = true := by decide +kernel

/-- #tjs03 "Expand JSON literal (double)" (js03-in.jsonld). -/
def c_tjs03 : SuiteCase where
  id := "#tjs03"
  input := "expand/js03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#double"), ("@type", .str "@json")])]), ("e", .num ⟨123, -2⟩)]
  expected := .output (.arr [.obj [("http://example.org/vocab#double", .arr [.obj [("@value", .num ⟨123, -2⟩), ("@type", .str "@json")]])]])
theorem tjs03 : c_tjs03.passes = true := by decide +kernel

/-- #tjs04 "Expand JSON literal (double-zero)" (js04-in.jsonld). -/
def c_tjs04 : SuiteCase where
  id := "#tjs04"
  input := "expand/js04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#double"), ("@type", .str "@json")])]), ("e", .num ⟨0, -1⟩)]
  expected := .output (.arr [.obj [("http://example.org/vocab#double", .arr [.obj [("@value", .num ⟨0, -1⟩), ("@type", .str "@json")]])]])
theorem tjs04 : c_tjs04.passes = true := by decide +kernel

/-- #tjs05 "Expand JSON literal (integer)" (js05-in.jsonld). -/
def c_tjs05 : SuiteCase where
  id := "#tjs05"
  input := "expand/js05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#integer"), ("@type", .str "@json")])]), ("e", .num ⟨123, 0⟩)]
  expected := .output (.arr [.obj [("http://example.org/vocab#integer", .arr [.obj [("@value", .num ⟨123, 0⟩), ("@type", .str "@json")]])]])
theorem tjs05 : c_tjs05.passes = true := by decide +kernel

/-- #tjs06 "Expand JSON literal (object)" (js06-in.jsonld). -/
def c_tjs06 : SuiteCase where
  id := "#tjs06"
  input := "expand/js06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#object"), ("@type", .str "@json")])]), ("e", .obj [("foo", .str "bar")])]
  expected := .output (.arr [.obj [("http://example.org/vocab#object", .arr [.obj [("@value", .obj [("foo", .str "bar")]), ("@type", .str "@json")]])]])
theorem tjs06 : c_tjs06.passes = true := by decide +kernel

/-- #tjs07 "Expand JSON literal (array)" (js07-in.jsonld). -/
def c_tjs07 : SuiteCase where
  id := "#tjs07"
  input := "expand/js07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#array"), ("@type", .str "@json")])]), ("e", .arr [.obj [("foo", .str "bar")]])]
  expected := .output (.arr [.obj [("http://example.org/vocab#array", .arr [.obj [("@value", .arr [.obj [("foo", .str "bar")]]), ("@type", .str "@json")]])]])
theorem tjs07 : c_tjs07.passes = true := by decide +kernel

/-- #tjs08 "Expand JSON literal with array canonicalization" (js08-in.jsonld). -/
def c_tjs08 : SuiteCase where
  id := "#tjs08"
  input := "expand/js08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#c14n"), ("@type", .str "@json")])]), ("e", .arr [.num ⟨56, 0⟩, .obj [("d", .bool true), ("10", .null), ("1", .arr [])]])]
  expected := .output (.arr [.obj [("http://example.org/vocab#c14n", .arr [.obj [("@type", .str "@json"), ("@value", .arr [.num ⟨56, 0⟩, .obj [("d", .bool true), ("10", .null), ("1", .arr [])]])]])]])
theorem tjs08 : c_tjs08.passes = true := by decide +kernel

/-- #tjs09 "Transform JSON literal with string canonicalization" (js09-in.jsonld). -/
def c_tjs09 : SuiteCase where
  id := "#tjs09"
  input := "expand/js09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#c14n"), ("@type", .str "@json")])]), ("e", .obj [("peach", .str "This sorting order"), ("péché", .str "is wrong according to French"), ("pêche", .str "but canonicalization MUST"), ("sin", .str "ignore locale")])]
  expected := .output (.arr [.obj [("http://example.org/vocab#c14n", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("peach", .str "This sorting order"), ("péché", .str "is wrong according to French"), ("pêche", .str "but canonicalization MUST"), ("sin", .str "ignore locale")])]])]])
theorem tjs09 : c_tjs09.passes = true := by decide +kernel

/-- #tjs10 "Expand JSON literal with structural canonicalization" (js10-in.jsonld). -/
def c_tjs10 : SuiteCase where
  id := "#tjs10"
  input := "expand/js10-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#c14n"), ("@type", .str "@json")])]), ("e", .obj [("1", .obj [("f", .obj [("f", .str "hi"), ("F", .num ⟨5, 0⟩)]), (" ", .num ⟨560, -1⟩)]), ("10", .obj []), ("", .str "empty"), ("a", .obj []), ("111", .arr [.obj [("e", .str "yes"), ("E", .str "no")]]), ("A", .obj [])])]
  expected := .output (.arr [.obj [("http://example.org/vocab#c14n", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("1", .obj [("f", .obj [("f", .str "hi"), ("F", .num ⟨5, 0⟩)]), (" ", .num ⟨560, -1⟩)]), ("10", .obj []), ("", .str "empty"), ("a", .obj []), ("111", .arr [.obj [("e", .str "yes"), ("E", .str "no")]]), ("A", .obj [])])]])]])
theorem tjs10 : c_tjs10.passes = true := by decide +kernel

/-- #tjs11 "Expand JSON literal with unicode canonicalization" (js11-in.jsonld). -/
def c_tjs11 : SuiteCase where
  id := "#tjs11"
  input := "expand/js11-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#c14n"), ("@type", .str "@json")])]), ("e", .obj [("Unnormalized Unicode", .str "Å")])]
  expected := .output (.arr [.obj [("http://example.org/vocab#c14n", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("Unnormalized Unicode", .str "Å")])]])]])
theorem tjs11 : c_tjs11.passes = true := by decide +kernel

/-- #tjs12 "Expand JSON literal with value canonicalization" (js12-in.jsonld). -/
def c_tjs12 : SuiteCase where
  id := "#tjs12"
  input := "expand/js12-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#c14n"), ("@type", .str "@json")])]), ("e", .obj [("numbers", .arr [.num ⟨33333333333333329, -8⟩, .num ⟨1, 30⟩, .num ⟨450, -2⟩, .num ⟨2, -3⟩, .num ⟨1, -27⟩]), ("string", .str "€$\x0f
A'B\"\\\\\"/"), ("literals", .arr [.null, .bool true, .bool false])])]
  expected := .output (.arr [.obj [("http://example.org/vocab#c14n", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("numbers", .arr [.num ⟨33333333333333329, -8⟩, .num ⟨1, 30⟩, .num ⟨450, -2⟩, .num ⟨2, -3⟩, .num ⟨1, -27⟩]), ("string", .str "€$\x0f
A'B\"\\\\\"/"), ("literals", .arr [.null, .bool true, .bool false])])]])]])
theorem tjs12 : c_tjs12.passes = true := by decide +kernel

/-- #tjs13 "Expand JSON literal with wierd canonicalization" (js13-in.jsonld). -/
def c_tjs13 : SuiteCase where
  id := "#tjs13"
  input := "expand/js13-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#c14n"), ("@type", .str "@json")])]), ("e", .obj [("€", .str "Euro Sign"), ("\r", .str "Carriage Return"), ("
", .str "Newline"), ("1", .str "One"), ("", .str "Control"), ("😂", .str "Smiley"), ("ö", .str "Latin Small Letter O With Diaeresis"), ("</script>", .str "Browser Challenge")])]
  expected := .output (.arr [.obj [("http://example.org/vocab#c14n", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("€", .str "Euro Sign"), ("\r", .str "Carriage Return"), ("
", .str "Newline"), ("1", .str "One"), ("", .str "Control"), ("😂", .str "Smiley"), ("ö", .str "Latin Small Letter O With Diaeresis"), ("</script>", .str "Browser Challenge")])]])]])
theorem tjs13 : c_tjs13.passes = true := by decide +kernel

/-- #tjs14 "Expand JSON literal without expanding contents" (js14-in.jsonld). -/
def c_tjs14 : SuiteCase where
  id := "#tjs14"
  input := "expand/js14-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#array"), ("@type", .str "@json")])]), ("e", .arr [.obj [("e", .str "bar")]])]
  expected := .output (.arr [.obj [("http://example.org/vocab#array", .arr [.obj [("@value", .arr [.obj [("e", .str "bar")]]), ("@type", .str "@json")]])]])
theorem tjs14 : c_tjs14.passes = true := by decide +kernel

/-- #tjs15 "Expand JSON literal aleady in expanded form" (js15-in.jsonld). -/
def c_tjs15 : SuiteCase where
  id := "#tjs15"
  input := "expand/js15-in.jsonld"
  inputDoc := .obj [("http://example.org/vocab#object", .arr [.obj [("@value", .obj [("foo", .str "bar")]), ("@type", .str "@json")]])]
  expected := .output (.arr [.obj [("http://example.org/vocab#object", .arr [.obj [("@value", .obj [("foo", .str "bar")]), ("@type", .str "@json")]])]])
theorem tjs15 : c_tjs15.passes = true := by decide +kernel

/-- #tjs16 "Expand JSON literal aleady in expanded form with aliased keys" (js16-in.jsonld). -/
def c_tjs16 : SuiteCase where
  id := "#tjs16"
  input := "expand/js16-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("value", .str "@value"), ("type", .str "@type"), ("json", .str "@json")]), ("http://example.org/vocab#object", .arr [.obj [("value", .obj [("foo", .str "bar")]), ("type", .str "json")]])]
  expected := .output (.arr [.obj [("http://example.org/vocab#object", .arr [.obj [("@value", .obj [("foo", .str "bar")]), ("@type", .str "@json")]])]])
theorem tjs16 : c_tjs16.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
