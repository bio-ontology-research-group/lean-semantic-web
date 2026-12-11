import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteA

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #t0001 "drop free-floating nodes" (0001-in.jsonld). -/
def c_t0001 : SuiteCase where
  id := "#t0001"
  input := "expand/0001-in.jsonld"
  inputDoc := .obj [("@id", .str "http://example.org/test#example")]
  expected := .output (.arr [])
theorem t0001 : c_t0001.passes = true := by decide +kernel

/-- #t0002 "basic" (0002-in.jsonld). -/
def c_t0002 : SuiteCase where
  id := "#t0002"
  input := "expand/0002-in.jsonld"
  inputDoc := .obj [("@context", .obj [("t1", .str "http://example.com/t1"), ("t2", .str "http://example.com/t2"), ("term1", .str "http://example.com/term1"), ("term2", .str "http://example.com/term2"), ("term3", .str "http://example.com/term3"), ("term4", .str "http://example.com/term4"), ("term5", .str "http://example.com/term5")]), ("@id", .str "http://example.com/id1"), ("@type", .str "t1"), ("term1", .str "v1"), ("term2", .obj [("@value", .str "v2"), ("@type", .str "t2")]), ("term3", .obj [("@value", .str "v3"), ("@language", .str "en")]), ("term4", .num ⟨4, 0⟩), ("term5", .arr [.num ⟨50, 0⟩, .num ⟨51, 0⟩])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/id1"), ("@type", .arr [.str "http://example.com/t1"]), ("http://example.com/term1", .arr [.obj [("@value", .str "v1")]]), ("http://example.com/term2", .arr [.obj [("@value", .str "v2"), ("@type", .str "http://example.com/t2")]]), ("http://example.com/term3", .arr [.obj [("@value", .str "v3"), ("@language", .str "en")]]), ("http://example.com/term4", .arr [.obj [("@value", .num ⟨4, 0⟩)]]), ("http://example.com/term5", .arr [.obj [("@value", .num ⟨50, 0⟩)], .obj [("@value", .num ⟨51, 0⟩)]])]])
theorem t0002 : c_t0002.passes = true := by decide +kernel

/-- #t0003 "drop null and unmapped properties" (0003-in.jsonld). -/
def c_t0003 : SuiteCase where
  id := "#t0003"
  input := "expand/0003-in.jsonld"
  inputDoc := .obj [("@id", .str "http://example.org/id"), ("http://example.org/property", .null), ("regularJson", .obj [("nonJsonLd", .str "property"), ("deep", .arr [.obj [("foo", .str "bar")], .obj [("bar", .str "foo")]])])]
  expected := .output (.arr [])
theorem t0003 : c_t0003.passes = true := by decide +kernel

/-- #t0004 "optimize @set, keep empty arrays" (0004-in.jsonld). -/
def c_t0004 : SuiteCase where
  id := "#t0004"
  input := "expand/0004-in.jsonld"
  inputDoc := .obj [("@context", .obj [("mylist1", .obj [("@id", .str "http://example.com/mylist1"), ("@container", .str "@list")]), ("mylist2", .obj [("@id", .str "http://example.com/mylist2"), ("@container", .str "@list")]), ("myset2", .obj [("@id", .str "http://example.com/myset2"), ("@container", .str "@set")]), ("myset3", .obj [("@id", .str "http://example.com/myset3"), ("@container", .str "@set")])]), ("@id", .str "http://example.org/id"), ("mylist1", .obj [("@list", .arr [])]), ("mylist2", .str "one item"), ("myset2", .obj [("@set", .arr [])]), ("myset3", .arr [.str "v1"]), ("http://example.org/list1", .obj [("@list", .arr [.null])]), ("http://example.org/list2", .obj [("@list", .arr [.obj [("@value", .null)]])]), ("http://example.org/set1", .obj [("@set", .arr [])]), ("http://example.org/set2", .obj [("@set", .arr [.null])]), ("http://example.org/set3", .arr []), ("http://example.org/set4", .arr [.null]), ("http://example.org/set5", .str "one item"), ("http://example.org/property", .obj [("@list", .str "one item")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/id"), ("http://example.com/mylist1", .arr [.obj [("@list", .arr [])]]), ("http://example.com/mylist2", .arr [.obj [("@list", .arr [.obj [("@value", .str "one item")]])]]), ("http://example.com/myset2", .arr []), ("http://example.com/myset3", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/list1", .arr [.obj [("@list", .arr [])]]), ("http://example.org/list2", .arr [.obj [("@list", .arr [])]]), ("http://example.org/set1", .arr []), ("http://example.org/set2", .arr []), ("http://example.org/set3", .arr []), ("http://example.org/set4", .arr []), ("http://example.org/set5", .arr [.obj [("@value", .str "one item")]]), ("http://example.org/property", .arr [.obj [("@list", .arr [.obj [("@value", .str "one item")]])]])]])
theorem t0004 : c_t0004.passes = true := by decide +kernel

/-- #t0005 "do not expand aliased @id/@type" (0005-in.jsonld). -/
def c_t0005 : SuiteCase where
  id := "#t0005"
  input := "expand/0005-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("homepage", .obj [("@id", .str "http://xmlns.com/foaf/0.1/homepage"), ("@type", .str "@id")]), ("know", .str "http://xmlns.com/foaf/0.1/knows"), ("@iri", .str "@id")]), ("@id", .str "#me"), ("know", .arr [.obj [("@id", .str "http://example.com/bob#me"), ("name", .str "Bob"), ("homepage", .str "http://example.com/bob")], .obj [("@id", .str "http://example.com/alice#me"), ("name", .str "Alice"), ("homepage", .str "http://example.com/alice")]])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0005-in.jsonld#me"), ("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/bob#me"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Bob")]]), ("http://xmlns.com/foaf/0.1/homepage", .arr [.obj [("@id", .str "http://example.com/bob")]])], .obj [("@id", .str "http://example.com/alice#me"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Alice")]]), ("http://xmlns.com/foaf/0.1/homepage", .arr [.obj [("@id", .str "http://example.com/alice")]])]])]])
theorem t0005 : c_t0005.passes = true := by decide +kernel

/-- #t0006 "alias keywords" (0006-in.jsonld). -/
def c_t0006 : SuiteCase where
  id := "#t0006"
  input := "expand/0006-in.jsonld"
  inputDoc := .obj [("@context", .obj [("http://example.org/test#property1", .obj [("@type", .str "@id")]), ("http://example.org/test#property2", .obj [("@type", .str "@id")]), ("uri", .str "@id")]), ("http://example.org/test#property1", .obj [("http://example.org/test#property4", .str "foo"), ("uri", .str "http://example.org/test#example2")]), ("http://example.org/test#property2", .str "http://example.org/test#example3"), ("http://example.org/test#property3", .obj [("uri", .str "http://example.org/test#example4")]), ("uri", .str "http://example.org/test#example1")]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#example1"), ("http://example.org/test#property1", .arr [.obj [("@id", .str "http://example.org/test#example2"), ("http://example.org/test#property4", .arr [.obj [("@value", .str "foo")]])]]), ("http://example.org/test#property2", .arr [.obj [("@id", .str "http://example.org/test#example3")]]), ("http://example.org/test#property3", .arr [.obj [("@id", .str "http://example.org/test#example4")]])]])
theorem t0006 : c_t0006.passes = true := by decide +kernel

/-- #t0007 "date type-coercion" (0007-in.jsonld). -/
def c_t0007 : SuiteCase where
  id := "#t0007"
  input := "expand/0007-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ex", .str "http://example.org/vocab#"), ("ex:date", .obj [("@type", .str "xsd:dateTime")]), ("ex:parent", .obj [("@type", .str "@id")]), ("xsd", .str "http://www.w3.org/2001/XMLSchema#")]), ("@id", .str "http://example.org/test#example1"), ("ex:date", .str "2011-01-25T00:00:00Z"), ("ex:embed", .obj [("@id", .str "http://example.org/test#example2"), ("ex:parent", .str "http://example.org/test#example1")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#example1"), ("http://example.org/vocab#date", .arr [.obj [("@value", .str "2011-01-25T00:00:00Z"), ("@type", .str "http://www.w3.org/2001/XMLSchema#dateTime")]]), ("http://example.org/vocab#embed", .arr [.obj [("@id", .str "http://example.org/test#example2"), ("http://example.org/vocab#parent", .arr [.obj [("@id", .str "http://example.org/test#example1")]])]])]])
theorem t0007 : c_t0007.passes = true := by decide +kernel

/-- #t0008 "@value with @language" (0008-in.jsonld). -/
def c_t0008 : SuiteCase where
  id := "#t0008"
  input := "expand/0008-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ex", .str "http://example.org/vocab#")]), ("@id", .str "http://example.org/test"), ("ex:test", .obj [("@value", .str "test"), ("@language", .str "en")]), ("ex:drop-lang-only", .obj [("@language", .str "en")]), ("ex:keep-full-value", .obj [("@value", .str "only value")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test"), ("http://example.org/vocab#test", .arr [.obj [("@value", .str "test"), ("@language", .str "en")]]), ("http://example.org/vocab#keep-full-value", .arr [.obj [("@value", .str "only value")]])]])
theorem t0008 : c_t0008.passes = true := by decide +kernel

/-- #t0009 "@graph with terms" (0009-in.jsonld). -/
def c_t0009 : SuiteCase where
  id := "#t0009"
  input := "expand/0009-in.jsonld"
  inputDoc := .obj [("@context", .obj [("authored", .obj [("@id", .str "http://example.org/vocab#authored"), ("@type", .str "@id")]), ("contains", .obj [("@id", .str "http://example.org/vocab#contains"), ("@type", .str "@id")]), ("contributor", .str "http://purl.org/dc/elements/1.1/contributor"), ("description", .str "http://purl.org/dc/elements/1.1/description"), ("name", .str "http://xmlns.com/foaf/0.1/name"), ("title", .obj [("@id", .str "http://purl.org/dc/elements/1.1/title")])]), ("@graph", .arr [.obj [("@id", .str "http://example.org/test#chapter"), ("description", .str "Fun"), ("title", .str "Chapter One")], .obj [("@id", .str "http://example.org/test#jane"), ("authored", .str "http://example.org/test#chapter"), ("name", .str "Jane")], .obj [("@id", .str "http://example.org/test#john"), ("name", .str "John")], .obj [("@id", .str "http://example.org/test#library"), ("contains", .obj [("@id", .str "http://example.org/test#book"), ("contains", .str "http://example.org/test#chapter"), ("contributor", .str "Writer"), ("title", .str "My Book")])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#chapter"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "Fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter One")]])], .obj [("@id", .str "http://example.org/test#jane"), ("http://example.org/vocab#authored", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Jane")]])], .obj [("@id", .str "http://example.org/test#john"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "John")]])], .obj [("@id", .str "http://example.org/test#library"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#book"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://purl.org/dc/elements/1.1/contributor", .arr [.obj [("@value", .str "Writer")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "My Book")]])]])]])
theorem t0009 : c_t0009.passes = true := by decide +kernel

/-- #t0010 "native types" (0010-in.jsonld). -/
def c_t0010 : SuiteCase where
  id := "#t0010"
  input := "expand/0010-in.jsonld"
  inputDoc := .obj [("@context", .obj [("d", .str "http://purl.org/dc/elements/1.1/"), ("e", .str "http://example.org/vocab#"), ("f", .str "http://xmlns.com/foaf/0.1/"), ("xsd", .str "http://www.w3.org/2001/XMLSchema#")]), ("@id", .str "http://example.org/test"), ("e:bool", .bool true), ("e:int", .num ⟨123, 0⟩)]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test"), ("http://example.org/vocab#bool", .arr [.obj [("@value", .bool true)]]), ("http://example.org/vocab#int", .arr [.obj [("@value", .num ⟨123, 0⟩)]])]])
theorem t0010 : c_t0010.passes = true := by decide +kernel

/-- #t0011 "coerced @id" (0011-in.jsonld). -/
def c_t0011 : SuiteCase where
  id := "#t0011"
  input := "expand/0011-in.jsonld"
  inputDoc := .obj [("@context", .obj [("dc11", .str "http://purl.org/dc/elements/1.1/"), ("ex", .str "http://example.org/vocab#"), ("ex:contains", .obj [("@type", .str "@id")]), ("xsd", .str "http://www.w3.org/2001/XMLSchema#")]), ("@id", .str "http://example.org/test#book"), ("dc11:title", .str "Title"), ("ex:contains", .str "http://example.org/test#chapter")]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#book"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Title")]])]])
theorem t0011 : c_t0011.passes = true := by decide +kernel

/-- #t0012 "@graph with embed" (0012-in.jsonld). -/
def c_t0012 : SuiteCase where
  id := "#t0012"
  input := "expand/0012-in.jsonld"
  inputDoc := .obj [("@context", .obj [("dc11", .str "http://purl.org/dc/elements/1.1/"), ("ex", .str "http://example.org/vocab#"), ("ex:authored", .obj [("@type", .str "@id")]), ("ex:contains", .obj [("@type", .str "@id")]), ("foaf", .str "http://xmlns.com/foaf/0.1/"), ("xsd", .str "http://www.w3.org/2001/XMLSchema#")]), ("@graph", .arr [.obj [("@id", .str "http://example.org/test#chapter"), ("dc11:description", .str "Fun"), ("dc11:title", .str "Chapter One")], .obj [("@id", .str "http://example.org/test#jane"), ("ex:authored", .str "http://example.org/test#chapter"), ("foaf:name", .str "Jane")], .obj [("@id", .str "http://example.org/test#john"), ("foaf:name", .str "John")], .obj [("@id", .str "http://example.org/test#library"), ("ex:contains", .obj [("@id", .str "http://example.org/test#book"), ("dc11:contributor", .str "Writer"), ("dc11:title", .str "My Book"), ("ex:contains", .str "http://example.org/test#chapter")])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#chapter"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "Fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter One")]])], .obj [("@id", .str "http://example.org/test#jane"), ("http://example.org/vocab#authored", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Jane")]])], .obj [("@id", .str "http://example.org/test#john"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "John")]])], .obj [("@id", .str "http://example.org/test#library"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#book"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://purl.org/dc/elements/1.1/contributor", .arr [.obj [("@value", .str "Writer")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "My Book")]])]])]])
theorem t0012 : c_t0012.passes = true := by decide +kernel

/-- #t0013 "expand already expanded" (0013-in.jsonld). -/
def c_t0013 : SuiteCase where
  id := "#t0013"
  input := "expand/0013-in.jsonld"
  inputDoc := .arr [.obj [("@id", .str "http://example.com/id1"), ("@type", .arr [.str "http://example.com/t1"]), ("http://example.com/term1", .arr [.str "v1"]), ("http://example.com/term2", .arr [.obj [("@value", .str "v2"), ("@type", .str "http://example.com/t2")]]), ("http://example.com/term3", .arr [.obj [("@value", .str "v3"), ("@language", .str "en")]]), ("http://example.com/term4", .arr [.num ⟨4, 0⟩]), ("http://example.com/term5", .arr [.num ⟨50, 0⟩, .num ⟨51, 0⟩])]]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/id1"), ("@type", .arr [.str "http://example.com/t1"]), ("http://example.com/term1", .arr [.obj [("@value", .str "v1")]]), ("http://example.com/term2", .arr [.obj [("@value", .str "v2"), ("@type", .str "http://example.com/t2")]]), ("http://example.com/term3", .arr [.obj [("@value", .str "v3"), ("@language", .str "en")]]), ("http://example.com/term4", .arr [.obj [("@value", .num ⟨4, 0⟩)]]), ("http://example.com/term5", .arr [.obj [("@value", .num ⟨50, 0⟩)], .obj [("@value", .num ⟨51, 0⟩)]])]])
theorem t0013 : c_t0013.passes = true := by decide +kernel

/-- #t0014 "@set of @value objects with keyword aliases" (0014-in.jsonld). -/
def c_t0014 : SuiteCase where
  id := "#t0014"
  input := "expand/0014-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ex", .str "http://example.org/test#"), ("property1", .obj [("@id", .str "http://example.org/test#property1"), ("@type", .str "@id")]), ("property2", .obj [("@id", .str "ex:property2"), ("@type", .str "@id")]), ("uri", .str "@id"), ("set", .str "@set"), ("value", .str "@value"), ("type", .str "@type"), ("xsd", .str "http://www.w3.org/2001/XMLSchema#")]), ("property1", .obj [("uri", .str "ex:example2"), ("http://example.org/test#property4", .str "foo")]), ("property2", .str "http://example.org/test#example3"), ("http://example.org/test#property3", .obj [("uri", .str "http://example.org/test#example4")]), ("ex:property4", .obj [("uri", .str "ex:example4"), ("ex:property5", .arr [.obj [("set", .arr [.obj [("value", .str "2012-03-31"), ("type", .str "xsd:date")]])]])]), ("ex:property6", .arr [.obj [("set", .arr [.obj [("value", .null), ("type", .str "xsd:date")]])]]), ("uri", .str "http://example.org/test#example1")]
  expected := .output (.arr [.obj [("http://example.org/test#property1", .arr [.obj [("@id", .str "http://example.org/test#example2"), ("http://example.org/test#property4", .arr [.obj [("@value", .str "foo")]])]]), ("http://example.org/test#property2", .arr [.obj [("@id", .str "http://example.org/test#example3")]]), ("http://example.org/test#property3", .arr [.obj [("@id", .str "http://example.org/test#example4")]]), ("http://example.org/test#property4", .arr [.obj [("@id", .str "http://example.org/test#example4"), ("http://example.org/test#property5", .arr [.obj [("@value", .str "2012-03-31"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")]])]]), ("http://example.org/test#property6", .arr []), ("@id", .str "http://example.org/test#example1")]])
theorem t0014 : c_t0014.passes = true := by decide +kernel

/-- #t0015 "collapse set of sets, keep empty lists" (0015-in.jsonld). -/
def c_t0015 : SuiteCase where
  id := "#t0015"
  input := "expand/0015-in.jsonld"
  inputDoc := .obj [("@context", .obj [("mylist1", .obj [("@id", .str "http://example.com/mylist1"), ("@container", .str "@list")]), ("mylist2", .obj [("@id", .str "http://example.com/mylist2"), ("@container", .str "@list")]), ("myset1", .obj [("@id", .str "http://example.com/myset1"), ("@container", .str "@set")]), ("myset2", .obj [("@id", .str "http://example.com/myset2"), ("@container", .str "@set")]), ("myset3", .obj [("@id", .str "http://example.com/myset3"), ("@container", .str "@set")])]), ("@id", .str "http://example.org/id"), ("mylist1", .arr []), ("myset1", .obj [("@set", .arr [])]), ("myset2", .arr [.obj [("@set", .arr [])], .arr [], .obj [("@set", .arr [.null])], .arr [.null]]), ("myset3", .arr [.obj [("@set", .arr [.str "hello", .str "this"])], .str "will", .obj [("@set", .arr [.str "be", .str "collapsed"])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/id"), ("http://example.com/mylist1", .arr [.obj [("@list", .arr [])]]), ("http://example.com/myset1", .arr []), ("http://example.com/myset2", .arr []), ("http://example.com/myset3", .arr [.obj [("@value", .str "hello")], .obj [("@value", .str "this")], .obj [("@value", .str "will")], .obj [("@value", .str "be")], .obj [("@value", .str "collapsed")]])]])
theorem t0015 : c_t0015.passes = true := by decide +kernel

/-- #t0016 "context reset" (0016-in.jsonld). -/
def c_t0016 : SuiteCase where
  id := "#t0016"
  input := "expand/0016-in.jsonld"
  inputDoc := .obj [("@context", .obj [("myproperty", .obj [("@id", .str "http://example.com/myproperty")]), ("mylist1", .obj [("@id", .str "http://example.com/mylist1"), ("@container", .str "@list")]), ("mylist2", .obj [("@id", .str "http://example.com/mylist2"), ("@container", .str "@list")]), ("myset1", .obj [("@id", .str "http://example.com/myset1"), ("@container", .str "@set")]), ("myset2", .obj [("@id", .str "http://example.com/myset2"), ("@container", .str "@set")])]), ("@id", .str "http://example.org/id1"), ("mylist1", .arr []), ("mylist2", .arr [.num ⟨2, 0⟩, .str "hi"]), ("myset1", .obj [("@set", .arr [])]), ("myset2", .arr [.obj [("@set", .arr [])], .arr [], .obj [("@set", .arr [.null])], .arr [.null]]), ("myproperty", .obj [("@context", .null), ("@id", .str "http://example.org/id2"), ("mylist1", .arr []), ("mylist2", .arr [.num ⟨2, 0⟩, .str "hi"]), ("myset1", .obj [("@set", .arr [])]), ("myset2", .arr [.obj [("@set", .arr [])], .arr [], .obj [("@set", .arr [.null])], .arr [.null]]), ("http://example.org/myproperty2", .str "ok")]), ("http://example.com/emptyobj", .obj [("@context", .null), ("mylist1", .arr []), ("mylist2", .arr [.num ⟨2, 0⟩, .str "hi"]), ("myset1", .obj [("@set", .arr [])]), ("myset2", .arr [.obj [("@set", .arr [])], .arr [], .obj [("@set", .arr [.null])], .arr [.null]])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/id1"), ("http://example.com/mylist1", .arr [.obj [("@list", .arr [])]]), ("http://example.com/mylist2", .arr [.obj [("@list", .arr [.obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .str "hi")]])]]), ("http://example.com/myset1", .arr []), ("http://example.com/myset2", .arr []), ("http://example.com/myproperty", .arr [.obj [("@id", .str "http://example.org/id2"), ("http://example.org/myproperty2", .arr [.obj [("@value", .str "ok")]])]]), ("http://example.com/emptyobj", .arr [.obj []])]])
theorem t0016 : c_t0016.passes = true := by decide +kernel

/-- #t0017 "@graph and @id aliased" (0017-in.jsonld). -/
def c_t0017 : SuiteCase where
  id := "#t0017"
  input := "expand/0017-in.jsonld"
  inputDoc := .obj [("@context", .obj [("authored", .obj [("@id", .str "http://example.org/vocab#authored"), ("@type", .str "@id")]), ("contains", .obj [("@id", .str "http://example.org/vocab#contains"), ("@type", .str "@id")]), ("contributor", .str "http://purl.org/dc/elements/1.1/contributor"), ("description", .str "http://purl.org/dc/elements/1.1/description"), ("name", .str "http://xmlns.com/foaf/0.1/name"), ("title", .obj [("@id", .str "http://purl.org/dc/elements/1.1/title")]), ("id", .str "@id"), ("data", .str "@graph")]), ("data", .arr [.obj [("id", .str "http://example.org/test#chapter"), ("description", .str "Fun"), ("title", .str "Chapter One")], .obj [("@id", .str "http://example.org/test#jane"), ("authored", .str "http://example.org/test#chapter"), ("name", .str "Jane")], .obj [("id", .str "http://example.org/test#john"), ("name", .str "John")], .obj [("id", .str "http://example.org/test#library"), ("contains", .obj [("@id", .str "http://example.org/test#book"), ("contains", .str "http://example.org/test#chapter"), ("contributor", .str "Writer"), ("title", .str "My Book")])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#chapter"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "Fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter One")]])], .obj [("@id", .str "http://example.org/test#jane"), ("http://example.org/vocab#authored", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Jane")]])], .obj [("@id", .str "http://example.org/test#john"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "John")]])], .obj [("@id", .str "http://example.org/test#library"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#book"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://purl.org/dc/elements/1.1/contributor", .arr [.obj [("@value", .str "Writer")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "My Book")]])]])]])
theorem t0017 : c_t0017.passes = true := by decide +kernel

/-- #t0018 "override default @language" (0018-in.jsonld). -/
def c_t0018 : SuiteCase where
  id := "#t0018"
  input := "expand/0018-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ex", .str "http://example.org/vocab#"), ("@language", .str "en"), ("de", .obj [("@id", .str "ex:german"), ("@language", .str "de")]), ("nolang", .obj [("@id", .str "ex:nolang"), ("@language", .null)])]), ("@id", .str "http://example.org/test"), ("ex:test-default", .arr [.str "hello", .num ⟨1, 0⟩, .bool true]), ("de", .arr [.str "hallo", .num ⟨2, 0⟩, .bool true]), ("nolang", .arr [.str "no language", .num ⟨3, 0⟩, .bool false])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test"), ("http://example.org/vocab#test-default", .arr [.obj [("@value", .str "hello"), ("@language", .str "en")], .obj [("@value", .num ⟨1, 0⟩)], .obj [("@value", .bool true)]]), ("http://example.org/vocab#german", .arr [.obj [("@value", .str "hallo"), ("@language", .str "de")], .obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .bool true)]]), ("http://example.org/vocab#nolang", .arr [.obj [("@value", .str "no language")], .obj [("@value", .num ⟨3, 0⟩)], .obj [("@value", .bool false)]])]])
theorem t0018 : c_t0018.passes = true := by decide +kernel

/-- #t0019 "remove @value = null" (0019-in.jsonld). -/
def c_t0019 : SuiteCase where
  id := "#t0019"
  input := "expand/0019-in.jsonld"
  inputDoc := .obj [("@context", .obj [("myproperty", .str "http://example.com/myproperty")]), ("myproperty", .obj [("@value", .null)])]
  expected := .output (.arr [])
theorem t0019 : c_t0019.passes = true := by decide +kernel

/-- #t0020 "do not remove @graph if not at top-level" (0020-in.jsonld). -/
def c_t0020 : SuiteCase where
  id := "#t0020"
  input := "expand/0020-in.jsonld"
  inputDoc := .obj [("@context", .obj [("authored", .obj [("@id", .str "http://example.org/vocab#authored"), ("@type", .str "@id")]), ("contains", .obj [("@id", .str "http://example.org/vocab#contains"), ("@type", .str "@id")]), ("contributor", .str "http://purl.org/dc/elements/1.1/contributor"), ("description", .str "http://purl.org/dc/elements/1.1/description"), ("name", .str "http://xmlns.com/foaf/0.1/name"), ("title", .obj [("@id", .str "http://purl.org/dc/elements/1.1/title")])]), ("@graph", .arr [.obj [("@id", .str "http://example.org/test#jane"), ("name", .str "Jane"), ("authored", .obj [("@graph", .arr [.obj [("@id", .str "http://example.org/test#chapter1"), ("description", .str "Fun"), ("title", .str "Chapter One")], .obj [("@id", .str "http://example.org/test#chapter2"), ("description", .str "More fun"), ("title", .str "Chapter Two")]])])], .obj [("@id", .str "http://example.org/test#john"), ("name", .str "John")], .obj [("@id", .str "http://example.org/test#library"), ("contains", .obj [("@id", .str "http://example.org/test#book"), ("contains", .str "http://example.org/test#chapter"), ("contributor", .str "Writer"), ("title", .str "My Book")])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#jane"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Jane")]]), ("http://example.org/vocab#authored", .arr [.obj [("@graph", .arr [.obj [("@id", .str "http://example.org/test#chapter1"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "Fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter One")]])], .obj [("@id", .str "http://example.org/test#chapter2"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "More fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter Two")]])]])]])], .obj [("@id", .str "http://example.org/test#john"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "John")]])], .obj [("@id", .str "http://example.org/test#library"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#book"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://purl.org/dc/elements/1.1/contributor", .arr [.obj [("@value", .str "Writer")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "My Book")]])]])]])
theorem t0020 : c_t0020.passes = true := by decide +kernel

/-- #t0021 "do not remove @graph at top-level if not only property" (0021-in.jsonld). -/
def c_t0021 : SuiteCase where
  id := "#t0021"
  input := "expand/0021-in.jsonld"
  inputDoc := .obj [("@context", .obj [("authored", .obj [("@id", .str "http://example.org/vocab#authored"), ("@type", .str "@id")]), ("contains", .obj [("@id", .str "http://example.org/vocab#contains"), ("@type", .str "@id")]), ("contributor", .str "http://purl.org/dc/elements/1.1/contributor"), ("description", .str "http://purl.org/dc/elements/1.1/description"), ("name", .str "http://xmlns.com/foaf/0.1/name"), ("title", .obj [("@id", .str "http://purl.org/dc/elements/1.1/title")])]), ("title", .str "My first graph"), ("@graph", .arr [.obj [("@id", .str "http://example.org/test#jane"), ("name", .str "Jane"), ("authored", .obj [("@graph", .arr [.obj [("@id", .str "http://example.org/test#chapter1"), ("description", .str "Fun"), ("title", .str "Chapter One")], .obj [("@id", .str "http://example.org/test#chapter2"), ("description", .str "More fun"), ("title", .str "Chapter Two")], .obj [("@id", .str "http://example.org/test#chapter3"), ("title", .str "Chapter Three")]])])], .obj [("@id", .str "http://example.org/test#john"), ("name", .str "John")], .obj [("@id", .str "http://example.org/test#library"), ("contains", .obj [("@id", .str "http://example.org/test#book"), ("contains", .str "http://example.org/test#chapter"), ("contributor", .str "Writer"), ("title", .str "My Book")])]])]
  expected := .output (.arr [.obj [("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "My first graph")]]), ("@graph", .arr [.obj [("@id", .str "http://example.org/test#jane"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Jane")]]), ("http://example.org/vocab#authored", .arr [.obj [("@graph", .arr [.obj [("@id", .str "http://example.org/test#chapter1"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "Fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter One")]])], .obj [("@id", .str "http://example.org/test#chapter2"), ("http://purl.org/dc/elements/1.1/description", .arr [.obj [("@value", .str "More fun")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter Two")]])], .obj [("@id", .str "http://example.org/test#chapter3"), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "Chapter Three")]])]])]])], .obj [("@id", .str "http://example.org/test#john"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "John")]])], .obj [("@id", .str "http://example.org/test#library"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#book"), ("http://example.org/vocab#contains", .arr [.obj [("@id", .str "http://example.org/test#chapter")]]), ("http://purl.org/dc/elements/1.1/contributor", .arr [.obj [("@value", .str "Writer")]]), ("http://purl.org/dc/elements/1.1/title", .arr [.obj [("@value", .str "My Book")]])]])]])]])
theorem t0021 : c_t0021.passes = true := by decide +kernel

/-- #t0022 "expand value with default language" (0022-in.jsonld). -/
def c_t0022 : SuiteCase where
  id := "#t0022"
  input := "expand/0022-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .str "http://example.com/term"), ("@language", .str "en")]), ("term", .str "v")]
  expected := .output (.arr [.obj [("http://example.com/term", .arr [.obj [("@value", .str "v"), ("@language", .str "en")]])]])
theorem t0022 : c_t0022.passes = true := by decide +kernel

/-- #t0023 "Expanding list/set with coercion" (0023-in.jsonld). -/
def c_t0023 : SuiteCase where
  id := "#t0023"
  input := "expand/0023-in.jsonld"
  inputDoc := .obj [("@context", .obj [("xsd", .str "http://www.w3.org/2001/XMLSchema#"), ("idlist", .obj [("@id", .str "http://example.com/idlist"), ("@container", .str "@list"), ("@type", .str "@id")]), ("datelist", .obj [("@id", .str "http://example.com/datelist"), ("@container", .str "@list"), ("@type", .str "xsd:date")]), ("idset", .obj [("@id", .str "http://example.com/idset"), ("@container", .str "@set"), ("@type", .str "@id")]), ("dateset", .obj [("@id", .str "http://example.com/dateset"), ("@container", .str "@set"), ("@type", .str "xsd:date")]), ("idprop", .obj [("@id", .str "http://example.com/idprop"), ("@type", .str "@id")]), ("dateprop", .obj [("@id", .str "http://example.com/dateprop"), ("@type", .str "xsd:date")]), ("idprop2", .obj [("@id", .str "http://example.com/idprop2"), ("@type", .str "@id")]), ("dateprop2", .obj [("@id", .str "http://example.com/dateprop2"), ("@type", .str "xsd:date")])]), ("idlist", .arr [.str "http://example.org/id"]), ("datelist", .arr [.str "2012-04-12"]), ("idprop", .obj [("@list", .arr [.str "http://example.org/id"])]), ("dateprop", .obj [("@list", .arr [.str "2012-04-12"])]), ("idset", .arr [.str "http://example.org/id"]), ("dateset", .arr [.str "2012-04-12"]), ("idprop2", .obj [("@set", .arr [.str "http://example.org/id"])]), ("dateprop2", .obj [("@set", .arr [.str "2012-04-12"])])]
  expected := .output (.arr [.obj [("http://example.com/idlist", .arr [.obj [("@list", .arr [.obj [("@id", .str "http://example.org/id")]])]]), ("http://example.com/datelist", .arr [.obj [("@list", .arr [.obj [("@value", .str "2012-04-12"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")]])]]), ("http://example.com/idprop", .arr [.obj [("@list", .arr [.obj [("@id", .str "http://example.org/id")]])]]), ("http://example.com/dateprop", .arr [.obj [("@list", .arr [.obj [("@value", .str "2012-04-12"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")]])]]), ("http://example.com/idset", .arr [.obj [("@id", .str "http://example.org/id")]]), ("http://example.com/dateset", .arr [.obj [("@value", .str "2012-04-12"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")]]), ("http://example.com/idprop2", .arr [.obj [("@id", .str "http://example.org/id")]]), ("http://example.com/dateprop2", .arr [.obj [("@value", .str "2012-04-12"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")]])]])
theorem t0023 : c_t0023.passes = true := by decide +kernel

/-- #t0024 "Multiple contexts" (0024-in.jsonld). -/
def c_t0024 : SuiteCase where
  id := "#t0024"
  input := "expand/0024-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("homepage", .obj [("@id", .str "http://xmlns.com/foaf/0.1/homepage"), ("@type", .str "@id")])], .obj [("ical", .str "http://www.w3.org/2002/12/cal/ical#")]]), ("@id", .str "http://example.com/speakers#Alice"), ("name", .str "Alice"), ("homepage", .str "http://xkcd.com/177/"), ("ical:summary", .str "Alice Talk"), ("ical:location", .str "Lyon Convention Centre, Lyon, France")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/speakers#Alice"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Alice")]]), ("http://xmlns.com/foaf/0.1/homepage", .arr [.obj [("@id", .str "http://xkcd.com/177/")]]), ("http://www.w3.org/2002/12/cal/ical#summary", .arr [.obj [("@value", .str "Alice Talk")]]), ("http://www.w3.org/2002/12/cal/ical#location", .arr [.obj [("@value", .str "Lyon Convention Centre, Lyon, France")]])]])
theorem t0024 : c_t0024.passes = true := by decide +kernel

/-- #t0025 "Problematic IRI expansion tests" (0025-in.jsonld). -/
def c_t0025 : SuiteCase where
  id := "#t0025"
  input := "expand/0025-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .str "http://example.com/foo/"), ("foo:bar", .str "http://example.com/foo/bar"), ("bar", .obj [("@id", .str "foo:bar"), ("@type", .str "@id")]), ("_", .str "http://example.com/underscore/")]), ("@type", .arr [.str "foo", .str "foo:bar", .str "_"])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/foo/", .str "http://example.com/foo/bar", .str "http://example.com/underscore/"])]])
theorem t0025 : c_t0025.passes = true := by decide +kernel

/-- #t0027 "Duplicate values in @list and @set" (0027-in.jsonld). -/
def c_t0027 : SuiteCase where
  id := "#t0027"
  input := "expand/0027-in.jsonld"
  inputDoc := .obj [("@context", .obj [("mylist", .obj [("@id", .str "http://example.com/mylist"), ("@container", .str "@list")]), ("myset", .obj [("@id", .str "http://example.com/myset"), ("@container", .str "@set")])]), ("@id", .str "http://example.org/id"), ("mylist", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩]), ("myset", .arr [.num ⟨1, 0⟩, .num ⟨2, 0⟩, .num ⟨2, 0⟩, .num ⟨3, 0⟩])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/id"), ("http://example.com/mylist", .arr [.obj [("@list", .arr [.obj [("@value", .num ⟨1, 0⟩)], .obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .num ⟨3, 0⟩)]])]]), ("http://example.com/myset", .arr [.obj [("@value", .num ⟨1, 0⟩)], .obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .num ⟨3, 0⟩)]])]])
theorem t0027 : c_t0027.passes = true := by decide +kernel

/-- #t0028 "Use @vocab in properties and @type but not in @id" (0028-in.jsonld). -/
def c_t0028 : SuiteCase where
  id := "#t0028"
  input := "expand/0028-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/vocab#"), ("date", .obj [("@type", .str "dateTime")])]), ("@id", .str "example1"), ("@type", .str "test"), ("date", .str "2011-01-25T00:00:00Z"), ("embed", .obj [("@id", .str "example2"), ("expandedDate", .obj [("@value", .str "2012-08-01T00:00:00Z"), ("@type", .str "dateTime")])])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/example1"), ("@type", .arr [.str "http://example.org/vocab#test"]), ("http://example.org/vocab#date", .arr [.obj [("@value", .str "2011-01-25T00:00:00Z"), ("@type", .str "http://example.org/vocab#dateTime")]]), ("http://example.org/vocab#embed", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/example2"), ("http://example.org/vocab#expandedDate", .arr [.obj [("@value", .str "2012-08-01T00:00:00Z"), ("@type", .str "http://example.org/vocab#dateTime")]])]])]])
theorem t0028 : c_t0028.passes = true := by decide +kernel

/-- #t0029 "Relative IRIs" (0029-in.jsonld). -/
def c_t0029 : SuiteCase where
  id := "#t0029"
  input := "expand/0029-in.jsonld"
  inputDoc := .obj [("@context", .obj [("links", .obj [("@id", .str "http://www.example.com/link"), ("@type", .str "@id"), ("@container", .str "@list")])]), ("@id", .str "relativeIris"), ("@type", .arr [.str "link", .str "#fragment-works", .str "?query=works", .str "./", .str "../", .str "../parent", .str "../../../parent-parent-eq-root", .str "../../../../../still-root", .str "../.././.././../../too-many-dots", .str "/absolute", .str "//example.org/scheme-relative"]), ("links", .arr [.str "link", .str "#fragment-works", .str "?query=works", .str "./", .str "../", .str "../parent", .str "../../../parent-parent-eq-root", .str "./../../../useless/../../../still-root", .str "../.././.././../../too-many-dots", .str "/absolute", .str "//example.org/scheme-relative"])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/relativeIris"), ("@type", .arr [.str "https://w3c.github.io/json-ld-api/tests/expand/link", .str "https://w3c.github.io/json-ld-api/tests/expand/0029-in.jsonld#fragment-works", .str "https://w3c.github.io/json-ld-api/tests/expand/0029-in.jsonld?query=works", .str "https://w3c.github.io/json-ld-api/tests/expand/", .str "https://w3c.github.io/json-ld-api/tests/", .str "https://w3c.github.io/json-ld-api/tests/parent", .str "https://w3c.github.io/parent-parent-eq-root", .str "https://w3c.github.io/still-root", .str "https://w3c.github.io/too-many-dots", .str "https://w3c.github.io/absolute", .str "https://example.org/scheme-relative"]), ("http://www.example.com/link", .arr [.obj [("@list", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/link")], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0029-in.jsonld#fragment-works")], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0029-in.jsonld?query=works")], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/")], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/")], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/parent")], .obj [("@id", .str "https://w3c.github.io/parent-parent-eq-root")], .obj [("@id", .str "https://w3c.github.io/still-root")], .obj [("@id", .str "https://w3c.github.io/too-many-dots")], .obj [("@id", .str "https://w3c.github.io/absolute")], .obj [("@id", .str "https://example.org/scheme-relative")]])]])]])
theorem t0029 : c_t0029.passes = true := by decide +kernel

/-- #t0030 "Language maps" (0030-in.jsonld). -/
def c_t0030 : SuiteCase where
  id := "#t0030"
  input := "expand/0030-in.jsonld"
  inputDoc := .obj [("@context", .obj [("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de")], .obj [("@value", .str "The Queen"), ("@language", .str "en")]])]])
theorem t0030 : c_t0030.passes = true := by decide +kernel

/-- #t0031 "type-coercion of native types" (0031-in.jsonld). -/
def c_t0031 : SuiteCase where
  id := "#t0031"
  input := "expand/0031-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ex", .str "http://example.org/vocab#"), ("xsd", .str "http://www.w3.org/2001/XMLSchema#"), ("ex:integer", .obj [("@type", .str "xsd:integer")]), ("ex:double", .obj [("@type", .str "xsd:double")]), ("ex:boolean", .obj [("@type", .str "xsd:boolean")])]), ("@id", .str "http://example.org/test#example1"), ("ex:integer", .num ⟨1, 0⟩), ("ex:double", .num ⟨12345, -2⟩), ("ex:boolean", .bool true)]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/test#example1"), ("http://example.org/vocab#integer", .arr [.obj [("@value", .num ⟨1, 0⟩), ("@type", .str "http://www.w3.org/2001/XMLSchema#integer")]]), ("http://example.org/vocab#double", .arr [.obj [("@value", .num ⟨12345, -2⟩), ("@type", .str "http://www.w3.org/2001/XMLSchema#double")]]), ("http://example.org/vocab#boolean", .arr [.obj [("@value", .bool true), ("@type", .str "http://www.w3.org/2001/XMLSchema#boolean")]])]])
theorem t0031 : c_t0031.passes = true := by decide +kernel

/-- #t0032 "Null term and @vocab" (0032-in.jsonld). -/
def c_t0032 : SuiteCase where
  id := "#t0032"
  input := "expand/0032-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://xmlns.com/foaf/0.1/"), ("from", .null), ("university", .obj [("@id", .null)])]), ("@id", .str "http://me.markus-lanthaler.com/"), ("name", .str "Markus Lanthaler"), ("from", .str "Italy"), ("university", .str "TU Graz")]
  expected := .output (.arr [.obj [("@id", .str "http://me.markus-lanthaler.com/"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0032 : c_t0032.passes = true := by decide +kernel

/-- #t0033 "Using @vocab with with type-coercion" (0033-in.jsonld). -/
def c_t0033 : SuiteCase where
  id := "#t0033"
  input := "expand/0033-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/vocab#"), ("homepage", .obj [("@type", .str "@id")]), ("created_at", .obj [("@type", .str "http://www.w3.org/2001/XMLSchema#date")])]), ("name", .str "Markus Lanthaler"), ("homepage", .str "http://www.markus-lanthaler.com/"), ("created_at", .str "2012-10-28")]
  expected := .output (.arr [.obj [("http://example.com/vocab#name", .arr [.obj [("@value", .str "Markus Lanthaler")]]), ("http://example.com/vocab#homepage", .arr [.obj [("@id", .str "http://www.markus-lanthaler.com/")]]), ("http://example.com/vocab#created_at", .arr [.obj [("@value", .str "2012-10-28"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")]])]])
theorem t0033 : c_t0033.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
