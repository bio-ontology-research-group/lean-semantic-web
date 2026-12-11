import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteJ

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #tm015 "graph id index map with aliased @none" (m015-in.jsonld). -/
def c_tm015 : SuiteCase where
  id := "#tm015"
  input := "expand/m015-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("@none", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem tm015 : c_tm015.passes = true := by decide +kernel

/-- #tm016 "graph id index map with aliased @none" (m016-in.jsonld). -/
def c_tm016 : SuiteCase where
  id := "#tm016"
  input := "expand/m016-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])]), ("none", .str "@none")]), ("input", .obj [("none", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem tm016 : c_tm016.passes = true := by decide +kernel

/-- #tm017 "string value of type map expands to node reference" (m017-in.jsonld). -/
def c_tm017 : SuiteCase where
  id := "#tm017"
  input := "expand/m017-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/ns/"), ("@base", .str "http://example.org/base/"), ("foo", .obj [("@container", .str "@type")])]), ("foo", .obj [("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example.org/ns/foo", .arr [.obj [("@id", .str "http://example.org/base/baz"), ("@type", .arr [.str "http://example.org/ns/bar"])]])]])
theorem tm017 : c_tm017.passes = true := by decide +kernel

/-- #tm018 "string value of type map expands to node reference with @type: @id" (m018-in.jsonld). -/
def c_tm018 : SuiteCase where
  id := "#tm018"
  input := "expand/m018-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/ns/"), ("@base", .str "http://example.org/base/"), ("foo", .obj [("@type", .str "@id"), ("@container", .str "@type")])]), ("foo", .obj [("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example.org/ns/foo", .arr [.obj [("@id", .str "http://example.org/base/baz"), ("@type", .arr [.str "http://example.org/ns/bar"])]])]])
theorem tm018 : c_tm018.passes = true := by decide +kernel

/-- #tm019 "string value of type map expands to node reference with @type: @vocab" (m019-in.jsonld). -/
def c_tm019 : SuiteCase where
  id := "#tm019"
  input := "expand/m019-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/ns/"), ("@base", .str "http://example.org/base/"), ("foo", .obj [("@type", .str "@vocab"), ("@container", .str "@type")])]), ("foo", .obj [("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example.org/ns/foo", .arr [.obj [("@id", .str "http://example.org/ns/baz"), ("@type", .arr [.str "http://example.org/ns/bar"])]])]])
theorem tm019 : c_tm019.passes = true := by decide +kernel

/-- #tm020 "string value of type map must not be a literal" (m020-in.jsonld). -/
def c_tm020 : SuiteCase where
  id := "#tm020"
  input := "expand/m020-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/ns/"), ("@base", .str "http://example.org/base/"), ("foo", .obj [("@type", .str "literal"), ("@container", .str "@type")])]), ("foo", .obj [("bar", .str "baz")])]
  expected := .error "invalid type mapping"
theorem tm020 : c_tm020.passes = true := by decide +kernel

/-- #tn001 "Expands input using @nest" (n001-in.jsonld). -/
def c_tn001 : SuiteCase where
  id := "#tn001"
  input := "expand/n001-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/")]), ("p1", .str "v1"), ("@nest", .obj [("p2", .str "v2")])]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")]])]])
theorem tn001 : c_tn001.passes = true := by decide +kernel

/-- #tn002 "Expands input using aliased @nest" (n002-in.jsonld). -/
def c_tn002 : SuiteCase where
  id := "#tn002"
  input := "expand/n002-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("nest", .str "@nest")]), ("p1", .str "v1"), ("nest", .obj [("p2", .str "v2")])]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")]])]])
theorem tn002 : c_tn002.passes = true := by decide +kernel

/-- #tn003 "Appends nested values when property at base and nested" (n003-in.jsonld). -/
def c_tn003 : SuiteCase where
  id := "#tn003"
  input := "expand/n003-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("nest", .str "@nest")]), ("p1", .str "v1"), ("nest", .obj [("p2", .str "v3")]), ("p2", .str "v2")]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")], .obj [("@value", .str "v3")]])]])
theorem tn003 : c_tn003.passes = true := by decide +kernel

/-- #tn004 "Appends nested values from all @nest aliases" (n004-in.jsonld). -/
def c_tn004 : SuiteCase where
  id := "#tn004"
  input := "expand/n004-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("nest1", .str "@nest"), ("nest2", .str "@nest")]), ("p1", .str "v1"), ("nest2", .obj [("p2", .str "v4")]), ("p2", .str "v2"), ("nest1", .obj [("p2", .str "v3")])]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")], .obj [("@value", .str "v3")], .obj [("@value", .str "v4")]])]])
theorem tn004 : c_tn004.passes = true := by decide +kernel

/-- #tn005 "Nested nested containers" (n005-in.jsonld). -/
def c_tn005 : SuiteCase where
  id := "#tn005"
  input := "expand/n005-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/")]), ("p1", .str "v1"), ("@nest", .obj [("p2", .str "v3"), ("@nest", .obj [("p2", .str "v4")])]), ("p2", .str "v2")]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")], .obj [("@value", .str "v3")], .obj [("@value", .str "v4")]])]])
theorem tn005 : c_tn005.passes = true := by decide +kernel

/-- #tn006 "Arrays of nested values" (n006-in.jsonld). -/
def c_tn006 : SuiteCase where
  id := "#tn006"
  input := "expand/n006-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("nest", .str "@nest")]), ("p1", .str "v1"), ("nest", .obj [("p2", .arr [.str "v4", .str "v5"])]), ("p2", .arr [.str "v2", .str "v3"])]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")], .obj [("@value", .str "v3")], .obj [("@value", .str "v4")], .obj [("@value", .str "v5")]])]])
theorem tn006 : c_tn006.passes = true := by decide +kernel

/-- #tn007 "A nest of arrays" (n007-in.jsonld). -/
def c_tn007 : SuiteCase where
  id := "#tn007"
  input := "expand/n007-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("nest", .str "@nest")]), ("p1", .str "v1"), ("nest", .arr [.obj [("p2", .str "v4")], .obj [("p2", .str "v5")]]), ("p2", .arr [.str "v2", .str "v3"])]
  expected := .output (.arr [.obj [("http://example.org/p1", .arr [.obj [("@value", .str "v1")]]), ("http://example.org/p2", .arr [.obj [("@value", .str "v2")], .obj [("@value", .str "v3")], .obj [("@value", .str "v4")], .obj [("@value", .str "v5")]])]])
theorem tn007 : c_tn007.passes = true := by decide +kernel

/-- #tn008 "Multiple keys may mapping to @type when nesting" (n008-in.jsonld). -/
def c_tn008 : SuiteCase where
  id := "#tn008"
  input := "expand/n008-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("nest", .str "@nest")]), ("p1", .str "v1"), ("nest", .arr [.obj [("@type", .str "T1")], .obj [("@type", .str "T2")]])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.org/T1", .str "http://example.org/T2"]), ("http://example.org/p1", .arr [.obj [("@value", .str "v1")]])]])
theorem tn008 : c_tn008.passes = true := by decide +kernel

/-- #tp001 "@version may be specified after first context" (p001-in.jsonld). -/
def c_tp001 : SuiteCase where
  id := "#tp001"
  input := "expand/p001-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@vocab", .str "http://example/")], .obj [("@version", .num ⟨11, -1⟩), ("a", .obj [("@type", .str "@id")])]]), ("a", .str "http://example.org/foo")]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@id", .str "http://example.org/foo")]])]])
theorem tp001 : c_tp001.passes = true := by decide +kernel

/-- #tp002 "@version setting [1.0, 1.1, 1.0]" (p002-in.jsonld). -/
def c_tp002 : SuiteCase where
  id := "#tp002"
  input := "expand/p002-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@vocab", .str "http://example/")], .obj [("@version", .num ⟨11, -1⟩), ("a", .obj [("@type", .str "@id")])], .obj [("b", .obj [("@type", .str "@id")])]]), ("a", .str "http://example.org/foo"), ("b", .str "http://example.org/bar")]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@id", .str "http://example.org/foo")]]), ("http://example/b", .arr [.obj [("@id", .str "http://example.org/bar")]])]])
theorem tp002 : c_tp002.passes = true := by decide +kernel

/-- #tp003 "@version setting [1.1, 1.0]" (p003-in.jsonld). -/
def c_tp003 : SuiteCase where
  id := "#tp003"
  input := "expand/p003-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("a", .obj [("@id", .str "http://example/a"), ("@type", .str "@id")])], .obj [("@vocab", .str "http://example/"), ("b", .obj [("@type", .str "@id")])]]), ("a", .str "http://example.org/foo"), ("b", .str "http://example.org/bar")]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@id", .str "http://example.org/foo")]]), ("http://example/b", .arr [.obj [("@id", .str "http://example.org/bar")]])]])
theorem tp003 : c_tp003.passes = true := by decide +kernel

/-- #tp004 "@version setting [1.1, 1.0, 1.1]" (p004-in.jsonld). -/
def c_tp004 : SuiteCase where
  id := "#tp004"
  input := "expand/p004-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("a", .obj [("@id", .str "http://example/a"), ("@type", .str "@id")])], .obj [("@vocab", .str "http://example/")], .obj [("@version", .num ⟨11, -1⟩), ("b", .obj [("@type", .str "@id")])]]), ("a", .str "http://example.org/foo"), ("b", .str "http://example.org/bar")]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@id", .str "http://example.org/foo")]]), ("http://example/b", .arr [.obj [("@id", .str "http://example.org/bar")]])]])
theorem tp004 : c_tp004.passes = true := by decide +kernel

/-- #tpi01 "error if @version is json-ld-1.0 for property-valued index" (pi01-in.jsonld). -/
def c_tpi01 : SuiteCase where
  id := "#tpi01"
  input := "expand/pi01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("container", .obj [("@container", .str "@index"), ("@index", .str "prop")])]), ("@id", .str "http://example.com/annotationsTest"), ("container", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .error "invalid term definition"
  processingMode := .jsonLd10
theorem tpi01 : c_tpi01.passes = true := by decide +kernel

/-- #tpi02 "error if @container does not include @index for property-valued index" (pi02-in.jsonld). -/
def c_tpi02 : SuiteCase where
  id := "#tpi02"
  input := "expand/pi02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.com/"), ("container", .obj [("@index", .str "prop")])]), ("@id", .str "http://example.com/annotationsTest"), ("container", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .error "invalid term definition"
theorem tpi02 : c_tpi02.passes = true := by decide +kernel

/-- #tpi03 "error if @index is a keyword for property-valued index" (pi03-in.jsonld). -/
def c_tpi03 : SuiteCase where
  id := "#tpi03"
  input := "expand/pi03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.com/"), ("container", .obj [("@id", .str "http://example.com/container"), ("@container", .str "@index"), ("@index", .str "@index")])]), ("@id", .str "http://example.com/annotationsTest"), ("container", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .error "invalid term definition"
theorem tpi03 : c_tpi03.passes = true := by decide +kernel

/-- #tpi04 "error if @index is not a string for property-valued index" (pi04-in.jsonld). -/
def c_tpi04 : SuiteCase where
  id := "#tpi04"
  input := "expand/pi04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.com/"), ("container", .obj [("@id", .str "http://example.com/container"), ("@container", .str "@index"), ("@index", .bool true)])]), ("@id", .str "http://example.com/annotationsTest"), ("container", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .error "invalid term definition"
theorem tpi04 : c_tpi04.passes = true := by decide +kernel

/-- #tpi05 "error if attempting to add property to value object for property-valued index" (pi05-in.jsonld). -/
def c_tpi05 : SuiteCase where
  id := "#tpi05"
  input := "expand/pi05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.com/"), ("container", .obj [("@id", .str "http://example.com/container"), ("@container", .str "@index"), ("@index", .str "prop")])]), ("@id", .str "http://example.com/annotationsTest"), ("container", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .error "invalid value object"
theorem tpi05 : c_tpi05.passes = true := by decide +kernel

/-- #tpi06 "property-valued index expands to property value, instead of @index (value)" (pi06-in.jsonld). -/
def c_tpi06 : SuiteCase where
  id := "#tpi06"
  input := "expand/pi06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/"), ("@vocab", .str "http://example.com/"), ("author", .obj [("@type", .str "@id"), ("@container", .str "@index"), ("@index", .str "prop")])]), ("@id", .str "article"), ("author", .obj [("regular", .str "person/1"), ("guest", .arr [.str "person/2", .str "person/3"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/article"), ("http://example.com/author", .arr [.obj [("@id", .str "http://example.com/person/2"), ("http://example.com/prop", .arr [.obj [("@value", .str "guest")]])], .obj [("@id", .str "http://example.com/person/3"), ("http://example.com/prop", .arr [.obj [("@value", .str "guest")]])], .obj [("@id", .str "http://example.com/person/1"), ("http://example.com/prop", .arr [.obj [("@value", .str "regular")]])]])]])
theorem tpi06 : c_tpi06.passes = true := by decide +kernel

/-- #tpi07 "property-valued index appends to property value, instead of @index (value)" (pi07-in.jsonld). -/
def c_tpi07 : SuiteCase where
  id := "#tpi07"
  input := "expand/pi07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/"), ("@vocab", .str "http://example.com/"), ("author", .obj [("@type", .str "@id"), ("@container", .str "@index"), ("@index", .str "prop")])]), ("@id", .str "article"), ("author", .obj [("regular", .obj [("@id", .str "person/1"), ("http://example.com/prop", .str "foo")]), ("guest", .arr [.obj [("@id", .str "person/2"), ("prop", .str "foo")], .obj [("@id", .str "person/3"), ("prop", .str "foo")]])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/article"), ("http://example.com/author", .arr [.obj [("@id", .str "http://example.com/person/2"), ("http://example.com/prop", .arr [.obj [("@value", .str "guest")], .obj [("@value", .str "foo")]])], .obj [("@id", .str "http://example.com/person/3"), ("http://example.com/prop", .arr [.obj [("@value", .str "guest")], .obj [("@value", .str "foo")]])], .obj [("@id", .str "http://example.com/person/1"), ("http://example.com/prop", .arr [.obj [("@value", .str "regular")], .obj [("@value", .str "foo")]])]])]])
theorem tpi07 : c_tpi07.passes = true := by decide +kernel

/-- #tpi08 "property-valued index expands to property value, instead of @index (node)" (pi08-in.jsonld). -/
def c_tpi08 : SuiteCase where
  id := "#tpi08"
  input := "expand/pi08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/"), ("@vocab", .str "http://example.com/"), ("author", .obj [("@type", .str "@id"), ("@container", .str "@index"), ("@index", .str "prop")]), ("prop", .obj [("@type", .str "@vocab")])]), ("@id", .str "http://example.com/article"), ("author", .obj [("regular", .str "person/1"), ("guest", .arr [.str "person/2", .str "person/3"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/article"), ("http://example.com/author", .arr [.obj [("@id", .str "http://example.com/person/2"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/guest")]])], .obj [("@id", .str "http://example.com/person/3"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/guest")]])], .obj [("@id", .str "http://example.com/person/1"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/regular")]])]])]])
theorem tpi08 : c_tpi08.passes = true := by decide +kernel

/-- #tpi09 "property-valued index appends to property value, instead of @index (node)" (pi09-in.jsonld). -/
def c_tpi09 : SuiteCase where
  id := "#tpi09"
  input := "expand/pi09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/"), ("@vocab", .str "http://example.com/"), ("author", .obj [("@type", .str "@id"), ("@container", .str "@index"), ("@index", .str "prop")]), ("prop", .obj [("@type", .str "@vocab")])]), ("@id", .str "http://example.com/article"), ("author", .obj [("regular", .obj [("@id", .str "person/1"), ("prop", .str "foo")]), ("guest", .arr [.obj [("@id", .str "person/2"), ("prop", .str "foo")], .obj [("@id", .str "person/3"), ("prop", .str "foo")]])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/article"), ("http://example.com/author", .arr [.obj [("@id", .str "http://example.com/person/2"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/guest")], .obj [("@id", .str "http://example.com/foo")]])], .obj [("@id", .str "http://example.com/person/3"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/guest")], .obj [("@id", .str "http://example.com/foo")]])], .obj [("@id", .str "http://example.com/person/1"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/regular")], .obj [("@id", .str "http://example.com/foo")]])]])]])
theorem tpi09 : c_tpi09.passes = true := by decide +kernel

/-- #tpi10 "property-valued index does not output property for @none" (pi10-in.jsonld). -/
def c_tpi10 : SuiteCase where
  id := "#tpi10"
  input := "expand/pi10-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/"), ("@vocab", .str "http://example.com/"), ("author", .obj [("@type", .str "@id"), ("@container", .str "@index"), ("@index", .str "prop")]), ("prop", .obj [("@type", .str "@vocab")])]), ("@id", .str "http://example.com/article"), ("author", .obj [("@none", .obj [("@id", .str "person/1")]), ("guest", .arr [.obj [("@id", .str "person/2")], .obj [("@id", .str "person/3")]])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/article"), ("http://example.com/author", .arr [.obj [("@id", .str "http://example.com/person/1")], .obj [("@id", .str "http://example.com/person/2"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/guest")]])], .obj [("@id", .str "http://example.com/person/3"), ("http://example.com/prop", .arr [.obj [("@id", .str "http://example.com/guest")]])]])]])
theorem tpi10 : c_tpi10.passes = true := by decide +kernel

/-- #tpi11 "property-valued index adds property to graph object" (pi11-in.jsonld). -/
def c_tpi11 : SuiteCase where
  id := "#tpi11"
  input := "expand/pi11-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"]), ("@index", .str "prop")])]), ("input", .obj [("g1", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("http://example.org/prop", .arr [.obj [("@value", .str "g1")]]), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem tpi11 : c_tpi11.passes = true := by decide +kernel

/-- #tpr01 "Protect a term" (pr01-in.jsonld). -/
def c_tpr01 : SuiteCase where
  id := "#tpr01"
  input := "expand/pr01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("protected", .obj [("@protected", .bool true)])]), ("protected", .obj [("@context", .obj [("protected", .str "http://example.com/something-else")]), ("protected", .str "error / property http://example.com/protected")])]
  expected := .error "protected term redefinition"
theorem tpr01 : c_tpr01.passes = true := by decide +kernel

/-- #tpr02 "Set a term to not be protected" (pr02-in.jsonld). -/
def c_tpr02 : SuiteCase where
  id := "#tpr02"
  input := "expand/pr02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("protected", .obj [("@protected", .bool true)]), ("unprotected", .obj [("@protected", .bool false)])]), ("protected", .bool true), ("unprotected", .bool true), ("scope", .obj [("@context", .obj [("unprotected", .str "http://example.com/something-else")]), ("unprotected", .str "property http://example.com/something-else")])]
  expected := .output (.arr [.obj [("http://example.com/protected", .arr [.obj [("@value", .bool true)]]), ("http://example.com/unprotected", .arr [.obj [("@value", .bool true)]]), ("http://example.com/scope", .arr [.obj [("http://example.com/something-else", .arr [.obj [("@value", .str "property http://example.com/something-else")]])]])]])
theorem tpr02 : c_tpr02.passes = true := by decide +kernel

/-- #tpr03 "Protect all terms in context" (pr03-in.jsonld). -/
def c_tpr03 : SuiteCase where
  id := "#tpr03"
  input := "expand/pr03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .obj [("@id", .str "http://example.com/protected1")]), ("protected2", .obj [("@id", .str "http://example.com/protected2")])]), ("protected1", .obj [("@context", .obj [("protected1", .str "http://example.com/something-else"), ("protected2", .str "http://example.com/something-else")]), ("protected1", .str "error / property http://example.com/protected1"), ("protected2", .str "error / property http://example.com/protected2")])]
  expected := .error "protected term redefinition"
theorem tpr03 : c_tpr03.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
