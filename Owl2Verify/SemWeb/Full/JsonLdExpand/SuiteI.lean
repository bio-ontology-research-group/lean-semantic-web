import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteI

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #tjs17 "Expand JSON literal (string)" (js17-in.jsonld). -/
def c_tjs17 : SuiteCase where
  id := "#tjs17"
  input := "expand/js17-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#string"), ("@type", .str "@json")])]), ("e", .str "string")]
  expected := .output (.arr [.obj [("http://example.org/vocab#string", .arr [.obj [("@value", .str "string"), ("@type", .str "@json")]])]])
theorem tjs17 : c_tjs17.passes = true := by decide +kernel

/-- #tjs18 "Expand JSON literal (null)" (js18-in.jsonld). -/
def c_tjs18 : SuiteCase where
  id := "#tjs18"
  input := "expand/js18-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("e", .obj [("@id", .str "http://example.org/vocab#null"), ("@type", .str "@json")])]), ("e", .null)]
  expected := .output (.arr [.obj [("http://example.org/vocab#null", .arr [.obj [("@value", .null), ("@type", .str "@json")]])]])
theorem tjs18 : c_tjs18.passes = true := by decide +kernel

/-- #tjs19 "Expand JSON literal with aliased @type" (js19-in.jsonld). -/
def c_tjs19 : SuiteCase where
  id := "#tjs19"
  input := "expand/js19-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("type", .str "@type")]), ("ex:foo", .obj [("type", .str "@json"), ("@value", .obj [("test", .num ⟨1, 0⟩)])])]
  expected := .output (.arr [.obj [("ex:foo", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("test", .num ⟨1, 0⟩)])]])]])
theorem tjs19 : c_tjs19.passes = true := by decide +kernel

/-- #tjs20 "Expand JSON literal with aliased @value" (js20-in.jsonld). -/
def c_tjs20 : SuiteCase where
  id := "#tjs20"
  input := "expand/js20-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("value", .str "@value")]), ("ex:foo", .obj [("@type", .str "@json"), ("value", .obj [("test", .num ⟨1, 0⟩)])])]
  expected := .output (.arr [.obj [("ex:foo", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("test", .num ⟨1, 0⟩)])]])]])
theorem tjs20 : c_tjs20.passes = true := by decide +kernel

/-- #tjs21 "Expand JSON literal with @context" (js21-in.jsonld). -/
def c_tjs21 : SuiteCase where
  id := "#tjs21"
  input := "expand/js21-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("ex:foo", .obj [("@type", .str "@json")])]), ("ex:foo", .obj [("@context", .str "ex:not:a:context"), ("test", .num ⟨1, 0⟩)])]
  expected := .output (.arr [.obj [("ex:foo", .arr [.obj [("@type", .str "@json"), ("@value", .obj [("@context", .str "ex:not:a:context"), ("test", .num ⟨1, 0⟩)])]])]])
theorem tjs21 : c_tjs21.passes = true := by decide +kernel

/-- #tjs22 "Expand JSON literal (null) aleady in expanded form." (js22-in.jsonld). -/
def c_tjs22 : SuiteCase where
  id := "#tjs22"
  input := "expand/js22-in.jsonld"
  inputDoc := .obj [("http://example.org/vocab#null", .obj [("@value", .null), ("@type", .str "@json")])]
  expected := .output (.arr [.obj [("http://example.org/vocab#null", .arr [.obj [("@value", .null), ("@type", .str "@json")]])]])
theorem tjs22 : c_tjs22.passes = true := by decide +kernel

/-- #tjs23 "Expand JSON literal (empty array)." (js23-in.jsonld). -/
def c_tjs23 : SuiteCase where
  id := "#tjs23"
  input := "expand/js23-in.jsonld"
  inputDoc := .obj [("http://example.org/vocab#null", .obj [("@value", .arr []), ("@type", .str "@json")])]
  expected := .output (.arr [.obj [("http://example.org/vocab#null", .arr [.obj [("@value", .arr []), ("@type", .str "@json")]])]])
theorem tjs23 : c_tjs23.passes = true := by decide +kernel

/-- #tl001 "Language map with null value" (l001-in.jsonld). -/
def c_tl001 : SuiteCase where
  id := "#tl001"
  input := "expand/l001-in.jsonld"
  inputDoc := .obj [("@context", .obj [("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .null), ("de", .arr [.str "Die Königin", .null])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de")]])]])
theorem tl001 : c_tl001.passes = true := by decide +kernel

/-- #tli01 "@list containing @list" (li01-in.jsonld). -/
def c_tli01 : SuiteCase where
  id := "#tli01"
  input := "expand/li01-in.jsonld"
  inputDoc := .obj [("http://example.com/foo", .obj [("@list", .arr [.obj [("@list", .arr [.str "baz"])]])])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@value", .str "baz")]])]])]])]])
theorem tli01 : c_tli01.passes = true := by decide +kernel

/-- #tli02 "@list containing empty @list" (li02-in.jsonld). -/
def c_tli02 : SuiteCase where
  id := "#tli02"
  input := "expand/li02-in.jsonld"
  inputDoc := .obj [("http://example.com/foo", .obj [("@list", .arr [.obj [("@list", .arr [])]])])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [])]])]])]])
theorem tli02 : c_tli02.passes = true := by decide +kernel

/-- #tli03 "@list containing @list (with coercion)" (li03-in.jsonld). -/
def c_tli03 : SuiteCase where
  id := "#tli03"
  input := "expand/li03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.obj [("@list", .arr [.str "baz"])]])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@value", .str "baz")]])]])]])]])
theorem tli03 : c_tli03.passes = true := by decide +kernel

/-- #tli04 "@list containing empty @list (with coercion)" (li04-in.jsonld). -/
def c_tli04 : SuiteCase where
  id := "#tli04"
  input := "expand/li04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.obj [("@list", .arr [])]])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [])]])]])]])
theorem tli04 : c_tli04.passes = true := by decide +kernel

/-- #tli05 "coerced @list containing an array" (li05-in.jsonld). -/
def c_tli05 : SuiteCase where
  id := "#tli05"
  input := "expand/li05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.arr [.str "baz"]])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@value", .str "baz")]])]])]])]])
theorem tli05 : c_tli05.passes = true := by decide +kernel

/-- #tli06 "coerced @list containing an empty array" (li06-in.jsonld). -/
def c_tli06 : SuiteCase where
  id := "#tli06"
  input := "expand/li06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.arr []])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [])]])]])]])
theorem tli06 : c_tli06.passes = true := by decide +kernel

/-- #tli07 "coerced @list containing deep arrays" (li07-in.jsonld). -/
def c_tli07 : SuiteCase where
  id := "#tli07"
  input := "expand/li07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.arr [.arr [.str "baz"]]])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@value", .str "baz")]])]])]])]])]])
theorem tli07 : c_tli07.passes = true := by decide +kernel

/-- #tli08 "coerced @list containing deep empty arrays" (li08-in.jsonld). -/
def c_tli08 : SuiteCase where
  id := "#tli08"
  input := "expand/li08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.arr [.arr []]])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@list", .arr [])]])]])]])]])
theorem tli08 : c_tli08.passes = true := by decide +kernel

/-- #tli09 "coerced @list containing multiple lists" (li09-in.jsonld). -/
def c_tli09 : SuiteCase where
  id := "#tli09"
  input := "expand/li09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.arr [.str "a"], .arr [.str "b"]])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@value", .str "a")]])], .obj [("@list", .arr [.obj [("@value", .str "b")]])]])]])]])
theorem tli09 : c_tli09.passes = true := by decide +kernel

/-- #tli10 "coerced @list containing mixed list values" (li10-in.jsonld). -/
def c_tli10 : SuiteCase where
  id := "#tli10"
  input := "expand/li10-in.jsonld"
  inputDoc := .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list")])]), ("foo", .arr [.arr [.str "a"], .str "b"])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@list", .arr [.obj [("@value", .str "a")]])], .obj [("@value", .str "b")]])]])]])
theorem tli10 : c_tli10.passes = true := by decide +kernel

/-- #tm001 "Adds @id to object not having an @id" (m001-in.jsonld). -/
def c_tm001 : SuiteCase where
  id := "#tm001"
  input := "expand/m001-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("idmap", .obj [("@container", .str "@id")])]), ("idmap", .obj [("http://example.org/foo", .obj [("label", .str "Object with @id <foo>")]), ("_:bar", .obj [("label", .str "Object with @id _:bar")])])]
  expected := .output (.arr [.obj [("http://example/idmap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with @id _:bar")]]), ("@id", .str "_:bar")], .obj [("http://example/label", .arr [.obj [("@value", .str "Object with @id <foo>")]]), ("@id", .str "http://example.org/foo")]])]])
theorem tm001 : c_tm001.passes = true := by decide +kernel

/-- #tm002 "Retains @id in object already having an @id" (m002-in.jsonld). -/
def c_tm002 : SuiteCase where
  id := "#tm002"
  input := "expand/m002-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("idmap", .obj [("@container", .str "@id")])]), ("idmap", .obj [("http://example.org/foo", .obj [("@id", .str "http://example.org/bar"), ("label", .str "Object with @id <foo>")]), ("_:bar", .obj [("@id", .str "_:foo"), ("label", .str "Object with @id _:bar")])])]
  expected := .output (.arr [.obj [("http://example/idmap", .arr [.obj [("@id", .str "_:foo"), ("http://example/label", .arr [.obj [("@value", .str "Object with @id _:bar")]])], .obj [("@id", .str "http://example.org/bar"), ("http://example/label", .arr [.obj [("@value", .str "Object with @id <foo>")]])]])]])
theorem tm002 : c_tm002.passes = true := by decide +kernel

/-- #tm003 "Adds @type to object not having an @type" (m003-in.jsonld). -/
def c_tm003 : SuiteCase where
  id := "#tm003"
  input := "expand/m003-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("typemap", .obj [("@container", .str "@type")])]), ("typemap", .obj [("http://example.org/foo", .obj [("label", .str "Object with @type <foo>")]), ("_:bar", .obj [("label", .str "Object with @type _:bar")])])]
  expected := .output (.arr [.obj [("http://example/typemap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with @type _:bar")]]), ("@type", .arr [.str "_:bar"])], .obj [("http://example/label", .arr [.obj [("@value", .str "Object with @type <foo>")]]), ("@type", .arr [.str "http://example.org/foo"])]])]])
theorem tm003 : c_tm003.passes = true := by decide +kernel

/-- #tm004 "Prepends @type in object already having an @type" (m004-in.jsonld). -/
def c_tm004 : SuiteCase where
  id := "#tm004"
  input := "expand/m004-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("typemap", .obj [("@container", .str "@type")])]), ("typemap", .obj [("http://example.org/foo", .obj [("@type", .str "http://example.org/bar"), ("label", .str "Object with @type <foo>")]), ("_:bar", .obj [("@type", .str "_:foo"), ("label", .str "Object with @type _:bar")])])]
  expected := .output (.arr [.obj [("http://example/typemap", .arr [.obj [("@type", .arr [.str "_:bar", .str "_:foo"]), ("http://example/label", .arr [.obj [("@value", .str "Object with @type _:bar")]])], .obj [("@type", .arr [.str "http://example.org/foo", .str "http://example.org/bar"]), ("http://example/label", .arr [.obj [("@value", .str "Object with @type <foo>")]])]])]])
theorem tm004 : c_tm004.passes = true := by decide +kernel

/-- #tm005 "Adds expanded @id to object" (m005-in.jsonld). -/
def c_tm005 : SuiteCase where
  id := "#tm005"
  input := "expand/m005-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("idmap", .obj [("@container", .str "@id")])]), ("idmap", .obj [("foo", .obj [("label", .str "Object with @id <foo>")])])]
  expected := .output (.arr [.obj [("http://example/idmap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with @id <foo>")]]), ("@id", .str "http://example.org/foo")]])]])
  base := some "http://example.org/"
theorem tm005 : c_tm005.passes = true := by decide +kernel

/-- #tm006 "Adds vocabulary expanded @type to object" (m006-in.jsonld). -/
def c_tm006 : SuiteCase where
  id := "#tm006"
  input := "expand/m006-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("typemap", .obj [("@container", .str "@type")])]), ("typemap", .obj [("Foo", .obj [("label", .str "Object with @type <foo>")])])]
  expected := .output (.arr [.obj [("http://example/typemap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with @type <foo>")]]), ("@type", .arr [.str "http://example/Foo"])]])]])
theorem tm006 : c_tm006.passes = true := by decide +kernel

/-- #tm007 "Adds document expanded @type to object" (m007-in.jsonld). -/
def c_tm007 : SuiteCase where
  id := "#tm007"
  input := "expand/m007-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("typemap", .obj [("@container", .str "@type")]), ("label", .str "http://example/label")]), ("typemap", .obj [("Foo", .obj [("label", .str "Object with @type <foo>")])])]
  expected := .output (.arr [.obj [("http://example/typemap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with @type <foo>")]]), ("@type", .arr [.str "http://example/Foo"])]])]])
theorem tm007 : c_tm007.passes = true := by decide +kernel

/-- #tm008 "When type is in a type map" (m008-in.jsonld). -/
def c_tm008 : SuiteCase where
  id := "#tm008"
  input := "expand/m008-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("typemap", .obj [("@container", .str "@type")]), ("Type", .obj [("@context", .obj [("a", .str "http://example.org/a")])])]), ("typemap", .obj [("Type", .obj [("a", .str "Object with @type <Type>")])])]
  expected := .output (.arr [.obj [("http://example/typemap", .arr [.obj [("http://example.org/a", .arr [.obj [("@value", .str "Object with @type <Type>")]]), ("@type", .arr [.str "http://example/Type"])]])]])
theorem tm008 : c_tm008.passes = true := by decide +kernel

/-- #tm009 "language map with @none" (m009-in.jsonld). -/
def c_tm009 : SuiteCase where
  id := "#tm009"
  input := "expand/m009-in.jsonld"
  inputDoc := .obj [("@context", .obj [("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"]), ("@none", .str "The Queen")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "The Queen")], .obj [("@value", .str "Die Königin"), ("@language", .str "de")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de")], .obj [("@value", .str "The Queen"), ("@language", .str "en")]])]])
theorem tm009 : c_tm009.passes = true := by decide +kernel

/-- #tm010 "language map with alias of @none" (m010-in.jsonld). -/
def c_tm010 : SuiteCase where
  id := "#tm010"
  input := "expand/m010-in.jsonld"
  inputDoc := .obj [("@context", .obj [("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")]), ("none", .str "@none")]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"]), ("none", .str "The Queen")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de")], .obj [("@value", .str "The Queen"), ("@language", .str "en")], .obj [("@value", .str "The Queen")]])]])
theorem tm010 : c_tm010.passes = true := by decide +kernel

/-- #tm011 "id map with @none" (m011-in.jsonld). -/
def c_tm011 : SuiteCase where
  id := "#tm011"
  input := "expand/m011-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("idmap", .obj [("@container", .str "@id")]), ("none", .str "@none")]), ("idmap", .obj [("@none", .obj [("label", .str "Object with no @id")]), ("none", .obj [("label", .str "Another object with no @id")])])]
  expected := .output (.arr [.obj [("http://example/idmap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with no @id")]])], .obj [("http://example/label", .arr [.obj [("@value", .str "Another object with no @id")]])]])]])
theorem tm011 : c_tm011.passes = true := by decide +kernel

/-- #tm012 "type map with alias of @none" (m012-in.jsonld). -/
def c_tm012 : SuiteCase where
  id := "#tm012"
  input := "expand/m012-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("typemap", .obj [("@container", .str "@type")]), ("none", .str "@none")]), ("typemap", .obj [("@none", .obj [("label", .str "Object with no @type")]), ("none", .obj [("label", .str "Another object with no @type")])])]
  expected := .output (.arr [.obj [("http://example/typemap", .arr [.obj [("http://example/label", .arr [.obj [("@value", .str "Object with no @type")]])], .obj [("http://example/label", .arr [.obj [("@value", .str "Another object with no @type")]])]])]])
theorem tm012 : c_tm012.passes = true := by decide +kernel

/-- #tm013 "graph index map with @none" (m013-in.jsonld). -/
def c_tm013 : SuiteCase where
  id := "#tm013"
  input := "expand/m013-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("@none", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem tm013 : c_tm013.passes = true := by decide +kernel

/-- #tm014 "graph index map with alias @none" (m014-in.jsonld). -/
def c_tm014 : SuiteCase where
  id := "#tm014"
  input := "expand/m014-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])]), ("none", .str "@none")]), ("input", .obj [("none", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem tm014 : c_tm014.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
