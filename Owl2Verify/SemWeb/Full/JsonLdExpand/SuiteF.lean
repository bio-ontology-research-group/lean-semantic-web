import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteF

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #tc034 "Remote scoped context." (c034-in.jsonld). -/
def c_tc034 : SuiteCase where
  id := "#tc034"
  input := "expand/c034-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("foo", .obj [("@context", .str "c034-context.jsonld")])]), ("foo", .obj [("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example/foo", .arr [.obj [("http://example.org/bar", .arr [.obj [("@value", .str "baz")]])]])]])
  files := [("expand/c034-context.jsonld", .obj [("@context", .obj [("bar", .str "http://example.org/bar")])])]
theorem tc034 : c_tc034.passes = true := by decide +kernel

/-- #tc035 "Term scoping with embedded contexts." (c035-in.jsonld). -/
def c_tc035 : SuiteCase where
  id := "#tc035"
  input := "expand/c035-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://vocab.org/"), ("prop1", .obj [])]), ("@id", .str "ex:outer"), ("foo", .obj [("@context", .obj [("@vocab", .str "http://vocab.override.org/")]), ("@id", .str "ex:inner"), ("prop1", .str "baz1"), ("prop2", .str "baz2")])]
  expected := .output (.arr [.obj [("@id", .str "ex:outer"), ("http://vocab.org/foo", .arr [.obj [("@id", .str "ex:inner"), ("http://vocab.org/prop1", .arr [.obj [("@value", .str "baz1")]]), ("http://vocab.override.org/prop2", .arr [.obj [("@value", .str "baz2")]])]])]])
theorem tc035 : c_tc035.passes = true := by decide +kernel

/-- #tc036 "Expansion with empty property-scoped context." (c036-in.jsonld). -/
def c_tc036 : SuiteCase where
  id := "#tc036"
  input := "expand/c036-in.jsonld"
  inputDoc := .obj [("@context", .obj [("thing", .obj [("@id", .str "ex:thing"), ("@context", .obj [])]), ("title", .str "ex:title")]), ("title", .str "top"), ("thing", .obj [("title", .str "sub")])]
  expected := .output (.arr [.obj [("ex:title", .arr [.obj [("@value", .str "top")]]), ("ex:thing", .arr [.obj [("ex:title", .arr [.obj [("@value", .str "sub")]])]])]])
theorem tc036 : c_tc036.passes = true := by decide +kernel

/-- #tdi01 "Expand string using default and term directions" (di01-in.jsonld). -/
def c_tdi01 : SuiteCase where
  id := "#tdi01"
  input := "expand/di01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@direction", .str "rtl"), ("ex", .str "http://example.org/vocab#"), ("ex:ltr", .obj [("@direction", .str "ltr")]), ("ex:none", .obj [("@direction", .null)])]), ("ex:rtl", .str "rtl"), ("ex:ltr", .str "ltr"), ("ex:none", .str "no direction")]
  expected := .output (.arr [.obj [("http://example.org/vocab#rtl", .arr [.obj [("@value", .str "rtl"), ("@direction", .str "rtl")]]), ("http://example.org/vocab#ltr", .arr [.obj [("@value", .str "ltr"), ("@direction", .str "ltr")]]), ("http://example.org/vocab#none", .arr [.obj [("@value", .str "no direction")]])]])
theorem tdi01 : c_tdi01.passes = true := by decide +kernel

/-- #tdi02 "Expand string using default and term directions and languages" (di02-in.jsonld). -/
def c_tdi02 : SuiteCase where
  id := "#tdi02"
  input := "expand/di02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@language", .str "en"), ("@direction", .str "rtl"), ("ex", .str "http://example.org/vocab#"), ("ex:ltr", .obj [("@direction", .str "ltr")]), ("ex:none", .obj [("@direction", .null)]), ("ex:german", .obj [("@language", .str "de")]), ("ex:nolang", .obj [("@language", .null)]), ("ex:german_ltr", .obj [("@language", .str "de"), ("@direction", .str "ltr")]), ("ex:nolang_ltr", .obj [("@language", .null), ("@direction", .str "ltr")]), ("ex:none_none", .obj [("@language", .null), ("@direction", .null)]), ("ex:german_none", .obj [("@language", .str "de"), ("@direction", .null)])]), ("ex:rtl", .str "rtl en"), ("ex:ltr", .str "ltr en"), ("ex:none", .str "no direction en"), ("ex:german", .str "german rtl"), ("ex:nolang", .str "no language rtl"), ("ex:german_ltr", .str "german ltr"), ("ex:nolang_ltr", .str "no language ltr"), ("ex:none_none", .str "no language or direction"), ("ex:german_none", .str "german no direction")]
  expected := .output (.arr [.obj [("http://example.org/vocab#rtl", .arr [.obj [("@value", .str "rtl en"), ("@language", .str "en"), ("@direction", .str "rtl")]]), ("http://example.org/vocab#ltr", .arr [.obj [("@value", .str "ltr en"), ("@language", .str "en"), ("@direction", .str "ltr")]]), ("http://example.org/vocab#none", .arr [.obj [("@value", .str "no direction en"), ("@language", .str "en")]]), ("http://example.org/vocab#german", .arr [.obj [("@value", .str "german rtl"), ("@language", .str "de"), ("@direction", .str "rtl")]]), ("http://example.org/vocab#nolang", .arr [.obj [("@value", .str "no language rtl"), ("@direction", .str "rtl")]]), ("http://example.org/vocab#german_ltr", .arr [.obj [("@value", .str "german ltr"), ("@language", .str "de"), ("@direction", .str "ltr")]]), ("http://example.org/vocab#nolang_ltr", .arr [.obj [("@value", .str "no language ltr"), ("@direction", .str "ltr")]]), ("http://example.org/vocab#none_none", .arr [.obj [("@value", .str "no language or direction")]]), ("http://example.org/vocab#german_none", .arr [.obj [("@value", .str "german no direction"), ("@language", .str "de")]])]])
theorem tdi02 : c_tdi02.passes = true := by decide +kernel

/-- #tdi03 "expand list values with @direction" (di03-in.jsonld). -/
def c_tdi03 : SuiteCase where
  id := "#tdi03"
  input := "expand/di03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("foo_ltr", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list"), ("@direction", .str "ltr")]), ("foo_rtl", .obj [("@id", .str "http://example.com/foo"), ("@container", .str "@list"), ("@direction", .str "rtl")])]), ("foo_ltr", .arr [.str "en"]), ("foo_rtl", .arr [.str "ar"])]
  expected := .output (.arr [.obj [("http://example.com/foo", .arr [.obj [("@list", .arr [.obj [("@value", .str "en"), ("@direction", .str "ltr")]])], .obj [("@list", .arr [.obj [("@value", .str "ar"), ("@direction", .str "rtl")]])]])]])
theorem tdi03 : c_tdi03.passes = true := by decide +kernel

/-- #tdi04 "simple language map with term direction" (di04-in.jsonld). -/
def c_tdi04 : SuiteCase where
  id := "#tdi04"
  input := "expand/di04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@direction", .str "ltr"), ("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de"), ("@direction", .str "ltr")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de"), ("@direction", .str "ltr")], .obj [("@value", .str "The Queen"), ("@language", .str "en"), ("@direction", .str "ltr")]])]])
theorem tdi04 : c_tdi04.passes = true := by decide +kernel

/-- #tdi05 "simple language mapwith overriding term direction" (di05-in.jsonld). -/
def c_tdi05 : SuiteCase where
  id := "#tdi05"
  input := "expand/di05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@direction", .str "ltr"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de"), ("@direction", .str "ltr")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de"), ("@direction", .str "ltr")], .obj [("@value", .str "The Queen"), ("@language", .str "en"), ("@direction", .str "ltr")]])]])
theorem tdi05 : c_tdi05.passes = true := by decide +kernel

/-- #tdi06 "simple language mapwith overriding null direction" (di06-in.jsonld). -/
def c_tdi06 : SuiteCase where
  id := "#tdi06"
  input := "expand/di06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("vocab", .str "http://example.com/vocab/"), ("@direction", .str "rtl"), ("label", .obj [("@id", .str "vocab:label"), ("@direction", .str "ltr"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de"), ("@direction", .str "ltr")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de"), ("@direction", .str "ltr")], .obj [("@value", .str "The Queen"), ("@language", .str "en"), ("@direction", .str "ltr")]])]])
theorem tdi06 : c_tdi06.passes = true := by decide +kernel

/-- #tdi07 "simple language map with mismatching term direction" (di07-in.jsonld). -/
def c_tdi07 : SuiteCase where
  id := "#tdi07"
  input := "expand/di07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("vocab", .str "http://example.com/vocab/"), ("@direction", .str "rtl"), ("label", .obj [("@id", .str "vocab:label"), ("@direction", .null), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Die Königin"), ("@language", .str "de")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de")], .obj [("@value", .str "The Queen"), ("@language", .str "en")]])]])
theorem tdi07 : c_tdi07.passes = true := by decide +kernel

/-- #tdi08 "@direction must be one of ltr or rtl" (di08-in.jsonld). -/
def c_tdi08 : SuiteCase where
  id := "#tdi08"
  input := "expand/di08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@direction", .str "foo")]), ("vocab:term", .str "bar")]
  expected := .error "invalid base direction"
theorem tdi08 : c_tdi08.passes = true := by decide +kernel

/-- #tdi09 "@direction is incompatible with @type" (di09-in.jsonld). -/
def c_tdi09 : SuiteCase where
  id := "#tdi09"
  input := "expand/di09-in.jsonld"
  inputDoc := .obj [("ex:p", .obj [("@value", .str "v"), ("@type", .str "ex:t"), ("@direction", .str "rtl")])]
  expected := .error "invalid value object"
theorem tdi09 : c_tdi09.passes = true := by decide +kernel

/-- #tdi13 "Default @direction is inherited by a scoped context" (di13-in.jsonld). -/
def c_tdi13 : SuiteCase where
  id := "#tdi13"
  input := "expand/di13-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@language", .str "en"), ("@direction", .str "rtl"), ("publisher", .obj [("@id", .str "http://example.com/publisher"), ("@context", .obj [("name", .str "http://example.com/name")])])]), ("@id", .str "http://example.com/doc"), ("http://example.com/title", .str "outer"), ("publisher", .obj [("@id", .str "http://example.com/org"), ("name", .str "inner")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/doc"), ("http://example.com/publisher", .arr [.obj [("@id", .str "http://example.com/org"), ("http://example.com/name", .arr [.obj [("@value", .str "inner"), ("@language", .str "en"), ("@direction", .str "rtl")]])]]), ("http://example.com/title", .arr [.obj [("@value", .str "outer"), ("@language", .str "en"), ("@direction", .str "rtl")]])]])
theorem tdi13 : c_tdi13.passes = true := by decide +kernel

/-- #tec01 "Invalid keyword in term definition" (ec01-in.jsonld). -/
def c_tec01 : SuiteCase where
  id := "#tec01"
  input := "expand/ec01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/"), ("@index", .bool true)])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid term definition"
theorem tec01 : c_tec01.passes = true := by decide +kernel

/-- #tec02 "Term definition on @type with empty map" (ec02-in.jsonld). -/
def c_tec02 : SuiteCase where
  id := "#tec02"
  input := "expand/ec02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@type", .obj [])])]
  expected := .error "keyword redefinition"
theorem tec02 : c_tec02.passes = true := by decide +kernel

/-- #tem01 "Invalid container mapping" (em01-in.jsonld). -/
def c_tem01 : SuiteCase where
  id := "#tem01"
  input := "expand/em01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@container", .str "@context")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid container mapping"
theorem tem01 : c_tem01.passes = true := by decide +kernel

/-- #ten01 "@nest MUST NOT have a string value" (en01-in.jsonld). -/
def c_ten01 : SuiteCase where
  id := "#ten01"
  input := "expand/en01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/")]), ("@nest", .str "This should generate an error")]
  expected := .error "invalid @nest value"
theorem ten01 : c_ten01.passes = true := by decide +kernel

/-- #ten02 "@nest MUST NOT have a boolen value" (en02-in.jsonld). -/
def c_ten02 : SuiteCase where
  id := "#ten02"
  input := "expand/en02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/")]), ("@nest", .bool true)]
  expected := .error "invalid @nest value"
theorem ten02 : c_ten02.passes = true := by decide +kernel

/-- #ten03 "@nest MUST NOT have a numeric value" (en03-in.jsonld). -/
def c_ten03 : SuiteCase where
  id := "#ten03"
  input := "expand/en03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/")]), ("@nest", .num ⟨1, 0⟩)]
  expected := .error "invalid @nest value"
theorem ten03 : c_ten03.passes = true := by decide +kernel

/-- #ten04 "@nest MUST NOT have a value object value" (en04-in.jsonld). -/
def c_ten04 : SuiteCase where
  id := "#ten04"
  input := "expand/en04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/")]), ("@nest", .obj [("@value", .str "This should generate an error")])]
  expected := .error "invalid @nest value"
theorem ten04 : c_ten04.passes = true := by decide +kernel

/-- #ten05 "does not allow a keyword other than @nest for the value of @nest" (en05-in.jsonld). -/
def c_ten05 : SuiteCase where
  id := "#ten05"
  input := "expand/en05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@nest", .str "@id")])])]
  expected := .error "invalid @nest value"
theorem ten05 : c_ten05.passes = true := by decide +kernel

/-- #ten06 "does not allow @nest with @reverse" (en06-in.jsonld). -/
def c_ten06 : SuiteCase where
  id := "#ten06"
  input := "expand/en06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@reverse", .str "http://example/term"), ("@nest", .str "@nest")])])]
  expected := .error "invalid reverse property"
theorem ten06 : c_ten06.passes = true := by decide +kernel

/-- #tep02 "processingMode json-ld-1.0 conflicts with @version: 1.1" (ep02-in.jsonld). -/
def c_tep02 : SuiteCase where
  id := "#tep02"
  input := "expand/ep02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩)])]
  expected := .error "processing mode conflict"
  processingMode := .jsonLd10
theorem tep02 : c_tep02.passes = true := by decide +kernel

/-- #tep03 "@version must be 1.1" (ep03-in.jsonld). -/
def c_tep03 : SuiteCase where
  id := "#tep03"
  input := "expand/ep03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨10, -1⟩)])]
  expected := .error "invalid @version value"
theorem tep03 : c_tep03.passes = true := by decide +kernel

/-- #ter01 "Keywords cannot be aliased to other keywords" (er01-in.jsonld). -/
def c_ter01 : SuiteCase where
  id := "#ter01"
  input := "expand/er01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@type", .str "@id")]), ("@type", .str "http://example.org/type")]
  expected := .error "keyword redefinition"
theorem ter01 : c_ter01.passes = true := by decide +kernel

/-- #ter04 "Error dereferencing a remote context" (er04-in.jsonld). -/
def c_ter04 : SuiteCase where
  id := "#ter04"
  input := "expand/er04-in.jsonld"
  inputDoc := .obj [("@context", .str "tag:non-dereferencable-iri"), ("@id", .str "http://example/test#example")]
  expected := .error "loading remote context failed"
theorem ter04 : c_ter04.passes = true := by decide +kernel

/-- #ter05 "Invalid remote context" (er05-in.jsonld). -/
def c_ter05 : SuiteCase where
  id := "#ter05"
  input := "expand/er05-in.jsonld"
  inputDoc := .arr [.obj [("@context", .str "er05-in.jsonld"), ("@id", .str "http://example/test#example")]]
  expected := .error "invalid remote context"
theorem ter05 : c_ter05.passes = true := by decide +kernel

/-- #ter06 "Invalid local context" (er06-in.jsonld). -/
def c_ter06 : SuiteCase where
  id := "#ter06"
  input := "expand/er06-in.jsonld"
  inputDoc := .obj [("@context", .bool true), ("@id", .str "http://example/test#example")]
  expected := .error "invalid local context"
theorem ter06 : c_ter06.passes = true := by decide +kernel

/-- #ter07 "Invalid base IRI" (er07-in.jsonld). -/
def c_ter07 : SuiteCase where
  id := "#ter07"
  input := "expand/er07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .bool true)]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid base IRI"
theorem ter07 : c_ter07.passes = true := by decide +kernel

/-- #ter08 "Invalid vocab mapping" (er08-in.jsonld). -/
def c_ter08 : SuiteCase where
  id := "#ter08"
  input := "expand/er08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .bool true)]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid vocab mapping"
theorem ter08 : c_ter08.passes = true := by decide +kernel

/-- #ter09 "Invalid default language" (er09-in.jsonld). -/
def c_ter09 : SuiteCase where
  id := "#ter09"
  input := "expand/er09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@language", .bool true)]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid default language"
theorem ter09 : c_ter09.passes = true := by decide +kernel

/-- #ter10 "Cyclic IRI mapping" (er10-in.jsonld). -/
def c_ter10 : SuiteCase where
  id := "#ter10"
  input := "expand/er10-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "term:term")])]), ("@id", .str "http://example/test#example")]
  expected := .error "cyclic IRI mapping"
theorem ter10 : c_ter10.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
