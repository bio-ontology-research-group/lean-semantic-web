import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteL

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #tpr37 "Ignores a term mapping to a value in the form of a keyword (with @vocab)." (pr37-in.jsonld). -/
def c_tpr37 : SuiteCase where
  id := "#tpr37"
  input := "expand/pr37-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("ignoreMe", .str "@ignoreMe")]), ("@type", .str "http://example.com/IgnoreTest"), ("ignoreMe", .str "vocabulary relative")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/IgnoreTest"]), ("http://example.org/ignoreMe", .arr [.obj [("@value", .str "vocabulary relative")]])]])
theorem tpr37 : c_tpr37.passes = true := by decide +kernel

/-- #tpr38 "Ignores a term mapping to a value in the form of a keyword (@reverse)." (pr38-in.jsonld). -/
def c_tpr38 : SuiteCase where
  id := "#tpr38"
  input := "expand/pr38-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ignoreMe", .obj [("@reverse", .str "@ignoreMe")])]), ("@type", .str "http://example.com/IgnoreTest"), ("ignoreMe", .obj [("http://example.org/text", .str "should not be here")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/IgnoreTest"])]])
theorem tpr38 : c_tpr38.passes = true := by decide +kernel

/-- #tpr39 "Ignores a term mapping to a value in the form of a keyword (@reverse with @vocab)." (pr39-in.jsonld). -/
def c_tpr39 : SuiteCase where
  id := "#tpr39"
  input := "expand/pr39-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("ignoreMe", .obj [("@reverse", .str "@ignoreMe")])]), ("@type", .str "http://example.com/IgnoreTest"), ("ignoreMe", .obj [("text", .str "not reversed")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/IgnoreTest"]), ("http://example.org/ignoreMe", .arr [.obj [("http://example.org/text", .arr [.obj [("@value", .str "not reversed")]])]])]])
theorem tpr39 : c_tpr39.passes = true := by decide +kernel

/-- #tpr40 "Protected terms and property-scoped contexts" (pr40-in.jsonld). -/
def c_tpr40 : SuiteCase where
  id := "#tpr40"
  input := "expand/pr40-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://vocab.org/"), ("@protected", .bool true), ("bar", .str "http://ignored.org/bar"), ("foo", .obj [("@context", .obj [("bar", .str "http://example.org/other")])])]), ("@id", .str "ex:outer"), ("foo", .obj [("@id", .str "ex:inner"), ("bar", .str "baz")])]
  expected := .output (.arr [.obj [("@id", .str "ex:outer"), ("http://vocab.org/foo", .arr [.obj [("@id", .str "ex:inner"), ("http://example.org/other", .arr [.obj [("@value", .str "baz")]])]])]])
theorem tpr40 : c_tpr40.passes = true := by decide +kernel

/-- #tpr41 "Allows protected redefinition of equivalent id terms" (pr41-in.jsonld). -/
def c_tpr41 : SuiteCase where
  id := "#tpr41"
  input := "expand/pr41-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@protected", .bool true), ("foo", .obj [("@id", .str "ex:foo")])]), ("@id", .str "ex:outer"), ("foo", .obj [("@context", .obj [("@protected", .bool true), ("foo", .str "ex:foo")]), ("@id", .str "ex:inner")])]
  expected := .output (.arr [.obj [("@id", .str "ex:outer"), ("ex:foo", .arr [.obj [("@id", .str "ex:inner")]])]])
theorem tpr41 : c_tpr41.passes = true := by decide +kernel

/-- #tpr42 "Fail if protected flag not retained during redefinition" (pr42-in.jsonld). -/
def c_tpr42 : SuiteCase where
  id := "#tpr42"
  input := "expand/pr42-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@protected", .bool true), ("protected", .str "ex:protected")], .obj [("protected", .str "ex:protected")], .obj [("protected", .str "ex:unprotected")]]), ("protected", .str "fail / should retain protection during redefinition")]
  expected := .error "protected term redefinition"
theorem tpr42 : c_tpr42.passes = true := by decide +kernel

/-- #tpr43 "Clear protection in @graph @container with null context." (pr43-in.jsonld). -/
def c_tpr43 : SuiteCase where
  id := "#tpr43"
  input := "expand/pr43-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@protected", .bool true), ("protected", .obj [("@id", .str "ex:protected1"), ("@type", .str "@id")]), ("unprotected", .obj [("@id", .str "ex:unprotected"), ("@type", .str "@id"), ("@container", .str "@graph"), ("@context", .null)])]), ("@id", .str "ex:outer"), ("unprotected", .obj [("@context", .obj [("protected", .str "ex:protected2")]), ("@id", .str "ex:inner"), ("protected", .str "p === ex:protected2")])]
  expected := .output (.arr [.obj [("@id", .str "ex:outer"), ("ex:unprotected", .arr [.obj [("@graph", .arr [.obj [("@id", .str "ex:inner"), ("ex:protected2", .arr [.obj [("@value", .str "p === ex:protected2")]])]])]])]])
theorem tpr43 : c_tpr43.passes = true := by decide +kernel

/-- #tso01 "@import is invalid in 1.0." (so01-in.jsonld). -/
def c_tso01 : SuiteCase where
  id := "#tso01"
  input := "expand/so01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@import", .str "so01-in.jsonld")])]
  expected := .error "invalid context entry"
  processingMode := .jsonLd10
theorem tso01 : c_tso01.passes = true := by decide +kernel

/-- #tso02 "@import must be a string" (so02-in.jsonld). -/
def c_tso02 : SuiteCase where
  id := "#tso02"
  input := "expand/so02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@import", .obj [])])]
  expected := .error "invalid @import value"
theorem tso02 : c_tso02.passes = true := by decide +kernel

/-- #tso03 "@import overflow" (so03-in.jsonld). -/
def c_tso03 : SuiteCase where
  id := "#tso03"
  input := "expand/so03-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@import", .str "so03-in.jsonld")])]
  expected := .error "invalid context entry"
theorem tso03 : c_tso03.passes = true := by decide +kernel

/-- #tso05 "@propagate: true on type-scoped context with @import" (so05-in.jsonld). -/
def c_tso05 : SuiteCase where
  id := "#tso05"
  input := "expand/so05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example/"), ("Foo", .obj [("@context", .obj [("@import", .str "so05-context.jsonld"), ("@propagate", .bool true)])])]), ("@type", .str "Foo"), ("bar", .obj [("baz", .str "buzz")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example/bar", .arr [.obj [("http://example.org/baz", .arr [.obj [("@id", .str "http://example/buzz")]])]])]])
  files := [("expand/so05-context.jsonld", .obj [("@context", .obj [("baz", .obj [("@id", .str "http://example.org/baz"), ("@type", .str "@vocab")])])])]
theorem tso05 : c_tso05.passes = true := by decide +kernel

/-- #tso06 "@propagate: false on property-scoped context with @import" (so06-in.jsonld). -/
def c_tso06 : SuiteCase where
  id := "#tso06"
  input := "expand/so06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example/"), ("bar", .obj [("@context", .obj [("@import", .str "so06-context.jsonld"), ("@propagate", .bool false)])])]), ("bar", .obj [("baz", .obj [("baz", .str "buzz")])])]
  expected := .output (.arr [.obj [("http://example/bar", .arr [.obj [("http://example.com/baz", .arr [.obj [("http://example/baz", .arr [.obj [("@value", .str "buzz")]])]])]])]])
  files := [("expand/so06-context.jsonld", .obj [("@context", .obj [("baz", .obj [("@id", .str "http://example.com/baz"), ("@type", .str "@id")])])])]
theorem tso06 : c_tso06.passes = true := by decide +kernel

/-- #tso07 "Protect all terms in sourced context" (so07-in.jsonld). -/
def c_tso07 : SuiteCase where
  id := "#tso07"
  input := "expand/so07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("@import", .str "so07-context.jsonld")]), ("protected1", .obj [("@context", .obj [("protected1", .str "http://example.com/something-else"), ("protected2", .str "http://example.com/something-else")]), ("protected1", .str "error / property http://example.com/protected1"), ("protected2", .str "error / property http://example.com/protected2")])]
  expected := .error "protected term redefinition"
  files := [("expand/so07-context.jsonld", .obj [("@context", .obj [("protected1", .obj [("@id", .str "http://example.com/protected1")]), ("protected2", .obj [("@id", .str "http://example.com/protected2")])])])]
theorem tso07 : c_tso07.passes = true := by decide +kernel

/-- #tso08 "Override term defined in sourced context" (so08-in.jsonld). -/
def c_tso08 : SuiteCase where
  id := "#tso08"
  input := "expand/so08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@import", .str "so08-context.jsonld"), ("term", .str "http://example.org/redefined")]), ("term", .str "value")]
  expected := .output (.arr [.obj [("http://example.org/redefined", .arr [.obj [("@value", .str "value")]])]])
  files := [("expand/so08-context.jsonld", .obj [("@context", .obj [("term", .str "http://example.org/sourced")])])]
theorem tso08 : c_tso08.passes = true := by decide +kernel

/-- #tso09 "Override @vocab defined in sourced context" (so09-in.jsonld). -/
def c_tso09 : SuiteCase where
  id := "#tso09"
  input := "expand/so09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@import", .str "so09-context.jsonld"), ("@vocab", .str "http://example.org/redefined/")]), ("term", .str "value")]
  expected := .output (.arr [.obj [("http://example.org/redefined/term", .arr [.obj [("@value", .str "value")]])]])
  files := [("expand/so09-context.jsonld", .obj [("@context", .obj [("@vocab", .str "http://example.org/source/"), ("term", .obj [("@id", .str "term")])])])]
theorem tso09 : c_tso09.passes = true := by decide +kernel

/-- #tso10 "Protect terms in sourced context" (so10-in.jsonld). -/
def c_tso10 : SuiteCase where
  id := "#tso10"
  input := "expand/so10-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("@import", .str "so10-context.jsonld")], .obj [("term", .str "http://example.org/unprotected")]]), ("term", .str "value")]
  expected := .error "protected term redefinition"
  files := [("expand/so10-context.jsonld", .obj [("@context", .obj [("term", .str "http://example.org/protected")])])]
theorem tso10 : c_tso10.passes = true := by decide +kernel

/-- #tso11 "Override protected terms in sourced context" (so11-in.jsonld). -/
def c_tso11 : SuiteCase where
  id := "#tso11"
  input := "expand/so11-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("@import", .str "so08-context.jsonld"), ("term", .str "http://example.org/redefined")]), ("term", .str "value")]
  expected := .output (.arr [.obj [("http://example.org/redefined", .arr [.obj [("@value", .str "value")]])]])
  files := [("expand/so08-context.jsonld", .obj [("@context", .obj [("term", .str "http://example.org/sourced")])])]
theorem tso11 : c_tso11.passes = true := by decide +kernel

/-- #tso12 "@import may not be used in an imported context." (so12-in.jsonld). -/
def c_tso12 : SuiteCase where
  id := "#tso12"
  input := "expand/so12-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@import", .str "so12-in.jsonld")])]
  expected := .error "invalid context entry"
theorem tso12 : c_tso12.passes = true := by decide +kernel

/-- #tso13 "@import can only reference a single context" (so13-in.jsonld). -/
def c_tso13 : SuiteCase where
  id := "#tso13"
  input := "expand/so13-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@import", .str "so13-context.jsonld")]), ("term", .str "value")]
  expected := .error "invalid remote context"
  files := [("expand/so13-context.jsonld", .obj [("@context", .arr [.obj [("term", .str "http://example.org/term")], .obj [("term2", .str "http://example.org/term2")]])])]
theorem tso13 : c_tso13.passes = true := by decide +kernel

/-- #ttn01 "@type: @none is illegal in 1.0." (tn01-in.jsonld). -/
def c_ttn01 : SuiteCase where
  id := "#ttn01"
  input := "expand/tn01-in.jsonld"
  inputDoc := .obj [("@context", .obj [("xsd", .str "http://www.w3.org/2001/XMLSchema#"), ("notype", .obj [("@id", .str "http://example.com/notype"), ("@type", .str "@none")])]), ("notype", .arr [.str "string", .bool true, .bool false, .num ⟨1, 0⟩, .num ⟨100, -1⟩, .obj [("@value", .str "plain")], .obj [("@value", .bool true), ("@type", .str "xsd:boolean")], .obj [("@value", .str "english"), ("@language", .str "en")], .obj [("@value", .str "2018-02-17"), ("@type", .str "xsd:date")], .obj [("@id", .str "http://example.com/iri")]])]
  expected := .error "invalid type mapping"
  processingMode := .jsonLd10
theorem ttn01 : c_ttn01.passes = true := by decide +kernel

/-- #ttn02 "@type: @none expands strings as value objects" (tn02-in.jsonld). -/
def c_ttn02 : SuiteCase where
  id := "#ttn02"
  input := "expand/tn02-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("xsd", .str "http://www.w3.org/2001/XMLSchema#"), ("notype", .obj [("@id", .str "http://example.com/notype"), ("@type", .str "@none")])]), ("notype", .arr [.str "string", .bool true, .bool false, .num ⟨1, 0⟩, .num ⟨100, -1⟩, .obj [("@value", .str "plain")], .obj [("@value", .bool true), ("@type", .str "xsd:boolean")], .obj [("@value", .str "english"), ("@language", .str "en")], .obj [("@value", .str "2018-02-17"), ("@type", .str "xsd:date")], .obj [("@id", .str "http://example.com/iri")]])]
  expected := .output (.arr [.obj [("http://example.com/notype", .arr [.obj [("@value", .str "string")], .obj [("@value", .bool true)], .obj [("@value", .bool false)], .obj [("@value", .num ⟨1, 0⟩)], .obj [("@value", .num ⟨100, -1⟩)], .obj [("@value", .str "plain")], .obj [("@value", .bool true), ("@type", .str "http://www.w3.org/2001/XMLSchema#boolean")], .obj [("@value", .str "english"), ("@language", .str "en")], .obj [("@value", .str "2018-02-17"), ("@type", .str "http://www.w3.org/2001/XMLSchema#date")], .obj [("@id", .str "http://example.com/iri")]])]])
theorem ttn02 : c_ttn02.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
