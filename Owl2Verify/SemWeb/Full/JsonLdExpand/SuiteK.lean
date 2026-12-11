import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteK

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #tpr04 "Do not protect term with @protected: false" (pr04-in.jsonld). -/
def c_tpr04 : SuiteCase where
  id := "#tpr04"
  input := "expand/pr04-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected", .obj [("@id", .str "http://example.com/protected")]), ("unprotected", .obj [("@id", .str "http://example.com/unprotected"), ("@protected", .bool false)])]), ("protected", .obj [("@context", .obj [("protected", .str "http://example.com/something-else1"), ("unprotected", .str "http://example.com/something-else2")]), ("protected", .str "error / property http://example.com/protected"), ("unprotected", .str "property http://example.com/something-else2")])]
  expected := .error "protected term redefinition"
theorem tpr04 : c_tpr04.passes = true := by decide +kernel

/-- #tpr05 "Clear active context with protected terms from an embedded context" (pr05-in.jsonld). -/
def c_tpr05 : SuiteCase where
  id := "#tpr05"
  input := "expand/pr05-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected", .obj [("@language", .null)])]), ("protected", .obj [("@context", .arr [.null, .obj [("@vocab", .str "http://something-else/")]]), ("protected", .str "error / property http://example.com/protected")])]
  expected := .error "invalid context nullification"
theorem tpr05 : c_tpr05.passes = true := by decide +kernel

/-- #tpr06 "Clear active context of protected terms from a term." (pr06-in.jsonld). -/
def c_tpr06 : SuiteCase where
  id := "#tpr06"
  input := "expand/pr06-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected", .obj [("@type", .str "@id")]), ("unprotected", .obj [("@protected", .bool false), ("@context", .null)])]), ("unprotected", .obj [("protected", .str "not expanded, as protected is not a defined term")])]
  expected := .output (.arr [.obj [("http://example.com/unprotected", .arr [.obj []])]])
theorem tpr06 : c_tpr06.passes = true := by decide +kernel

/-- #tpr08 "Term with protected scoped context." (pr08-in.jsonld). -/
def c_tpr08 : SuiteCase where
  id := "#tpr08"
  input := "expand/pr08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/"), ("@version", .num ⟨11, -1⟩), ("protected", .obj [("@protected", .bool false)]), ("scope1", .obj [("@protected", .bool false), ("@context", .obj [("protected", .obj [("@id", .str "http://example.com/something-else")])])]), ("scope2", .obj [("@protected", .bool true), ("@context", .obj [("protected", .obj [("@protected", .bool true)])])])]), ("protected", .bool false), ("scope1", .obj [("@context", .obj [("protected", .str "http://example.com/another-thing")]), ("protected", .str "property http://example.com/another-thing")]), ("scope2", .obj [("@context", .obj [("protected", .str "http://example.com/another-thing")]), ("protected", .str "error / property http://example.com/protected")])]
  expected := .error "protected term redefinition"
theorem tpr08 : c_tpr08.passes = true := by decide +kernel

/-- #tpr09 "Attempt to redefine term in other protected context." (pr09-in.jsonld). -/
def c_tpr09 : SuiteCase where
  id := "#tpr09"
  input := "expand/pr09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "http://example.org/protected1"), ("protected2", .str "http://example.org/protected2")]), ("protected2", .obj [("@context", .obj [("protected1", .str "http://example.org/something-else")]), ("protected1", .str "error / property http://example.org/protected1")])]
  expected := .error "protected term redefinition"
theorem tpr09 : c_tpr09.passes = true := by decide +kernel

/-- #tpr10 "Simple protected and unprotected terms." (pr10-in.jsonld). -/
def c_tpr10 : SuiteCase where
  id := "#tpr10"
  input := "expand/pr10-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("protected", .obj [("@id", .str "ex:protected"), ("@protected", .bool true)]), ("unprotected", .str "ex:unprotected")]), ("protected", .str "p === ex:protected"), ("unprotected", .obj [("protected", .str "p === ex:protected")])]
  expected := .output (.arr [.obj [("ex:protected", .arr [.obj [("@value", .str "p === ex:protected")]]), ("ex:unprotected", .arr [.obj [("ex:protected", .arr [.obj [("@value", .str "p === ex:protected")]])]])]])
theorem tpr10 : c_tpr10.passes = true := by decide +kernel

/-- #tpr11 "Fail to override protected term." (pr11-in.jsonld). -/
def c_tpr11 : SuiteCase where
  id := "#tpr11"
  input := "expand/pr11-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("protected", .obj [("@id", .str "ex:protected"), ("@protected", .bool true)]), ("unprotected", .str "ex:unprotected")]), ("protected", .str "p === ex:protected"), ("unprotected", .obj [("@context", .obj [("protected", .str "ex:protected2")]), ("protected", .str "p === ex:protected")])]
  expected := .error "protected term redefinition"
theorem tpr11 : c_tpr11.passes = true := by decide +kernel

/-- #tpr12 "Scoped context fail to override protected term." (pr12-in.jsonld). -/
def c_tpr12 : SuiteCase where
  id := "#tpr12"
  input := "expand/pr12-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("protected2", .str "ex:protected2")]), ("protected1", .str "p === ex:protected1"), ("protected2", .obj [("@context", .obj [("protected1", .str "ex:protected1:error")]), ("protected1", .str "error / p === ex:protected1")])]
  expected := .error "protected term redefinition"
theorem tpr12 : c_tpr12.passes = true := by decide +kernel

/-- #tpr13 "Override unprotected term." (pr13-in.jsonld). -/
def c_tpr13 : SuiteCase where
  id := "#tpr13"
  input := "expand/pr13-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected", .str "ex:protected"), ("unprotected", .obj [("@id", .str "ex:unprotected1"), ("@protected", .bool false)])]), ("protected", .obj [("@context", .obj [("unprotected", .str "ex:unprotected2")]), ("unprotected", .str "p === ex:unprotected2")]), ("unprotected", .str "p === ex:unprotected1")]
  expected := .output (.arr [.obj [("ex:protected", .arr [.obj [("ex:unprotected2", .arr [.obj [("@value", .str "p === ex:unprotected2")]])]]), ("ex:unprotected1", .arr [.obj [("@value", .str "p === ex:unprotected1")]])]])
theorem tpr13 : c_tpr13.passes = true := by decide +kernel

/-- #tpr14 "Clear protection with null context." (pr14-in.jsonld). -/
def c_tpr14 : SuiteCase where
  id := "#tpr14"
  input := "expand/pr14-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("protected2", .obj [("@id", .str "ex:protected2"), ("@context", .null)])]), ("protected1", .str "p === ex:protected1"), ("protected2", .obj [("@context", .obj [("protected1", .str "ex:protected3")]), ("protected1", .str "p === ex:protected3")])]
  expected := .output (.arr [.obj [("ex:protected1", .arr [.obj [("@value", .str "p === ex:protected1")]]), ("ex:protected2", .arr [.obj [("ex:protected3", .arr [.obj [("@value", .str "p === ex:protected3")]])]])]])
theorem tpr14 : c_tpr14.passes = true := by decide +kernel

/-- #tpr15 "Clear protection with array with null context" (pr15-in.jsonld). -/
def c_tpr15 : SuiteCase where
  id := "#tpr15"
  input := "expand/pr15-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("protected2", .obj [("@id", .str "ex:protected2"), ("@context", .arr [.null])])]), ("protected1", .str "p === ex:protected1"), ("protected2", .obj [("@context", .obj [("protected1", .str "ex:protected3")]), ("protected1", .str "p === ex:protected3")])]
  expected := .output (.arr [.obj [("ex:protected1", .arr [.obj [("@value", .str "p === ex:protected1")]]), ("ex:protected2", .arr [.obj [("ex:protected3", .arr [.obj [("@value", .str "p === ex:protected3")]])]])]])
theorem tpr15 : c_tpr15.passes = true := by decide +kernel

/-- #tpr16 "Override protected terms after null." (pr16-in.jsonld). -/
def c_tpr16 : SuiteCase where
  id := "#tpr16"
  input := "expand/pr16-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("protected2", .obj [("@id", .str "ex:protected2"), ("@context", .arr [.null, .obj [("protected1", .str "ex:protected3"), ("unprotected", .str "ex:unprotected2")]])]), ("unprotected", .obj [("@protected", .bool false), ("@id", .str "ex:unprotected1")])]), ("protected1", .str "p === ex:protected1"), ("protected2", .obj [("@context", .obj [("protected1", .str "ex:protected3")]), ("protected1", .str "p === ex:protected3"), ("unprotected", .str "p === ex:unprotected2")]), ("unprotected", .str "p === ex:unprotected1")]
  expected := .output (.arr [.obj [("ex:protected1", .arr [.obj [("@value", .str "p === ex:protected1")]]), ("ex:protected2", .arr [.obj [("ex:protected3", .arr [.obj [("@value", .str "p === ex:protected3")]]), ("ex:unprotected2", .arr [.obj [("@value", .str "p === ex:unprotected2")]])]]), ("ex:unprotected1", .arr [.obj [("@value", .str "p === ex:unprotected1")]])]])
theorem tpr16 : c_tpr16.passes = true := by decide +kernel

/-- #tpr17 "Fail to override protected terms with type." (pr17-in.jsonld). -/
def c_tpr17 : SuiteCase where
  id := "#tpr17"
  input := "expand/pr17-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("protected2", .str "ex:protected2"), ("Protected", .obj [("@id", .str "ex:Protected"), ("@context", .arr [.null])])]), ("protected1", .str "p === protected1"), ("protected2", .obj [("@context", .obj [("unprotected", .str "ex:unprotected")]), ("@type", .str "Protected"), ("unprotected", .str "error / omitted")])]
  expected := .error "invalid context nullification"
theorem tpr17 : c_tpr17.passes = true := by decide +kernel

/-- #tpr18 "Fail to override protected terms with type+null+ctx." (pr18-in.jsonld). -/
def c_tpr18 : SuiteCase where
  id := "#tpr18"
  input := "expand/pr18-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected", .str "ex:protected1"), ("Protected", .obj [("@id", .str "ex:Protected"), ("@context", .arr [.null, .obj [("protected", .str "ex:protected2")]])])]), ("@type", .str "Protected"), ("protected", .str "error / p === ex:protected1")]
  expected := .error "invalid context nullification"
theorem tpr18 : c_tpr18.passes = true := by decide +kernel

/-- #tpr19 "Mix of protected and unprotected terms." (pr19-in.jsonld). -/
def c_tpr19 : SuiteCase where
  id := "#tpr19"
  input := "expand/pr19-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("protected2", .obj [("@id", .str "ex:protected2"), ("@context", .arr [.null, .obj [("protected1", .str "ex:protected3")]])]), ("unprotected", .obj [("@protected", .bool false), ("@id", .str "ex:unprotected1")])]), ("protected1", .str "p === ex:protected1"), ("protected2", .obj [("@context", .obj [("protected1", .str "ex:protected3")]), ("protected1", .str "p === ex:protected3"), ("unprotected", .str "p === ex:unprotected2")]), ("unprotected", .str "p === ex:unprotected1")]
  expected := .output (.arr [.obj [("ex:protected1", .arr [.obj [("@value", .str "p === ex:protected1")]]), ("ex:protected2", .arr [.obj [("ex:protected3", .arr [.obj [("@value", .str "p === ex:protected3")]])]]), ("ex:unprotected1", .arr [.obj [("@value", .str "p === ex:unprotected1")]])]])
theorem tpr19 : c_tpr19.passes = true := by decide +kernel

/-- #tpr20 "Fail with mix of protected and unprotected terms with type+null+ctx." (pr20-in.jsonld). -/
def c_tpr20 : SuiteCase where
  id := "#tpr20"
  input := "expand/pr20-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected1", .str "ex:protected1"), ("Protected", .obj [("@id", .str "ex:Protected"), ("@context", .arr [.null, .obj [("protected1", .str "ex:protected2"), ("unprotected", .str "ex:unprotected2")]])]), ("unprotected", .obj [("@protected", .bool false), ("@id", .str "ex:unprotected1")])]), ("@type", .str "Protected"), ("protected1", .str "error / p === ex:protected1"), ("unprotected", .str "p === ex:unprotected2")]
  expected := .error "invalid context nullification"
theorem tpr20 : c_tpr20.passes = true := by decide +kernel

/-- #tpr21 "Fail with mix of protected and unprotected terms with type+null." (pr21-in.jsonld). -/
def c_tpr21 : SuiteCase where
  id := "#tpr21"
  input := "expand/pr21-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("protected", .str "ex:protected"), ("Protected", .obj [("@id", .str "ex:Protected"), ("@context", .arr [.null])]), ("unprotected", .obj [("@protected", .bool false), ("@id", .str "ex:unprotected")])]), ("@type", .str "Protected"), ("protected", .str "error / p === ex:protected"), ("unprotected", .str "missing")]
  expected := .error "invalid context nullification"
theorem tpr21 : c_tpr21.passes = true := by decide +kernel

/-- #tpr22 "Check legal overriding of type-scoped protected term from nested node." (pr22-in.jsonld). -/
def c_tpr22 : SuiteCase where
  id := "#tpr22"
  input := "expand/pr22-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("@vocab", .str "http://example.com/"), ("Parent", .obj [("@context", .obj [("@protected", .bool true), ("foo", .obj [("@type", .str "@id")])])])], .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("Child", .obj [("@context", .obj [("@protected", .bool true), ("foo", .obj [("@type", .str "@id")])])])]]), ("@type", .str "Parent"), ("foo", .obj [("@type", .str "Child"), ("foo", .str "http://example.com/test")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/Parent"]), ("http://example.com/foo", .arr [.obj [("@type", .arr [.str "http://example.com/Child"]), ("http://example.com/foo", .arr [.obj [("@id", .str "http://example.com/test")]])]])]])
theorem tpr22 : c_tpr22.passes = true := by decide +kernel

/-- #tpr23 "Allows redefinition of protected alias term with same definition." (pr23-in.jsonld). -/
def c_tpr23 : SuiteCase where
  id := "#tpr23"
  input := "expand/pr23-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type")], .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type")]]), ("id", .str "http://example/id"), ("type", .str "http://example/type")]
  expected := .output (.arr [.obj [("@id", .str "http://example/id"), ("@type", .arr [.str "http://example/type"])]])
theorem tpr23 : c_tpr23.passes = true := by decide +kernel

/-- #tpr24 "Allows redefinition of protected prefix term with same definition." (pr24-in.jsonld). -/
def c_tpr24 : SuiteCase where
  id := "#tpr24"
  input := "expand/pr24-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("foo", .str "http://example/foo#")], .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("foo", .str "http://example/foo#")]]), ("foo:bar", .str "foobar")]
  expected := .output (.arr [.obj [("http://example/foo#bar", .arr [.obj [("@value", .str "foobar")]])]])
theorem tpr24 : c_tpr24.passes = true := by decide +kernel

/-- #tpr25 "Allows redefinition of terms with scoped contexts using same definitions." (pr25-in.jsonld). -/
def c_tpr25 : SuiteCase where
  id := "#tpr25"
  input := "expand/pr25-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type"), ("foo", .obj [("@id", .str "http://example/foo"), ("@container", .arr [.str "@graph", .str "@set"])]), ("bar", .obj [("@id", .str "http://example/bar"), ("@type", .str "@id"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Bar", .obj [("@id", .str "http://example/Bar"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])], .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type"), ("foo", .obj [("@id", .str "http://example/foo"), ("@container", .arr [.str "@graph", .str "@set"])]), ("bar", .obj [("@id", .str "http://example/bar"), ("@type", .str "@id"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Bar", .obj [("@id", .str "http://example/Bar"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])]]), ("type", .str "Bar"), ("foo", .arr [.obj [("bar", .str "http://example/")]]), ("bar-1", .obj [("bar-2", .obj [("type", .str "Foo"), ("bar-2", .str "bar-2")])])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Bar"]), ("http://example/foo", .arr [.obj [("@graph", .arr [.obj [("http://example/bar", .arr [.obj [("@id", .str "http://example/")]])]])]]), ("http://example/bar-1", .arr [.obj [("http://example/bar-2", .arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example/bar-2", .arr [.obj [("@value", .str "bar-2")]])]])]])]])
theorem tpr25 : c_tpr25.passes = true := by decide +kernel

/-- #tpr26 "Fails on redefinition of terms with scoped contexts using different definitions." (pr26-in.jsonld). -/
def c_tpr26 : SuiteCase where
  id := "#tpr26"
  input := "expand/pr26-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type"), ("foo", .obj [("@id", .str "http://example/foo"), ("@container", .arr [.str "@graph", .str "@set"])]), ("bar", .obj [("@id", .str "http://example/bar"), ("@type", .str "@id"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Bar", .obj [("@id", .str "http://example/Bar"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])], .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type"), ("foo", .obj [("@id", .str "http://example/foo"), ("@container", .arr [.str "@graph", .str "@set"])]), ("bar", .obj [("@id", .str "http://example/bar"), ("@type", .str "@id"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Bar", .obj [("@id", .str "http://example/Bar"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-1", .obj [("@id", .str "http://example/bar-1"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2"), ("Foo", .obj [("@id", .str "http://example/Foo"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("bar-2", .str "http://example/bar-2")])])])])])]), ("Foo", .obj [("@id", .str "http://example/Foo")])]]), ("type", .str "Bar"), ("foo", .arr [.obj [("bar", .str "http://example/")]]), ("bar-1", .obj [("bar-2", .obj [("type", .str "Foo"), ("bar-2", .str "bar-2")])])]
  expected := .error "protected term redefinition"
theorem tpr26 : c_tpr26.passes = true := by decide +kernel

/-- #tpr27 "Allows redefinition of protected alias term with same definition modulo protected flag." (pr27-in.jsonld). -/
def c_tpr27 : SuiteCase where
  id := "#tpr27"
  input := "expand/pr27-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("id", .str "@id"), ("type", .str "@type")], .obj [("@version", .num ⟨11, -1⟩), ("id", .str "@id"), ("type", .str "@type")]]), ("id", .str "http://example/id"), ("type", .str "http://example/type")]
  expected := .output (.arr [.obj [("@id", .str "http://example/id"), ("@type", .arr [.str "http://example/type"])]])
theorem tpr27 : c_tpr27.passes = true := by decide +kernel

/-- #tpr28 "Fails if trying to redefine a protected null term." (pr28-in.jsonld). -/
def c_tpr28 : SuiteCase where
  id := "#tpr28"
  input := "expand/pr28-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@protected", .bool true), ("term", .null)], .obj [("@version", .num ⟨11, -1⟩), ("term", .obj [("@id", .str "http://example.com/term")])]]), ("term", .str "undefined")]
  expected := .error "protected term redefinition"
theorem tpr28 : c_tpr28.passes = true := by decide +kernel

/-- #tpr29 "Does not expand a Compact IRI using a non-prefix term." (pr29-in.jsonld). -/
def c_tpr29 : SuiteCase where
  id := "#tpr29"
  input := "expand/pr29-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("tag", .obj [("@id", .str "http://example.org/ns/tag/"), ("@prefix", .bool false)])]), ("tag:champin.net,2019:prop", .str "This is not treated as a Compact IRI"), ("tag", .str "tricky")]
  expected := .output (.arr [.obj [("http://example.org/ns/tag/", .arr [.obj [("@value", .str "tricky")]]), ("tag:champin.net,2019:prop", .arr [.obj [("@value", .str "This is not treated as a Compact IRI")]])]])
theorem tpr29 : c_tpr29.passes = true := by decide +kernel

/-- #tpr30 "Keywords may be protected." (pr30-in.jsonld). -/
def c_tpr30 : SuiteCase where
  id := "#tpr30"
  input := "expand/pr30-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("id", .obj [("@id", .str "@id"), ("@protected", .bool true)]), ("type", .obj [("@id", .str "@type"), ("@container", .str "@set"), ("@protected", .bool true)]), ("@type", .obj [("@container", .str "@set"), ("@protected", .bool true)])]), ("id", .str "http://example.com/1"), ("type", .str "http://example.org/ns/Foo"), ("@type", .str "http://example.org/ns/Bar")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/1"), ("@type", .arr [.str "http://example.org/ns/Bar", .str "http://example.org/ns/Foo"])]])
theorem tpr30 : c_tpr30.passes = true := by decide +kernel

/-- #tpr31 "Protected keyword aliases cannot be overridden." (pr31-in.jsonld). -/
def c_tpr31 : SuiteCase where
  id := "#tpr31"
  input := "expand/pr31-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("id", .obj [("@id", .str "@id"), ("@protected", .bool true)]), ("type", .obj [("@id", .str "@type"), ("@container", .str "@set"), ("@protected", .bool true)]), ("@type", .obj [("@container", .str "@set"), ("@protected", .bool true)])], .obj [("@version", .num ⟨11, -1⟩), ("id", .str "http://example.com/id")]]), ("id", .str "http://example.com/1"), ("type", .arr [.str "http://example.org/ns/Foo"])]
  expected := .error "protected term redefinition"
theorem tpr31 : c_tpr31.passes = true := by decide +kernel

/-- #tpr32 "Protected @type cannot be overridden." (pr32-in.jsonld). -/
def c_tpr32 : SuiteCase where
  id := "#tpr32"
  input := "expand/pr32-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("id", .obj [("@id", .str "@id"), ("@protected", .bool true)]), ("type", .obj [("@id", .str "@type"), ("@container", .str "@set"), ("@protected", .bool true)]), ("@type", .obj [("@container", .str "@set"), ("@protected", .bool true)])], .obj [("@version", .num ⟨11, -1⟩), ("@type", .obj [("@protected", .bool true)])]]), ("id", .str "http://example.com/1"), ("type", .arr [.str "http://example.org/ns/Foo"])]
  expected := .error "protected term redefinition"
theorem tpr32 : c_tpr32.passes = true := by decide +kernel

/-- #tpr33 "Fails if trying to declare a keyword alias as prefix." (pr33-in.jsonld). -/
def c_tpr33 : SuiteCase where
  id := "#tpr33"
  input := "expand/pr33-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("foo", .obj [("@id", .str "@type"), ("@prefix", .bool true)])]), ("foo:bar", .str "http://example.org/baz")]
  expected := .error "invalid term definition"
theorem tpr33 : c_tpr33.passes = true := by decide +kernel

/-- #tpr34 "Ignores a non-keyword term starting with '@'" (pr34-in.jsonld). -/
def c_tpr34 : SuiteCase where
  id := "#tpr34"
  input := "expand/pr34-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@ignoreMe", .str "http://example.org/should-ignore")]), ("@type", .str "http://example.com/IgnoreTest"), ("@ignoreMe", .str "should not be here")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/IgnoreTest"])]])
theorem tpr34 : c_tpr34.passes = true := by decide +kernel

/-- #tpr35 "Ignores a non-keyword term starting with '@' (with @vocab)" (pr35-in.jsonld). -/
def c_tpr35 : SuiteCase where
  id := "#tpr35"
  input := "expand/pr35-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("@ignoreMe", .str "http://example.org/should-ignore")]), ("@type", .str "http://example.com/IgnoreTest"), ("@ignoreMe", .str "should not be here")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/IgnoreTest"])]])
theorem tpr35 : c_tpr35.passes = true := by decide +kernel

/-- #tpr36 "Ignores a term mapping to a value in the form of a keyword." (pr36-in.jsonld). -/
def c_tpr36 : SuiteCase where
  id := "#tpr36"
  input := "expand/pr36-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ignoreMe", .str "@ignoreMe")]), ("@type", .str "http://example.com/IgnoreTest"), ("ignoreMe", .str "should not be here")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.com/IgnoreTest"])]])
theorem tpr36 : c_tpr36.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
