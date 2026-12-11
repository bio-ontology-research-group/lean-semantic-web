import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteE

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #tc002 "overriding a term" (c002-in.jsonld). -/
def c_tc002 : SuiteCase where
  id := "#tc002"
  input := "expand/c002-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("foo", .obj [("@context", .obj [("bar", .obj [("@type", .str "@id")])])]), ("bar", .obj [("@type", .str "http://www.w3.org/2001/XMLSchema#string")])]), ("foo", .obj [("bar", .str "http://example/baz")])]
  expected := .output (.arr [.obj [("http://example/foo", .arr [.obj [("http://example/bar", .arr [.obj [("@id", .str "http://example/baz")]])]])]])
theorem tc002 : c_tc002.passes = true := by decide +kernel

/-- #tc003 "property and value with different terms mapping to the same expanded property" (c003-in.jsonld). -/
def c_tc003 : SuiteCase where
  id := "#tc003"
  input := "expand/c003-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("foo", .obj [("@context", .obj [("Bar", .obj [("@id", .str "bar")])])])]), ("foo", .obj [("Bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example/foo", .arr [.obj [("http://example/bar", .arr [.obj [("@value", .str "baz")]])]])]])
theorem tc003 : c_tc003.passes = true := by decide +kernel

/-- #tc004 "deep @context affects nested nodes" (c004-in.jsonld). -/
def c_tc004 : SuiteCase where
  id := "#tc004"
  input := "expand/c004-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("foo", .obj [("@context", .obj [("baz", .obj [("@type", .str "@vocab")])])])]), ("foo", .obj [("bar", .obj [("baz", .str "buzz")])])]
  expected := .output (.arr [.obj [("http://example/foo", .arr [.obj [("http://example/bar", .arr [.obj [("http://example/baz", .arr [.obj [("@id", .str "http://example/buzz")]])]])]])]])
theorem tc004 : c_tc004.passes = true := by decide +kernel

/-- #tc005 "scoped context layers on intemediate contexts" (c005-in.jsonld). -/
def c_tc005 : SuiteCase where
  id := "#tc005"
  input := "expand/c005-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("b", .obj [("@context", .obj [("c", .str "http://example.org/c")])])]), ("a", .obj [("@context", .obj [("@vocab", .str "http://example.com/")]), ("b", .obj [("a", .str "A in example.com"), ("c", .str "C in example.org")]), ("c", .str "C in example.com")]), ("c", .str "C in example")]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("http://example.com/c", .arr [.obj [("@value", .str "C in example.com")]]), ("http://example/b", .arr [.obj [("http://example.com/a", .arr [.obj [("@value", .str "A in example.com")]]), ("http://example.org/c", .arr [.obj [("@value", .str "C in example.org")]])]])]]), ("http://example/c", .arr [.obj [("@value", .str "C in example")]])]])
theorem tc005 : c_tc005.passes = true := by decide +kernel

/-- #tc006 "adding new term" (c006-in.jsonld). -/
def c_tc006 : SuiteCase where
  id := "#tc006"
  input := "expand/c006-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("Foo", .obj [("@context", .obj [("bar", .str "http://example.org/bar")])])]), ("a", .obj [("@type", .str "Foo"), ("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example.org/bar", .arr [.obj [("@value", .str "baz")]])]])]])
theorem tc006 : c_tc006.passes = true := by decide +kernel

/-- #tc007 "overriding a term" (c007-in.jsonld). -/
def c_tc007 : SuiteCase where
  id := "#tc007"
  input := "expand/c007-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("Foo", .obj [("@context", .obj [("bar", .obj [("@type", .str "@id")])])]), ("bar", .obj [("@type", .str "http://www.w3.org/2001/XMLSchema#string")])]), ("a", .obj [("@type", .str "Foo"), ("bar", .str "http://example/baz")])]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example/bar", .arr [.obj [("@id", .str "http://example/baz")]])]])]])
theorem tc007 : c_tc007.passes = true := by decide +kernel

/-- #tc008 "alias of @type" (c008-in.jsonld). -/
def c_tc008 : SuiteCase where
  id := "#tc008"
  input := "expand/c008-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("type", .str "@type"), ("Foo", .obj [("@context", .obj [("bar", .str "http://example.org/bar")])])]), ("a", .obj [("type", .str "Foo"), ("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example.org/bar", .arr [.obj [("@value", .str "baz")]])]])]])
theorem tc008 : c_tc008.passes = true := by decide +kernel

/-- #tc009 "deep @type-scoped @context does NOT affect nested nodes" (c009-in.jsonld). -/
def c_tc009 : SuiteCase where
  id := "#tc009"
  input := "expand/c009-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("Foo", .obj [("@context", .obj [("baz", .obj [("@type", .str "@vocab")])])])]), ("@type", .str "Foo"), ("bar", .obj [("baz", .str "buzz")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example/bar", .arr [.obj [("http://example/baz", .arr [.obj [("@value", .str "buzz")]])]])]])
theorem tc009 : c_tc009.passes = true := by decide +kernel

/-- #tc010 "scoped context layers on intemediate contexts" (c010-in.jsonld). -/
def c_tc010 : SuiteCase where
  id := "#tc010"
  input := "expand/c010-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("B", .obj [("@context", .obj [("c", .str "http://example.org/c")])])]), ("a", .obj [("@context", .obj [("@vocab", .str "http://example.com/")]), ("@type", .str "B"), ("a", .str "A in example.com"), ("c", .str "C in example.org")]), ("c", .str "C in example")]
  expected := .output (.arr [.obj [("http://example/a", .arr [.obj [("@type", .arr [.str "http://example/B"]), ("http://example.com/a", .arr [.obj [("@value", .str "A in example.com")]]), ("http://example.org/c", .arr [.obj [("@value", .str "C in example.org")]])]]), ("http://example/c", .arr [.obj [("@value", .str "C in example")]])]])
theorem tc010 : c_tc010.passes = true := by decide +kernel

/-- #tc011 "orders @type terms when applying scoped contexts" (c011-in.jsonld). -/
def c_tc011 : SuiteCase where
  id := "#tc011"
  input := "expand/c011-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("t1", .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.com/foo")])])]), ("t2", .obj [("@context", .obj [("foo", .obj [("@id", .str "http://example.org/foo"), ("@type", .str "@id")])])])]), ("@type", .arr [.str "t2", .str "t1"]), ("foo", .str "urn:bar")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/t2", .str "http://example/t1"]), ("http://example.org/foo", .arr [.obj [("@id", .str "urn:bar")]])]])
theorem tc011 : c_tc011.passes = true := by decide +kernel

/-- #tc012 "deep property-term scoped @context in @type-scoped @context affects nested nodes" (c012-in.jsonld). -/
def c_tc012 : SuiteCase where
  id := "#tc012"
  input := "expand/c012-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("Foo", .obj [("@context", .obj [("bar", .obj [("@context", .obj [("baz", .obj [("@type", .str "@vocab")])])])])])]), ("@type", .str "Foo"), ("bar", .obj [("baz", .str "buzz")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example/bar", .arr [.obj [("http://example/baz", .arr [.obj [("@id", .str "http://example/buzz")]])]])]])
theorem tc012 : c_tc012.passes = true := by decide +kernel

/-- #tc013 "type maps use scoped context from type index and not scoped context from containing" (c013-in.jsonld). -/
def c_tc013 : SuiteCase where
  id := "#tc013"
  input := "expand/c013-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("prop", .obj [("@container", .str "@index")]), ("foo", .str "http://example/base-foo"), ("Outer", .obj [("@context", .obj [("prop", .obj [("@id", .str "http://example/outer-prop"), ("@container", .str "@type")])])]), ("Inner", .obj [("@context", .obj [("foo", .str "http://example/inner-foo")])])]), ("@type", .str "Outer"), ("prop", .obj [("Inner", .obj [("prop", .obj [("index", .obj [("@id", .str "http://example/inner-with-index"), ("foo", .str "inner-foo")])])])]), ("foo", .str "base-foo")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Outer"]), ("http://example/base-foo", .arr [.obj [("@value", .str "base-foo")]]), ("http://example/outer-prop", .arr [.obj [("@type", .arr [.str "http://example/Inner"]), ("http://example/prop", .arr [.obj [("@id", .str "http://example/inner-with-index"), ("@index", .str "index"), ("http://example/inner-foo", .arr [.obj [("@value", .str "inner-foo")]])]])]])]])
theorem tc013 : c_tc013.passes = true := by decide +kernel

/-- #tc014 "type-scoped context nullification" (c014-in.jsonld). -/
def c_tc014 : SuiteCase where
  id := "#tc014"
  input := "expand/c014-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("foo", .str "http://example/foo"), ("Type", .obj [("@context", .arr [.null])])]), ("foo", .str "will-exist"), ("p", .obj [("@type", .str "Type"), ("foo", .str "will-not-exist")])]
  expected := .output (.arr [.obj [("http://example/foo", .arr [.obj [("@value", .str "will-exist")]]), ("http://example/p", .arr [.obj [("@type", .arr [.str "http://example/Type"])]])]])
theorem tc014 : c_tc014.passes = true := by decide +kernel

/-- #tc015 "type-scoped base" (c015-in.jsonld). -/
def c_tc015 : SuiteCase where
  id := "#tc015"
  input := "expand/c015-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example/base-base"), ("@vocab", .str "http://example/"), ("foo", .str "http://example/foo"), ("Type", .obj [("@context", .obj [("@base", .str "http://example/typed-base")])])]), ("@id", .str "#base-id"), ("p", .obj [("@id", .str "#typed-id"), ("@type", .str "Type"), ("subjectReference", .obj [("@id", .str "#subject-reference-id")]), ("nestedNode", .obj [("@id", .str "#nested-id"), ("foo", .str "bar")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example/base-base#base-id"), ("http://example/p", .arr [.obj [("@id", .str "http://example/typed-base#typed-id"), ("@type", .arr [.str "http://example/Type"]), ("http://example/subjectReference", .arr [.obj [("@id", .str "http://example/typed-base#subject-reference-id")]]), ("http://example/nestedNode", .arr [.obj [("@id", .str "http://example/base-base#nested-id"), ("http://example/foo", .arr [.obj [("@value", .str "bar")]])]])]])]])
theorem tc015 : c_tc015.passes = true := by decide +kernel

/-- #tc016 "type-scoped vocab" (c016-in.jsonld). -/
def c_tc016 : SuiteCase where
  id := "#tc016"
  input := "expand/c016-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("Type", .obj [("@context", .obj [("@vocab", .str "http://example.com/")])])]), ("foo", .str "org"), ("p", .obj [("@type", .str "Type"), ("foo", .str "com"), ("nested", .obj [("nested-prop", .str "org")])])]
  expected := .output (.arr [.obj [("http://example.org/foo", .arr [.obj [("@value", .str "org")]]), ("http://example.org/p", .arr [.obj [("@type", .arr [.str "http://example.org/Type"]), ("http://example.com/foo", .arr [.obj [("@value", .str "com")]]), ("http://example.com/nested", .arr [.obj [("http://example.org/nested-prop", .arr [.obj [("@value", .str "org")]])]])]])]])
theorem tc016 : c_tc016.passes = true := by decide +kernel

/-- #tc017 "multiple type-scoped contexts are properly reverted" (c017-in.jsonld). -/
def c_tc017 : SuiteCase where
  id := "#tc017"
  input := "expand/c017-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("Bar", .obj [("@context", .arr [.obj [("prop", .str "http://example/bar-prop")]])]), ("Foo", .obj [("@context", .arr [.obj [("prop", .str "http://example/foo-prop")]])])]), ("@type", .arr [.str "Foo", .str "Bar"]), ("prop", .str "foo"), ("nested", .obj [("prop", .str "vocab")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Foo", .str "http://example/Bar"]), ("http://example/foo-prop", .arr [.obj [("@value", .str "foo")]]), ("http://example/nested", .arr [.obj [("http://example/prop", .arr [.obj [("@value", .str "vocab")]])]])]])
theorem tc017 : c_tc017.passes = true := by decide +kernel

/-- #tc018 "multiple type-scoped types resolved against previous context" (c018-in.jsonld). -/
def c_tc018 : SuiteCase where
  id := "#tc018"
  input := "expand/c018-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("Bar", .obj [("@context", .arr [.null, .obj [("prop", .str "http://example/bar-prop")]])]), ("Foo", .obj [("@context", .arr [.null, .obj [("prop", .str "http://example/foo-prop")]])])]), ("@type", .arr [.str "Foo", .str "Bar"]), ("prop", .str "foo"), ("nested", .obj [("prop", .str "will-not-exist")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Foo", .str "http://example/Bar"]), ("http://example/foo-prop", .arr [.obj [("@value", .str "foo")]])]])
theorem tc018 : c_tc018.passes = true := by decide +kernel

/-- #tc019 "type-scoped context with multiple property scoped terms" (c019-in.jsonld). -/
def c_tc019 : SuiteCase where
  id := "#tc019"
  input := "expand/c019-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("prop", .str "http://example/base-prop"), ("Type", .obj [("@context", .obj [("foo", .obj [("@context", .obj [("prop", .str "http://example/foo-prop")])]), ("bar", .obj [("@context", .obj [("prop", .str "http://example/bar-prop")])])])])]), ("@type", .str "Type"), ("foo", .obj [("prop", .str "foo")]), ("bar", .obj [("prop", .str "bar")]), ("baz", .obj [("prop", .str "baz")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Type"]), ("http://example/foo", .arr [.obj [("http://example/foo-prop", .arr [.obj [("@value", .str "foo")]])]]), ("http://example/bar", .arr [.obj [("http://example/bar-prop", .arr [.obj [("@value", .str "bar")]])]]), ("http://example/baz", .arr [.obj [("http://example/base-prop", .arr [.obj [("@value", .str "baz")]])]])]])
theorem tc019 : c_tc019.passes = true := by decide +kernel

/-- #tc020 "type-scoped value" (c020-in.jsonld). -/
def c_tc020 : SuiteCase where
  id := "#tc020"
  input := "expand/c020-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("type", .str "@type"), ("Type", .obj [("@context", .obj [("value", .str "@value")])])]), ("type", .str "Type"), ("v", .obj [("value", .str "value"), ("type", .str "value-type")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Type"]), ("http://example/v", .arr [.obj [("@type", .str "http://example/value-type"), ("@value", .str "value")]])]])
theorem tc020 : c_tc020.passes = true := by decide +kernel

/-- #tc021 "type-scoped value mix" (c021-in.jsonld). -/
def c_tc021 : SuiteCase where
  id := "#tc021"
  input := "expand/c021-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "ex:"), ("type", .str "@type"), ("prop", .str "ex:untyped"), ("Type", .obj [("@context", .obj [("prop", .str "ex:typed"), ("value", .str "@value")])])]), ("prop", .obj [("type", .str "Type"), ("prop", .arr [.str "v1", .obj [("value", .str "v2")], .obj [("@value", .str "v3")], .obj [("prop", .arr [.str "v4", .obj [("type", .str "Type"), ("prop", .str "v5")]])]])])]
  expected := .output (.arr [.obj [("ex:untyped", .arr [.obj [("@type", .arr [.str "ex:Type"]), ("ex:typed", .arr [.obj [("@value", .str "v1")], .obj [("@value", .str "v2")], .obj [("@value", .str "v3")], .obj [("ex:untyped", .arr [.obj [("@value", .str "v4")], .obj [("@type", .arr [.str "ex:Type"]), ("ex:typed", .arr [.obj [("@value", .str "v5")]])]])]])]])]])
theorem tc021 : c_tc021.passes = true := by decide +kernel

/-- #tc022 "type-scoped property-scoped contexts including @type:@vocab" (c022-in.jsonld). -/
def c_tc022 : SuiteCase where
  id := "#tc022"
  input := "expand/c022-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "ex:"), ("Type", .obj [("@context", .obj [("foo", .obj [("@id", .str "ex:foo"), ("@type", .str "@vocab"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("Foo", .str "ex:Foo"), ("Bar", .str "ex:Bar")])])])])]), ("@type", .str "Type"), ("foo", .str "Bar")]
  expected := .output (.arr [.obj [("@type", .arr [.str "ex:Type"]), ("ex:foo", .arr [.obj [("@id", .str "ex:Bar")]])]])
theorem tc022 : c_tc022.passes = true := by decide +kernel

/-- #tc023 "composed type-scoped property-scoped contexts including @type:@vocab" (c023-in.jsonld). -/
def c_tc023 : SuiteCase where
  id := "#tc023"
  input := "expand/c023-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("Outer", .obj [("@id", .str "ex:Outer"), ("@context", .obj [("nested", .str "ex:nested")])]), ("Inner", .obj [("@id", .str "ex:Inner"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("foo", .obj [("@id", .str "ex:foo"), ("@type", .str "@vocab"), ("@context", .obj [("Foo", .str "ex:Foo")])])])])]), ("@type", .str "Outer"), ("nested", .obj [("@type", .str "Inner"), ("foo", .str "Foo")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "ex:Outer"]), ("ex:nested", .arr [.obj [("@type", .arr [.str "ex:Inner"]), ("ex:foo", .arr [.obj [("@id", .str "ex:Foo")]])]])]])
theorem tc023 : c_tc023.passes = true := by decide +kernel

/-- #tc024 "type-scoped + property-scoped + values evaluates against previous context" (c024-in.jsonld). -/
def c_tc024 : SuiteCase where
  id := "#tc024"
  input := "expand/c024-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("Outer", .obj [("@id", .str "ex:Outer"), ("@context", .obj [("nested", .str "ex:nested")])]), ("Inner", .obj [("@id", .str "ex:Inner"), ("@context", .obj [("@version", .num ⟨11, -1⟩), ("foo", .obj [("@id", .str "ex:foo"), ("@container", .str "@set"), ("@type", .str "ex:Number"), ("@context", .obj [("value", .str "@value")])]), ("bar", .obj [("@id", .str "ex:bar"), ("@container", .str "@set"), ("@type", .str "@id"), ("@context", .obj [("@base", .str "http://example/")])])])])]), ("@type", .str "Outer"), ("nested", .obj [("@type", .str "Inner"), ("foo", .arr [.obj [("value", .str "1")], .str "2"]), ("bar", .arr [.obj [("@id", .str "a")], .str "b"])])]
  expected := .output (.arr [.obj [("@type", .arr [.str "ex:Outer"]), ("ex:nested", .arr [.obj [("@type", .arr [.str "ex:Inner"]), ("ex:foo", .arr [.obj [("@value", .str "1")], .obj [("@type", .str "ex:Number"), ("@value", .str "2")]]), ("ex:bar", .arr [.obj [("@id", .str "http://example/a")], .obj [("@id", .str "http://example/b")]])]])]])
theorem tc024 : c_tc024.passes = true := by decide +kernel

/-- #tc025 "type-scoped + graph container" (c025-in.jsonld). -/
def c_tc025 : SuiteCase where
  id := "#tc025"
  input := "expand/c025-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("type", .str "@type"), ("Outer", .obj [("@id", .str "ex:Outer"), ("@context", .obj [("nested", .obj [("@id", .str "ex:nested"), ("@type", .str "@id"), ("@container", .str "@graph")])])]), ("Inner", .obj [("@id", .str "ex:Inner"), ("@context", .obj [("foo", .str "ex:foo")])])]), ("type", .str "Outer"), ("nested", .obj [("type", .str "Inner"), ("foo", .str "bar")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "ex:Outer"]), ("ex:nested", .arr [.obj [("@graph", .arr [.obj [("@type", .arr [.str "ex:Inner"]), ("ex:foo", .arr [.obj [("@value", .str "bar")]])]])]])]])
theorem tc025 : c_tc025.passes = true := by decide +kernel

/-- #tc026 "@propagate: true on type-scoped context" (c026-in.jsonld). -/
def c_tc026 : SuiteCase where
  id := "#tc026"
  input := "expand/c026-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example/"), ("Foo", .obj [("@context", .obj [("@propagate", .bool true), ("baz", .obj [("@type", .str "@vocab")])])])]), ("@type", .str "Foo"), ("bar", .obj [("baz", .str "buzz")])]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example/Foo"]), ("http://example/bar", .arr [.obj [("http://example/baz", .arr [.obj [("@id", .str "http://example/buzz")]])]])]])
theorem tc026 : c_tc026.passes = true := by decide +kernel

/-- #tc027 "@propagate: false on property-scoped context" (c027-in.jsonld). -/
def c_tc027 : SuiteCase where
  id := "#tc027"
  input := "expand/c027-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example/"), ("bar", .obj [("@context", .obj [("@propagate", .bool false), ("baz", .obj [("@type", .str "@id")])])])]), ("bar", .obj [("baz", .obj [("baz", .str "buzz")])])]
  expected := .output (.arr [.obj [("http://example/bar", .arr [.obj [("http://example/baz", .arr [.obj [("http://example/baz", .arr [.obj [("@value", .str "buzz")]])]])]])]])
theorem tc027 : c_tc027.passes = true := by decide +kernel

/-- #tc028 "@propagate: false on embedded context" (c028-in.jsonld). -/
def c_tc028 : SuiteCase where
  id := "#tc028"
  input := "expand/c028-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example/")]), ("bar", .obj [("@context", .obj [("@propagate", .bool false), ("baz", .obj [("@type", .str "@vocab")])]), ("baz", .obj [("baz", .str "buzz")])])]
  expected := .output (.arr [.obj [("http://example/bar", .arr [.obj [("http://example/baz", .arr [.obj [("http://example/baz", .arr [.obj [("@value", .str "buzz")]])]])]])]])
theorem tc028 : c_tc028.passes = true := by decide +kernel

/-- #tc029 "@propagate is invalid in 1.0" (c029-in.jsonld). -/
def c_tc029 : SuiteCase where
  id := "#tc029"
  input := "expand/c029-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@propagate", .bool true)])]
  expected := .error "invalid context entry"
  processingMode := .jsonLd10
theorem tc029 : c_tc029.passes = true := by decide +kernel

/-- #tc030 "@propagate must be boolean valued" (c030-in.jsonld). -/
def c_tc030 : SuiteCase where
  id := "#tc030"
  input := "expand/c030-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@propagate", .str "not boolean")])]
  expected := .error "invalid @propagate value"
theorem tc030 : c_tc030.passes = true := by decide +kernel

/-- #tc031 "@context resolutions respects relative URLs." (c031-in.jsonld). -/
def c_tc031 : SuiteCase where
  id := "#tc031"
  input := "expand/c031-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@base", .str "http://example.org/a/")], .str "c031/c031-context.jsonld"]), ("outer", .obj [("inner", .str "ab")])]
  expected := .output (.arr [.obj [("http://a.example/out", .arr [.obj [("http://a.example/in", .arr [.obj [("@value", .str "ab")]])]])]])
  files := [("expand/c031-context.jsonld", .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.org/c/"), ("inner", .obj [("@id", .str "http://a.example/in")])])]),
    ("expand/c031/c031-context.jsonld", .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.org/b/"), ("outer", .obj [("@id", .str "http://a.example/out"), ("@context", .str "../c031-context.jsonld")])])])]
theorem tc031 : c_tc031.passes = true := by decide +kernel

/-- #tc032 "Unused embedded context with error." (c032-in.jsonld). -/
def c_tc032 : SuiteCase where
  id := "#tc032"
  input := "expand/c032-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("t1", .obj [("@id", .str "ex:t1"), ("@context", .obj [("t2", .obj [("@context", .obj [("type", .null)])])])])]), ("t1", .str "something")]
  expected := .error "invalid scoped context"
theorem tc032 : c_tc032.passes = true := by decide +kernel

/-- #tc033 "Unused context with an embedded context error." (c033-in.jsonld). -/
def c_tc033 : SuiteCase where
  id := "#tc033"
  input := "expand/c033-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("t1", .obj [("@id", .str "ex:t1"), ("@context", .obj [("t2", .obj [("@context", .obj [("type", .null)])])])])])]
  expected := .error "invalid scoped context"
theorem tc033 : c_tc033.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
