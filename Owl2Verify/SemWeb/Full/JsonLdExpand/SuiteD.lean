import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteD

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #t0100 "expand [@graph, @id, @set] container (multiple objects)" (0100-in.jsonld). -/
def c_t0100 : SuiteCase where
  id := "#t0100"
  input := "expand/0100-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id", .str "@set"])])]), ("input", .obj [("http://example.com/g1", .obj [("value", .str "x")]), ("http://example.com/g2", .obj [("value", .str "y")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@id", .str "http://example.com/g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0100 : c_t0100.passes = true := by decide +kernel

/-- #t0101 "Do not expand [@graph, @id] container if value is a graph (multiple objects)" (0101-in.jsonld). -/
def c_t0101 : SuiteCase where
  id := "#t0101"
  input := "expand/0101-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("http://example.com/g1", .obj [("@graph", .obj [("value", .str "x")])]), ("http://example.com/g2", .obj [("@graph", .obj [("value", .str "y")])])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@id", .str "http://example.com/g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0101 : c_t0101.passes = true := by decide +kernel

/-- #t0102 "Expand @graph container if value is a graph (multiple objects)" (0102-in.jsonld). -/
def c_t0102 : SuiteCase where
  id := "#t0102"
  input := "expand/0102-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .str "@graph")])]), ("input", .obj [("@graph", .arr [.obj [("value", .str "x")], .obj [("value", .str "y")]])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])], .obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])]])
theorem t0102 : c_t0102.passes = true := by decide +kernel

/-- #t0103 "Expand @graph container if value is a graph (multiple graphs)" (0103-in.jsonld). -/
def c_t0103 : SuiteCase where
  id := "#t0103"
  input := "expand/0103-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .str "@graph")])]), ("input", .arr [.obj [("@graph", .obj [("value", .str "x")])], .obj [("@graph", .obj [("value", .str "y")])]])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])], .obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])]])
theorem t0103 : c_t0103.passes = true := by decide +kernel

/-- #t0104 "Creates an @graph container if value is a graph (mixed graph and object)" (0104-in.jsonld). -/
def c_t0104 : SuiteCase where
  id := "#t0104"
  input := "expand/0104-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .str "@graph")])]), ("input", .arr [.obj [("@graph", .obj [("value", .str "x")])], .obj [("value", .str "y")]])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])], .obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0104 : c_t0104.passes = true := by decide +kernel

/-- #t0105 "Do not expand [@graph, @index] container if value is a graph (mixed graph and object)" (0105-in.jsonld). -/
def c_t0105 : SuiteCase where
  id := "#t0105"
  input := "expand/0105-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("g1", .arr [.obj [("@graph", .obj [("value", .str "x")])], .obj [("value", .str "y")]]), ("g2", .arr [.obj [("@graph", .obj [("value", .str "a")])], .obj [("value", .str "b")]])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "a")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "b")]])]])]])]])
theorem t0105 : c_t0105.passes = true := by decide +kernel

/-- #t0106 "Do not expand [@graph, @id] container if value is a graph (mixed graph and object)" (0106-in.jsonld). -/
def c_t0106 : SuiteCase where
  id := "#t0106"
  input := "expand/0106-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("http://example.com/g1", .obj [("@graph", .obj [("value", .str "x")])]), ("http://example.com/g2", .obj [("@graph", .obj [("value", .str "y")])])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@id", .str "http://example.com/g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0106 : c_t0106.passes = true := by decide +kernel

/-- #t0107 "expand [@graph, @index] container (indexes with multiple objects)" (0107-in.jsonld). -/
def c_t0107 : SuiteCase where
  id := "#t0107"
  input := "expand/0107-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("g1", .arr [.obj [("value", .str "x")], .obj [("value", .str "y")]]), ("g2", .arr [.obj [("value", .str "a")], .obj [("value", .str "b")]])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "a")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "b")]])]])]])]])
theorem t0107 : c_t0107.passes = true := by decide +kernel

/-- #t0108 "expand [@graph, @id] container (multiple ids and objects)" (0108-in.jsonld). -/
def c_t0108 : SuiteCase where
  id := "#t0108"
  input := "expand/0108-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("http://example.com/g1", .arr [.obj [("value", .str "x")], .obj [("value", .str "y")]]), ("http://example.com/g2", .arr [.obj [("value", .str "a")], .obj [("value", .str "b")]])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])], .obj [("@id", .str "http://example.com/g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "a")]])]])], .obj [("@id", .str "http://example.com/g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "b")]])]])]])]])
theorem t0108 : c_t0108.passes = true := by decide +kernel

/-- #t0109 "IRI expansion of fragments including ':'" (0109-in.jsonld). -/
def c_t0109 : SuiteCase where
  id := "#t0109"
  input := "expand/0109-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "https://ex.org/"), ("u", .obj [("@id", .str "urn:u:"), ("@type", .str "@id")])]), ("u", .arr [.str "#Test", .str "#Test:2"])]
  expected := .output (.arr [.obj [("urn:u:", .arr [.obj [("@id", .str "https://ex.org/#Test")], .obj [("@id", .str "https://ex.org/#Test:2")]])]])
theorem t0109 : c_t0109.passes = true := by decide +kernel

/-- #t0110 "Various relative IRIs as properties with with relative @vocab" (0110-in.jsonld). -/
def c_t0110 : SuiteCase where
  id := "#t0110"
  input := "expand/0110-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example.com/some/deep/directory/and/file/"), ("@vocab", .str "/relative")]), ("@id", .str "relativePropertyIris"), ("link", .str "link"), ("#fragment-works", .str "#fragment-works"), ("?query=works", .str "?query=works"), ("./", .str "./"), ("../", .str "../"), ("../parent", .str "../parent"), ("../../parent-parent-eq-root", .str "../../parent-parent-eq-root"), ("../../../../../still-root", .str "../../../../../still-root"), ("../.././.././../../too-many-dots", .str "../.././.././../../too-many-dots"), ("/absolute", .str "/absolute"), ("//example.org/scheme-relative", .str "//example.org/scheme-relative")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/some/deep/directory/and/file/relativePropertyIris"), ("http://example.com/relative#fragment-works", .arr [.obj [("@value", .str "#fragment-works")]]), ("http://example.com/relative../", .arr [.obj [("@value", .str "../")]]), ("http://example.com/relative../../../../../still-root", .arr [.obj [("@value", .str "../../../../../still-root")]]), ("http://example.com/relative../.././.././../../too-many-dots", .arr [.obj [("@value", .str "../.././.././../../too-many-dots")]]), ("http://example.com/relative../../parent-parent-eq-root", .arr [.obj [("@value", .str "../../parent-parent-eq-root")]]), ("http://example.com/relative../parent", .arr [.obj [("@value", .str "../parent")]]), ("http://example.com/relative./", .arr [.obj [("@value", .str "./")]]), ("http://example.com/relative//example.org/scheme-relative", .arr [.obj [("@value", .str "//example.org/scheme-relative")]]), ("http://example.com/relative/absolute", .arr [.obj [("@value", .str "/absolute")]]), ("http://example.com/relative?query=works", .arr [.obj [("@value", .str "?query=works")]]), ("http://example.com/relativelink", .arr [.obj [("@value", .str "link")]])]])
theorem t0110 : c_t0110.passes = true := by decide +kernel

/-- #t0111 "Various relative IRIs as properties with with relative @vocab itself relative to an existing vocabulary base" (0111-in.jsonld). -/
def c_t0111 : SuiteCase where
  id := "#t0111"
  input := "expand/0111-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/some/deep/directory/and/file/"), ("@vocab", .str "http://example.com/vocabulary/")], .obj [("@vocab", .str "./rel2#")]]), ("@id", .str "relativePropertyIris"), ("link", .str "link"), ("#fragment-works", .str "#fragment-works"), ("?query=works", .str "?query=works"), ("./", .str "./"), ("../", .str "../"), ("../parent", .str "../parent"), ("../../parent-parent-eq-root", .str "../../parent-parent-eq-root"), ("../../../../../still-root", .str "../../../../../still-root"), ("../.././.././../../too-many-dots", .str "../.././.././../../too-many-dots"), ("/absolute", .str "/absolute"), ("//example.org/scheme-relative", .str "//example.org/scheme-relative")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/some/deep/directory/and/file/relativePropertyIris"), ("http://example.com/vocabulary/./rel2##fragment-works", .arr [.obj [("@value", .str "#fragment-works")]]), ("http://example.com/vocabulary/./rel2#../", .arr [.obj [("@value", .str "../")]]), ("http://example.com/vocabulary/./rel2#../../../../../still-root", .arr [.obj [("@value", .str "../../../../../still-root")]]), ("http://example.com/vocabulary/./rel2#../.././.././../../too-many-dots", .arr [.obj [("@value", .str "../.././.././../../too-many-dots")]]), ("http://example.com/vocabulary/./rel2#../../parent-parent-eq-root", .arr [.obj [("@value", .str "../../parent-parent-eq-root")]]), ("http://example.com/vocabulary/./rel2#../parent", .arr [.obj [("@value", .str "../parent")]]), ("http://example.com/vocabulary/./rel2#./", .arr [.obj [("@value", .str "./")]]), ("http://example.com/vocabulary/./rel2#//example.org/scheme-relative", .arr [.obj [("@value", .str "//example.org/scheme-relative")]]), ("http://example.com/vocabulary/./rel2#/absolute", .arr [.obj [("@value", .str "/absolute")]]), ("http://example.com/vocabulary/./rel2#?query=works", .arr [.obj [("@value", .str "?query=works")]]), ("http://example.com/vocabulary/./rel2#link", .arr [.obj [("@value", .str "link")]])]])
theorem t0111 : c_t0111.passes = true := by decide +kernel

/-- #t0112 "Various relative IRIs as properties with with relative @vocab relative to another relative vocabulary base" (0112-in.jsonld). -/
def c_t0112 : SuiteCase where
  id := "#t0112"
  input := "expand/0112-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.com/some/deep/directory/and/file/"), ("@vocab", .str "/rel1")], .obj [("@vocab", .str "./rel2#")]]), ("@id", .str "relativePropertyIris"), ("link", .str "link"), ("#fragment-works", .str "#fragment-works"), ("?query=works", .str "?query=works"), ("./", .str "./"), ("../", .str "../"), ("../parent", .str "../parent"), ("../../parent-parent-eq-root", .str "../../parent-parent-eq-root"), ("../../../../../still-root", .str "../../../../../still-root"), ("../.././.././../../too-many-dots", .str "../.././.././../../too-many-dots"), ("/absolute", .str "/absolute"), ("//example.org/scheme-relative", .str "//example.org/scheme-relative")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/some/deep/directory/and/file/relativePropertyIris"), ("http://example.com/rel1./rel2##fragment-works", .arr [.obj [("@value", .str "#fragment-works")]]), ("http://example.com/rel1./rel2#../", .arr [.obj [("@value", .str "../")]]), ("http://example.com/rel1./rel2#../../../../../still-root", .arr [.obj [("@value", .str "../../../../../still-root")]]), ("http://example.com/rel1./rel2#../.././.././../../too-many-dots", .arr [.obj [("@value", .str "../.././.././../../too-many-dots")]]), ("http://example.com/rel1./rel2#../../parent-parent-eq-root", .arr [.obj [("@value", .str "../../parent-parent-eq-root")]]), ("http://example.com/rel1./rel2#../parent", .arr [.obj [("@value", .str "../parent")]]), ("http://example.com/rel1./rel2#./", .arr [.obj [("@value", .str "./")]]), ("http://example.com/rel1./rel2#//example.org/scheme-relative", .arr [.obj [("@value", .str "//example.org/scheme-relative")]]), ("http://example.com/rel1./rel2#/absolute", .arr [.obj [("@value", .str "/absolute")]]), ("http://example.com/rel1./rel2#?query=works", .arr [.obj [("@value", .str "?query=works")]]), ("http://example.com/rel1./rel2#link", .arr [.obj [("@value", .str "link")]])]])
theorem t0112 : c_t0112.passes = true := by decide +kernel

/-- #t0113 "context with JavaScript Object property names" (0113-in.jsonld). -/
def c_t0113 : SuiteCase where
  id := "#t0113"
  input := "expand/0113-in.jsonld"
  inputDoc := .obj [("@context", .obj [("valueOf", .str "http://example.org/valueOf"), ("toString", .str "http://example.org/toString")]), ("valueOf", .str "first"), ("toString", .str "second")]
  expected := .output (.arr [.obj [("http://example.org/toString", .arr [.obj [("@value", .str "second")]]), ("http://example.org/valueOf", .arr [.obj [("@value", .str "first")]])]])
theorem t0113 : c_t0113.passes = true := by decide +kernel

/-- #t0114 "Expansion allows multiple properties expanding to @type" (0114-in.jsonld). -/
def c_t0114 : SuiteCase where
  id := "#t0114"
  input := "expand/0114-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("type1", .str "@type"), ("type2", .str "@type")]), ("type1", .str "Type1"), ("type2", .str "Type2")]
  expected := .output (.arr [.obj [("@type", .arr [.str "http://example.org/Type1", .str "http://example.org/Type2"])]])
theorem t0114 : c_t0114.passes = true := by decide +kernel

/-- #t0117 "A term starting with a colon can expand to a different IRI" (0117-in.jsonld). -/
def c_t0117 : SuiteCase where
  id := "#t0117"
  input := "expand/0117-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/vocab"), (":term", .obj [("@type", .str "@id")])]), (":term", .str "http://example.org/base")]
  expected := .output (.arr [.obj [("http://example.org/vocab:term", .arr [.obj [("@id", .str "http://example.org/base")]])]])
theorem t0117 : c_t0117.passes = true := by decide +kernel

/-- #t0118 "Expanding a value staring with a colon does not treat that value as an IRI" (0118-in.jsonld). -/
def c_t0118 : SuiteCase where
  id := "#t0118"
  input := "expand/0118-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://schema.org/")]), ("@id", .str "foo:bar-id"), ("@type", .str "foo:bar-type"), ("foo:bar", .str "is an absolute iri property"), ("term", .str "is schema.org/term"), (":fish", .str "is schema.org/:fish")]
  expected := .output (.arr [.obj [("@id", .str "foo:bar-id"), ("@type", .arr [.str "foo:bar-type"]), ("foo:bar", .arr [.obj [("@value", .str "is an absolute iri property")]]), ("http://schema.org/term", .arr [.obj [("@value", .str "is schema.org/term")]]), ("http://schema.org/:fish", .arr [.obj [("@value", .str "is schema.org/:fish")]])]])
theorem t0118 : c_t0118.passes = true := by decide +kernel

/-- #t0119 "Ignore some terms with @, allow others." (0119-in.jsonld). -/
def c_t0119 : SuiteCase where
  id := "#t0119"
  input := "expand/0119-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@", .str "http://example.org/vocab/at"), ("@foo.bar", .str "http://example.org/vocab/foo.bar"), ("@ignoreMe", .str "http://example.org/vocab/ignoreMe")]), ("@", .str "allowed"), ("@foo.bar", .str "allowed"), ("@ignoreMe", .str "ignored")]
  expected := .output (.arr [.obj [("http://example.org/vocab/at", .arr [.obj [("@value", .str "allowed")]]), ("http://example.org/vocab/foo.bar", .arr [.obj [("@value", .str "allowed")]])]])
theorem t0119 : c_t0119.passes = true := by decide +kernel

/-- #t0120 "Ignore some values of @id with @, allow others." (0120-in.jsonld). -/
def c_t0120 : SuiteCase where
  id := "#t0120"
  input := "expand/0120-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.orb/vocab/"), ("at", .obj [("@id", .str "@")]), ("foo.bar", .obj [("@id", .str "@foo.bar")]), ("ignoreMe", .obj [("@id", .str "@ignoreMe")])]), ("at", .str "allowed"), ("foo.bar", .str "allowed"), ("ignoreMe", .str "resolves to @vocab")]
  expected := .output (.arr [.obj [("http://example.orb/vocab/@", .arr [.obj [("@value", .str "allowed")]]), ("http://example.orb/vocab/@foo.bar", .arr [.obj [("@value", .str "allowed")]]), ("http://example.orb/vocab/ignoreMe", .arr [.obj [("@value", .str "resolves to @vocab")]])]])
theorem t0120 : c_t0120.passes = true := by decide +kernel

/-- #t0121 "Ignore some values of @reverse with @, allow others." (0121-in.jsonld). -/
def c_t0121 : SuiteCase where
  id := "#t0121"
  input := "expand/0121-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example.org/"), ("@vocab", .str "http://example.org/vocab/"), ("at", .obj [("@reverse", .str "@")]), ("foo.bar", .obj [("@reverse", .str "@foo.bar")])]), ("@id", .str "foo"), ("at", .obj [("@id", .str "allowed")]), ("foo.bar", .obj [("@id", .str "allowed")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/foo"), ("@reverse", .obj [("http://example.org/vocab/@", .arr [.obj [("@id", .str "http://example.org/allowed")]]), ("http://example.org/vocab/@foo.bar", .arr [.obj [("@id", .str "http://example.org/allowed")]])])]])
theorem t0121 : c_t0121.passes = true := by decide +kernel

/-- #t0122 "Ignore some IRIs when that start with @ when expanding." (0122-in.jsonld). -/
def c_t0122 : SuiteCase where
  id := "#t0122"
  input := "expand/0122-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example.org/")]), ("http://example.org/vocab/at", .obj [("@id", .str "@")]), ("http://example.org/vocab/foo.bar", .obj [("@id", .str "@foo.bar")]), ("http://example.org/vocab/ignoreme", .obj [("@id", .str "@ignoreMe")])]
  expected := .output (.arr [.obj [("http://example.org/vocab/at", .arr [.obj [("@id", .str "http://example.org/@")]]), ("http://example.org/vocab/foo.bar", .arr [.obj [("@id", .str "http://example.org/@foo.bar")]]), ("http://example.org/vocab/ignoreme", .arr [.obj [("@id", .null)]])]])
theorem t0122 : c_t0122.passes = true := by decide +kernel

/-- #t0123 "Value objects including invalid literal datatype IRIs are rejected" (0123-in.jsonld). -/
def c_t0123 : SuiteCase where
  id := "#t0123"
  input := "expand/0123-in.jsonld"
  inputDoc := .obj [("@id", .str "http://example.com/foo"), ("http://example.com/bar", .obj [("@value", .str "bar"), ("@type", .str "http://example.com/baz z")])]
  expected := .error "invalid typed value"
theorem t0123 : c_t0123.passes = true := by decide +kernel

/-- #t0124 "compact IRI as @vocab" (0124-in.jsonld). -/
def c_t0124 : SuiteCase where
  id := "#t0124"
  input := "expand/0124-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("ex", .obj [("@id", .str "http://example.org/"), ("@prefix", .bool true)])], .obj [("@vocab", .str "ex:ns/")]]), ("foo", .str "bar")]
  expected := .output (.arr [.obj [("http://example.org/ns/foo", .arr [.obj [("@value", .str "bar")]])]])
theorem t0124 : c_t0124.passes = true := by decide +kernel

/-- #t0125 "term as @vocab" (0125-in.jsonld). -/
def c_t0125 : SuiteCase where
  id := "#t0125"
  input := "expand/0125-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@version", .num ⟨11, -1⟩), ("ex", .obj [("@id", .str "http://example.org/"), ("@prefix", .bool true)])], .obj [("@vocab", .str "ex")]]), ("foo", .str "bar")]
  expected := .output (.arr [.obj [("http://example.org/foo", .arr [.obj [("@value", .str "bar")]])]])
theorem t0125 : c_t0125.passes = true := by decide +kernel

/-- #t0126 "A scoped context may include itself recursively (direct)" (0126-in.jsonld). -/
def c_t0126 : SuiteCase where
  id := "#t0126"
  input := "expand/0126-in.jsonld"
  inputDoc := .obj [("@context", .str "0126-context.jsonld"), ("@id", .str "ex:id"), ("prop", .obj [("value", .str "v")])]
  expected := .output (.arr [.obj [("@id", .str "ex:id"), ("ex:prop", .arr [.obj [("ex:value", .arr [.obj [("@value", .str "v")]])]])]])
  files := [("expand/0126-context.jsonld", .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("prop", .obj [("@id", .str "ex:prop"), ("@context", .str "0126-context.jsonld")]), ("value", .obj [("@id", .str "ex:value")])])])]
theorem t0126 : c_t0126.passes = true := by decide +kernel

/-- #t0127 "A scoped context may include itself recursively (indirect)" (0127-in.jsonld). -/
def c_t0127 : SuiteCase where
  id := "#t0127"
  input := "expand/0127-in.jsonld"
  inputDoc := .obj [("@context", .str "0127-context-1.jsonld"), ("@id", .str "ex:id"), ("prop", .obj [("value", .str "v")])]
  expected := .output (.arr [.obj [("@id", .str "ex:id"), ("ex:prop", .arr [.obj [("ex:value", .arr [.obj [("@value", .str "v")]])]])]])
  files := [("expand/0127-context-1.jsonld", .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("prop", .obj [("@id", .str "ex:prop"), ("@context", .str "0127-context-2.jsonld")]), ("value", .obj [("@id", .str "ex:value")])])]),
    ("expand/0127-context-2.jsonld", .obj [("@context", .str "0127-context-1.jsonld")])]
theorem t0127 : c_t0127.passes = true := by decide +kernel

/-- #t0128 "Two scoped context may include a shared context" (0128-in.jsonld). -/
def c_t0128 : SuiteCase where
  id := "#t0128"
  input := "expand/0128-in.jsonld"
  inputDoc := .obj [("@context", .arr [.str "0128-context-1.jsonld", .str "0128-context-2.jsonld"]), ("@id", .str "ex:id"), ("prop", .obj [("value", .str "v")])]
  expected := .output (.arr [.obj [("@id", .str "ex:id"), ("ex:prop", .arr [.obj [("ex:value", .arr [.obj [("@value", .str "v")]])]])]])
  files := [("expand/0128-context-1.jsonld", .obj [("@context", .str "0128-context-3.jsonld")]),
    ("expand/0128-context-2.jsonld", .obj [("@context", .str "0128-context-3.jsonld")]),
    ("expand/0128-context-3.jsonld", .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("prop", .obj [("@id", .str "ex:prop"), ("@context", .str "0128-context-3.jsonld")]), ("value", .obj [("@id", .str "ex:value")])])])]
theorem t0128 : c_t0128.passes = true := by decide +kernel

/-- #t0129 "Base without trailing slash, without path" (0129-in.jsonld). -/
def c_t0129 : SuiteCase where
  id := "#t0129"
  input := "expand/0129-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example")]), ("@id", .str "relative-iri"), ("http://prop", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "http://example/relative-iri"), ("http://prop", .arr [.obj [("@value", .str "value")]])]])
theorem t0129 : c_t0129.passes = true := by decide +kernel

/-- #t0130 "Base without trailing slash, with path" (0130-in.jsonld). -/
def c_t0130 : SuiteCase where
  id := "#t0130"
  input := "expand/0130-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example/base")]), ("@id", .str "relative-iri"), ("http://prop", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "http://example/relative-iri"), ("http://prop", .arr [.obj [("@value", .str "value")]])]])
theorem t0130 : c_t0130.passes = true := by decide +kernel

/-- #t0132 "@base does not expand property keys" (0132-in.jsonld). -/
def c_t0132 : SuiteCase where
  id := "#t0132"
  input := "expand/0132-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "https://example.org/vocab/base/")]), ("@id", .str "https://example.org/doc"), ("@type", .str "Thing"), ("name", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "https://example.org/doc"), ("@type", .arr [.str "https://example.org/vocab/base/Thing"])]])
theorem t0132 : c_t0132.passes = true := by decide +kernel

/-- #t0133 "String value with type mapping and default @language" (0133-in.jsonld). -/
def c_t0133 : SuiteCase where
  id := "#t0133"
  input := "expand/0133-in.jsonld"
  inputDoc := .obj [("@context", .obj [("typed", .obj [("@id", .str "https://example.org/typed"), ("@type", .str "https://example.com/dt")]), ("@language", .str "und")]), ("typed", .str "v")]
  expected := .output (.arr [.obj [("https://example.org/typed", .arr [.obj [("@type", .str "https://example.com/dt"), ("@value", .str "v")]])]])
theorem t0133 : c_t0133.passes = true := by decide +kernel

/-- #tc001 "adding new term" (c001-in.jsonld). -/
def c_tc001 : SuiteCase where
  id := "#tc001"
  input := "expand/c001-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example/"), ("foo", .obj [("@context", .obj [("bar", .str "http://example.org/bar")])])]), ("foo", .obj [("bar", .str "baz")])]
  expected := .output (.arr [.obj [("http://example/foo", .arr [.obj [("http://example.org/bar", .arr [.obj [("@value", .str "baz")]])]])]])
theorem tc001 : c_tc001.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
