import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteB

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #t0034 "Multiple properties expanding to the same IRI" (0034-in.jsonld). -/
def c_t0034 : SuiteCase where
  id := "#t0034"
  input := "expand/0034-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/vocab/"), ("colliding", .str "http://example.com/vocab/collidingTerm")]), ("@id", .str "http://example.com/IriCollissions"), ("colliding", .arr [.str "value 1", .num ⟨2, 0⟩]), ("collidingTerm", .arr [.num ⟨3, 0⟩, .str "four"]), ("http://example.com/vocab/collidingTerm", .num ⟨5, 0⟩)]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/IriCollissions"), ("http://example.com/vocab/collidingTerm", .arr [.obj [("@value", .str "value 1")], .obj [("@value", .num ⟨2, 0⟩)], .obj [("@value", .num ⟨3, 0⟩)], .obj [("@value", .str "four")], .obj [("@value", .num ⟨5, 0⟩)]])]])
theorem t0034 : c_t0034.passes = true := by decide +kernel

/-- #t0035 "Language maps with @vocab, default language, and colliding property" (0035-in.jsonld). -/
def c_t0035 : SuiteCase where
  id := "#t0035"
  input := "expand/0035-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.com/vocab/"), ("@language", .str "it"), ("label", .obj [("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .str "The Queen"), ("de", .arr [.str "Die Königin", .str "Ihre Majestät"])]), ("http://example.com/vocab/label", .arr [.str "Il re", .obj [("@value", .str "The king"), ("@language", .str "en")]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "Il re"), ("@language", .str "it")], .obj [("@value", .str "The king"), ("@language", .str "en")], .obj [("@value", .str "Die Königin"), ("@language", .str "de")], .obj [("@value", .str "Ihre Majestät"), ("@language", .str "de")], .obj [("@value", .str "The Queen"), ("@language", .str "en")]])]])
theorem t0035 : c_t0035.passes = true := by decide +kernel

/-- #t0036 "Expanding @index" (0036-in.jsonld). -/
def c_t0036 : SuiteCase where
  id := "#t0036"
  input := "expand/0036-in.jsonld"
  inputDoc := .obj [("@context", .obj [("property", .str "http://example.com/property"), ("indexContainer", .obj [("@id", .str "http://example.com/container"), ("@container", .str "@index")])]), ("@id", .str "http://example.org/indexTest"), ("indexContainer", .obj [("A", .arr [.obj [("@id", .str "http://example.org/nodeWithoutIndexA")], .obj [("@id", .str "http://example.org/nodeWithIndexA"), ("@index", .str "this overrides the 'A' index from the container")], .num ⟨1, 0⟩, .bool true, .bool false, .null, .str "simple string A", .obj [("@value", .str "typed literal A"), ("@type", .str "http://example.org/type")], .obj [("@value", .str "language-tagged string A"), ("@language", .str "en")]]), ("B", .str "simple string B"), ("C", .arr [.obj [("@id", .str "http://example.org/nodeWithoutIndexC")], .obj [("@id", .str "http://example.org/nodeWithIndexC"), ("@index", .str "this overrides the 'C' index from the container")], .num ⟨3, 0⟩, .bool true, .bool false, .null, .str "simple string C", .obj [("@value", .str "typed literal C"), ("@type", .str "http://example.org/type")], .obj [("@value", .str "language-tagged string C"), ("@language", .str "en")]])]), ("property", .arr [.obj [("@id", .str "http://example.org/nodeWithoutIndexProp")], .obj [("@id", .str "http://example.org/nodeWithIndexProp"), ("@index", .str "prop")], .obj [("@value", .num ⟨3, 0⟩), ("@index", .str "prop")], .obj [("@value", .bool true), ("@index", .str "prop")], .obj [("@value", .bool false), ("@index", .str "prop")], .obj [("@value", .null), ("@index", .str "prop")], .str "simple string no index", .obj [("@value", .str "typed literal Prop"), ("@type", .str "http://example.org/type"), ("@index", .str "prop")], .obj [("@value", .str "language-tagged string Prop"), ("@language", .str "en"), ("@index", .str "prop")]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/indexTest"), ("http://example.com/container", .arr [.obj [("@id", .str "http://example.org/nodeWithoutIndexA"), ("@index", .str "A")], .obj [("@id", .str "http://example.org/nodeWithIndexA"), ("@index", .str "this overrides the 'A' index from the container")], .obj [("@value", .num ⟨1, 0⟩), ("@index", .str "A")], .obj [("@value", .bool true), ("@index", .str "A")], .obj [("@value", .bool false), ("@index", .str "A")], .obj [("@value", .str "simple string A"), ("@index", .str "A")], .obj [("@value", .str "typed literal A"), ("@type", .str "http://example.org/type"), ("@index", .str "A")], .obj [("@value", .str "language-tagged string A"), ("@language", .str "en"), ("@index", .str "A")], .obj [("@value", .str "simple string B"), ("@index", .str "B")], .obj [("@id", .str "http://example.org/nodeWithoutIndexC"), ("@index", .str "C")], .obj [("@id", .str "http://example.org/nodeWithIndexC"), ("@index", .str "this overrides the 'C' index from the container")], .obj [("@value", .num ⟨3, 0⟩), ("@index", .str "C")], .obj [("@value", .bool true), ("@index", .str "C")], .obj [("@value", .bool false), ("@index", .str "C")], .obj [("@value", .str "simple string C"), ("@index", .str "C")], .obj [("@value", .str "typed literal C"), ("@type", .str "http://example.org/type"), ("@index", .str "C")], .obj [("@value", .str "language-tagged string C"), ("@language", .str "en"), ("@index", .str "C")]]), ("http://example.com/property", .arr [.obj [("@id", .str "http://example.org/nodeWithoutIndexProp")], .obj [("@id", .str "http://example.org/nodeWithIndexProp"), ("@index", .str "prop")], .obj [("@value", .num ⟨3, 0⟩), ("@index", .str "prop")], .obj [("@value", .bool true), ("@index", .str "prop")], .obj [("@value", .bool false), ("@index", .str "prop")], .obj [("@value", .str "simple string no index")], .obj [("@value", .str "typed literal Prop"), ("@type", .str "http://example.org/type"), ("@index", .str "prop")], .obj [("@value", .str "language-tagged string Prop"), ("@language", .str "en"), ("@index", .str "prop")]])]])
theorem t0036 : c_t0036.passes = true := by decide +kernel

/-- #t0037 "Expanding @reverse" (0037-in.jsonld). -/
def c_t0037 : SuiteCase where
  id := "#t0037"
  input := "expand/0037-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name")]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0037 : c_t0037.passes = true := by decide +kernel

/-- #t0039 "Using terms in a reverse-maps" (0039-in.jsonld). -/
def c_t0039 : SuiteCase where
  id := "#t0039"
  input := "expand/0039-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("knows", .str "http://xmlns.com/foaf/0.1/knows")]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("@reverse", .obj [("knows", .obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0039 : c_t0039.passes = true := by decide +kernel

/-- #t0040 "language and index expansion on non-objects" (0040-in.jsonld). -/
def c_t0040 : SuiteCase where
  id := "#t0040"
  input := "expand/0040-in.jsonld"
  inputDoc := .obj [("@context", .obj [("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")]), ("indexes", .obj [("@id", .str "vocab:index"), ("@container", .str "@index")])]), ("@id", .str "http://example.com/queen"), ("label", .arr [.str "The Queen"]), ("indexes", .arr [.str "No", .str "indexes", .obj [("@id", .str "asTheValueIsntAnObject")]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/queen"), ("http://example.com/vocab/label", .arr [.obj [("@value", .str "The Queen")]]), ("http://example.com/vocab/index", .arr [.obj [("@value", .str "No")], .obj [("@value", .str "indexes")], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/asTheValueIsntAnObject")]])]])
theorem t0040 : c_t0040.passes = true := by decide +kernel

/-- #t0041 "@language: null" (0041-in.jsonld). -/
def c_t0041 : SuiteCase where
  id := "#t0041"
  input := "expand/0041-in.jsonld"
  inputDoc := .obj [("@context", .obj [("property", .str "http://example.com/property"), ("nested", .str "http://example.com/nested"), ("@language", .str "en")]), ("property", .str "this is English"), ("nested", .obj [("@context", .obj [("@language", .null)]), ("property", .str "and this is a plain string")])]
  expected := .output (.arr [.obj [("http://example.com/property", .arr [.obj [("@value", .str "this is English"), ("@language", .str "en")]]), ("http://example.com/nested", .arr [.obj [("http://example.com/property", .arr [.obj [("@value", .str "and this is a plain string")]])]])]])
theorem t0041 : c_t0041.passes = true := by decide +kernel

/-- #t0042 "Reverse properties" (0042-in.jsonld). -/
def c_t0042 : SuiteCase where
  id := "#t0042"
  input := "expand/0042-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("isKnownBy", .obj [("@reverse", .str "http://xmlns.com/foaf/0.1/knows")])]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("isKnownBy", .obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0042 : c_t0042.passes = true := by decide +kernel

/-- #t0043 "Using reverse properties inside a @reverse-container" (0043-in.jsonld). -/
def c_t0043 : SuiteCase where
  id := "#t0043"
  input := "expand/0043-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("isKnownBy", .obj [("@reverse", .str "http://xmlns.com/foaf/0.1/knows")])]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("@reverse", .obj [("isKnownBy", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")], .obj [("@id", .str "http://example.com/people/gregg"), ("name", .str "Gregg Kellogg")]])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])], .obj [("@id", .str "http://example.com/people/gregg"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Gregg Kellogg")]])]]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0043 : c_t0043.passes = true := by decide +kernel

/-- #t0044 "Index maps with language mappings" (0044-in.jsonld). -/
def c_t0044 : SuiteCase where
  id := "#t0044"
  input := "expand/0044-in.jsonld"
  inputDoc := .obj [("@context", .obj [("property", .obj [("@id", .str "http://example.com/vocab/property"), ("@language", .str "de")]), ("indexMap", .obj [("@id", .str "http://example.com/vocab/indexMap"), ("@language", .str "en"), ("@container", .str "@index")])]), ("@id", .str "http://example.com/node"), ("property", .arr [.obj [("@id", .str "http://example.com/propertyValueNode"), ("indexMap", .obj [("expands to english string", .str "simple string")])], .str "einfacher String"])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/node"), ("http://example.com/vocab/property", .arr [.obj [("@id", .str "http://example.com/propertyValueNode"), ("http://example.com/vocab/indexMap", .arr [.obj [("@value", .str "simple string"), ("@language", .str "en"), ("@index", .str "expands to english string")]])], .obj [("@value", .str "einfacher String"), ("@language", .str "de")]])]])
theorem t0044 : c_t0044.passes = true := by decide +kernel

/-- #t0045 "Top-level value objects" (0045-in.jsonld). -/
def c_t0045 : SuiteCase where
  id := "#t0045"
  input := "expand/0045-in.jsonld"
  inputDoc := .obj [("@value", .str "free-floating value")]
  expected := .output (.arr [])
theorem t0045 : c_t0045.passes = true := by decide +kernel

/-- #t0046 "Free-floating nodes" (0046-in.jsonld). -/
def c_t0046 : SuiteCase where
  id := "#t0046"
  input := "expand/0046-in.jsonld"
  inputDoc := .obj [("@graph", .arr [.obj [("@id", .str "http://example.com/free-floating-node")], .obj [("@value", .str "free-floating value object")], .obj [("@value", .str "free-floating value language-tagged string"), ("@language", .str "en")], .obj [("@value", .str "free-floating value typed value"), ("@type", .str "http://example.com/type")], .str "free-floating plain string", .bool true, .bool false, .null, .num ⟨1, 0⟩, .num ⟨15, -1⟩])]
  expected := .output (.arr [])
theorem t0046 : c_t0046.passes = true := by decide +kernel

/-- #t0047 "Free-floating values in sets and free-floating lists" (0047-in.jsonld). -/
def c_t0047 : SuiteCase where
  id := "#t0047"
  input := "expand/0047-in.jsonld"
  inputDoc := .obj [("@context", .obj [("property", .str "http://example.com/property")]), ("@graph", .arr [.obj [("@set", .arr [.str "free-floating strings in set objects are removed", .obj [("@id", .str "http://example.com/free-floating-node")], .obj [("@id", .str "http://example.com/node"), ("property", .str "nodes with properties are not removed")]])], .obj [("@list", .arr [.str "lists are removed even though they represent an invisible linked structure, they have no real meaning", .obj [("@id", .str "http://example.com/node-in-free-floating-list"), ("property", .str "everything inside a free-floating list is removed with the list; also nodes with properties")]])]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/node"), ("http://example.com/property", .arr [.obj [("@value", .str "nodes with properties are not removed")]])]])
theorem t0047 : c_t0047.passes = true := by decide +kernel

/-- #t0048 "Terms are ignored in @id" (0048-in.jsonld). -/
def c_t0048 : SuiteCase where
  id := "#t0048"
  input := "expand/0048-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .str "http://example.com/terms-are-not-considered-in-id"), ("compact-iris", .str "http://example.com/compact-iris#"), ("property", .str "http://example.com/property"), ("@vocab", .str "http://example.org/vocab-is-not-considered-for-id")]), ("@id", .str "term"), ("property", .arr [.obj [("@id", .str "compact-iris:are-considered"), ("property", .str "@id supports the following values: relative, absolute, and compact IRIs")], .obj [("@id", .str "../parent-node"), ("property", .str "relative IRIs get resolved against the document's base IRI")]])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/term"), ("http://example.com/property", .arr [.obj [("@id", .str "http://example.com/compact-iris#are-considered"), ("http://example.com/property", .arr [.obj [("@value", .str "@id supports the following values: relative, absolute, and compact IRIs")]])], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/parent-node"), ("http://example.com/property", .arr [.obj [("@value", .str "relative IRIs get resolved against the document's base IRI")]])]])]])
theorem t0048 : c_t0048.passes = true := by decide +kernel

/-- #t0049 "String values of reverse properties" (0049-in.jsonld). -/
def c_t0049 : SuiteCase where
  id := "#t0049"
  input := "expand/0049-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("isKnownBy", .obj [("@reverse", .str "http://xmlns.com/foaf/0.1/knows"), ("@type", .str "@id")])]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("isKnownBy", .arr [.str "http://example.com/people/dave", .str "http://example.com/people/gregg"])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave")], .obj [("@id", .str "http://example.com/people/gregg")]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0049 : c_t0049.passes = true := by decide +kernel

/-- #t0050 "Term definitions with prefix separate from prefix definitions" (0050-in.jsonld). -/
def c_t0050 : SuiteCase where
  id := "#t0050"
  input := "expand/0050-in.jsonld"
  inputDoc := .obj [("@context", .obj [("issue", .obj [("@id", .str "http://example.com/issue/"), ("@type", .str "@id")]), ("issue:raisedBy", .obj [("@container", .str "@set")])]), ("issue", .str "/issue/1"), ("issue:raisedBy", .str "Markus")]
  expected := .output (.arr [.obj [("http://example.com/issue/", .arr [.obj [("@id", .str "https://w3c.github.io/issue/1")]]), ("http://example.com/issue/raisedBy", .arr [.obj [("@value", .str "Markus")]])]])
theorem t0050 : c_t0050.passes = true := by decide +kernel

/-- #t0051 "Expansion of keyword aliases in term definitions" (0051-in.jsonld). -/
def c_t0051 : SuiteCase where
  id := "#t0051"
  input := "expand/0051-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("id", .str "@id")], .obj [("url", .str "id")]]), ("url", .str "/issue/1"), ("http://example.com/property", .str "ok")]
  expected := .output (.arr [.obj [("http://example.com/property", .arr [.obj [("@value", .str "ok")]]), ("@id", .str "https://w3c.github.io/issue/1")]])
theorem t0051 : c_t0051.passes = true := by decide +kernel

/-- #t0052 "@vocab-relative IRIs in term definitions" (0052-in.jsonld). -/
def c_t0052 : SuiteCase where
  id := "#t0052"
  input := "expand/0052-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("property", .str "vocabRelativeProperty")]), ("property", .str "must expand to http://example.org/vocabRelativeProperty"), ("http://example.org/property", .str "ok")]
  expected := .output (.arr [.obj [("http://example.org/property", .arr [.obj [("@value", .str "ok")]]), ("http://example.org/vocabRelativeProperty", .arr [.obj [("@value", .str "must expand to http://example.org/vocabRelativeProperty")]])]])
theorem t0052 : c_t0052.passes = true := by decide +kernel

/-- #t0053 "Expand absolute IRI with @type: @vocab" (0053-in.jsonld). -/
def c_t0053 : SuiteCase where
  id := "#t0053"
  input := "expand/0053-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example.org/term"), ("@type", .str "@vocab")])]), ("term", .str "http://example.org/enum")]
  expected := .output (.arr [.obj [("http://example.org/term", .arr [.obj [("@id", .str "http://example.org/enum")]])]])
theorem t0053 : c_t0053.passes = true := by decide +kernel

/-- #t0054 "Expand term with @type: @vocab" (0054-in.jsonld). -/
def c_t0054 : SuiteCase where
  id := "#t0054"
  input := "expand/0054-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example.org/term"), ("@type", .str "@vocab")]), ("enum", .obj [("@id", .str "http://example.org/enum")])]), ("term", .str "enum")]
  expected := .output (.arr [.obj [("http://example.org/term", .arr [.obj [("@id", .str "http://example.org/enum")]])]])
theorem t0054 : c_t0054.passes = true := by decide +kernel

/-- #t0055 "Expand @vocab-relative term with @type: @vocab" (0055-in.jsonld). -/
def c_t0055 : SuiteCase where
  id := "#t0055"
  input := "expand/0055-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("term", .obj [("@id", .str "http://example.org/term"), ("@type", .str "@vocab")])]), ("term", .str "enum")]
  expected := .output (.arr [.obj [("http://example.org/term", .arr [.obj [("@id", .str "http://example.org/enum")]])]])
theorem t0055 : c_t0055.passes = true := by decide +kernel

/-- #t0056 "Use terms with @type: @vocab but not with @type: @id" (0056-in.jsonld). -/
def c_t0056 : SuiteCase where
  id := "#t0056"
  input := "expand/0056-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("homepage", .obj [("@id", .str "http://xmlns.com/foaf/0.1/homepage"), ("@type", .str "@vocab")]), ("link", .obj [("@id", .str "http://example.com/link"), ("@type", .str "@id")]), ("MarkusHomepage", .str "http://www.markus-lanthaler.com/"), ("relative-iri", .str "http://example.com/error-if-this-is-used-for-link")]), ("@id", .str "http://me.markus-lanthaler.com/"), ("name", .str "Markus Lanthaler"), ("homepage", .str "MarkusHomepage"), ("link", .str "relative-iri")]
  expected := .output (.arr [.obj [("@id", .str "http://me.markus-lanthaler.com/"), ("http://xmlns.com/foaf/0.1/homepage", .arr [.obj [("@id", .str "http://www.markus-lanthaler.com/")]]), ("http://example.com/link", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/relative-iri")]]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0056 : c_t0056.passes = true := by decide +kernel

/-- #t0057 "Expand relative IRI with @type: @vocab" (0057-in.jsonld). -/
def c_t0057 : SuiteCase where
  id := "#t0057"
  input := "expand/0057-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example.org/term"), ("@type", .str "@vocab")])]), ("term", .str "not-a-term-thus-a-relative-IRI")]
  expected := .output (.arr [.obj [("http://example.org/term", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/not-a-term-thus-a-relative-IRI")]])]])
theorem t0057 : c_t0057.passes = true := by decide +kernel

/-- #t0058 "Expand compact IRI with @type: @vocab" (0058-in.jsonld). -/
def c_t0058 : SuiteCase where
  id := "#t0058"
  input := "expand/0058-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example.org/term"), ("@type", .str "@vocab")]), ("prefix", .str "http://example.com/vocab#")]), ("term", .str "prefix:suffix")]
  expected := .output (.arr [.obj [("http://example.org/term", .arr [.obj [("@id", .str "http://example.com/vocab#suffix")]])]])
theorem t0058 : c_t0058.passes = true := by decide +kernel

/-- #t0059 "Reset @vocab by setting it to null" (0059-in.jsonld). -/
def c_t0059 : SuiteCase where
  id := "#t0059"
  input := "expand/0059-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/vocab#")]), ("@id", .str "example-with-vocab"), ("@type", .str "vocab-prefixed"), ("property", .str "property expanded using @vocab"), ("embed", .obj [("@context", .obj [("@vocab", .null)]), ("@id", .str "example-vocab-reset"), ("@type", .str "document-relative"), ("property", .str "@vocab reset, property will be dropped")])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/example-with-vocab"), ("@type", .arr [.str "http://example.org/vocab#vocab-prefixed"]), ("http://example.org/vocab#embed", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/example-vocab-reset"), ("@type", .arr [.str "https://w3c.github.io/json-ld-api/tests/expand/document-relative"])]]), ("http://example.org/vocab#property", .arr [.obj [("@value", .str "property expanded using @vocab")]])]])
theorem t0059 : c_t0059.passes = true := by decide +kernel

/-- #t0060 "Overwrite document base with @base and reset it again" (0060-in.jsonld). -/
def c_t0060 : SuiteCase where
  id := "#t0060"
  input := "expand/0060-in.jsonld"
  inputDoc := .obj [("@context", .obj [("property", .str "http://example.com/vocab#property")]), ("@id", .str "../document-relative"), ("@type", .str "#document-relative"), ("property", .obj [("@context", .obj [("@base", .str "http://example.org/test/")]), ("@id", .str "../document-base-overwritten"), ("@type", .str "#document-base-overwritten"), ("property", .arr [.obj [("@context", .null), ("@id", .str "../document-relative"), ("@type", .str "#document-relative"), ("property", .str "context completely reset, drops property")], .obj [("@context", .obj [("@base", .null)]), ("@id", .str "../document-relative"), ("@type", .str "#document-relative"), ("property", .str "only @base is cleared")]])])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/document-relative"), ("@type", .arr [.str "https://w3c.github.io/json-ld-api/tests/expand/0060-in.jsonld#document-relative"]), ("http://example.com/vocab#property", .arr [.obj [("@id", .str "http://example.org/document-base-overwritten"), ("@type", .arr [.str "http://example.org/test/#document-base-overwritten"]), ("http://example.com/vocab#property", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/document-relative"), ("@type", .arr [.str "https://w3c.github.io/json-ld-api/tests/expand/0060-in.jsonld#document-relative"])], .obj [("@id", .str "../document-relative"), ("@type", .arr [.str "#document-relative"]), ("http://example.com/vocab#property", .arr [.obj [("@value", .str "only @base is cleared")]])]])]])]])
theorem t0060 : c_t0060.passes = true := by decide +kernel

/-- #t0061 "Coercing native types to arbitrary datatypes" (0061-in.jsonld). -/
def c_t0061 : SuiteCase where
  id := "#t0061"
  input := "expand/0061-in.jsonld"
  inputDoc := .obj [("@context", .obj [("property", .obj [("@id", .str "http://example.com/property"), ("@type", .str "http://example.com/datatype")])]), ("property", .arr [.num ⟨1, 0⟩, .bool true, .bool false, .num ⟨51, -1⟩])]
  expected := .output (.arr [.obj [("http://example.com/property", .arr [.obj [("@value", .num ⟨1, 0⟩), ("@type", .str "http://example.com/datatype")], .obj [("@value", .bool true), ("@type", .str "http://example.com/datatype")], .obj [("@value", .bool false), ("@type", .str "http://example.com/datatype")], .obj [("@value", .num ⟨51, -1⟩), ("@type", .str "http://example.com/datatype")]])]])
theorem t0061 : c_t0061.passes = true := by decide +kernel

/-- #t0062 "Various relative IRIs with with @base" (0062-in.jsonld). -/
def c_t0062 : SuiteCase where
  id := "#t0062"
  input := "expand/0062-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example.com/some/deep/directory/and/file#with-a-fragment"), ("links", .obj [("@id", .str "http://www.example.com/link"), ("@type", .str "@id"), ("@container", .str "@list")])]), ("@id", .str "relativeIris"), ("@type", .arr [.str "link", .str "#fragment-works", .str "?query=works", .str "./", .str "../", .str "../parent", .str "../../parent-parent-eq-root", .str "../../../../../still-root", .str "../.././.././../../too-many-dots", .str "/absolute", .str "//example.org/scheme-relative"]), ("links", .arr [.str "link", .str "#fragment-works", .str "?query=works", .str "./", .str "../", .str "../parent", .str "../../parent-parent-eq-root", .str "./../../../../../still-root", .str "../.././.././../../too-many-dots", .str "/absolute", .str "//example.org/scheme-relative", .str "//example.org/../scheme-relative", .str "//example.org/.././useless/../../scheme-relative"])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/some/deep/directory/and/relativeIris"), ("@type", .arr [.str "http://example.com/some/deep/directory/and/link", .str "http://example.com/some/deep/directory/and/file#fragment-works", .str "http://example.com/some/deep/directory/and/file?query=works", .str "http://example.com/some/deep/directory/and/", .str "http://example.com/some/deep/directory/", .str "http://example.com/some/deep/directory/parent", .str "http://example.com/some/deep/parent-parent-eq-root", .str "http://example.com/still-root", .str "http://example.com/too-many-dots", .str "http://example.com/absolute", .str "http://example.org/scheme-relative"]), ("http://www.example.com/link", .arr [.obj [("@list", .arr [.obj [("@id", .str "http://example.com/some/deep/directory/and/link")], .obj [("@id", .str "http://example.com/some/deep/directory/and/file#fragment-works")], .obj [("@id", .str "http://example.com/some/deep/directory/and/file?query=works")], .obj [("@id", .str "http://example.com/some/deep/directory/and/")], .obj [("@id", .str "http://example.com/some/deep/directory/")], .obj [("@id", .str "http://example.com/some/deep/directory/parent")], .obj [("@id", .str "http://example.com/some/deep/parent-parent-eq-root")], .obj [("@id", .str "http://example.com/still-root")], .obj [("@id", .str "http://example.com/too-many-dots")], .obj [("@id", .str "http://example.com/absolute")], .obj [("@id", .str "http://example.org/scheme-relative")], .obj [("@id", .str "http://example.org/scheme-relative")], .obj [("@id", .str "http://example.org/scheme-relative")]])]])]])
theorem t0062 : c_t0062.passes = true := by decide +kernel

/-- #t0063 "Reverse property and index container" (0063-in.jsonld). -/
def c_t0063 : SuiteCase where
  id := "#t0063"
  input := "expand/0063-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("isKnownBy", .obj [("@reverse", .str "http://xmlns.com/foaf/0.1/knows"), ("@container", .str "@index")])]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("isKnownBy", .obj [("Dave", .obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")]), ("Gregg", .obj [("@id", .str "http://example.com/people/gregg"), ("name", .str "Gregg Kellogg")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("@index", .str "Dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])], .obj [("@id", .str "http://example.com/people/gregg"), ("@index", .str "Gregg"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Gregg Kellogg")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0063 : c_t0063.passes = true := by decide +kernel

/-- #t0064 "bnode values of reverse properties" (0064-in.jsonld). -/
def c_t0064 : SuiteCase where
  id := "#t0064"
  input := "expand/0064-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("isKnownBy", .obj [("@reverse", .str "http://xmlns.com/foaf/0.1/knows")])]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("isKnownBy", .arr [.obj [("name", .str "Dave Longley")], .obj [("name", .str "Gregg Kellogg")]])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])], .obj [("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Gregg Kellogg")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0064 : c_t0064.passes = true := by decide +kernel

/-- #t0065 "Drop unmapped keys in reverse map" (0065-in.jsonld). -/
def c_t0065 : SuiteCase where
  id := "#t0065"
  input := "expand/0065-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("knows", .str "http://xmlns.com/foaf/0.1/knows")]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("@reverse", .obj [("knows", .obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")]), ("relative-iri", .obj [("@id", .str "relative-node"), ("name", .str "Keys that are not mapped to an IRI in a reverse-map are dropped")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0065 : c_t0065.passes = true := by decide +kernel

/-- #t0066 "Reverse-map keys with @vocab" (0066-in.jsonld). -/
def c_t0066 : SuiteCase where
  id := "#t0066"
  input := "expand/0066-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name"), ("knows", .str "http://xmlns.com/foaf/0.1/knows"), ("@vocab", .str "http://example.com/vocab/")]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("@reverse", .obj [("knows", .obj [("@id", .str "http://example.com/people/dave"), ("name", .str "Dave Longley")]), ("noTerm", .obj [("@id", .str "relative-node"), ("name", .str "Compact keys using @vocab")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/people/markus"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .arr [.obj [("@id", .str "http://example.com/people/dave"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Dave Longley")]])]]), ("http://example.com/vocab/noTerm", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/relative-node"), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Compact keys using @vocab")]])]])]), ("http://xmlns.com/foaf/0.1/name", .arr [.obj [("@value", .str "Markus Lanthaler")]])]])
theorem t0066 : c_t0066.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
