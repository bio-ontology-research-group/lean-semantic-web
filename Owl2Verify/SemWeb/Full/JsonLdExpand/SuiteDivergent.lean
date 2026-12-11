import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteDivergent

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  The cases below are the ones where the Recommendation text read literally does NOT give
  the expected result; each is discussed in the coverage file (Observations O27-O29).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #t0131 "Reverse term with property based indexed container" (0131-in.jsonld). -/
def c_t0131 : SuiteCase where
  id := "#t0131"
  input := "expand/0131-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "https://example.org/"), ("@vocab", .str "https://example.net/ns#"), ("rdf", .str "http://www.w3.org/1999/02/22-rdf-syntax-ns#"), ("statement", .obj [("@reverse", .str "rdf:subject"), ("@container", .str "@index"), ("@index", .str "predicate")]), ("predicate", .obj [("@id", .str "rdf:predicate"), ("@type", .str "@vocab")]), ("term", .obj [("@id", .str "rdf:object"), ("@type", .str "@vocab")]), ("addedIn", .obj [("@type", .str "@id")])]), ("@id", .str "item/1"), ("statement", .obj [("rdf:type", .obj [("term", .str "A"), ("addedIn", .str "v1")])])]
  expected := .output (.arr [.obj [("@id", .str "https://example.org/item/1"), ("@reverse", .obj [("http://www.w3.org/1999/02/22-rdf-syntax-ns#subject", .arr [.obj [("https://example.net/ns#addedIn", .arr [.obj [("@id", .str "https://example.org/v1")]]), ("http://www.w3.org/1999/02/22-rdf-syntax-ns#object", .arr [.obj [("@id", .str "https://example.net/ns#A")]]), ("http://www.w3.org/1999/02/22-rdf-syntax-ns#predicate", .arr [.obj [("@id", .str "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")]])]])])]])
theorem t0131_differs : c_t0131.passes = false := by decide +kernel

/-- #tc037 "property-scoped contexts which are alias of @nest" (c037-in.jsonld). -/
def c_tc037 : SuiteCase where
  id := "#tc037"
  input := "expand/c037-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/"), ("nest", .obj [("@id", .str "@nest"), ("@context", .obj [("@vocab", .str "http://example.org/nest/")])])]), ("nest", .obj [("property", .str "should be in /nest")])]
  expected := .output (.arr [.obj [("http://example.org/nest/property", .arr [.obj [("@value", .str "should be in /nest")]])]])
theorem tc037_differs : c_tc037.passes = false := by decide +kernel

/-- #tc038 "Bibframe example (poor-mans inferrence)" (c038-in.jsonld). -/
def c_tc038 : SuiteCase where
  id := "#tc038"
  input := "expand/c038-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@base", .str "http://example.org/base/"), ("@vocab", .str "http://purl.org/dc/terms/"), ("bibo", .str "http://purl.org/ontology/bibo/"), ("Print", .str "bibo:Book"), ("name", .str "http://www.w3.org/2000/01/rdf-schema#label"), ("instanceOf", .str "@nest"), ("contributionByRole", .obj [("@id", .str "@nest"), ("@context", .obj [("agent", .str "@nest"), ("aut", .str "creator")])]), ("provisionActivityByType", .obj [("@id", .str "@nest"), ("@context", .obj [("Publication", .obj [("@id", .str "@nest"), ("@context", .obj [("date", .str "published"), ("agent", .str "publisher")])])])]), ("identifiedByType", .obj [("@id", .str "@nest"), ("@context", .obj [("Isbn", .obj [("@id", .str "@nest")]), ("value", .str "bibo:isbn")])])]), ("@id", .str "book/one"), ("@type", .str "Print"), ("instanceOf", .obj [("contributionByRole", .obj [("aut", .obj [("agent", .obj [("name", .str "Some Body")])])])]), ("identifiedByType", .obj [("Isbn", .obj [("value", .str "1234567890")])]), ("provisionActivityByType", .obj [("Publication", .obj [("date", .str "1999"), ("agent", .obj [("name", .str "PubCorp")])])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/base/book/one"), ("@type", .arr [.str "http://purl.org/ontology/bibo/Book"]), ("http://purl.org/dc/terms/creator", .arr [.obj [("http://www.w3.org/2000/01/rdf-schema#label", .arr [.obj [("@value", .str "Some Body")]])]]), ("http://purl.org/ontology/bibo/isbn", .arr [.obj [("@value", .str "1234567890")]]), ("http://purl.org/dc/terms/published", .arr [.obj [("@value", .str "1999")]]), ("http://purl.org/dc/terms/publisher", .arr [.obj [("http://www.w3.org/2000/01/rdf-schema#label", .arr [.obj [("@value", .str "PubCorp")]])]])]])
theorem tc038_differs : c_tc038.passes = false := by decide +kernel

/-- #tin07 "Error if @included value is a string" (in07-in.jsonld). -/
def c_tin07 : SuiteCase where
  id := "#tin07"
  input := "expand/in07-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("@included", .str "string")]
  expected := .error "invalid @included value"
theorem tin07_differs : c_tin07.passes = false := by decide +kernel

/-- #tin08 "Error if @included value is a value object" (in08-in.jsonld). -/
def c_tin08 : SuiteCase where
  id := "#tin08"
  input := "expand/in08-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("@included", .obj [("@value", .str "value")])]
  expected := .error "invalid @included value"
theorem tin08_differs : c_tin08.passes = false := by decide +kernel

/-- #tin09 "Error if @included value is a list object" (in09-in.jsonld). -/
def c_tin09 : SuiteCase where
  id := "#tin09"
  input := "expand/in09-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("@vocab", .str "http://example.org/")]), ("@included", .obj [("@list", .arr [.str "value"])])]
  expected := .error "invalid @included value"
theorem tin09_differs : c_tin09.passes = false := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
