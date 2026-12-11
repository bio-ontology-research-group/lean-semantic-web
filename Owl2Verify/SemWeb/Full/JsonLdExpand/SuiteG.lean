import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteG

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #ter11 "Invalid term definition" (er11-in.jsonld). -/
def c_ter11 : SuiteCase where
  id := "#ter11"
  input := "expand/er11-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .bool true)]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid term definition"
theorem ter11 : c_ter11.passes = true := by decide +kernel

/-- #ter12 "Invalid type mapping (not a string)" (er12-in.jsonld). -/
def c_ter12 : SuiteCase where
  id := "#ter12"
  input := "expand/er12-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@type", .bool true)])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid type mapping"
theorem ter12 : c_ter12.passes = true := by decide +kernel

/-- #ter13 "Invalid type mapping (not absolute IRI)" (er13-in.jsonld). -/
def c_ter13 : SuiteCase where
  id := "#ter13"
  input := "expand/er13-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@type", .str "_:not-an-iri")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid type mapping"
theorem ter13 : c_ter13.passes = true := by decide +kernel

/-- #ter14 "Invalid reverse property (contains @id)" (er14-in.jsonld). -/
def c_ter14 : SuiteCase where
  id := "#ter14"
  input := "expand/er14-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@reverse", .str "http://example/reverse")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid reverse property"
theorem ter14 : c_ter14.passes = true := by decide +kernel

/-- #ter15 "Invalid IRI mapping (@reverse not a string)" (er15-in.jsonld). -/
def c_ter15 : SuiteCase where
  id := "#ter15"
  input := "expand/er15-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@reverse", .bool true)])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid IRI mapping"
theorem ter15 : c_ter15.passes = true := by decide +kernel

/-- #ter17 "Invalid reverse property (invalid @container)" (er17-in.jsonld). -/
def c_ter17 : SuiteCase where
  id := "#ter17"
  input := "expand/er17-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@reverse", .str "http://example/reverse"), ("@container", .str "@list")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid reverse property"
theorem ter17 : c_ter17.passes = true := by decide +kernel

/-- #ter18 "Invalid IRI mapping (@id not a string)" (er18-in.jsonld). -/
def c_ter18 : SuiteCase where
  id := "#ter18"
  input := "expand/er18-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .bool true)])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid IRI mapping"
theorem ter18 : c_ter18.passes = true := by decide +kernel

/-- #ter19 "Invalid keyword alias (@context)" (er19-in.jsonld). -/
def c_ter19 : SuiteCase where
  id := "#ter19"
  input := "expand/er19-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "@context")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid keyword alias"
theorem ter19 : c_ter19.passes = true := by decide +kernel

/-- #ter20 "Invalid IRI mapping (no vocab mapping)" (er20-in.jsonld). -/
def c_ter20 : SuiteCase where
  id := "#ter20"
  input := "expand/er20-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@container", .str "@set")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid IRI mapping"
theorem ter20 : c_ter20.passes = true := by decide +kernel

/-- #ter21 "Invalid container mapping" (er21-in.jsonld). -/
def c_ter21 : SuiteCase where
  id := "#ter21"
  input := "expand/er21-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@container", .str "@id")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid container mapping"
  processingMode := .jsonLd10
theorem ter21 : c_ter21.passes = true := by decide +kernel

/-- #ter22 "Invalid language mapping" (er22-in.jsonld). -/
def c_ter22 : SuiteCase where
  id := "#ter22"
  input := "expand/er22-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@language", .bool true)])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid language mapping"
theorem ter22 : c_ter22.passes = true := by decide +kernel

/-- #ter23 "Invalid IRI mapping (relative IRI in @type)" (er23-in.jsonld). -/
def c_ter23 : SuiteCase where
  id := "#ter23"
  input := "expand/er23-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@id", .str "http://example/term"), ("@type", .str "relative/iri")])]), ("@id", .str "http://example/test#example")]
  expected := .error "invalid type mapping"
theorem ter23 : c_ter23.passes = true := by decide +kernel

/-- #ter25 "Invalid reverse property map" (er25-in.jsonld). -/
def c_ter25 : SuiteCase where
  id := "#ter25"
  input := "expand/er25-in.jsonld"
  inputDoc := .obj [("@id", .str "http://example/foo"), ("@reverse", .obj [("@id", .str "http://example/bar")])]
  expected := .error "invalid reverse property map"
theorem ter25 : c_ter25.passes = true := by decide +kernel

/-- #ter26 "Colliding keywords" (er26-in.jsonld). -/
def c_ter26 : SuiteCase where
  id := "#ter26"
  input := "expand/er26-in.jsonld"
  inputDoc := .obj [("@context", .obj [("id", .str "@id"), ("ID", .str "@id")]), ("id", .str "http://example/foo"), ("ID", .str "http://example/bar")]
  expected := .error "colliding keywords"
theorem ter26 : c_ter26.passes = true := by decide +kernel

/-- #ter27 "Invalid @id value" (er27-in.jsonld). -/
def c_ter27 : SuiteCase where
  id := "#ter27"
  input := "expand/er27-in.jsonld"
  inputDoc := .obj [("@id", .bool true)]
  expected := .error "invalid @id value"
theorem ter27 : c_ter27.passes = true := by decide +kernel

/-- #ter28 "Invalid type value" (er28-in.jsonld). -/
def c_ter28 : SuiteCase where
  id := "#ter28"
  input := "expand/er28-in.jsonld"
  inputDoc := .obj [("@type", .bool true)]
  expected := .error "invalid type value"
theorem ter28 : c_ter28.passes = true := by decide +kernel

/-- #ter29 "Invalid value object value" (er29-in.jsonld). -/
def c_ter29 : SuiteCase where
  id := "#ter29"
  input := "expand/er29-in.jsonld"
  inputDoc := .obj [("http://example/prop", .obj [("@value", .arr [.str "foo"])])]
  expected := .error "invalid value object value"
theorem ter29 : c_ter29.passes = true := by decide +kernel

/-- #ter30 "Invalid language-tagged string" (er30-in.jsonld). -/
def c_ter30 : SuiteCase where
  id := "#ter30"
  input := "expand/er30-in.jsonld"
  inputDoc := .obj [("http://example/prop", .obj [("@value", .str "foo"), ("@language", .bool true)])]
  expected := .error "invalid language-tagged string"
theorem ter30 : c_ter30.passes = true := by decide +kernel

/-- #ter31 "Invalid @index value" (er31-in.jsonld). -/
def c_ter31 : SuiteCase where
  id := "#ter31"
  input := "expand/er31-in.jsonld"
  inputDoc := .obj [("http://example.com/vocab/indexMap", .obj [("@value", .str "simple string"), ("@language", .str "en"), ("@index", .bool true)])]
  expected := .error "invalid @index value"
theorem ter31 : c_ter31.passes = true := by decide +kernel

/-- #ter33 "Invalid @reverse value" (er33-in.jsonld). -/
def c_ter33 : SuiteCase where
  id := "#ter33"
  input := "expand/er33-in.jsonld"
  inputDoc := .obj [("http://example/prop", .obj [("@reverse", .bool true)])]
  expected := .error "invalid @reverse value"
theorem ter33 : c_ter33.passes = true := by decide +kernel

/-- #ter34 "Invalid reverse property value (in @reverse)" (er34-in.jsonld). -/
def c_ter34 : SuiteCase where
  id := "#ter34"
  input := "expand/er34-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://xmlns.com/foaf/0.1/name")]), ("@id", .str "http://example.com/people/markus"), ("name", .str "Markus Lanthaler"), ("@reverse", .obj [("http://xmlns.com/foaf/0.1/knows", .str "Dave Longley")])]
  expected := .error "invalid reverse property value"
theorem ter34 : c_ter34.passes = true := by decide +kernel

/-- #ter35 "Invalid language map value" (er35-in.jsonld). -/
def c_ter35 : SuiteCase where
  id := "#ter35"
  input := "expand/er35-in.jsonld"
  inputDoc := .obj [("@context", .obj [("vocab", .str "http://example.com/vocab/"), ("label", .obj [("@id", .str "vocab:label"), ("@container", .str "@language")])]), ("@id", .str "http://example.com/queen"), ("label", .obj [("en", .bool true)])]
  expected := .error "invalid language map value"
theorem ter35 : c_ter35.passes = true := by decide +kernel

/-- #ter36 "Invalid reverse property value (through coercion)" (er36-in.jsonld). -/
def c_ter36 : SuiteCase where
  id := "#ter36"
  input := "expand/er36-in.jsonld"
  inputDoc := .obj [("@context", .obj [("term", .obj [("@reverse", .str "http://example/reverse")])]), ("@id", .str "http://example/foo"), ("term", .obj [("@list", .arr [.str "http://example/bar"])])]
  expected := .error "invalid reverse property value"
theorem ter36 : c_ter36.passes = true := by decide +kernel

/-- #ter37 "Invalid value object (unexpected keyword)" (er37-in.jsonld). -/
def c_ter37 : SuiteCase where
  id := "#ter37"
  input := "expand/er37-in.jsonld"
  inputDoc := .obj [("http://example/foo", .obj [("@value", .str "bar"), ("@id", .str "http://example/baz")])]
  expected := .error "invalid value object"
theorem ter37 : c_ter37.passes = true := by decide +kernel

/-- #ter38 "Invalid value object (@type and @language)" (er38-in.jsonld). -/
def c_ter38 : SuiteCase where
  id := "#ter38"
  input := "expand/er38-in.jsonld"
  inputDoc := .obj [("http://example/foo", .obj [("@value", .str "bar"), ("@language", .str "en"), ("@type", .str "http://example/type")])]
  expected := .error "invalid value object"
theorem ter38 : c_ter38.passes = true := by decide +kernel

/-- #ter39 "Invalid language-tagged value" (er39-in.jsonld). -/
def c_ter39 : SuiteCase where
  id := "#ter39"
  input := "expand/er39-in.jsonld"
  inputDoc := .obj [("http://example/foo", .obj [("@value", .bool true), ("@language", .str "en")])]
  expected := .error "invalid language-tagged value"
theorem ter39 : c_ter39.passes = true := by decide +kernel

/-- #ter40 "Invalid typed value" (er40-in.jsonld). -/
def c_ter40 : SuiteCase where
  id := "#ter40"
  input := "expand/er40-in.jsonld"
  inputDoc := .obj [("http://example/foo", .obj [("@value", .str "bar"), ("@type", .str "_:dt")])]
  expected := .error "invalid typed value"
theorem ter40 : c_ter40.passes = true := by decide +kernel

/-- #ter41 "Invalid set or list object" (er41-in.jsonld). -/
def c_ter41 : SuiteCase where
  id := "#ter41"
  input := "expand/er41-in.jsonld"
  inputDoc := .obj [("http://example/prop", .obj [("@list", .arr [.str "foo"]), ("@id", .str "http://example/bar")])]
  expected := .error "invalid set or list object"
theorem ter41 : c_ter41.passes = true := by decide +kernel

/-- #ter42 "Keywords may not be redefined in 1.0" (er42-in.jsonld). -/
def c_ter42 : SuiteCase where
  id := "#ter42"
  input := "expand/er42-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@type", .obj [("@container", .str "@set")])]), ("@type", .str "http://example.org/type")]
  expected := .error "keyword redefinition"
  processingMode := .jsonLd10
theorem ter42 : c_ter42.passes = true := by decide +kernel

/-- #ter43 "Term definition with @id: @type" (er43-in.jsonld). -/
def c_ter43 : SuiteCase where
  id := "#ter43"
  input := "expand/er43-in.jsonld"
  inputDoc := .obj [("@context", .obj [("http://www.w3.org/1999/02/22-rdf-syntax-ns#type", .obj [("@id", .str "@type"), ("@type", .str "@id")])]), ("@graph", .arr [.obj [("@id", .str "http://example.com/a"), ("http://www.w3.org/1999/02/22-rdf-syntax-ns#type", .str "http://example.com/b")], .obj [("@id", .str "http://example.com/c"), ("http://www.w3.org/1999/02/22-rdf-syntax-ns#type", .arr [.str "http://example.com/d", .str "http://example.com/e"])], .obj [("@id", .str "http://example.com/f"), ("http://www.w3.org/1999/02/22-rdf-syntax-ns#type", .str "http://example.com/g")]])]
  expected := .error "invalid IRI mapping"
theorem ter43 : c_ter43.passes = true := by decide +kernel

/-- #ter44 "Redefine terms looking like compact IRIs" (er44-in.jsonld). -/
def c_ter44 : SuiteCase where
  id := "#ter44"
  input := "expand/er44-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("v", .str "http://example.com/vocab#"), ("v:term", .str "v:somethingElse"), ("v:termId", .obj [("@id", .str "v:somethingElseId")])]]), ("v:term", .str "value of v:term"), ("v:termId", .str "value of v:termId")]
  expected := .error "invalid IRI mapping"
theorem ter44 : c_ter44.passes = true := by decide +kernel

/-- #ter48 "Invalid term as relative IRI" (er48-in.jsonld). -/
def c_ter48 : SuiteCase where
  id := "#ter48"
  input := "expand/er48-in.jsonld"
  inputDoc := .obj [("@context", .obj [("./something", .str "http://example.com/vocab#somethingElse")]), ("./something", .str "something")]
  expected := .error "invalid IRI mapping"
theorem ter48 : c_ter48.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
