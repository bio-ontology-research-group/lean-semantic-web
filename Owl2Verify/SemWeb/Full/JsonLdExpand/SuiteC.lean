import Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.SuiteC

  Part of the transcription of the official JSON-LD 1.1 expansion test suite
  (https://w3c.github.io/json-ld-api/tests/expand-manifest.jsonld, repository snapshot of
  11 December 2026).  Each case is transcribed from the input, expected-output and context
  files into the internal representation; see `Suite` for the harness and the comparison.
  Each theorem states that the translation of the Recommendation reproduces the expected
  result (output document up to JSON-LD object comparison, or the expected error code).
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand.Suite

/-- #t0067 "prefix://suffix not a compact IRI" (0067-in.jsonld). -/
def c_t0067 : SuiteCase where
  id := "#t0067"
  input := "expand/0067-in.jsonld"
  inputDoc := .obj [("@context", .obj [("http", .str "http://example.com/this-prefix-would-overwrite-all-http-iris")]), ("@id", .str "http://example.org/node1"), ("@type", .str "http://example.org/type"), ("http://example.org/property", .str "all these IRIs remain unchanged because they are interpreted as absolute IRIs")]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/node1"), ("@type", .arr [.str "http://example.org/type"]), ("http://example.org/property", .arr [.obj [("@value", .str "all these IRIs remain unchanged because they are interpreted as absolute IRIs")]])]])
theorem t0067 : c_t0067.passes = true := by decide +kernel

/-- #t0068 "_:suffix values are not a compact IRI" (0068-in.jsonld). -/
def c_t0068 : SuiteCase where
  id := "#t0068"
  input := "expand/0068-in.jsonld"
  inputDoc := .obj [("@context", .obj [("_", .str "http://example.com/this-prefix-would-overwrite-all-blank-node-identifiers")]), ("@id", .str "_:node1"), ("@type", .str "_:type"), ("_:property", .str "all these IRIs remain unchanged because they are interpreted as blank node identifiers")]
  expected := .output (.arr [.obj [("@id", .str "_:node1"), ("@type", .arr [.str "_:type"]), ("_:property", .arr [.obj [("@value", .str "all these IRIs remain unchanged because they are interpreted as blank node identifiers")]])]])
theorem t0068 : c_t0068.passes = true := by decide +kernel

/-- #t0069 "Compact IRI as term with type mapping" (0069-in.jsonld). -/
def c_t0069 : SuiteCase where
  id := "#t0069"
  input := "expand/0069-in.jsonld"
  inputDoc := .obj [("@context", .obj [("rdfs", .str "http://www.w3.org/2000/01/rdf-schema#"), ("rdfs:subClassOf", .obj [("@id", .str "rdfs:subClassOf"), ("@type", .str "@id")])]), ("@id", .str "http://example.com/vocab#class"), ("@type", .str "rdfs:Class"), ("rdfs:subClassOf", .str "http://example.com/vocab#someOtherClass")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/vocab#class"), ("@type", .arr [.str "http://www.w3.org/2000/01/rdf-schema#Class"]), ("http://www.w3.org/2000/01/rdf-schema#subClassOf", .arr [.obj [("@id", .str "http://example.com/vocab#someOtherClass")]])]])
theorem t0069 : c_t0069.passes = true := by decide +kernel

/-- #t0070 "Compact IRI as term defined using equivalent compact IRI" (0070-in.jsonld). -/
def c_t0070 : SuiteCase where
  id := "#t0070"
  input := "expand/0070-in.jsonld"
  inputDoc := .obj [("@context", .obj [("prefix", .str "http://www.example.org/vocab#"), ("prefix:foo", .str "prefix:foo")]), ("@id", .str "http://example.com/vocab#id"), ("@type", .str "prefix:Class"), ("prefix:foo", .str "bar")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/vocab#id"), ("@type", .arr [.str "http://www.example.org/vocab#Class"]), ("http://www.example.org/vocab#foo", .arr [.obj [("@value", .str "bar")]])]])
theorem t0070 : c_t0070.passes = true := by decide +kernel

/-- #t0072 "Redefine term using @vocab, not itself" (0072-in.jsonld). -/
def c_t0072 : SuiteCase where
  id := "#t0072"
  input := "expand/0072-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("v", .str "http://example.com/vocab#"), ("term", .str "v:somethingElse")], .obj [("@vocab", .str "http://example.com/anotherVocab#"), ("term", .str "term")]]), ("term", .str "value of term")]
  expected := .output (.arr [.obj [("http://example.com/anotherVocab#term", .arr [.obj [("@value", .str "value of term")]])]])
theorem t0072 : c_t0072.passes = true := by decide +kernel

/-- #t0073 "@context not first property" (0073-in.jsonld). -/
def c_t0073 : SuiteCase where
  id := "#t0073"
  input := "expand/0073-in.jsonld"
  inputDoc := .obj [("@id", .str "ex:node1"), ("owl:sameAs", .obj [("@id", .str "ex:node2"), ("rdfs:label", .str "Node 2"), ("link", .str "ex:node3"), ("@context", .obj [("rdfs", .str "http://www.w3.org/2000/01/rdf-schema#")])]), ("@context", .obj [("ex", .str "http://example.org/"), ("owl", .str "http://www.w3.org/2002/07/owl#"), ("link", .obj [("@id", .str "ex:link"), ("@type", .str "@id")])])]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/node1"), ("http://www.w3.org/2002/07/owl#sameAs", .arr [.obj [("@id", .str "http://example.org/node2"), ("http://example.org/link", .arr [.obj [("@id", .str "http://example.org/node3")]]), ("http://www.w3.org/2000/01/rdf-schema#label", .arr [.obj [("@value", .str "Node 2")]])]])]])
theorem t0073 : c_t0073.passes = true := by decide +kernel

/-- #t0074 "@id not first property" (0074-in.jsonld). -/
def c_t0074 : SuiteCase where
  id := "#t0074"
  input := "expand/0074-in.jsonld"
  inputDoc := .obj [("@context", .obj [("ex", .str "http://example.org/"), ("owl", .str "http://www.w3.org/2002/07/owl#"), ("link", .obj [("@id", .str "ex:link"), ("@type", .str "@id")])]), ("owl:sameAs", .obj [("@context", .obj [("rdfs", .str "http://www.w3.org/2000/01/rdf-schema#")]), ("rdfs:label", .str "Node 2"), ("link", .str "ex:node3"), ("@id", .str "ex:node2")]), ("@id", .str "ex:node1")]
  expected := .output (.arr [.obj [("@id", .str "http://example.org/node1"), ("http://www.w3.org/2002/07/owl#sameAs", .arr [.obj [("@id", .str "http://example.org/node2"), ("http://example.org/link", .arr [.obj [("@id", .str "http://example.org/node3")]]), ("http://www.w3.org/2000/01/rdf-schema#label", .arr [.obj [("@value", .str "Node 2")]])]])]])
theorem t0074 : c_t0074.passes = true := by decide +kernel

/-- #t0075 "@vocab as blank node identifier" (0075-in.jsonld). -/
def c_t0075 : SuiteCase where
  id := "#t0075"
  input := "expand/0075-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "_:")]), ("@id", .str "ex:node1"), ("b1", .str "blank node property 1"), ("b2", .str "blank node property 1")]
  expected := .output (.arr [.obj [("@id", .str "ex:node1"), ("_:b1", .arr [.obj [("@value", .str "blank node property 1")]]), ("_:b2", .arr [.obj [("@value", .str "blank node property 1")]])]])
  processingMode := .jsonLd10
theorem t0075 : c_t0075.passes = true := by decide +kernel

/-- #t0076 "base option overrides document location" (0076-in.jsonld). -/
def c_t0076 : SuiteCase where
  id := "#t0076"
  input := "expand/0076-in.jsonld"
  inputDoc := .obj [("@id", .str "relative-iri"), ("http://prop", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "http://example/base/relative-iri"), ("http://prop", .arr [.obj [("@value", .str "value")]])]])
  base := some "http://example/base/"
theorem t0076 : c_t0076.passes = true := by decide +kernel

/-- #t0077 "expandContext option" (0077-in.jsonld). -/
def c_t0077 : SuiteCase where
  id := "#t0077"
  input := "expand/0077-in.jsonld"
  inputDoc := .obj [("@id", .str "http://example.com/id1"), ("@type", .str "t1"), ("term1", .str "v1"), ("term2", .obj [("@value", .str "v2"), ("@type", .str "t2")]), ("term3", .obj [("@value", .str "v3"), ("@language", .str "en")]), ("term4", .num ⟨4, 0⟩), ("term5", .arr [.num ⟨50, 0⟩, .num ⟨51, 0⟩])]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/id1"), ("@type", .arr [.str "http://example.com/t1"]), ("http://example.com/term1", .arr [.obj [("@value", .str "v1")]]), ("http://example.com/term2", .arr [.obj [("@value", .str "v2"), ("@type", .str "http://example.com/t2")]]), ("http://example.com/term3", .arr [.obj [("@value", .str "v3"), ("@language", .str "en")]]), ("http://example.com/term4", .arr [.obj [("@value", .num ⟨4, 0⟩)]]), ("http://example.com/term5", .arr [.obj [("@value", .num ⟨50, 0⟩)], .obj [("@value", .num ⟨51, 0⟩)]])]])
  files := [("expand/0077-context.jsonld", .obj [("@context", .obj [("t1", .str "http://example.com/t1"), ("t2", .str "http://example.com/t2"), ("term1", .str "http://example.com/term1"), ("term2", .str "http://example.com/term2"), ("term3", .str "http://example.com/term3"), ("term4", .str "http://example.com/term4"), ("term5", .str "http://example.com/term5")])])]
  expandContext := some "expand/0077-context.jsonld"
theorem t0077 : c_t0077.passes = true := by decide +kernel

/-- #t0078 "multiple reverse properties" (0078-in.jsonld). -/
def c_t0078 : SuiteCase where
  id := "#t0078"
  input := "expand/0078-in.jsonld"
  inputDoc := .obj [("@context", .obj [("name", .str "http://example.com/vocab#name"), ("children", .obj [("@reverse", .str "http://example.com/vocab#parent")]), ("pets", .obj [("@reverse", .str "http://example.com/vocab#owner")])]), ("@id", .str "#homer"), ("name", .str "Homer"), ("children", .arr [.obj [("@id", .str "#bart"), ("name", .str "Bart")], .obj [("@id", .str "#lisa"), ("name", .str "Lisa")]]), ("pets", .arr [.obj [("@id", .str "#snowball-ii"), ("name", .str "Snowball II")], .obj [("@id", .str "#santas-little-helper"), ("name", .str "Santa's Little Helper")]])]
  expected := .output (.arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0078-in.jsonld#homer"), ("@reverse", .obj [("http://example.com/vocab#parent", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0078-in.jsonld#bart"), ("http://example.com/vocab#name", .arr [.obj [("@value", .str "Bart")]])], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0078-in.jsonld#lisa"), ("http://example.com/vocab#name", .arr [.obj [("@value", .str "Lisa")]])]]), ("http://example.com/vocab#owner", .arr [.obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0078-in.jsonld#snowball-ii"), ("http://example.com/vocab#name", .arr [.obj [("@value", .str "Snowball II")]])], .obj [("@id", .str "https://w3c.github.io/json-ld-api/tests/expand/0078-in.jsonld#santas-little-helper"), ("http://example.com/vocab#name", .arr [.obj [("@value", .str "Santa's Little Helper")]])]])]), ("http://example.com/vocab#name", .arr [.obj [("@value", .str "Homer")]])]])
theorem t0078 : c_t0078.passes = true := by decide +kernel

/-- #t0079 "expand @graph container" (0079-in.jsonld). -/
def c_t0079 : SuiteCase where
  id := "#t0079"
  input := "expand/0079-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("input", .obj [("@id", .str "foo:input"), ("@container", .str "@graph")]), ("value", .str "foo:value")]), ("input", .obj [("value", .str "x")])]
  expected := .output (.arr [.obj [("foo:input", .arr [.obj [("@graph", .arr [.obj [("foo:value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0079 : c_t0079.passes = true := by decide +kernel

/-- #t0080 "expand [@graph, @set] container" (0080-in.jsonld). -/
def c_t0080 : SuiteCase where
  id := "#t0080"
  input := "expand/0080-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("input", .obj [("@id", .str "foo:input"), ("@container", .arr [.str "@graph", .str "@set"])]), ("value", .str "foo:value")]), ("input", .arr [.obj [("value", .str "x")]])]
  expected := .output (.arr [.obj [("foo:input", .arr [.obj [("@graph", .arr [.obj [("foo:value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0080 : c_t0080.passes = true := by decide +kernel

/-- #t0081 "Creates an @graph container if value is a graph" (0081-in.jsonld). -/
def c_t0081 : SuiteCase where
  id := "#t0081"
  input := "expand/0081-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .str "@graph")])]), ("input", .obj [("@graph", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])]])
theorem t0081 : c_t0081.passes = true := by decide +kernel

/-- #t0082 "expand [@graph, @index] container" (0082-in.jsonld). -/
def c_t0082 : SuiteCase where
  id := "#t0082"
  input := "expand/0082-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("g1", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0082 : c_t0082.passes = true := by decide +kernel

/-- #t0083 "expand [@graph, @index, @set] container" (0083-in.jsonld). -/
def c_t0083 : SuiteCase where
  id := "#t0083"
  input := "expand/0083-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index", .str "@set"])])]), ("input", .obj [("g1", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0083 : c_t0083.passes = true := by decide +kernel

/-- #t0084 "Do not expand [@graph, @index] container if value is a graph" (0084-in.jsonld). -/
def c_t0084 : SuiteCase where
  id := "#t0084"
  input := "expand/0084-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("g1", .obj [("@graph", .obj [("value", .str "x")])])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0084 : c_t0084.passes = true := by decide +kernel

/-- #t0085 "expand [@graph, @id] container" (0085-in.jsonld). -/
def c_t0085 : SuiteCase where
  id := "#t0085"
  input := "expand/0085-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("http://example.com/g1", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0085 : c_t0085.passes = true := by decide +kernel

/-- #t0086 "expand [@graph, @id, @set] container" (0086-in.jsonld). -/
def c_t0086 : SuiteCase where
  id := "#t0086"
  input := "expand/0086-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id", .str "@set"])])]), ("input", .obj [("http://example.com/g1", .obj [("value", .str "x")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0086 : c_t0086.passes = true := by decide +kernel

/-- #t0087 "Do not expand [@graph, @id] container if value is a graph" (0087-in.jsonld). -/
def c_t0087 : SuiteCase where
  id := "#t0087"
  input := "expand/0087-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("http://example.com/g1", .obj [("@graph", .obj [("value", .str "x")])])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])]])
theorem t0087 : c_t0087.passes = true := by decide +kernel

/-- #t0088 "Do not expand native values to IRIs" (0088-in.jsonld). -/
def c_t0088 : SuiteCase where
  id := "#t0088"
  input := "expand/0088-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("@base", .str "http://example.com/"), ("coerceId", .obj [("@type", .str "@id")]), ("coerceVocab", .obj [("@type", .str "@vocab")])]), ("coerceDefault", .arr [.str "string", .bool true, .bool false, .num ⟨0, 0⟩, .num ⟨1, 0⟩]), ("coerceId", .arr [.str "string", .bool true, .bool false, .num ⟨0, 0⟩, .num ⟨1, 0⟩]), ("coerceVocab", .arr [.str "string", .bool true, .bool false, .num ⟨0, 0⟩, .num ⟨1, 0⟩])]
  expected := .output (.arr [.obj [("http://example.org/coerceDefault", .arr [.obj [("@value", .str "string")], .obj [("@value", .bool true)], .obj [("@value", .bool false)], .obj [("@value", .num ⟨0, 0⟩)], .obj [("@value", .num ⟨1, 0⟩)]]), ("http://example.org/coerceId", .arr [.obj [("@id", .str "http://example.com/string")], .obj [("@value", .bool true)], .obj [("@value", .bool false)], .obj [("@value", .num ⟨0, 0⟩)], .obj [("@value", .num ⟨1, 0⟩)]]), ("http://example.org/coerceVocab", .arr [.obj [("@id", .str "http://example.org/string")], .obj [("@value", .bool true)], .obj [("@value", .bool false)], .obj [("@value", .num ⟨0, 0⟩)], .obj [("@value", .num ⟨1, 0⟩)]])]])
theorem t0088 : c_t0088.passes = true := by decide +kernel

/-- #t0089 "empty @base applied to the base option" (0089-in.jsonld). -/
def c_t0089 : SuiteCase where
  id := "#t0089"
  input := "expand/0089-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "")]), ("@id", .str "relative-iri"), ("http://prop", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "http://example/base/relative-iri"), ("http://prop", .arr [.obj [("@value", .str "value")]])]])
  base := some "http://example/base/"
theorem t0089 : c_t0089.passes = true := by decide +kernel

/-- #t0090 "relative @base overrides base option and document location" (0090-in.jsonld). -/
def c_t0090 : SuiteCase where
  id := "#t0090"
  input := "expand/0090-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "..")]), ("@id", .str "relative-iri"), ("http://prop", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "http://example/relative-iri"), ("http://prop", .arr [.obj [("@value", .str "value")]])]])
  base := some "http://example/base/"
theorem t0090 : c_t0090.passes = true := by decide +kernel

/-- #t0091 "relative and absolute @base overrides base option and document location" (0091-in.jsonld). -/
def c_t0091 : SuiteCase where
  id := "#t0091"
  input := "expand/0091-in.jsonld"
  inputDoc := .obj [("@context", .arr [.obj [("@base", .str "http://foo.bar/./baz/")], .obj [("@base", .str "example/")]]), ("@id", .str "relative-iri"), ("http://prop", .str "value")]
  expected := .output (.arr [.obj [("@id", .str "http://foo.bar/baz/example/relative-iri"), ("http://prop", .arr [.obj [("@value", .str "value")]])]])
  base := some "http://example/base/"
theorem t0091 : c_t0091.passes = true := by decide +kernel

/-- #t0092 "Various relative IRIs as properties with with @vocab: ''" (0092-in.jsonld). -/
def c_t0092 : SuiteCase where
  id := "#t0092"
  input := "expand/0092-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@base", .str "http://example.com/some/deep/directory/and/file/"), ("@vocab", .str "")]), ("@id", .str "relativePropertyIris"), ("link", .str "link"), ("#fragment-works", .str "#fragment-works"), ("?query=works", .str "?query=works"), ("./", .str "./"), ("../", .str "../"), ("../parent", .str "../parent"), ("../../parent-parent-eq-root", .str "../../parent-parent-eq-root"), ("../../../../../still-root", .str "../../../../../still-root"), ("../.././.././../../too-many-dots", .str "../.././.././../../too-many-dots"), ("/absolute", .str "/absolute"), ("//example.org/scheme-relative", .str "//example.org/scheme-relative")]
  expected := .output (.arr [.obj [("@id", .str "http://example.com/some/deep/directory/and/file/relativePropertyIris"), ("http://example.com/some/deep/directory/and/file/#fragment-works", .arr [.obj [("@value", .str "#fragment-works")]]), ("http://example.com/some/deep/directory/and/file/../", .arr [.obj [("@value", .str "../")]]), ("http://example.com/some/deep/directory/and/file/../../../../../still-root", .arr [.obj [("@value", .str "../../../../../still-root")]]), ("http://example.com/some/deep/directory/and/file/../.././.././../../too-many-dots", .arr [.obj [("@value", .str "../.././.././../../too-many-dots")]]), ("http://example.com/some/deep/directory/and/file/../../parent-parent-eq-root", .arr [.obj [("@value", .str "../../parent-parent-eq-root")]]), ("http://example.com/some/deep/directory/and/file/../parent", .arr [.obj [("@value", .str "../parent")]]), ("http://example.com/some/deep/directory/and/file/./", .arr [.obj [("@value", .str "./")]]), ("http://example.com/some/deep/directory/and/file///example.org/scheme-relative", .arr [.obj [("@value", .str "//example.org/scheme-relative")]]), ("http://example.com/some/deep/directory/and/file//absolute", .arr [.obj [("@value", .str "/absolute")]]), ("http://example.com/some/deep/directory/and/file/?query=works", .arr [.obj [("@value", .str "?query=works")]]), ("http://example.com/some/deep/directory/and/file/link", .arr [.obj [("@value", .str "link")]])]])
theorem t0092 : c_t0092.passes = true := by decide +kernel

/-- #t0093 "expand @graph container (multiple objects)" (0093-in.jsonld). -/
def c_t0093 : SuiteCase where
  id := "#t0093"
  input := "expand/0093-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("input", .obj [("@id", .str "foo:input"), ("@container", .str "@graph")]), ("value", .str "foo:value")]), ("input", .arr [.obj [("value", .str "x")], .obj [("value", .str "y")]])]
  expected := .output (.arr [.obj [("foo:input", .arr [.obj [("@graph", .arr [.obj [("foo:value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@graph", .arr [.obj [("foo:value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0093 : c_t0093.passes = true := by decide +kernel

/-- #t0094 "expand [@graph, @set] container (multiple objects)" (0094-in.jsonld). -/
def c_t0094 : SuiteCase where
  id := "#t0094"
  input := "expand/0094-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@version", .num ⟨11, -1⟩), ("input", .obj [("@id", .str "foo:input"), ("@container", .arr [.str "@graph", .str "@set"])]), ("value", .str "foo:value")]), ("input", .arr [.obj [("value", .str "x")], .obj [("value", .str "y")]])]
  expected := .output (.arr [.obj [("foo:input", .arr [.obj [("@graph", .arr [.obj [("foo:value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@graph", .arr [.obj [("foo:value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0094 : c_t0094.passes = true := by decide +kernel

/-- #t0095 "Creates an @graph container if value is a graph (multiple objects)" (0095-in.jsonld). -/
def c_t0095 : SuiteCase where
  id := "#t0095"
  input := "expand/0095-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .str "@graph")])]), ("input", .arr [.obj [("@graph", .obj [("value", .str "x")])], .obj [("@graph", .obj [("value", .str "y")])]])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])]])], .obj [("@graph", .arr [.obj [("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])]])
theorem t0095 : c_t0095.passes = true := by decide +kernel

/-- #t0096 "expand [@graph, @index] container (multiple indexed objects)" (0096-in.jsonld). -/
def c_t0096 : SuiteCase where
  id := "#t0096"
  input := "expand/0096-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("g1", .obj [("value", .str "x")]), ("g2", .obj [("value", .str "y")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0096 : c_t0096.passes = true := by decide +kernel

/-- #t0097 "expand [@graph, @index, @set] container (multiple objects)" (0097-in.jsonld). -/
def c_t0097 : SuiteCase where
  id := "#t0097"
  input := "expand/0097-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index", .str "@set"])])]), ("input", .obj [("g1", .obj [("value", .str "x")]), ("g2", .obj [("value", .str "y")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0097 : c_t0097.passes = true := by decide +kernel

/-- #t0098 "Do not expand [@graph, @index] container if value is a graph (multiple objects)" (0098-in.jsonld). -/
def c_t0098 : SuiteCase where
  id := "#t0098"
  input := "expand/0098-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@index"])])]), ("input", .obj [("g1", .obj [("@graph", .obj [("value", .str "x")])]), ("g2", .obj [("@graph", .obj [("value", .str "y")])])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@index", .str "g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@index", .str "g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0098 : c_t0098.passes = true := by decide +kernel

/-- #t0099 "expand [@graph, @id] container (multiple objects)" (0099-in.jsonld). -/
def c_t0099 : SuiteCase where
  id := "#t0099"
  input := "expand/0099-in.jsonld"
  inputDoc := .obj [("@context", .obj [("@vocab", .str "http://example.org/"), ("input", .obj [("@container", .arr [.str "@graph", .str "@id"])])]), ("input", .obj [("http://example.com/g1", .obj [("value", .str "x")]), ("http://example.com/g2", .obj [("value", .str "y")])])]
  expected := .output (.arr [.obj [("http://example.org/input", .arr [.obj [("@id", .str "http://example.com/g1"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "x")]])]])], .obj [("@id", .str "http://example.com/g2"), ("@graph", .arr [.obj [("http://example.org/value", .arr [.obj [("@value", .str "y")]])]])]])]])
theorem t0099 : c_t0099.passes = true := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand.Suite
