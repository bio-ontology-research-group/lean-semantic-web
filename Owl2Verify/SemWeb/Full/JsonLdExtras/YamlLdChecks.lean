import Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdExt
/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLdChecks

  YAML-LD 1.0: the document's examples and a sample of the YAML-LD test suite
  (https://w3c.github.io/yaml-ld/tests/, saved under the scratch `src/yamltests/`), as checks.

  The character-level YAML grammar is a parameter, so each example is given as the
  serialization tree a YAML 1.2 parser produces for it (written by hand from the example
  text: plain scalars are `p`, quoted and block scalars `q`, the folded scalar of Example 1
  already folded).  Expected values are read off the document's JSON-LD examples or the test
  case input; the test suite's expected outputs are expanded JSON-LD, which needs the JSON-LD
  Expansion Algorithm (not part of this module), so the checks compare the internal
  representation that expansion starts from.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd.Checks

open Owl2Verify.SemWeb.Full.JsonLdExtras
open Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd

/-- Plain scalar. -/
def p (s : String) : SNode := .scalar none none true s
/-- Quoted (or block) scalar. -/
def q (s : String) : SNode := .scalar none none false s
/-- Block / flow mapping. -/
def m (es : List (SNode × SNode)) : SNode := .map none none es
/-- Sequence. -/
def sq (xs : List SNode) : SNode := .seq none none xs
/-- JSON string. -/
def s (x : String) : Json := .str x
/-- JSON object. -/
def o (kvs : List (String × Json)) : Json := .obj kvs

/-- The result is the expected value. -/
def okJ (r : Except LoadErr Json) (j : Json) : Bool :=
  match r with
  | .ok v => Json.beq v j
  | .error _ => false
/-- The result is the expected error. -/
def errIs {V : Type} (r : Except LoadErr V) (e : LoadErr) : Bool :=
  match r with
  | .ok _ => false
  | .error e' => decide (e = e')
/-- Extended result is the expected value. -/
def okX (r : Except LoadErr XJson) (j : XJson) : Bool :=
  match r with
  | .ok v => XJson.beq v j
  | .error _ => false

/-- Both loaders (through the representation graph, and one-pass) agree and give `j`. -/
def bothOk (n : SNode) (j : Json) : Bool :=
  okJ (loadDoc basicBuilder n) j && okJ (loadDocG basicBuilder n) j
/-- Both loaders fail with `e`. -/
def bothErr (n : SNode) (e : LoadErr) : Bool :=
  errIs (loadDoc basicBuilder n) e && errIs (loadDocG basicBuilder n) e

/-! ## Example 1 → Example 2 (introductory document; also §4.3.1 timestamps stay strings) -/

def ex1 : SNode := m [
  (q "@context", m [
    (p "schema", p "https://schema.org/"),
    (p "dbo", p "http://dbpedia.org/ontology/"),
    (p "dbp", p "http://dbpedia.org/property/"),
    (p "dbr", p "http://dbpedia.org/resource/"),
    (p "xsd", p "http://www.w3.org/2001/XMLSchema#"),
    (p "dbp:discovered", m [(q "@type", p "xsd:date")]),
    (p "dbp:star", m [(q "@type", q "@id")])]),
  (q "@id", p "dbr:Proxima_Centauri_b"),
  (q "@type", p "dbo:Planet"),
  (p "schema:description",
    q "The closest known exoplanet to Earth, orbiting in Proxima Centauri's habitable zone."),
  (p "dbp:discovered", p "2016-08-24"),
  (p "dbp:star", p "dbr:Proxima_Centauri")]

def ex2 : Json := o [
  ("@context", o [
    ("schema", s "https://schema.org/"),
    ("dbo", s "http://dbpedia.org/ontology/"),
    ("dbp", s "http://dbpedia.org/property/"),
    ("dbr", s "http://dbpedia.org/resource/"),
    ("xsd", s "http://www.w3.org/2001/XMLSchema#"),
    ("dbp:discovered", o [("@type", s "xsd:date")]),
    ("dbp:star", o [("@type", s "@id")])]),
  ("@id", s "dbr:Proxima_Centauri_b"),
  ("@type", s "dbo:Planet"),
  ("schema:description",
    s "The closest known exoplanet to Earth, orbiting in Proxima Centauri's habitable zone."),
  ("dbp:discovered", s "2016-08-24"),
  ("dbp:star", s "dbr:Proxima_Centauri")]

theorem example1_2 : bothOk ex1 ex2 = true := by decide +kernel

/-- §3.2 round trip on Example 2: dump, then load. -/
theorem example2_roundTrip : okJ (loadDoc basicBuilder (dumpNode ex2)) ex2 = true := by
  decide +kernel

/-! ## Example 3: two documents in one stream (§4.1.3, §4.4.1) -/

def ex3a : SNode := m [
  (q "@context", m [(p "dbo", p "http://dbpedia.org/ontology/"),
                    (p "dbr", p "http://dbpedia.org/resource/")]),
  (q "@id", p "dbr:Proxima_Centauri"), (q "@type", p "dbo:Star")]
def ex3b : SNode := m [
  (q "@context", m [(p "dbo", p "http://dbpedia.org/ontology/"),
                    (p "dbr", p "http://dbpedia.org/resource/")]),
  (q "@id", p "dbr:Proxima_Centauri_b"), (q "@type", p "dbo:Planet")]

/-- "A YAML-LD stream MAY contain zero or more YAML-LD documents"; loading it for JSON-LD
processing with two documents is `loading document failed` (§4.4.1); each document alone
loads; zero documents give null. -/
theorem example3 :
    errIs (streamProcess basicBuilder .null [ex3a, ex3b]) .loadingDocumentFailed = true ∧
    okJ (streamProcess basicBuilder .null [ex3b]) (o [
      ("@context", o [("dbo", s "http://dbpedia.org/ontology/"),
                      ("dbr", s "http://dbpedia.org/resource/")]),
      ("@id", s "dbr:Proxima_Centauri_b"), ("@type", s "dbo:Planet")]) = true ∧
    okJ (streamProcess basicBuilder .null []) .null = true := by
  decide +kernel

/-! ## Example 4 → Example 5: anchors and aliases are copies (§4.2.1, §4.3) -/

def ex4 : SNode := m [
  (q "@context", m [
    (p "dbo", p "http://dbpedia.org/ontology/"),
    (p "dbp", p "http://dbpedia.org/property/"),
    (p "dbr", p "http://dbpedia.org/resource/"),
    (p "dbp:star", .map (some "iri") none [(q "@type", q "@id")]),
    (p "dbp:discoveryMethod", .alias "iri"),
    (p "dbp:discoverySite", .alias "iri")]),
  (q "@id", p "dbr:Proxima_Centauri_b"),
  (p "dbp:star", p "dbr:Proxima_Centauri"),
  (p "dbp:discoveryMethod", p "dbr:Doppler_spectroscopy"),
  (p "dbp:discoverySite", p "dbr:European_Southern_Observatory")]

def ex5 : Json := o [
  ("@context", o [
    ("dbo", s "http://dbpedia.org/ontology/"),
    ("dbp", s "http://dbpedia.org/property/"),
    ("dbr", s "http://dbpedia.org/resource/"),
    ("dbp:star", o [("@type", s "@id")]),
    ("dbp:discoveryMethod", o [("@type", s "@id")]),
    ("dbp:discoverySite", o [("@type", s "@id")])]),
  ("@id", s "dbr:Proxima_Centauri_b"),
  ("dbp:star", s "dbr:Proxima_Centauri"),
  ("dbp:discoveryMethod", s "dbr:Doppler_spectroscopy"),
  ("dbp:discoverySite", s "dbr:European_Southern_Observatory")]

theorem example4_5 : bothOk ex4 ex5 = true := by decide +kernel

/-- §4.2.1 "anchor names ... MAY be altered": renaming the anchor changes nothing. -/
theorem example4_renamed :
    bothOk (m [(q "a", .map (some "x") none [(q "@type", q "@id")]), (q "b", .alias "x")])
      (o [("a", o [("@type", s "@id")]), ("b", o [("@type", s "@id")])]) = true ∧
    bothOk (m [(q "a", .map (some "y") none [(q "@type", q "@id")]), (q "b", .alias "y")])
      (o [("a", o [("@type", s "@id")]), ("b", o [("@type", s "@id")])]) = true := by
  decide +kernel

/-- The representation graph of Example 4 shares one node for the three term definitions. -/
theorem example4_shared :
    (match composeDoc ex4 with
     | .ok g => match g.nodes[g.root]? with
       | some (.map _ es) => match es.head? with
         | some (_, ctx) => match g.nodes[ctx]? with
           | some (.map _ ces) => (ces.map (·.2)).drop 3 == [10, 10, 10]
           | _ => false
         | none => false
       | _ => false
     | .error _ => false) = true := by
  decide +kernel

/-! ## Example 6: a non-string mapping key (§4.4.2) -/

def ex6 : SNode := m [
  (q "@context", m [
    (p "dbo", p "http://dbpedia.org/ontology/"),
    (p "dbp", p "http://dbpedia.org/property/"),
    (p "dbr", p "http://dbpedia.org/resource/"),
    (p "xsd", p "http://www.w3.org/2001/XMLSchema#"),
    (p "dbp:discovered", m [(q "@type", p "xsd:date")])]),
  (m [(q "@id", p "dbr:Proxima_Centauri_b"), (q "@type", p "dbo:Planet")],
    m [(p "dbp:discovered", p "2016-08-24")])]

theorem example6 : bothErr ex6 .mappingKeyError = true := by decide +kernel

/-! ## Example 7 → Example 8: a JSON literal keeps its YAML-written value (§4.4.3) -/

def ex7 : SNode := m [
  (q "@context", m [(p "schema", p "https://schema.org/"),
                    (p "dbr", p "http://dbpedia.org/resource/")]),
  (q "@id", p "dbr:Proxima_Centauri_b"),
  (p "schema:additionalProperty", m [
    (q "@type", q "@json"),
    (q "@value", m [
      (p "semiMajorAxis", p "0.0485"),
      (p "orbitalPeriod", p "11.186"),
      (p "equilibriumTemperature", p "234"),
      (p "eccentricity", p "0.11")])])]

/-- The `@value` object of Example 8 is the constructed internal representation. -/
theorem example7_8 : bothOk ex7 (o [
  ("@context", o [("schema", s "https://schema.org/"), ("dbr", s "http://dbpedia.org/resource/")]),
  ("@id", s "dbr:Proxima_Centauri_b"),
  ("schema:additionalProperty", o [
    ("@type", s "@json"),
    ("@value", o [
      ("semiMajorAxis", .num ⟨485, -4⟩),
      ("orbitalPeriod", .num ⟨11186, -3⟩),
      ("equilibriumTemperature", .num ⟨234, 0⟩),
      ("eccentricity", .num ⟨11, -2⟩)])])]) = true := by
  decide +kernel

/-! ## Example 9 and the HTML tests (§9) -/

/-- A parser stand-in: a table from exact script contents to the documents a YAML 1.2 parser
returns for them (the contents of Example 9 and of the test files `unselected-stream.html`). -/
def tableSyntax (tbl : List (String × List PDoc)) : YamlSyntax where
  parse cs := lookupLast (String.ofList cs) tbl

/-- Presentation copies of serialization nodes (no comments). -/
def toP : SNode → PNode
  | .scalar a t pl x => .scalar a t pl x
  | .seq a t xs => .seq a t (xs.attach.map (fun ⟨x, _⟩ => toP x))
  | .map a t es => .map a t (es.attach.map (fun ⟨e, _⟩ => (toP e.1, toP e.2)))
  | .alias n => .alias n
termination_by n => sizeOf n
decreasing_by
  all_goals simp_wf
  · have := List.sizeOf_lt_of_mem ‹_ ∈ xs›; omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ es›; cases e; simp at this ⊢; omega
  · have := List.sizeOf_lt_of_mem ‹_ ∈ es›; cases e; simp at this ⊢; omega

def doc (n : SNode) : PDoc := ⟨[], toP n⟩

def item : SNode := m [(q "@id", p "https://example.org/item"),
                       (p "https://example.org/value", p "item")]
def itemJ : Json := o [("@id", s "https://example.org/item"),
                       ("https://example.org/value", s "item")]

def script1 : String := "\n\"@id\": https://example.org/item\nhttps://example.org/value: item\n"
def script2 : String := script1 ++ "---\n\"@id\": https://example.org/item\nhttps://example.org/value: item\n"

def htmlSyntax : YamlSyntax := tableSyntax [(script1, [doc item]), (script2, [doc item, doc item])]

def htmlScripts : List Script :=
  [⟨"application/ld+yaml", script1⟩, ⟨"application/ld+yaml", script2⟩]

def unArrJ : Json → Option (List Json)
  | .arr xs => some xs
  | _ => none

/-- Tests `html-unselected-stream` (positive, extractAllScripts false) and
`html-selected-stream` (negative, extractAllScripts true: the second script holds two
documents). -/
theorem html_tests :
    okJ (loadHtml htmlSyntax basicBuilder .null .arr unArrJ false htmlScripts) itemJ = true ∧
    errIs (loadHtml htmlSyntax basicBuilder .null .arr unArrJ true htmlScripts)
      .loadingDocumentFailed = true := by
  decide +kernel

def ex9script : String := "\n  \"@context\":\n    dbo: http://dbpedia.org/ontology/\n    dbp: http://dbpedia.org/property/\n    dbr: http://dbpedia.org/resource/\n    xsd: http://www.w3.org/2001/XMLSchema#\n    dbp:discovered:\n      \"@type\": xsd:date\n  \"@id\": dbr:Proxima_Centauri_b\n  \"@type\": dbo:Planet\n  dbp:discovered: \"2016-08-24\"\n"

def ex9tree : SNode := m [
  (q "@context", m [
    (p "dbo", p "http://dbpedia.org/ontology/"),
    (p "dbp", p "http://dbpedia.org/property/"),
    (p "dbr", p "http://dbpedia.org/resource/"),
    (p "xsd", p "http://www.w3.org/2001/XMLSchema#"),
    (p "dbp:discovered", m [(q "@type", p "xsd:date")])]),
  (q "@id", p "dbr:Proxima_Centauri_b"),
  (q "@type", p "dbo:Planet"),
  (p "dbp:discovered", q "2016-08-24")]

/-- Example 9: the script content is loaded as-is (indentation kept) and gives the value. -/
theorem example9 :
    okJ (loadHtml (tableSyntax [(ex9script, [doc ex9tree])]) basicBuilder .null .arr unArrJ
      false [⟨"application/ld+yaml", ex9script⟩]) (o [
      ("@context", o [
        ("dbo", s "http://dbpedia.org/ontology/"), ("dbp", s "http://dbpedia.org/property/"),
        ("dbr", s "http://dbpedia.org/resource/"), ("xsd", s "http://www.w3.org/2001/XMLSchema#"),
        ("dbp:discovered", o [("@type", s "xsd:date")])]),
      ("@id", s "dbr:Proxima_Centauri_b"), ("@type", s "dbo:Planet"),
      ("dbp:discovered", s "2016-08-24")]) = true := by
  decide +kernel

/-! ## Test suite sample -/

/-- `multiple-documents-default` (negative) and `single-document-mapping` (positive). -/
theorem test_streams :
    errIs (streamProcess basicBuilder .null [item, item]) .loadingDocumentFailed = true ∧
    okJ (streamProcess basicBuilder .null [item]) itemJ = true := by
  decide +kernel

/-- `cir-document-content-1-negative`: top-level plain scalar `string content`. -/
theorem test_content : bothErr (p "string content") .loadingDocumentFailed = true := by
  decide +kernel

/-- `cir-mapping-key-1..6-negative`: integer, mapping, sequence, float, null, boolean keys. -/
theorem test_mapping_keys :
    let pre : List (SNode × SNode) := [(q "@context", m [(q "@vocab", p "http://example.com/")]),
      (q "@id", p "http://example.org/test#example"), (q "@type", p "t1")]
    bothErr (m (pre ++ [(p "1", p "an integer key")])) .mappingKeyError = true ∧
    bothErr (m (pre ++ [(m [(p "a", p "b")], p "an object key")])) .mappingKeyError = true ∧
    bothErr (m (pre ++ [(sq [p "a"], p "a list key")])) .mappingKeyError = true ∧
    bothErr (m (pre ++ [(p "1.2345", p "a float key")])) .mappingKeyError = true ∧
    bothErr (m (pre ++ [(p "null", p "a null key")])) .mappingKeyError = true ∧
    bothErr (m (pre ++ [(p "true", p "a boolean key")])) .mappingKeyError = true := by
  decide +kernel

/-- A quoted key that looks like a number is a string (non-specific tag `!`). -/
theorem test_quoted_key : bothOk (m [(q "1", p "x")]) (o [("1", s "x")]) = true := by
  decide +kernel

def tg (t x : String) : SNode := .scalar none (some ("tag:yaml.org,2002:" ++ t)) true x

/-- `cir-scalar-core-1-positive`: explicitly tagged Core Schema scalars; the expected values
`true, false, -42, 63, 4277009102, 1.234e+57, string` are those of the test output. -/
theorem test_core_tags :
    bothOk (sq [tg "bool" "true", tg "bool" "false", tg "int" "-42", tg "int" "0o77",
      tg "int" "0xfeedface", tg "float" "12.34e56", tg "str" "string"])
      (.arr [.bool true, .bool false, .num ⟨-42, 0⟩, .num ⟨63, 0⟩, .num ⟨4277009102, 0⟩,
        .num ⟨1234, 54⟩, s "string"]) = true := by
  decide +kernel

/-- §4.3.1 infinity and not-a-number: `loading document failed`. -/
theorem test_inf_nan :
    bothErr (sq [p ".inf"]) .loadingDocumentFailed = true ∧
    bothErr (sq [p "-.Inf"]) .loadingDocumentFailed = true ∧
    bothErr (sq [p ".NaN"]) .loadingDocumentFailed = true ∧
    bothErr (sq [tg "float" ".nan"]) .loadingDocumentFailed = true := by
  decide +kernel

/-- `aa-cycles-1-positive`: an anchored node object reused by two aliases. -/
theorem test_aa_cycles_1 :
    bothOk (m [(q "@graph", sq [
        .map (some "ITA") none [(q "@id", p "countries:ITA")],
        m [(q "@id", p "http://people.example/Homer"), (p "name", p "Homer Simpson"),
           (p "nationality", .alias "ITA")],
        m [(q "@id", p "http://people.example/Lisa"), (p "name", p "Lisa Simpson"),
           (p "nationality", .alias "ITA")]])])
      (o [("@graph", .arr [
        o [("@id", s "countries:ITA")],
        o [("@id", s "http://people.example/Homer"), ("name", s "Homer Simpson"),
           ("nationality", o [("@id", s "countries:ITA")])],
        o [("@id", s "http://people.example/Lisa"), ("name", s "Lisa Simpson"),
           ("nationality", o [("@id", s "countries:ITA")])]])]) = true := by
  decide +kernel

/-- `aa-cycles-2-negative`: `"@graph": &node1 [ {..., "ref": *node1} ]` is a cycle. -/
def cyc : SNode := m [
  (q "@context", m [(q "@vocab", p "http://example.com/")]),
  (q "@graph", .seq (some "node1") none [
    m [(q "@id", p "http://example.org/test#example"), (q "@type", p "t1"),
       (q "ref", .alias "node1")]])]

theorem test_aa_cycles_2 : bothErr cyc .loadingDocumentFailed = true := by decide +kernel

/-- The composed graph of `aa-cycles-2` really has a cycle: the anchored sequence reaches
itself (§4.3, `RGraph.Acyclic` fails). Node 6 is the anchored sequence, node 7 the
mapping inside it, whose last child is node 6 again. -/
theorem test_aa_cycles_2_graph :
    (match composeDoc cyc with
     | .ok g => g.nodes[6]? == some (.seq tagSeq [7]) &&
                (g.nodes[7]?.map RNode.children) == some [8, 9, 10, 11, 12, 6]
     | .error _ => false) = true := by
  decide +kernel

/-- `aa-cycles-3-positive`: an anchored quoted scalar reused by an alias. -/
theorem test_aa_cycles_3 :
    bothOk (m [(q "@graph", sq [
        m [(q "@id", p "http://people.example/Homer"), (p "name", p "Homer Simpson"),
           (p "nationality", .scalar (some "ITA") none false "Italy")],
        m [(q "@id", p "http://people.example/Lisa"), (p "name", p "Lisa Simpson"),
           (p "nationality", .alias "ITA")]])])
      (o [("@graph", .arr [
        o [("@id", s "http://people.example/Homer"), ("name", s "Homer Simpson"),
           ("nationality", s "Italy")],
        o [("@id", s "http://people.example/Lisa"), ("name", s "Lisa Simpson"),
           ("nationality", s "Italy")]])]) = true := by
  decide +kernel

/-- `cr-well-formed-3-negative`: alias with no preceding anchor. -/
theorem test_undefined_alias :
    bothErr (m [(q "@id", p "http://people.example/Homer"), (p "nationality", .alias "ITA")])
      .loadingDocumentFailed = true := by
  decide +kernel

/-- `cr-utf8-2-negative` (invalid encoding) and UTF-8 decoding (overlong form, surrogate,
a two- and a four-byte character). -/
theorem test_utf8 :
    errIs (loadBasic htmlSyntax [0x22, 0xFF, 0x22]) .invalidEncoding = true ∧
    IsUtf8 [0xC0, 0x80] = false ∧ IsUtf8 [0xED, 0xA0, 0x80] = false ∧
    decodeUtf8 [0xC3, 0xA9] = some ['é'] ∧
    decodeUtf8 [0xF0, 0x9F, 0x93, 0x85] = some ['📅'] := by
  decide +kernel

/-- `cr-comments-1-positive` in part: comments vanish from the serialization tree. -/
theorem test_comments :
    (PNode.comment "# 1998 hr ranking" (.seq none none [.scalar none none true "Mark McGwire"])).strip
      = .seq none none [.scalar none none true "Mark McGwire"] := rfl

/-! ## Extended profile (note), test cases `cir-scalar-other-1` and `cir-scalar-i18n-1` -/

def xsdT (t x : String) : SNode := .scalar none (some (xsdNs ++ t)) true x

def other1 : SNode := m [
  (q "@context", m [(q "@vocab", p "http://example.com/")]),
  (p "yint", p "123"), (p "yfloat", p "123.45"), (p "ystring", p "string"),
  (p "ynull", p "null"), (p "ybool", p "true"),
  (p "integer", xsdT "integer" "123"), (p "decimal", xsdT "decimal" "123.456"),
  (p "double", xsdT "double" "123.456e78"), (p "bool", xsdT "boolean" "true"),
  (p "date", .scalar none (some (xsdNs ++ "date")) false "2022-08-08"),
  (p "time", .scalar none (some (xsdNs ++ "time")) false "12:00:00.000"),
  (p "dateTime", .scalar none (some (xsdNs ++ "dateTime")) false "2022-08-08T12:00:00.000")]

/-- Basic profile: §4.3.1 makes the non-Core tags an error (the test suite instead lists this
case as positive, "ignored without extendedYAML": Observation 2). -/
theorem test_other1_basic : bothErr other1 .loadingDocumentFailed = true := by decide +kernel

/-- Extended profile: RDF literals; then the transformation to the internal representation
gives the values of the test's expected output (123, 123.45, "string", true, 123, 123.456,
123.456e78, true, "2022-08-08", "12:00:00.000", "2022-08-08T12:00:00.000"). -/
theorem test_other1_extended :
    (match loadDoc extBuilder other1 with
     | .ok x => okJ (.ok (XJson.toBasic x)) (o [
        ("@context", o [("@vocab", s "http://example.com/")]),
        ("yint", .num ⟨123, 0⟩), ("yfloat", .num ⟨12345, -2⟩), ("ystring", s "string"),
        ("ynull", .null), ("ybool", .bool true),
        ("integer", .num ⟨123, 0⟩), ("decimal", .num ⟨123456, -3⟩),
        ("double", .num ⟨123456, 75⟩), ("bool", .bool true),
        ("date", s "2022-08-08"), ("time", s "12:00:00.000"),
        ("dateTime", s "2022-08-08T12:00:00.000")])
     | .error _ => false) = true ∧
    (match loadDoc extBuilder other1 with
     | .ok (.obj kvs) => (kvs.lookup "date").map (XJson.beq · (.lit "2022-08-08" (xsdNs ++ "date")))
     | _ => none) = some true := by
  decide +kernel

/-- `cir-scalar-i18n-1`: `!i18n!en-US` is a language-tagged string; a suffix with `_`
(`en-US_ltr`, `_rtl`) is not, and becomes an RDF literal with that datatype IRI. -/
theorem test_i18n :
    okX (loadDoc extBuilder (sq [p "Plain String",
        .scalar none (some (i18nNs ++ "en-US")) true "String in US English",
        .scalar none (some (i18nNs ++ "en-US_ltr")) true "String in US English and Left to Right",
        .scalar none (some (i18nNs ++ "_rtl")) true "Plain String Right to Left"]))
      (.arr [.str "Plain String", .lang "String in US English" "en-US",
        .lit "String in US English and Left to Right" (i18nNs ++ "en-US_ltr"),
        .lit "Plain String Right to Left" (i18nNs ++ "_rtl")]) = true := by
  decide +kernel

/-- Extended round trip on literals: dump (note's "Converting From the Internal
Representation"), then load in the extended profile. -/
theorem test_ext_roundTrip :
    let x : XJson := .obj [("a", .lit "2022-08-08" (xsdNs ++ "date")),
      ("b", .lang "chat" "fr"), ("c", .lit "plain" (xsdNs ++ "string")), ("d", .num ⟨15, -1⟩)]
    okX (loadDoc extBuilder (dumpX x)) (.obj [("a", .lit "2022-08-08" (xsdNs ++ "date")),
      ("b", .lang "chat" "fr"), ("c", .str "plain"), ("d", .num ⟨15, -1⟩)]) = true := by
  decide +kernel

/-- The note's `fromRdf` update turns a language-tagged string into an `i18n` literal. -/
theorem test_fromRdf :
    (match fromRdfExtended true .extended (.langString "chat" "fr") with
     | some x => XJson.beq x (.lit "chat" (i18nNs ++ "fr"))
     | none => false) = true ∧
    (fromRdfExtended true .basic (.langString "chat" "fr")).isNone = true := by
  decide +kernel

/-- §A.1 profile parameter quoting. -/
theorem test_profile_param :
    profileParamOk "\"http://www.w3.org/ns/json-ld#extended http://www.w3.org/ns/json-ld#flattened\"" = true ∧
    profileParamOk "http://www.w3.org/ns/json-ld#extended http://www.w3.org/ns/json-ld#flattened" = false ∧
    profileParamOk extendedProfileIri = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExtras.YamlLd.Checks
