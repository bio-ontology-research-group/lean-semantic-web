import Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf
import Owl2Verify.SemWeb.Full.Csvw.JsonText

/-!
  Owl2Verify.SemWeb.Full.Csvw.TestSuite

  A sample of the official CSVW test suite (https://w3c.github.io/csvw/tests/, manifests
  manifest-rdf.jsonld and manifest-validation.jsonld), hand-transcribed: the CSV and metadata
  files verbatim as string literals, the expected results from the `.ttl` files, checked by `#guard` (build-time evaluation, not kernel proofs, because metadata processing is compiled by well-founded recursion) (blank nodes
  renamed to the numbers the algorithm allocates) and from the test types
  (PositiveValidationTest / NegativeValidationTest / ToRdfTestWithWarnings).  The base URL
  of the suite is http://www.w3.org/2013/csvw/tests/.  Tests run as validators
  (`processFromMetadata ... true`).

  Sample: test008 (no metadata; no microsyntax), test162 (consecutive groupChar), test170
  (decimal with percent), test183 (boolean formats), test185 (boolean not matching format),
  test233 (multiple column primaryKey success), test256 (foreign key multiple columns),
  test258 (foreign key multiple referenced rows).  `pkDuplicate` is NOT from the suite: it
  is test233's metadata with a CSV with a repeated key, constructed because test234.csv
  could not be downloaded.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Csvw.TestSuite
open Owl2Verify.SemWeb.Full.Csvw

def B : String := "http://www.w3.org/2013/csvw/tests/"
def s (v : String) : Term := .lit v xsdString none
def u (f n : String) : Term := .iri (B ++ f ++ "#" ++ n)

/-! ## test162 -/

def test162M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"Implementations MUST add a validation error to the errors annotation for the cell if the string being parsed contains two consecutive groupChar strings.\",\n  \"rdfs:label\": \"numeric format (consecutive groupChar)\",\n  \"url\": \"test162.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"decimal\", \"datatype\": {\"base\": \"decimal\", \"format\": { \"groupChar\": \",\" }}}\n    ]\n  }\n}"
def test162_test162_csv : String := "decimal\n\"123,,456.789\"\n"
def test162W : Web := { fetchText := fun x => if x = B ++ "test162.csv" then some test162_test162_csv else none }
def test162 : Processed := processFromMetadata sampleParams test162W true (B ++ "test162-metadata.json") (parseJson test162M)

/- `test162_rdf`: test162 (ToRdfTestWithWarnings, NegativeValidationTest): "123,,456.789" with groupChar ","
    is not a valid decimal; the cell value is the string (test162.ttl), with a cell error. -/
#guard sameTriples (csv2rdf .minimal test162.group) [⟨.bnode 3, u "test162.csv" "decimal", s "123,,456.789"⟩] = true
/- `test162_invalid` -/
#guard validationErrors test162.group ≠ []
/- `test162_label`: test162.ttl: the table's rdfs:label (a common property) in standard mode. -/
#guard (csv2rdf .standard test162.group).contains
    ⟨.bnode 1, .iri (nsRdfs ++ "label"), s "numeric format (consecutive groupChar)"⟩ = true

/-! ## test170 -/

def test170M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"Implementations MUST use the sign, exponent, percent, and per-mille signs when parsing the string value of a cell to provide the value of the cell.\",\n  \"rdfs:label\": \"decimal with percent\",\n  \"url\": \"test170.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"decimal\", \"datatype\": {\"base\": \"decimal\", \"format\": { \"groupChar\": \",\" }}}\n    ]\n  }\n}"
def test170_test170_csv : String := "decimal\n123456.789%\n"
def test170W : Web := { fetchText := fun x => if x = B ++ "test170.csv" then some test170_test170_csv else none }
def test170 : Processed := processFromMetadata sampleParams test170W true (B ++ "test170-metadata.json") (parseJson test170M)

/- `test170_rdf`: test170: "123456.789%" with base decimal is 1234.56789 (test170.ttl). -/
#guard sameTriples (csv2rdf .minimal test170.group)
    [⟨.bnode 3, u "test170.csv" "decimal", .lit "1234.56789" (nsXsd ++ "decimal") none⟩] = true
/- `test170_valid` -/
#guard validationErrors test170.group = []

/-! ## test183 -/

def test183M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"If the datatype base for a cell is boolean, the datatype format annotation provides the true and false values expected, separated by `|`..\",\n  \"rdfs:label\": \"boolean format (valid combinations)\",\n  \"url\": \"test183.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"boolean\", \"datatype\": {\"base\": \"boolean\"}},\n      {\"titles\": \"boolean1\", \"datatype\": {\"base\": \"boolean\", \"format\": \"Y|N\"}}\n    ]\n  }\n}"
def test183_test183_csv : String := "boolean,boolean1\ntrue,Y\nfalse,N\n1,Y\n0,N\n"
def test183W : Web := { fetchText := fun x => if x = B ++ "test183.csv" then some test183_test183_csv else none }
def test183 : Processed := processFromMetadata sampleParams test183W true (B ++ "test183-metadata.json") (parseJson test183M)

/- `test183_rdf`: test183: booleans "true"/"1" and "false"/"0", and the format "Y|N" (test183.ttl). -/
#guard sameTriples (csv2rdf .minimal test183.group)
    (([(3, "true"), (5, "false"), (7, "true"), (9, "false")] : List (Nat × String)).flatMap fun (n, v) =>
      [⟨.bnode n, u "test183.csv" "boolean", .lit v (nsXsd ++ "boolean") none⟩,
       ⟨.bnode n, u "test183.csv" "boolean1", .lit v (nsXsd ++ "boolean") none⟩]) = true
/- `test183_valid` -/
#guard validationErrors test183.group = []

/-! ## test185 -/

def test185M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"If the datatype base for a cell is boolean, the datatype format annotation provides the true and false values expected, separated by `|`..\",\n  \"rdfs:label\": \"boolean format (value not matching format)\",\n  \"url\": \"test185.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"boolean\", \"datatype\": {\"base\": \"boolean\", \"format\": \"Y|N\"}}\n    ]\n  }\n}"
def test185_test185_csv : String := "boolean\ntrue\n"
def test185W : Web := { fetchText := fun x => if x = B ++ "test185.csv" then some test185_test185_csv else none }
def test185 : Processed := processFromMetadata sampleParams test185W true (B ++ "test185-metadata.json") (parseJson test185M)

/- `test185_rdf`: test185 (NegativeValidationTest): "true" does not match the format "Y|N"; the value is the
    string "true" (test185.ttl). -/
#guard sameTriples (csv2rdf .minimal test185.group) [⟨.bnode 3, u "test185.csv" "boolean", s "true"⟩] = true
/- `test185_invalid` -/
#guard validationErrors test185.group ≠ []

/-! ## test233 -/

def test233M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"As defined in [tabular-data-model], validators must check that each row has a unique combination of values of cells in the indicated columns.\",\n  \"rdfs:label\": \"multiple column primaryKey success\",\n  \"url\": \"test233.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"name\": \"PK1\", \"titles\": \"PK1\"},\n      {\"name\": \"PK2\", \"titles\": \"PK2\"}\n    ],\n    \"primaryKey\": [\"PK1\", \"PK2\"]\n  }\n}"
def test233_test233_csv : String := "PK1,PK2\nfoo,bar\nfoo,baz\nbaz,bar\n"
def test233W : Web := { fetchText := fun x => if x = B ++ "test233.csv" then some test233_test233_csv else none }
def test233 : Processed := processFromMetadata sampleParams test233W true (B ++ "test233-metadata.json") (parseJson test233M)

/- `test233_valid`: test233 (PositiveValidationTest): multiple column primaryKey with unique combinations. -/
#guard test233.diag.errors = [] ∧ validationErrors test233.group = []
/- `test233_primary_key` -/
#guard (test233.group.tables.head?.map fun t => t.rows.map (·.primaryKey)) = some [[1, 2], [1, 2], [1, 2]]

/-- Constructed (not from the suite): test233's metadata and a CSV with a repeated key. -/
def pkDuplicateW : Web := { fetchText := fun x => if x = B ++ "test233.csv" then some "PK1,PK2\nfoo,bar\nfoo,bar\n" else none }
def pkDuplicate : Processed := processFromMetadata sampleParams pkDuplicateW true (B ++ "test233-metadata.json") (parseJson test233M)
/- `pkDuplicate_invalid` -/
#guard validationErrors pkDuplicate.group = ["duplicate primary key in row 1"]

/-! ## test256 -/

def test256M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"The combination of cells in the referencing columns references a unique row within the referenced table through a combination of cells in the referenced columns.\",\n  \"rdfs:label\": \"foreign key multiple columns\",\n  \"tables\": [{\n    \"url\": \"test256.csv\",\n    \"tableSchema\": {\n      \"columns\": [\n        {\"name\": \"countryCode\", \"titles\": \"countryCode\"},\n        {\"name\": \"name\", \"titles\": \"name\"}\n      ],\n      \"foreignKeys\": [{\n        \"columnReference\": [\"countryCode\", \"name\"],\n        \"reference\": {\n          \"resource\": \"countries.csv\",\n          \"columnReference\": [\"countryCode\", \"name\"]\n        }\n      }]\n    }\n  }, {\n    \"url\": \"countries.csv\",\n    \"tableSchema\": {\n      \"columns\": [\n        {\"name\": \"countryCode\", \"titles\": \"countryCode\"},\n        {\"titles\": \"latitude\"},\n        {\"titles\": \"longitude\"},\n        {\"name\": \"name\", \"titles\": \"name\"}\n      ]\n    }\n  }]\n}\n"
def test256_test256_csv : String := "countryCode,name\nAD,Andorra\nAE,\"United Arab Emirates\"\nAF,Afghanistan\n"
def test256_countries_csv : String := "countryCode,latitude,longitude,name\nAD,42.546245,1.601554,Andorra\nAE,23.424076,53.847818,\"United Arab Emirates\"\nAF,33.93911,67.709953,Afghanistan\n"
def test256W : Web := { fetchText := fun x => if x = B ++ "test256.csv" then some test256_test256_csv else if x = B ++ "countries.csv" then some test256_countries_csv else none }
def test256 : Processed := processFromMetadata sampleParams test256W true (B ++ "test256-metadata.json") (parseJson test256M)

/- `test256_valid`: test256 (PositiveValidationTest): a two-column foreign key into countries.csv; every
    row has exactly one referenced row. -/
#guard test256.diag.errors = [] ∧ validationErrors test256.group = []
/- `test256_referenced` -/
#guard (test256.group.tables.head?.map fun t => t.rows.map (·.referencedRows)) =
    some [[(1, (2, 1))], [(1, (2, 2))], [(1, (2, 3))]]

/-! ## test258 -/

def test258M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"Validators MUST raise errors for each row that does not have a referenced row for each of the foreign keys on the table in which the row appears.\",\n  \"rdfs:label\": \"foreign key multiple referenced rows\",\n  \"url\": \"test258.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"name\": \"foo\", \"titles\": \"foo\"},\n      {\"name\": \"bar\", \"titles\": \"bar\"}\n    ],\n    \"foreignKeys\": [{\n      \"columnReference\": \"foo\",\n      \"reference\": {\n        \"resource\": \"test258.csv\",\n        \"columnReference\": \"bar\"\n      }\n    }]\n  }\n}\n"
def test258_test258_csv : String := "foo,bar\nfoo,foo\nfoo,foo"
def test258W : Web := { fetchText := fun x => if x = B ++ "test258.csv" then some test258_test258_csv else none }
def test258 : Processed := processFromMetadata sampleParams test258W true (B ++ "test258-metadata.json") (parseJson test258M)

/- `test258_invalid`: test258 (NegativeValidationTest): each row references two rows. -/
#guard validationErrors test258.group =
    ["row 1 has no unique referenced row", "row 2 has no unique referenced row"]

/-! ## test008 (no metadata) -/

def test008_test008_csv : String := "Book1,Book2,Path\n1,7680,\"http://dbpedia.org/ontology/language,http://dbpedia.org/resource/English_language,http://dbpedia.org/ontology/language\"\n1,2,\"http://dbpedia.org/ontology/author,http://dbpedia.org/resource/Diana_Gabaldon,http://dbpedia.org/ontology/author\"\n1,2,\"http://dbpedia.org/ontology/country,http://dbpedia.org/resource/United_States,http://dbpedia.org/ontology/country\"\n"
def test008W : Web := { fetchText := fun x => if x = B ++ "test008.csv" then some test008_test008_csv else none }
def test008 : Processed := processFromCsv sampleParams test008W true none (B ++ "test008.csv")

/- `test008_rdf`: test008: "One field has comma-separated values without metadata": without a separator
    the field is a single string (test008.ttl). -/
#guard sameTriples (csv2rdf .minimal test008.group)
    [⟨.bnode 3, u "test008.csv" "Book1", s "1"⟩, ⟨.bnode 3, u "test008.csv" "Book2", s "7680"⟩,
     ⟨.bnode 3, u "test008.csv" "Path", s "http://dbpedia.org/ontology/language,http://dbpedia.org/resource/English_language,http://dbpedia.org/ontology/language"⟩,
     ⟨.bnode 5, u "test008.csv" "Book1", s "1"⟩, ⟨.bnode 5, u "test008.csv" "Book2", s "2"⟩,
     ⟨.bnode 5, u "test008.csv" "Path", s "http://dbpedia.org/ontology/author,http://dbpedia.org/resource/Diana_Gabaldon,http://dbpedia.org/ontology/author"⟩,
     ⟨.bnode 7, u "test008.csv" "Book1", s "1"⟩, ⟨.bnode 7, u "test008.csv" "Book2", s "2"⟩,
     ⟨.bnode 7, u "test008.csv" "Path", s "http://dbpedia.org/ontology/country,http://dbpedia.org/resource/United_States,http://dbpedia.org/ontology/country"⟩] = true

end Owl2Verify.SemWeb.Full.Csvw.TestSuite
