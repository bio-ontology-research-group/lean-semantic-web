import Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf
import Owl2Verify.SemWeb.Full.Csvw.JsonText

/-!
  Owl2Verify.SemWeb.Full.Csvw.TestSuite2

  Completion pass (December 2026): a further sample of the official CSVW test suite
  (https://w3c.github.io/csvw/tests/, files saved under `src/tests/`), transcribed verbatim by
  `complete/scripts/tests.py` (file contents as string literals; nothing executed), expected
  results from the `.ttl` files and the test types, checked by `#guard` (compiled evaluation,
  not kernel proofs; see `TestSuite`).  Tests run as validators.
  * Positive, with RDF output: test188 (date formats), test189 (time formats with time
    zones), test195 (length on NMTOKEN, string, base64Binary, hexBinary), test228 (length with
    a separator), test254 (foreign key within one table).
  * Negative validation: test161 (number values not matching the type without a pattern),
    test216 (minInclusive with minExclusive).
  * Negative metadata (normalization must raise an error): test089 (no tables), test090 (no
    url), test104 (column reference to a column without name), test128 (duplicate names),
    test135 (@list), test142 (@value with @language and @type), test143 (@value with another
    property), test144 (@language outside @value).
  Column names derived from titles are percent-encoded as the suite's results show (Observation
  M9): `percentEncodeVarname` keeps ALPHA, DIGIT, `_` and `.` and encodes every other character.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Csvw.TestSuite2
open Owl2Verify.SemWeb.Full.Csvw

def B : String := "http://www.w3.org/2013/csvw/tests/"

/-- The encoding of names that the test suite's results show (`-` ↦ `%2D`, `/` ↦ `%2F`, `:` ↦
    `%3A`, space ↦ `%20`, `.` kept): the characters of an RFC 6570 `varname` (ALPHA, DIGIT,
    `_`, `.`) are kept, every other character is percent-encoded (UTF-8). -/
def percentEncodeVarname (s : String) : String :=
  String.ofList (pctEncodeL (fun c => (c.isAlphanum && c.toNat < 128) || c = '_' || c = '.') (chars s))

def P : Params := { sampleParams with percentEncode := percentEncodeVarname }

def u (f n : String) : Term := .iri (B ++ f ++ "#" ++ n)
def typed (v dt : String) : Term := .lit v (nsXsd ++ dt) none

def t188M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"The supported date and time formats listed here are expressed in terms of the date field symbols defined in [UAX35] and MUST be interpreted by implementations as defined in that specification.\",\n  \"rdfs:label\": \"date format (valid date combinations with formats)\",\n  \"url\": \"test188.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"yyyy-MM-dd\", \"datatype\": {\"base\": \"date\", \"format\": \"yyyy-MM-dd\"}},\n      {\"titles\": \"yyyyMMdd\",   \"datatype\": {\"base\": \"date\", \"format\": \"yyyyMMdd\"}},\n      {\"titles\": \"dd-MM-yyyy\", \"datatype\": {\"base\": \"date\", \"format\": \"dd-MM-yyyy\"}},\n      {\"titles\": \"d-M-yyyy\",   \"datatype\": {\"base\": \"date\", \"format\": \"d-M-yyyy\"}},\n      {\"titles\": \"MM-dd-yyyy\", \"datatype\": {\"base\": \"date\", \"format\": \"MM-dd-yyyy\"}},\n      {\"titles\": \"M-d-yyyy\",   \"datatype\": {\"base\": \"date\", \"format\": \"M-d-yyyy\"}},\n      {\"titles\": \"dd/MM/yyyy\", \"datatype\": {\"base\": \"date\", \"format\": \"dd/MM/yyyy\"}},\n      {\"titles\": \"d/M/yyyy\",   \"datatype\": {\"base\": \"date\", \"format\": \"d/M/yyyy\"}},\n      {\"titles\": \"MM/dd/yyyy\", \"datatype\": {\"base\": \"date\", \"format\": \"MM/dd/yyyy\"}},\n      {\"titles\": \"M/d/yyyy\",   \"datatype\": {\"base\": \"date\", \"format\": \"M/d/yyyy\"}},\n      {\"titles\": \"dd.MM.yyyy\", \"datatype\": {\"base\": \"date\", \"format\": \"dd.MM.yyyy\"}},\n      {\"titles\": \"d.M.yyyy\",   \"datatype\": {\"base\": \"date\", \"format\": \"d.M.yyyy\"}},\n      {\"titles\": \"MM.dd.yyyy\", \"datatype\": {\"base\": \"date\", \"format\": \"MM.dd.yyyy\"}},\n      {\"titles\": \"M.d.yyyy\",   \"datatype\": {\"base\": \"date\", \"format\": \"M.d.yyyy\"}},\n      {\"titles\": \"yyyy-MM-ddX\",      \"datatype\": {\"base\": \"date\", \"format\": \"yyyy-MM-ddX\"}},\n      {\"titles\": \"dd.MM.yyyy XXX\", \"datatype\": {\"base\": \"date\", \"format\": \"dd.MM.yyyy XXX\"}}\n    ]\n  }\n}"
def t188Csv : String := "yyyy-MM-dd,yyyyMMdd,dd-MM-yyyy,d-M-yyyy,MM-dd-yyyy,M-d-yyyy,dd/MM/yyyy,d/M/yyyy,MM/dd/yyyy,M/d/yyyy,dd.MM.yyyy,d.M.yyyy,MM.dd.yyyy,M.d.yyyy,yyyy-MM-ddX,dd.MM.yyyy XXX\n2015-03-22,20150322,22-03-2015,22-3-2015,03-22-2015,3-22-2015,22/03/2015,22/3/2015,03/22/2015,3/22/2015,22.03.2015,22.3.2015,03.22.2015,3.22.2015,2015-03-22Z,22.03.2015 Z\n"
def t188W : Web := { fetchText := fun x => if x = B ++ "test188.csv" then some t188Csv else none }
def t188 : Processed := processFromMetadata P t188W true (B ++ "test188-metadata.json") (parseJson t188M)

def t189M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"The supported date and time formats listed here are expressed in terms of the date field symbols defined in [UAX35] and MUST be interpreted by implementations as defined in that specification.\",\n  \"rdfs:label\": \"date format (valid time combinations with formats)\",\n  \"url\": \"test189.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"HH:mm:ss\", \"datatype\": {\"base\": \"time\", \"format\": \"HH:mm:ss\"}},\n      {\"titles\": \"HHmmss\",   \"datatype\": {\"base\": \"time\", \"format\": \"HHmmss\"}},\n      {\"titles\": \"HH:mm\",    \"datatype\": {\"base\": \"time\", \"format\": \"HH:mm\"}},\n      {\"titles\": \"HHmm\",     \"datatype\": {\"base\": \"time\", \"format\": \"HHmm\"}},\n      {\"titles\": \"HH:mm:ssX\",\"datatype\": {\"base\": \"time\", \"format\": \"HH:mm:ssX\"}},\n      {\"titles\": \"HHmm XX\",  \"datatype\": {\"base\": \"time\", \"format\": \"HHmm XX\"}}\n    ]\n  }\n}"
def t189Csv : String := "HH:mm:ss,HHmmss,HH:mm,HHmm,HH:mm:ssX,HHmm XX\n15:02:37,150237,15:02,1502,15:02:37-05,1502 +0800\n"
def t189W : Web := { fetchText := fun x => if x = B ++ "test189.csv" then some t189Csv else none }
def t189 : Processed := processFromMetadata P t189W true (B ++ "test189-metadata.json") (parseJson t189M)

def t195M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"validate the value based on the length constraints described in section 4.6.1 Length Constraints, the value constraints described in section 4.6.2 Value Constraints and the datatype format annotation if one is specified, as described below. If there are any errors, add them to the list of errors for the cell.\",\n  \"rdfs:label\": \"values with matching length\",\n  \"url\": \"test195.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"NMTOKEN\", \"datatype\": {\"base\": \"NMTOKEN\", \"length\": 5}},\n      {\"titles\": \"string\", \"datatype\": {\"base\": \"string\", \"length\": 0}},\n      {\"titles\": \"base64Binary\", \"datatype\": {\"base\": \"base64Binary\", \"length\": 19}},\n      {\"titles\": \"hexBinary\", \"datatype\": {\"base\": \"hexBinary\", \"length\": 2}}\n    ]\n  }\n}"
def t195Csv : String := "NMTOKEN,string,base64Binary,hexBinary\ntoken,,U2VuZCByZWluZm9yY2VtZW50cw==,0FB7\n"
def t195W : Web := { fetchText := fun x => if x = B ++ "test195.csv" then some t195Csv else none }
def t195 : Processed := processFromMetadata P t195W true (B ++ "test195-metadata.json") (parseJson t195M)

def t228M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"If the value is a list, the constraint applies to each element of the list.\",\n  \"rdfs:label\": \"length with separator\",\n  \"url\": \"test228.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"list\", \"separator\": \" \", \"datatype\": {\"base\": \"NMTOKEN\", \"length\": 1}}\n    ]\n  }\n}"
def t228Csv : String := "list\na b c\n"
def t228W : Web := { fetchText := fun x => if x = B ++ "test228.csv" then some t228Csv else none }
def t228 : Processed := processFromMetadata P t228W true (B ++ "test228-metadata.json") (parseJson t228M)

def t161M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"Implementations MUST add a validation error to the errors annotation for the cell if the string being parsed.\",\n  \"rdfs:label\": \"number format (not matching values without pattern)\",\n  \"url\": \"test161.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"integer\", \"datatype\": {\"base\": \"integer\"}},\n      {\"titles\": \"decimal\", \"datatype\": {\"base\": \"decimal\"}},\n      {\"titles\": \"double\", \"datatype\": {\"base\": \"double\"}}\n    ]\n  }\n}"
def t161Csv : String := "integer,decimal,double\n10.1,10.10e1,foo\n"
def t161W : Web := { fetchText := fun x => if x = B ++ "test161.csv" then some t161Csv else none }
def t161 : Processed := processFromMetadata P t161W true (B ++ "test161-metadata.json") (parseJson t161M)

def t216M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"Applications MUST raise an error if both minInclusive and minExclusive are specified, or if both maxInclusive and maxExclusive are specified.\",\n  \"rdfs:label\": \"minInclusive and minExclusive\",\n  \"url\": \"test216.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"date\", \"datatype\": {\"base\": \"date\", \"minInclusive\": \"2015-06-05\", \"minExclusive\": \"2015-06-05\"}, \"null\": \"NULL\"}\n    ]\n  }\n}"
def t216Csv : String := "date\nNULL\n"
def t216W : Web := { fetchText := fun x => if x = B ++ "test216.csv" then some t216Csv else none }
def t216 : Processed := processFromMetadata P t216W true (B ++ "test216-metadata.json") (parseJson t216M)

def t254M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"The combination of cells in the referencing columns references a unique row within the referenced table through a combination of cells in the referenced columns.\",\n  \"rdfs:label\": \"foreign key single column same table\",\n  \"url\": \"test254.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"name\": \"foo\", \"titles\": \"foo\"},\n      {\"name\": \"bar\", \"titles\": \"bar\"}\n    ],\n    \"foreignKeys\": [{\n      \"columnReference\": \"foo\",\n      \"reference\": {\n        \"resource\": \"test254.csv\",\n        \"columnReference\": \"bar\"\n      }\n    }]\n  }\n}\n"
def t254Csv : String := "foo,bar\nref,ref\n"
def t254W : Web := { fetchText := fun x => if x = B ++ "test254.csv" then some t254Csv else none }
def t254 : Processed := processFromMetadata P t254W true (B ++ "test254-metadata.json") (parseJson t254M)

def t089M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"@type\": \"TableGroup\"\n}\n"
def t089W : Web := { fetchText := fun _ => none }
def t089 : Processed := processFromMetadata P t089W true (B ++ "test089-metadata.json") (parseJson t089M)

def t090M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"tables\": [{\n    \"tableSchema\": {\n      \"columns\": [{\n        \"name\": \"GID\",\n        \"titles\": \"GID\"\n      }, {\n        \"name\": \"on_street\",\n        \"titles\": \"On Street\"\n      }, {\n        \"name\": \"species\",\n        \"titles\": \"Species\"\n      }, {\n        \"name\": \"trim_cycle\",\n        \"titles\": \"Trim Cycle\"\n      }, {\n        \"name\": \"inventory_date\",\n        \"titles\": \"Inventory Date\",\n        \"datatype\": {\"base\": \"date\", \"format\": \"M/d/yyyy\"}\n      }]\n    }\n  }]\n}\n"
def t090W : Web := { fetchText := fun _ => none }
def t090 : Processed := processFromMetadata P t090W true (B ++ "test090-metadata.json") (parseJson t090M)

def t104M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"A referenced column MUST have a `name` property\",\n  \"tables\": [{\n    \"url\": \"countries.csv\",\n    \"tableSchema\": {\n      \"columns\": [{\n        \"name\": \"countryCode\",\n        \"datatype\": \"string\",\n        \"propertyUrl\": \"http://www.geonames.org/ontology{#_name}\"\n      }, {\n        \"name\": \"latitude\",\n        \"datatype\": \"number\"\n      }, {\n        \"name\": \"longitude\",\n        \"datatype\": \"number\"\n      }, {\n        \"name\": \"name\",\n        \"datatype\": \"string\"\n      }],\n      \"aboutUrl\": \"http://example.org/countries.csv{#countryCode}\",\n      \"propertyUrl\": \"http://schema.org/{_name}\",\n      \"primaryKey\": \"countryCode\"\n    }\n  }, {\n    \"url\": \"country_slice.csv\",\n    \"tableSchema\": {\n      \"columns\": [{\n        \"titles\": \"countryRef\",\n        \"valueUrl\": \"http://example.org/countries.csv{#countryRef}\"\n      }, {\n        \"name\": \"year\",\n        \"datatype\": \"gYear\"\n      }, {\n        \"name\": \"population\",\n        \"datatype\": \"integer\"\n      }],\n      \"foreignKeys\": [{\n        \"columnReference\": \"countryRef\",\n        \"reference\": {\n          \"resource\": \"countries.csv\",\n          \"columnReference\": \"countryCode\"\n        }\n      }]\n    }\n  }]\n}\n"
def countriesCsv : String := "countryCode,latitude,longitude,name\nAD,42.546245,1.601554,Andorra\nAE,23.424076,53.847818,\"United Arab Emirates\"\nAF,33.93911,67.709953,Afghanistan\n"
def countrySliceCsv : String := "countryRef,year,population\nAF,1960,9616353\nAF,1961,9799379\nAF,1962,9989846\n"
def t104W : Web := { fetchText := fun x => if x = B ++ "countries.csv" then some countriesCsv
  else if x = B ++ "country_slice.csv" then some countrySliceCsv else none }
def t104 : Processed := processFromMetadata P t104W true (B ++ "test104-metadata.json") (parseJson t104M)

def t128M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"The name properties of the column descriptions MUST be unique within a given table description.\",\n  \"url\": \"tree-ops.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"name\": \"GID\", \"titles\": \"GID\"},\n      {\"name\": \"GID\", \"titles\": \"On Street\"},\n      {\"name\": \"GID\", \"titles\": \"Species\"},\n      {\"name\": \"GID\", \"titles\": \"Trim Cycle\"},\n      {\"name\": \"GID\", \"titles\": \"Inventory Date\"}\n    ]\n  }\n}"
def t128W : Web := { fetchText := fun _ => none }
def t128 : Processed := processFromMetadata P t128W true (B ++ "test128-metadata.json") (parseJson t128M)

def t135M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"Values MUST NOT use list objects or set objects.\",\n  \"rdf:value\": {\"@list\": [1, 2, 3]},\n  \"url\": \"tree-ops.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"GID\"},\n      {\"titles\": \"On Street\"},\n      {\"titles\": \"Species\"},\n      {\"titles\": \"Trim Cycle\"},\n      {\"titles\": \"Inventory Date\"}\n    ]\n  }\n}"
def t135W : Web := { fetchText := fun _ => none }
def t135 : Processed := processFromMetadata P t135W true (B ++ "test135-metadata.json") (parseJson t135M)

def t142M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"If a @value property is used on an object, that object MUST NOT have any other properties aside from either @type or @language, and MUST NOT have both @type and @language as properties. The value of the @value property MUST be a string, number, or boolean value.\",\n  \"rdfs:label\": \"@value with @language and @type\",\n  \"rdf:value\": {\"@value\": \"foo\", \"@language\": \"en\", \"@type\": \"xsd:string\"},\n  \"url\": \"tree-ops.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"GID\"},\n      {\"titles\": \"On Street\"},\n      {\"titles\": \"Species\"},\n      {\"titles\": \"Trim Cycle\"},\n      {\"titles\": \"Inventory Date\"}\n    ]\n  }\n}"
def t142W : Web := { fetchText := fun _ => none }
def t142 : Processed := processFromMetadata P t142W true (B ++ "test142-metadata.json") (parseJson t142M)

def t143M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"If a @value property is used on an object, that object MUST NOT have any other properties aside from either @type or @language, and MUST NOT have both @type and @language as properties. The value of the @value property MUST be a string, number, or boolean value.\",\n  \"rdfs:label\": \"@value with extra properties\",\n  \"rdf:value\": {\"@value\": \"foo\", \"@language\": \"en\", \"schema:name\": \"bar\"},\n  \"url\": \"tree-ops.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"GID\"},\n      {\"titles\": \"On Street\"},\n      {\"titles\": \"Species\"},\n      {\"titles\": \"Trim Cycle\"},\n      {\"titles\": \"Inventory Date\"}\n    ]\n  }\n}"
def t143W : Web := { fetchText := fun _ => none }
def t143 : Processed := processFromMetadata P t143W true (B ++ "test143-metadata.json") (parseJson t143M)

def t144M : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"rdfs:comment\": \"A @language property MUST NOT be used on an object unless it also has a @value property.\",\n  \"rdfs:label\": \"@language outside of @value\",\n  \"rdf:value\": {\n    \"@language\": \"en\",\n    \"schema:name\": \"foo\"\n  },\n  \"url\": \"tree-ops.csv\",\n  \"tableSchema\": {\n    \"columns\": [\n      {\"titles\": \"GID\"},\n      {\"titles\": \"On Street\"},\n      {\"titles\": \"Species\"},\n      {\"titles\": \"Trim Cycle\"},\n      {\"titles\": \"Inventory Date\"}\n    ]\n  }\n}"
def t144W : Web := { fetchText := fun _ => none }
def t144 : Processed := processFromMetadata P t144W true (B ++ "test144-metadata.json") (parseJson t144M)

/-! ## Positive tests with RDF output (minimal mode; the subject of the row is blank node 3) -/

/- `test188_rdf`: test188.ttl, every date format of the test gives 2015-03-22 (with `Z` for the
   two formats with a time zone). -/
#guard t188.diag.errors = [] ∧ validationErrors t188.group = [] ∧
  sameTriples (csv2rdf .minimal t188.group)
    ([("yyyy%2DMM%2Ddd", "2015-03-22"), ("yyyyMMdd", "2015-03-22"), ("dd%2DMM%2Dyyyy", "2015-03-22"),
      ("d%2DM%2Dyyyy", "2015-03-22"), ("MM%2Ddd%2Dyyyy", "2015-03-22"), ("M%2Dd%2Dyyyy", "2015-03-22"),
      ("dd%2FMM%2Fyyyy", "2015-03-22"), ("d%2FM%2Fyyyy", "2015-03-22"), ("MM%2Fdd%2Fyyyy", "2015-03-22"),
      ("M%2Fd%2Fyyyy", "2015-03-22"), ("dd.MM.yyyy", "2015-03-22"), ("d.M.yyyy", "2015-03-22"),
      ("MM.dd.yyyy", "2015-03-22"), ("M.d.yyyy", "2015-03-22"), ("yyyy%2DMM%2DddX", "2015-03-22Z"),
      ("dd.MM.yyyy%20XXX", "2015-03-22Z")].map fun (n, v) => (⟨.bnode 3, u "test188.csv" n, typed v "date"⟩ : Triple)) = true

/- `test189_rdf`: test189.ttl (time formats; `X` with `-05` and `XX` with `+0800`). -/
#guard t189.diag.errors = [] ∧ validationErrors t189.group = [] ∧
  sameTriples (csv2rdf .minimal t189.group)
    ([("HH%3Amm%3Ass", "15:02:37"), ("HHmmss", "15:02:37"), ("HH%3Amm", "15:02:00"), ("HHmm", "15:02:00"),
      ("HH%3Amm%3AssX", "15:02:37-05:00"), ("HHmm%20XX", "15:02:00+08:00")].map
      fun (n, v) => (⟨.bnode 3, u "test189.csv" n, typed v "time"⟩ : Triple)) = true

/- `test195_rdf`: test195.ttl (lengths 5, 0, 19 bytes, 2 bytes all match; the empty string
   cell is null and gives no triple). -/
#guard t195.diag.errors = [] ∧ validationErrors t195.group = [] ∧
  sameTriples (csv2rdf .minimal t195.group)
    [⟨.bnode 3, u "test195.csv" "NMTOKEN", typed "token" "NMTOKEN"⟩,
     ⟨.bnode 3, u "test195.csv" "base64Binary", typed "U2VuZCByZWluZm9yY2VtZW50cw==" "base64Binary"⟩,
     ⟨.bnode 3, u "test195.csv" "hexBinary", typed "0FB7" "hexBinary"⟩] = true

/- `test228_rdf`: test228.ttl (length 1 applies to each item of the list). -/
#guard t228.diag.errors = [] ∧ validationErrors t228.group = [] ∧
  sameTriples (csv2rdf .minimal t228.group)
    [⟨.bnode 3, u "test228.csv" "list", typed "a" "NMTOKEN"⟩, ⟨.bnode 3, u "test228.csv" "list", typed "b" "NMTOKEN"⟩,
     ⟨.bnode 3, u "test228.csv" "list", typed "c" "NMTOKEN"⟩] = true

/- `test254_valid`: PositiveValidationTest (the row references itself). -/
#guard t254.diag.errors = [] ∧ validationErrors t254.group = [] ∧
  (t254.group.tables.headD default).rows.map (·.referencedRows) = [[(1, (1, 1))]]

/-! ## Negative validation tests -/

/- `test161_invalid`: NegativeValidationTest: "10.1" is not an integer, "10.10e1" not a
   decimal, "foo" not a double: three cell errors. -/
#guard t161.diag.errors = [] ∧ (validationErrors t161.group).length = 3

/- `test216_invalid`: NegativeRdfTest / NegativeValidationTest: "Applications MUST raise an
   error if both minInclusive and minExclusive are specified" (Metadata §5.11.2). -/
#guard t216.diag.errors ≠ []

/-! ## Negative metadata tests: normalization (Metadata §6) raises an error, before any file
    is fetched. -/

def normErrors (m : String) (f : String) : List String := (processMetadata P (B ++ f) (parseJson m)).2.errors

/- `test089` (missing tables in TableGroup), `test090` (missing url in Table), `test128`
   (duplicate column names), `test135` (@list value), `test142` (@value with @language and
   @type), `test143` (@value with extra properties), `test144` (@language outside of @value). -/
#guard normErrors t089M "test089-metadata.json" ≠ [] ∧ normErrors t090M "test090-metadata.json" ≠ [] ∧
  normErrors t128M "test128-metadata.json" ≠ [] ∧ normErrors t135M "test135-metadata.json" ≠ [] ∧
  normErrors t142M "test142-metadata.json" ≠ [] ∧ normErrors t143M "test143-metadata.json" ≠ [] ∧
  normErrors t144M "test144-metadata.json" ≠ []

/- `test104`: invalid columnReference (a foreign key naming a column that has only titles): an
   error of the metadata (the error is raised when column references are checked, Metadata
   §5.1.4, after normalization). -/
#guard t104.diag.errors ≠ []

end Owl2Verify.SemWeb.Full.Csvw.TestSuite2
