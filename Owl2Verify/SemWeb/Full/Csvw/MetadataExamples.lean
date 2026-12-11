import Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf
import Owl2Verify.SemWeb.Full.Csvw.JsonText

/-!
  Owl2Verify.SemWeb.Full.Csvw.MetadataExamples

  Examples of the Metadata Vocabulary, transcribed verbatim:
  * §5.7.1 Examples 38 and 39.
  Every check that runs metadata processing (`processMetadata`, hence `processObject`) is a
  build-time `#guard` (evaluation by compiled code), not a kernel proof: `processObject` and
  its local helpers are mutually recursive and Lean compiles them by well-founded recursion,
  which the kernel does not evaluate.  The other checks are kernel proofs. (tree-ops with aboutUrl on the schema, resp. on every column),
    applied to the tree-ops CSV of the Model (§8.2.1, Example 13 of the Model): the claim "The
    equivalent effect could be achieved by using the aboutUrl property on each column" is
    checked on the annotated cells and on the RDF output;
  * §6.1 normalization Examples 41-49 (with the `[...]` placeholders replaced by `{}`,
    erratum #855/#857, and the syntax errors noted in Observation M6);
  * further checks of the property-type error rules, datatype description errors and
    compatibility.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Csvw.MetadataExamples
open Owl2Verify.SemWeb.Full.Csvw

def treeOpsCsv : String :=
  "GID,On Street,Species,Trim Cycle,Inventory Date\n1,ADDISON AV,Celtis australis,Large Tree Routine Prune,10/18/2010\n2,EMERSON ST,Liquidambar styraciflua,Large Tree Routine Prune,6/2/2010\n"

def web : Web := { fetchText := fun u => if u = "http://example.org/tree-ops.csv" then some treeOpsCsv else none }

/-- Metadata Example 38. -/
def ex38 : String := "{\n  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],\n  \"url\": \"tree-ops.csv\",\n  \"dc:title\": \"Tree Operations\",\n  \"dcat:keyword\": [\"tree\", \"street\", \"maintenance\"],\n  \"dc:publisher\": {\n    \"schema:name\": \"Example Municipality\",\n    \"schema:url\": {\"@id\": \"http://example.org\"}\n  },\n  \"dc:license\": {\"@id\": \"http://opendefinition.org/licenses/cc-by/\"},\n  \"dc:modified\": {\"@value\": \"2010-12-31\", \"@type\": \"xsd:date\"},\n  \"tableSchema\": {\n    \"columns\": [{\n      \"name\": \"GID\",\n      \"titles\": [\"GID\", \"Generic Identifier\"],\n      \"dc:description\": \"An identifier for the operation on a tree.\",\n      \"datatype\": \"string\",\n      \"required\": true\n    }, {\n      \"name\": \"on_street\",\n      \"titles\": \"On Street\",\n      \"dc:description\": \"The street that the tree is on.\",\n      \"datatype\": \"string\"\n    }, {\n      \"name\": \"species\",\n      \"titles\": \"Species\",\n      \"dc:description\": \"The species of the tree.\",\n      \"datatype\": \"string\"\n    }, {\n      \"name\": \"trim_cycle\",\n      \"titles\": \"Trim Cycle\",\n      \"dc:description\": \"The operation performed on the tree.\",\n      \"datatype\": \"string\"\n    }, {\n      \"name\": \"inventory_date\",\n      \"titles\": \"Inventory Date\",\n      \"dc:description\": \"The date of the operation that was performed.\",\n      \"datatype\": {\"base\": \"date\", \"format\": \"M/d/yyyy\"}\n    }],\n    \"primaryKey\": \"GID\",\n    \"aboutUrl\": \"#gid-{GID}\"\n  }\n}"

/-- Metadata Example 39. -/
def ex39 : String := "{\n  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],\n  \"url\": \"tree-ops.csv\",\n  \"dc:title\": \"Tree Operations\",\n  \"dcat:keyword\": [\"tree\", \"street\", \"maintenance\"],\n  \"dc:publisher\": {\n    \"schema:name\": \"Example Municipality\",\n    \"schema:url\": {\"@id\": \"http://example.org\"}\n  },\n  \"dc:license\": {\"@id\": \"http://opendefinition.org/licenses/cc-by/\"},\n  \"dc:modified\": {\"@value\": \"2010-12-31\", \"@type\": \"xsd:date\"},\n  \"tableSchema\": {\n    \"columns\": [{\n      \"name\": \"GID\",\n      \"titles\": [\"GID\", \"Generic Identifier\"],\n      \"aboutUrl\": \"#gid-{GID}\",\n      \"dc:description\": \"An identifier for the operation on a tree.\",\n      \"datatype\": \"string\",\n      \"required\": true\n    }, {\n      \"name\": \"on_street\",\n      \"titles\": \"On Street\",\n      \"aboutUrl\": \"#gid-{GID}\",\n      \"dc:description\": \"The street that the tree is on.\",\n      \"datatype\": \"string\"\n    }, {\n      \"name\": \"species\",\n      \"titles\": \"Species\",\n      \"aboutUrl\": \"#gid-{GID}\",\n      \"dc:description\": \"The species of the tree.\",\n      \"datatype\": \"string\"\n    }, {\n      \"name\": \"trim_cycle\",\n      \"titles\": \"Trim Cycle\",\n      \"aboutUrl\": \"#gid-{GID}\",\n      \"dc:description\": \"The operation performed on the tree.\",\n      \"datatype\": \"string\"\n    }, {\n      \"name\": \"inventory_date\",\n      \"titles\": \"Inventory Date\",\n      \"aboutUrl\": \"#gid-{GID}\",\n      \"dc:description\": \"The date of the operation that was performed.\",\n      \"datatype\": {\"base\": \"date\", \"format\": \"M/d/yyyy\"}\n    }],\n    \"primaryKey\": \"GID\"\n  }\n}"

def p38 : Processed := processFromMetadata sampleParams web true "http://example.org/tree-ops.csv-metadata.json" (parseJson ex38)
def p39 : Processed := processFromMetadata sampleParams web true "http://example.org/tree-ops.csv-metadata.json" (parseJson ex39)

def aboutUrls (p : Processed) : List (List (Option String)) :=
  p.group.tables.flatMap fun t => t.rows.map fun r => r.cells.map (·.aboutUrl)

/- `ex38_about`: §5.7 inheritance: the schema's aboutUrl gives every cell of a row the subject
    `#gid-{GID}`, expanded with the row's GID and resolved against the table URL. -/
#guard aboutUrls p38 = [List.replicate 5 (some "http://example.org/tree-ops.csv#gid-1"),
                     List.replicate 5 (some "http://example.org/tree-ops.csv#gid-2")]

/- `ex38_valid`:-/
#guard p38.diag.errors = [] ∧ validationErrors p38.group = []

/- `ex38_dates`: The date format "M/d/yyyy" parses "10/18/2010" and "6/2/2010". -/
#guard (p38.group.tables.flatMap fun t => t.rows.map fun r => (r.cell? 5).map (·.value)) =
      [some (.one (.val "2010-10-18" .date none none)), some (.one (.val "2010-06-02" .date none none))]

/- `ex39_equivalent`: Example 39 has "the equivalent effect": same subjects, same RDF in both modes. -/
#guard aboutUrls p39 = aboutUrls p38 ∧ csv2rdf .minimal p39.group = csv2rdf .minimal p38.group

/- `ex38_common`: The table-level common properties of Example 38 in standard mode: dc:title with the default
    language, the node object dc:publisher, dc:license, dc:modified typed xsd:date. -/
#guard let g := csv2rdf .standard p38.group
    g.contains ⟨.bnode 1, .iri "http://purl.org/dc/terms/title", .lit "Tree Operations" rdfLangString (some "en")⟩ ∧
    g.contains ⟨.bnode 1, .iri "http://purl.org/dc/terms/license", .iri "http://opendefinition.org/licenses/cc-by/"⟩ ∧
    g.contains ⟨.bnode 1, .iri "http://purl.org/dc/terms/modified", .lit "2010-12-31" (nsXsd ++ "date") none⟩ ∧
    g.contains ⟨.bnode 2, .iri "http://schema.org/url", .iri "http://example.org"⟩ ∧
    g.contains ⟨.bnode 1, .iri "http://purl.org/dc/terms/publisher", .bnode 2⟩ = true

/-! ## §6.1 normalization examples -/

/- Example 41 verbatim: `{ "http://www.w3.org/ns/csvw", { "@language": "en" } }` is not JSON
    (an object whose first member has no name), nor is `[...]` (Observation M6). -/
/-- `ex41` with the JSON repaired: @context braces → array, `[...]` → {}, trailing comma removed. -/
def ex41f : String := "{\n  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],\n  \"@type\": \"Table\",\n  \"url\": \"http://example.com/table.csv\",\n  \"tableSchema\": {},\n  \"dc:title\": \"The title of this Table\"\n}"

def ex41 : String := "{\n  \"@context\": { \"http://www.w3.org/ns/csvw\", { \"@language\": \"en\" } },\n  \"@type\": \"Table\",\n  \"url\": \"http://example.com/table.csv\",\n  \"tableSchema\": [...],\n  \"dc:title\": \"The title of this Table\"\n}"
theorem ex41_not_json : (parseJson ex41 == .null) = true := by decide +kernel

def norm (s : String) : Json := (processMetadata sampleParams "http://example.com/metadata.json" (parseJson s)).1

/- `ex41_42`: Example 41 ⇒ Example 42: the string becomes a value object with the default language. -/
#guard ((norm ex41f).get? "dc:title" == some (.obj [("@value", .str "The title of this Table"), ("@language", .str "en")])) = true

/- Example 44 ⇒ Example 45. -/
/-- `ex44` with the JSON repaired: @context braces → array, `[...]` → {}, trailing comma removed. -/
def ex44f : String := "{\n  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],\n  \"@type\": \"Table\",\n  \"url\": \"http://example.com/table.csv\",\n  \"tableSchema\": {},\n  \"dc:title\": [\n    \"The title of this Table\",\n    {\"@value\": \"Der Titel dieser Tabelle\", \"@language\": \"de\"}\n  ]\n}"

def ex44 : String := "{\n  \"@context\": { \"http://www.w3.org/ns/csvw\", { \"@language\": \"en\" } },\n  \"@type\": \"Table\",\n  \"url\": \"http://example.com/table.csv\",\n  \"tableSchema\": [...],\n  \"dc:title\": [\n    \"The title of this Table\",\n    {\"@value\": \"Der Titel dieser Tabelle\", \"@language\": \"de\"}\n  ]\n}"
/- `ex44_45`:-/
#guard ((norm ex44f).get? "dc:title" == some (.arr [.obj [("@value", .str "The title of this Table"), ("@language", .str "en")],
                .obj [("@value", .str "Der Titel dieser Tabelle"), ("@language", .str "de")]])) = true

/- Example 46 ⇒ Example 47: link property and @id resolved against @base. -/
/-- `ex46` with the JSON repaired: @context braces → array, `[...]` → {}, trailing comma removed. -/
def ex46f : String := "{\n  \"@context\": [ \"http://www.w3.org/ns/csvw\", { \"@base\": \"http://example.com/\" } ],\n  \"@type\": \"Table\",\n  \"url\": \"table.csv\",\n  \"tableSchema\": {},\n  \"schema:url\": {\"@id\": \"table.csv\"}\n}"

def ex46 : String := "{\n  \"@context\": [ \"http://www.w3.org/ns/csvw\", { \"@base\": \"http://example.com/\" } ],\n  \"@type\": \"Table\",\n  \"url\": \"table.csv\",\n  \"tableSchema\": [...],\n  \"schema:url\": {\"@id\": \"table.csv\"}\n}"
/- `ex46_47`:-/
#guard ((norm ex46f).get? "url" == some (.str "http://example.com/table.csv")) = true ∧
    ((norm ex46f).get? "schema:url" == some (.obj [("@id", .str "http://example.com/table.csv")])) = true

/- Example 48 ⇒ Example 49 (Example 48 has a trailing comma, Observation M6; removed). -/
/-- `ex48` with the JSON repaired: @context braces → array, `[...]` → {}, trailing comma removed. -/
def ex48f : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"@type\": \"Table\",\n  \"url\": \"http://example.com/table.csv\",\n  \"tableSchema\": {},\n  \"dc:publisher\": [{\n    \"schema:name\": \"Example Municipality\",\n    \"schema:url\": {\"@id\": \"http://example.org\"}\n  }]\n}"

def ex48 : String := "{\n  \"@context\": \"http://www.w3.org/ns/csvw\",\n  \"@type\": \"Table\",\n  \"url\": \"http://example.com/table.csv\",\n  \"tableSchema\": [...],\n  \"dc:publisher\": [{\n    \"schema:name\": \"Example Municipality\",\n    \"schema:url\": {\"@id\": \"http://example.org\"}\n  }],\n}"
theorem ex48_not_json : (parseJson ex48 == .null) = true := by decide +kernel
/- `ex48_49`:-/
#guard ((norm ex48f).get? "dc:publisher" == some (.arr [.obj [("schema:name", .obj [("@value", .str "Example Municipality")]),
                      ("schema:url", .obj [("@id", .str "http://example.org")])]])) = true

/-! ## Error rules -/

def diagOf (s : String) : Diag := (processMetadata sampleParams "http://example.com/m.json" (parseJson s)).2

/- `invalid_bool_warns`: §5.1 / §4: an invalid atomic value gives a warning and the property is ignored. -/
#guard let d := diagOf "{\"@context\": \"http://www.w3.org/ns/csvw\", \"url\": \"t.csv\", \"suppressOutput\": \"yes\"}"
    d.errors = [] ∧ d.warnings = ["invalid value for suppressOutput"]

/- `missing_url_error`: §5.4.2: url is required. -/
#guard (diagOf "{\"@context\": \"http://www.w3.org/ns/csvw\", \"tableSchema\": {}}").errors = ["missing required property url"]

/- `bad_context_error`: §5.2: an invalid @context is an error. -/
#guard (diagOf "{\"@context\": \"http://example.org/other\", \"url\": \"t.csv\"}").errors = ["invalid @context"]

/- `datatype_errors`: §5.11.2: "length < minLength" and a value facet on a string type are errors. -/
#guard (diagOf "{\"@context\": \"http://www.w3.org/ns/csvw\", \"url\": \"t.csv\", \"datatype\": {\"base\": \"string\", \"length\": 2, \"minLength\": 3, \"minimum\": \"5\"}}").errors =
      ["length < minLength", "value facet on a datatype that is not numeric, date/time or duration"]

/- `datatype_bounds_error`: §5.11.2: minimum > maximum is an error ("maxInclusive < minInclusive"). -/
#guard (diagOf "{\"@context\": \"http://www.w3.org/ns/csvw\", \"url\": \"t.csv\", \"datatype\": {\"base\": \"integer\", \"minimum\": 5, \"maximum\": 3}}").errors =
      ["maxInclusive < minInclusive"]

/- `common_list_error`: §5.8.2: a common property value using @list (outside the JSON-LD dialect) is an error. -/
#guard (diagOf "{\"@context\": \"http://www.w3.org/ns/csvw\", \"url\": \"t.csv\", \"dc:x\": {\"@list\": [1]}}").errors ≠ []

/-! ## Compatibility (§5.5.1) -/

theorem lang_match : langMatch "en" "en-US" = true ∧ langMatch "en" "de" = false ∧ langMatch "und" "fr" = true := by
  decide +kernel

/-- Titles match if one title is shared with matching languages; when not validating a name
    against titles-only is also accepted. -/
theorem columns_compat :
    let a := parseJson "{\"titles\": {\"en\": [\"GID\", \"Generic Identifier\"]}}"
    let b := parseJson "{\"titles\": {\"und\": [\"GID\"]}}"
    let c := parseJson "{\"name\": \"x\"}"
    columnsCompatible true a b = true ∧ columnsCompatible true c b = false ∧ columnsCompatible false c b = true := by
  decide +kernel

/-- Observation L1 (Model §5.3 Example 5): the template `/csvm?file={url}` expands, under
    RFC 6570 simple expansion, with the URL percent-encoded and without the ".json" the text
    shows ("http://example.org/csvm?file=http://example.org/south-west/devon.csv.json"). -/
theorem csvm_template :
    expandTemplateSimple "/csvm?file={url}" [("url", .one "http://example.org/south-west/devon.csv")] =
      "/csvm?file=http%3A%2F%2Fexample.org%2Fsouth-west%2Fdevon.csv" := by decide +kernel

end Owl2Verify.SemWeb.Full.Csvw.MetadataExamples
