import Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf
import Owl2Verify.SemWeb.Full.Csvw.Csv2Json
import Owl2Verify.SemWeb.Full.Csvw.JsonText

/-!
  Owl2Verify.SemWeb.Full.Csvw.Examples2

  Completion pass (December 2026): the two worked examples of csv2rdf §7 / csv2json §6 that the
  first pass did not run, end to end, checked by `#guard` (compiled evaluation, not kernel
  proofs; see `Examples`):
  * csv2rdf §7.2 / csv2json §6.2 "tree-ops-ext" (a single table with notes, common properties,
    a default language, a list-valued column, a boolean format with a default, an xml column,
    a suppressed column and an about URL): csv2rdf Examples 6-9, csv2json Examples 5-8;
  * csv2rdf §7.4 / csv2json §6.4 "public sector roles and salaries" (a table group of four
    tables, two suppressed, schemas referenced by URL, foreign keys between schemas, virtual
    columns, null values): csv2rdf Examples 14-24, csv2json Examples 13-23.
  Inputs are copied verbatim from the HTML of the documents (`complete/scripts/ex.py`; the
  csv2rdf and csv2json copies of the inputs are identical).  Blank nodes of the expected Turtle
  are renamed to the numbers the algorithm allocates; JSON objects are compared with member
  order ignored (`jsonEquiv`); typed literals of the expected Turtle are compared after mapping
  their lexical form to the canonical one (`canonTerm`: the documents write `"8.67"^^xsd:double`
  where the parsed value's canonical form is `8.67E0`; RDF 1.1 makes both the same value).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Csvw.Examples2
open Owl2Verify.SemWeb.Full.Csvw

/-- A typed literal with a built-in XSD datatype, rewritten to the canonical lexical form of its
    value (the identity on other terms). -/
def canonTerm : Term → Term
  | .lit lex dt none =>
    match Builtin.ofIri dt with
    | some b => .lit ((lexCanon b lex).getD lex) dt none
    | none => .lit lex dt none
  | t => t

def canonGraph (g : Graph) : Graph := g.map fun t => ⟨canonTerm t.s, t.p, canonTerm t.o⟩

def lstr (v : String) : Term := .lit v xsdString none
def lEn (v : String) : Term := .lit v rdfLangString (some "en")
def typed (v dt : String) : Term := .lit v (nsXsd ++ dt) none

/-! ## csv2rdf §7.2 / csv2json §6.2: tree-ops-ext -/

/-- Example 6 (verbatim from the document). -/
def treeOpsExtCsv : String := "GID,On Street,Species,Trim Cycle,Diameter at Breast Ht,Inventory Date,Comments,Protected,KML
1,ADDISON AV,Celtis australis,Large Tree Routine Prune,11,10/18/2010,,,\"<Point><coordinates>-122.156485,37.440963</coordinates></Point>\"
2,EMERSON ST,Liquidambar styraciflua,Large Tree Routine Prune,11,6/2/2010,,,\"<Point><coordinates>-122.156749,37.440958</coordinates></Point>\"
6,ADDISON AV,Robinia pseudoacacia,Large Tree Routine Prune,29,6/1/2010,cavity or decay; trunk decay; codominant leaders; included bark; large leader or limb decay; previous failure root damage; root decay;  beware of BEES,YES,\"<Point><coordinates>-122.156299,37.441151</coordinates></Point>\""

/-- Example 7 (verbatim from the document). -/
def treeOpsExtMeta : String := "{
  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],
  \"@id\": \"http://example.org/tree-ops-ext\",
  \"url\": \"tree-ops-ext.csv\",
  \"dc:title\": \"Tree Operations\",
  \"dcat:keyword\": [\"tree\", \"street\", \"maintenance\"],
  \"dc:publisher\": [{
    \"schema:name\": \"Example Municipality\",
    \"schema:url\": {\"@id\": \"http://example.org\"}
  }],
  \"dc:license\": {\"@id\": \"http://opendefinition.org/licenses/cc-by/\"},
  \"dc:modified\": {\"@value\": \"2010-12-31\", \"@type\": \"xsd:date\"},
  \"notes\": [{
    \"@type\": \"oa:Annotation\",
    \"oa:hasTarget\": {\"@id\": \"http://example.org/tree-ops-ext\"},
    \"oa:hasBody\": {
      \"@type\": \"oa:EmbeddedContent\",
      \"rdf:value\": \"This is a very interesting comment about the table; it's a table!\",
      \"dc:format\": {\"@value\": \"text/plain\"}
    }
  }],
  \"dialect\": {\"trim\": true},
  \"tableSchema\": {
    \"columns\": [{
      \"name\": \"GID\",
      \"titles\": [
        \"GID\",
        \"Generic Identifier\"
      ],
      \"dc:description\": \"An identifier for the operation on a tree.\",
      \"datatype\": \"string\",
      \"required\": true, 
      \"suppressOutput\": true
    }, {
      \"name\": \"on_street\",
      \"titles\": \"On Street\",
      \"dc:description\": \"The street that the tree is on.\",
      \"datatype\": \"string\"
    }, {
      \"name\": \"species\",
      \"titles\": \"Species\",
      \"dc:description\": \"The species of the tree.\",
      \"datatype\": \"string\"
    }, {
      \"name\": \"trim_cycle\",
      \"titles\": \"Trim Cycle\",
      \"dc:description\": \"The operation performed on the tree.\",
      \"datatype\": \"string\",
      \"lang\": \"en\"
    }, {
      \"name\": \"dbh\",
      \"titles\": \"Diameter at Breast Ht\",
      \"dc:description\": \"Diameter at Breast Height (DBH) of the tree (in feet), measured 4.5ft above ground.\",
      \"datatype\": \"integer\"
    }, {
      \"name\": \"inventory_date\",
      \"titles\": \"Inventory Date\",
      \"dc:description\": \"The date of the operation that was performed.\",
      \"datatype\": {\"base\": \"date\", \"format\": \"M/d/yyyy\"}
    }, {
      \"name\": \"comments\",
      \"titles\": \"Comments\",
      \"dc:description\": \"Supplementary comments relating to the operation or tree.\",
      \"datatype\": \"string\",
      \"separator\": \";\"
    }, {
      \"name\": \"protected\",
      \"titles\": \"Protected\",
      \"dc:description\": \"Indication (YES / NO) whether the tree is subject to a protection order.\",
      \"datatype\": {\"base\": \"boolean\", \"format\": \"YES|NO\"},
      \"default\": \"NO\"
    }, {
      \"name\": \"kml\",
      \"titles\": \"KML\",
      \"dc:description\": \"KML-encoded description of tree location.\",
      \"datatype\": \"xml\"
    }],
    \"primaryKey\": \"GID\",
    \"aboutUrl\": \"http://example.org/tree-ops-ext#gid-{GID}\"
  }
}"

def webT : Web := { fetchText := fun u => if u = "http://example.org/tree-ops-ext.csv" then some treeOpsExtCsv else none }

/-- Model §6.1 starting from the metadata file (user metadata, csv2rdf Example 7). -/
def treeOpsExt : Processed :=
  processFromMetadata sampleParams webT false "http://example.org/tree-ops-ext.csv-metadata.json" (parseJson treeOpsExtMeta)

def gid (n : String) : Term := .iri ("http://example.org/tree-ops-ext#gid-" ++ n)
def tP (n : String) : Term := .iri ("http://example.org/tree-ops-ext.csv#" ++ n)
def xmlLit (v : String) : Term := .lit v (nsRdf ++ "XMLLiteral") none

/-- The items of the comments cell of row 3 as the document shows them (csv2rdf Examples 8
    and 9, csv2json Examples 7 and 8): leading spaces removed. -/
def docComments : List String :=
  ["cavity or decay", "trunk decay", "codominant leaders", "included bark", "large leader or limb decay",
   "previous failure root damage", "root decay", "beware of BEES"]

/-- The comments cell of row 3 of Example 6. -/
def commentsCell : String :=
  "cavity or decay; trunk decay; codominant leaders; included bark; large leader or limb decay; previous failure root damage; root decay;  beware of BEES"

/-- Model §6.4 step 5: "2. split the normalized string at the character specified by the column
    separator annotation. 3. unless the datatype base is string or anyAtomicType, strip leading
    and trailing whitespace from these strings."  The column's datatype is string, so the items
    keep their leading spaces (Observation R2). -/
def cellComments : List String := splitOnS commentsCell ";"

/-- csv2rdf Example 8 (tree-ops-ext-minimal.ttl), with the comment items as a parameter. -/
def treeOpsExtMinimalTtl (comments : List String) : Graph :=
  let row (g street species dbh date : String) (prot : String) (kml : String) (cs : List String) : List Triple :=
    [⟨gid g, tP "on_street", lstr street⟩, ⟨gid g, tP "species", lstr species⟩,
     ⟨gid g, tP "trim_cycle", lEn "Large Tree Routine Prune"⟩, ⟨gid g, tP "dbh", typed dbh "integer"⟩,
     ⟨gid g, tP "inventory_date", typed date "date"⟩] ++
    cs.map (fun c => ⟨gid g, tP "comments", lstr c⟩) ++
    [⟨gid g, tP "protected", typed prot "boolean"⟩, ⟨gid g, tP "kml", xmlLit kml⟩]
  row "1" "ADDISON AV" "Celtis australis" "11" "2010-10-18" "false"
    "<Point><coordinates>-122.156485,37.440963</coordinates></Point>" [] ++
  row "2" "EMERSON ST" "Liquidambar styraciflua" "11" "2010-06-02" "false"
    "<Point><coordinates>-122.156749,37.440958</coordinates></Point>" [] ++
  row "6" "ADDISON AV" "Robinia pseudoacacia" "29" "2010-06-01" "true"
    "<Point><coordinates>-122.156299,37.441151</coordinates></Point>" comments

/-- csv2rdf Example 9 (tree-ops-ext-standard.ttl): the group _:68fc08e5… = 0, the note = 1,
    its body = 2, the publisher = 3, the rows = 4, 6, 8. -/
def treeOpsExtStandardTtl (comments : List String) : Graph :=
  let T : Term := .iri "http://example.org/tree-ops-ext"
  let row (r k : Nat) (g : String) : List Triple :=
    [⟨T, csvwT "row", .bnode r⟩, ⟨.bnode r, rdfType, csvwT "Row"⟩,
     ⟨.bnode r, csvwT "rownum", typed (natToStr k) "integer"⟩,
     ⟨.bnode r, csvwT "url", .iri ("http://example.org/tree-ops-ext.csv#row=" ++ natToStr (k + 1))⟩,
     ⟨.bnode r, csvwT "describes", gid g⟩]
  [⟨.bnode 0, rdfType, csvwT "TableGroup"⟩, ⟨.bnode 0, csvwT "table", T⟩,
   ⟨T, rdfType, csvwT "Table"⟩, ⟨T, csvwT "url", .iri "http://example.org/tree-ops-ext.csv"⟩,
   ⟨T, .iri (nsDc ++ "title"), lEn "Tree Operations"⟩,
   ⟨T, .iri "http://www.w3.org/ns/dcat#keyword", lEn "tree"⟩,
   ⟨T, .iri "http://www.w3.org/ns/dcat#keyword", lEn "street"⟩,
   ⟨T, .iri "http://www.w3.org/ns/dcat#keyword", lEn "maintenance"⟩,
   ⟨T, .iri (nsDc ++ "publisher"), .bnode 3⟩,
   ⟨.bnode 3, .iri (nsSchema ++ "name"), lEn "Example Municipality"⟩,
   ⟨.bnode 3, .iri (nsSchema ++ "url"), .iri "http://example.org"⟩,
   ⟨T, .iri (nsDc ++ "license"), .iri "http://opendefinition.org/licenses/cc-by/"⟩,
   ⟨T, .iri (nsDc ++ "modified"), typed "2010-12-31" "date"⟩,
   ⟨T, csvwT "note", .bnode 1⟩,
   ⟨.bnode 1, rdfType, .iri "http://www.w3.org/ns/oa#Annotation"⟩,
   ⟨.bnode 1, .iri "http://www.w3.org/ns/oa#hasTarget", T⟩,
   ⟨.bnode 1, .iri "http://www.w3.org/ns/oa#hasBody", .bnode 2⟩,
   ⟨.bnode 2, rdfType, .iri "http://www.w3.org/ns/oa#EmbeddedContent"⟩,
   ⟨.bnode 2, .iri (nsRdf ++ "value"), lEn "This is a very interesting comment about the table; it's a table!"⟩,
   ⟨.bnode 2, .iri (nsDc ++ "format"), lstr "text/plain"⟩] ++
  row 4 1 "1" ++ row 6 2 "2" ++ row 8 3 "6" ++ treeOpsExtMinimalTtl comments

/- `treeOps_no_errors`: no errors; the three warnings are those of Observation P3 (each row
   ends with a quoted field). -/
#guard treeOpsExt.diag.errors = [] ∧ treeOpsExt.diag.warnings.length = 3

/- `treeOps_comments_trimmed_in_doc`: the document's items are the cell's items with the
   surrounding whitespace removed. -/
#guard cellComments.map trimS = docComments ∧ cellComments ≠ docComments

/- `treeOps_rdf_minimal_differs` (Observation R2): csv2rdf Example 8 is not the output of the
   algorithm: its comment items have no leading spaces ... -/
#guard sameTriples (csv2rdf .minimal treeOpsExt.group) (canonGraph (treeOpsExtMinimalTtl docComments)) = false

/- `treeOps_rdf_minimal`: ... and is the output once the items keep the spaces of the cell. -/
#guard sameTriples (csv2rdf .minimal treeOpsExt.group) (canonGraph (treeOpsExtMinimalTtl cellComments)) = true

/- `treeOps_rdf_standard`: csv2rdf Example 9, likewise (the common properties with the default
   language "en", the note as a JSON-LD node, the publisher node, the rows). -/
#guard sameTriples (csv2rdf .standard treeOpsExt.group) (canonGraph (treeOpsExtStandardTtl docComments)) = false
#guard sameTriples (csv2rdf .standard treeOpsExt.group) (canonGraph (treeOpsExtStandardTtl cellComments)) = true

/-- Example 7 (verbatim from the document). -/
def treeOpsExtMinimalJson : String := "[{
  \"@id\": \"http://example.org/tree-ops-ext#gid-1\",
  \"on_street\": \"ADDISON AV\",
  \"species\": \"Celtis australis\",
  \"trim_cycle\": \"Large Tree Routine Prune\",
  \"dbh\": 11,
  \"inventory_date\": \"2010-10-18\",
  \"protected\": false,
  \"kml\": \"<Point><coordinates>-122.156485,37.440963</coordinates></Point>\"
}, {
  \"@id\": \"http://example.org/tree-ops-ext#gid-2\",
  \"on_street\": \"EMERSON ST\",
  \"species\": \"Liquidambar styraciflua\",
  \"trim_cycle\": \"Large Tree Routine Prune\",
  \"dbh\": 11,
  \"inventory_date\": \"2010-06-02\",
  \"protected\": false,
  \"kml\": \"<Point><coordinates>-122.156749,37.440958</coordinates></Point>\"
}, {
  \"@id\": \"http://example.org/tree-ops-ext#gid-6\",
  \"on_street\": \"ADDISON AV\",
  \"species\": \"Robinia pseudoacacia\",
  \"trim_cycle\": \"Large Tree Routine Prune\",
  \"dbh\": 29,
  \"inventory_date\": \"2010-06-01\",
  \"comments\": [ \"cavity or decay\", 
    \"trunk decay\", 
    \"codominant leaders\", 
    \"included bark\",
    \"large leader or limb decay\", 
    \"previous failure root damage\", 
    \"root decay\", 
    \"beware of BEES\" ],
  \"protected\": true,
  \"kml\": \"<Point><coordinates>-122.156299,37.441151</coordinates></Point>\"
}]"

/-- Example 8 (verbatim from the document). -/
def treeOpsExtStandardJson : String := "{
  \"tables\": [{
    \"@id\": \"http://example.org/tree-ops-ext\",
    \"url\": \"http://example.org/tree-ops-ext.csv\",
    \"dc:title\": \"Tree Operations\",
    \"dcat:keyword\": [ \"tree\", \"street\", \"maintenance\" ],
    \"dc:publisher\": [{
      \"schema:name\": \"Example Municipality\",
      \"schema:url\": \"http://example.org\"
    }],
    \"dc:license\": \"http://opendefinition.org/licenses/cc-by/\",
    \"dc:modified\": \"2010-12-31\",
    \"notes\": [{
      \"@type\": \"oa:Annotation\",
      \"oa:hasTarget\": \"http://example.org/tree-ops-ext\",
      \"oa:hasBody\": {
        \"@type\": \"oa:EmbeddedContent\",
        \"rdf:value\": \"This is a very interesting comment about the table; it's a table!\",
        \"dc:format\": \"text/plain\"
      }
    }],
    \"row\": [{
      \"url\": \"http://example.org/tree-ops-ext.csv#row=2\",
      \"rownum\": 1,
      \"describes\": [{ 
        \"@id\": \"http://example.org/tree-ops-ext#gid-1\",
        \"on_street\": \"ADDISON AV\",
        \"species\": \"Celtis australis\",
        \"trim_cycle\": \"Large Tree Routine Prune\",
        \"dbh\": 11,
        \"inventory_date\": \"2010-10-18\",
        \"protected\": false,
        \"kml\": \"<Point><coordinates>-122.156485,37.440963</coordinates></Point>\"
      }]
    }, {
      \"url\": \"http://example.org/tree-ops-ext.csv#row=3\",
      \"rownum\": 2,
      \"describes\": [{ 
        \"@id\": \"http://example.org/tree-ops-ext#gid-2\",
        \"on_street\": \"EMERSON ST\",
        \"species\": \"Liquidambar styraciflua\",
        \"trim_cycle\": \"Large Tree Routine Prune\",
        \"dbh\": 11,
        \"inventory_date\": \"2010-06-02\",
        \"protected\": false,
        \"kml\": \"<Point><coordinates>-122.156749,37.440958</coordinates></Point>\"
      }]
    }, {
      \"url\": \"http://example.org/tree-ops-ext.csv#row=4\",
      \"rownum\": 3,
      \"describes\": [{  
        \"@id\": \"http://example.org/tree-ops-ext#gid-6\",
        \"on_street\": \"ADDISON AV\",
        \"species\": \"Robinia pseudoacacia\",
        \"trim_cycle\": \"Large Tree Routine Prune\",
        \"dbh\": 29,
        \"inventory_date\": \"2010-06-01\",
        \"comments\": [ \"cavity or decay\", 
          \"trunk decay\", 
          \"codominant leaders\", 
          \"included bark\",
          \"large leader or limb decay\", 
          \"previous failure root damage\", 
          \"root decay\", 
          \"beware of BEES\" ],
        \"protected\": true,
        \"kml\": \"<Point><coordinates>-122.156299,37.441151</coordinates></Point>\"
      }]
    }]
  }]
}"

/-- Replace the members "comments" (arrays of strings) by the items of the cell. -/
def withCellComments : Nat → Json → Json
  | 0, j => j
  | f + 1, .arr xs => .arr (xs.map (withCellComments f))
  | f + 1, .obj kvs =>
    .obj (kvs.map fun (k, v) => if k = "comments" then (k, .arr (cellComments.map .str)) else (k, withCellComments f v))
  | _ + 1, j => j

/- `treeOps_json_minimal`: csv2json Example 7 (differs only in the comment items, R2). -/
#guard jsonEquiv 20 (csv2jsonMinimal treeOpsExt.group) (parseJson treeOpsExtMinimalJson) = false
#guard jsonEquiv 20 (csv2jsonMinimal treeOpsExt.group) (withCellComments 20 (parseJson treeOpsExtMinimalJson)) = true

/- `treeOps_json_standard`: csv2json Example 8 (likewise; common properties compacted by csv2json
   §5, the note, the rows). -/
#guard jsonEquiv 20 (csv2jsonStandard treeOpsExt.group) (parseJson treeOpsExtStandardJson) = false
#guard jsonEquiv 20 (csv2jsonStandard treeOpsExt.group) (withCellComments 20 (parseJson treeOpsExtStandardJson)) = true

/-! ## csv2rdf §7.4 / csv2json §6.4: public sector roles and salaries -/

/-- Example 14 (verbatim from the document). -/
def orgsCsv : String := "Organization Unique Reference,Organization Name,Department Reference
hefce.ac.uk,Higher Education Funding Council for England,bis.gov.uk
bis.gov.uk,\"Department for Business, Innovation and Skills\",xx"

/-- Example 15 (verbatim from the document). -/
def profsCsv : String := "Profession
Finance
Information Technology
Operational Delivery
Policy"

/-- Example 16 (verbatim from the document). -/
def seniorCsv : String := "Post Unique Reference,Name,Grade,Job Title,Reports to Senior Post,Profession,Organization Reference
90115,Steve Egan,SCS1A,Deputy Chief Executive,90334,Finance,hefce.ac.uk
90334,Sir Alan Langlands,SCS4,Chief Executive,xx,Policy,hefce.ac.uk"

/-- Example 17 (verbatim from the document). -/
def juniorCsv : String := "Reporting Senior Post,Grade,Payscale Minimum (£),Payscale Maximum (£),Generic Job Title,Number of Posts (FTE),Profession,Organization Reference
90115,4,17426,20002,Administrator,8.67,Operational Delivery,hefce.ac.uk
90115,5,19546,22478,Administrator,0.5,Operational Delivery,hefce.ac.uk"

/-- Example 18 (verbatim from the document). -/
def groupMeta : String := "{
  \"@type\": \"TableGroup\",
  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],
  \"tables\": [{
    \"url\": \"gov.uk/data/organizations.csv\",
    \"tableSchema\": \"gov.uk/schema/organizations.json\",
    \"suppressOutput\": true
  }, {
    \"url\": \"gov.uk/data/professions.csv\",
    \"tableSchema\": \"gov.uk/schema/professions.json\",
    \"suppressOutput\": true
  }, {
    \"url\": \"senior-roles.csv\",
    \"tableSchema\": \"gov.uk/schema/senior-roles.json\"
  }, {
    \"url\": \"junior-roles.csv\",
    \"tableSchema\": \"gov.uk/schema/junior-roles.json\"
  }]
}"

/-- Example 19 (verbatim from the document). -/
def orgsSchema : String := "{
  \"@id\": \"http://example.org/gov.uk/schema/organizations.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"columns\": [{
    \"name\": \"ref\",
    \"titles\": \"Organization Unique Reference\",
    \"datatype\": \"string\",
    \"required\": true,
    \"propertyUrl\": \"dc:identifier\"
  }, {
    \"name\": \"name\",
    \"titles\": \"Organization Name\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"foaf:name\"
  }, {
    \"name\": \"department\",
    \"titles\": \"Department Reference\",
    \"datatype\": \"string\",
    \"null\": \"xx\",
    \"propertyUrl\": \"org:subOrganizationOf\",
    \"valueUrl\": \"http://example.org/organization/{department}\"
  }],
  \"primaryKey\": \"ref\",
  \"aboutUrl\": \"http://example.org/organization/{ref}\",
  \"foreignKeys\": [{
    \"columnReference\": \"department\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/organizations.json\",
      \"columnReference\": \"ref\"
    }
  }]
}"

/-- Example 20 (verbatim from the document). -/
def profsSchema : String := "{
  \"@id\": \"http://example.org/gov.uk/schema/professions.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"columns\": [{
    \"name\": \"name\",
    \"titles\": \"Profession\",
    \"datatype\": \"string\",
    \"required\": true
  }],
  \"primaryKey\": \"name\"
}"

/-- Example 21 (verbatim from the document). -/
def seniorSchema : String := "{
  \"@id\": \"http://example.org/gov.uk/schema/senior-roles.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"columns\": [{
    \"name\": \"ref\",
    \"titles\": \"Post Unique Reference\",
    \"datatype\": \"string\",
    \"required\": true,
    \"propertyUrl\": \"dc:identifier\"
  }, {
    \"name\": \"name\",
    \"titles\": \"Name\",
    \"datatype\": \"string\",
    \"aboutUrl\": \"http://example.org/organization/{organizationRef}/person/{_row}\",
    \"propertyUrl\": \"foaf:name\"
  }, {
    \"name\": \"grade\",
    \"titles\": \"Grade\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/grade\"
  }, {
    \"name\": \"job\",
    \"titles\": \"Job Title\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/job\"
  }, {
    \"name\": \"reportsTo\",
    \"titles\": \"Reports to Senior Post\",
    \"datatype\": \"string\",
    \"null\": \"xx\",
    \"propertyUrl\": \"org:reportsTo\",
    \"valueUrl\": \"http://example.org/organization/{organizationRef}/post/{reportsTo}\"
  }, {
    \"name\": \"profession\",
    \"titles\": \"Profession\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/profession\"
  }, {
    \"name\": \"organizationRef\",
    \"titles\": \"Organization Reference\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"org:postIn\",
    \"valueUrl\": \"http://example.org/organization/{organizationRef}\",
    \"required\": true
  }, {
    \"name\": \"post_holder\",
    \"virtual\": true,
    \"propertyUrl\": \"org:heldBy\",
    \"valueUrl\": \"http://example.org/organization/{organizationRef}/person/{_row}\"
  }],
  \"primaryKey\": \"ref\",
  \"aboutUrl\": \"http://example.org/organization/{organizationRef}/post/{ref}\",
  \"foreignKeys\": [{
    \"columnReference\": \"reportsTo\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/senior-roles.json\",
      \"columnReference\": \"ref\"
    }
  }, {
    \"columnReference\": \"profession\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/professions.json\",
      \"columnReference\": \"name\"
    }
  }, {
    \"columnReference\": \"organizationRef\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/organizations.json\",
      \"columnReference\": \"ref\"
    }
  }]
}"

/-- Example 22 (verbatim from the document). -/
def juniorSchema : String := "{
  \"@id\": \"http://example.org/gov.uk/schema/junior-roles.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"columns\": [{
    \"name\": \"reportsToSenior\",
    \"titles\": \"Reporting Senior Post\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"org:reportsTo\",
    \"valueUrl\": \"http://example.org/organization/{organizationRef}/post/{reportsToSenior}\",
    \"required\": true
  }, {
    \"name\": \"grade\",
    \"titles\": \"Grade\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/grade\"
  }, {
    \"name\": \"min_pay\",
    \"titles\": \"Payscale Minimum (£)\",
    \"datatype\": \"integer\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/min_pay\"
  }, {
    \"name\": \"max_pay\",
    \"titles\": \"Payscale Maximum (£)\",
    \"datatype\": \"integer\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/max_pay\"
  }, {
    \"name\": \"job\",
    \"titles\": \"Generic Job Title\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/job\"
  }, {
    \"name\": \"number\",
    \"titles\": \"Number of Posts (FTE)\",
    \"datatype\": \"number\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/number_of_posts\" 
  }, {
    \"name\": \"profession\",
    \"titles\": \"Profession\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"http://example.org/gov.uk/def/profession\"
  }, {
    \"name\": \"organizationRef\",
    \"titles\": \"Organization Reference\",
    \"datatype\": \"string\",
    \"propertyUrl\": \"org:postIn\",
    \"valueUrl\": \"http://example.org/organization/{organizationRef}\",
    \"required\": true
  }],
  \"foreignKeys\": [{
    \"columnReference\": \"reportsToSenior\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/senior-roles.json\",
      \"columnReference\": \"ref\"
    }
  }, {
    \"columnReference\": \"profession\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/professions.json\",
      \"columns\": \"name\"
    }
  }, {
    \"columnReference\": \"organizationRef\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/gov.uk/schema/organizations.json\",
      \"columns\": \"ref\"
    }
  }]
}"


def webP : Web := { fetchText := fun u =>
  if u = "http://example.org/gov.uk/data/organizations.csv" then some orgsCsv
  else if u = "http://example.org/gov.uk/data/professions.csv" then some profsCsv
  else if u = "http://example.org/senior-roles.csv" then some seniorCsv
  else if u = "http://example.org/junior-roles.csv" then some juniorCsv else none }

/-- The schemas are object properties given as URLs (Metadata §5.1.5), fetched through
    `Params.fetchJson`. -/
def paramsP (junior : String) : Params := { sampleParams with fetchJson := fun u =>
  if u = "http://example.org/gov.uk/schema/organizations.json" then some (parseJson orgsSchema)
  else if u = "http://example.org/gov.uk/schema/professions.json" then some (parseJson profsSchema)
  else if u = "http://example.org/gov.uk/schema/senior-roles.json" then some (parseJson seniorSchema)
  else if u = "http://example.org/gov.uk/schema/junior-roles.json" then some (parseJson junior) else none }

/-- Example 22 (junior-roles.json) as in the document: two of its foreign key references use a
    property "columns", which Metadata §5.5 does not define, instead of "columnReference". -/
def psrDoc : Processed := processFromMetadata (paramsP juniorSchema) webP true "http://example.org/csv-metadata.json" (parseJson groupMeta)

/-- Example 22 repaired: `"columns": "…"` replaced by `"columnReference": "…"`, as in the test
    suite's copy of the same example (test034, `gov.uk/schema/junior-roles.json`). -/
def juniorSchemaFixed : String := juniorSchema.replace "\"columns\": \"" "\"columnReference\": \""

def psr : Processed := processFromMetadata (paramsP juniorSchemaFixed) webP true "http://example.org/csv-metadata.json" (parseJson groupMeta)

/- `psr_doc_invalid` (Observation R3): with Example 22 as written, normalization raises errors
   (Metadata §5.5: a property not allowed in a foreign key reference, test272; the referenced
   columns missing) and no table is produced. -/
#guard juniorSchemaFixed ≠ juniorSchema ∧ psrDoc.diag.errors ≠ [] ∧ psrDoc.group.tables = []

/- `psr_valid_metadata`: with the repair, no metadata error or warning.  Validation (Model §6.6)
   reports the two rows whose referencing cell is null ("xx" with `"null": "xx"`): row 2 of
   organizations.csv and row 2 of senior-roles.csv; the suite's test034 is a
   NegativeValidationTest "because organization.csv intentionally contains an invalid
   reference". -/
#guard psr.diag.errors = [] ∧ psr.diag.warnings = [] ∧
  validationErrors psr.group = ["row 2 has no unique referenced row", "row 2 has no unique referenced row"]

def oU (n : String) : Term := .iri ("http://example.org/organization/" ++ n)
def gU (n : String) : Term := .iri ("http://example.org/gov.uk/def/" ++ n)
def dcI : Term := .iri (nsDc ++ "identifier")
def org (n : String) : Term := .iri ("http://www.w3.org/ns/org#" ++ n)
def foaf (n : String) : Term := .iri ("http://xmlns.com/foaf/0.1/" ++ n)

/-- csv2rdf Example 23 (public-sector-roles-and-salaries-minimal.ttl); the two junior-role
    subjects _:d8b8e40c… and _:fa1fa954… renamed to 8 and 10. -/
def psrMinimalTtl : Graph :=
  let senior (ref person grade job prof : String) (reports : Option String) (name : String) : List Triple :=
    let post := oU ("hefce.ac.uk/post/" ++ ref)
    [⟨post, dcI, lstr ref⟩, ⟨post, org "heldBy", oU ("hefce.ac.uk/person/" ++ person)⟩,
     ⟨post, gU "grade", lstr grade⟩, ⟨post, gU "job", lstr job⟩] ++
    (match reports with | some r => [⟨post, org "reportsTo", oU ("hefce.ac.uk/post/" ++ r)⟩] | none => []) ++
    [⟨post, gU "profession", lstr prof⟩, ⟨post, org "postIn", oU "hefce.ac.uk"⟩,
     ⟨oU ("hefce.ac.uk/person/" ++ person), foaf "name", lstr name⟩]
  let junior (b : Nat) (grade minp maxp num : String) : List Triple :=
    [⟨.bnode b, org "reportsTo", oU "hefce.ac.uk/post/90115"⟩, ⟨.bnode b, gU "grade", lstr grade⟩,
     ⟨.bnode b, gU "min_pay", typed minp "integer"⟩, ⟨.bnode b, gU "max_pay", typed maxp "integer"⟩,
     ⟨.bnode b, gU "job", lstr "Administrator"⟩, ⟨.bnode b, gU "number_of_posts", typed num "double"⟩,
     ⟨.bnode b, gU "profession", lstr "Operational Delivery"⟩, ⟨.bnode b, org "postIn", oU "hefce.ac.uk"⟩]
  senior "90115" "1" "SCS1A" "Deputy Chief Executive" "Finance" (some "90334") "Steve Egan" ++
  senior "90334" "2" "SCS4" "Chief Executive" "Policy" none "Sir Alan Langlands" ++
  junior 8 "4" "17426" "20002" "8.67" ++ junior 10 "5" "19546" "22478" "0.5"

/-- csv2rdf Example 24 (…-standard.ttl): the group _:3d36cfbb… = 0, the tables 1 and 6, the
    rows 2, 4, 7, 9. -/
def psrStandardTtl : Graph :=
  let row (t r k : Nat) (file : String) (ds : List Term) : List Triple :=
    [⟨.bnode t, csvwT "row", .bnode r⟩, ⟨.bnode r, rdfType, csvwT "Row"⟩,
     ⟨.bnode r, csvwT "rownum", typed (natToStr k) "integer"⟩,
     ⟨.bnode r, csvwT "url", .iri ("http://example.org/" ++ file ++ "#row=" ++ natToStr (k + 1))⟩] ++
    ds.map (fun d => ⟨.bnode r, csvwT "describes", d⟩)
  [⟨.bnode 0, rdfType, csvwT "TableGroup"⟩, ⟨.bnode 0, csvwT "table", .bnode 1⟩, ⟨.bnode 0, csvwT "table", .bnode 6⟩,
   ⟨.bnode 1, rdfType, csvwT "Table"⟩, ⟨.bnode 1, csvwT "url", .iri "http://example.org/senior-roles.csv"⟩,
   ⟨.bnode 6, rdfType, csvwT "Table"⟩, ⟨.bnode 6, csvwT "url", .iri "http://example.org/junior-roles.csv"⟩] ++
  row 1 2 1 "senior-roles.csv" [oU "hefce.ac.uk/post/90115", oU "hefce.ac.uk/person/1"] ++
  row 1 4 2 "senior-roles.csv" [oU "hefce.ac.uk/post/90334", oU "hefce.ac.uk/person/2"] ++
  row 6 7 1 "junior-roles.csv" [.bnode 8] ++ row 6 9 2 "junior-roles.csv" [.bnode 10] ++
  psrMinimalTtl

/- `psr_rdf_minimal`: csv2rdf Example 23 (suppressed tables give no output; the virtual column
   `post_holder`; null "xx" gives no reportsTo triple for post 90334). -/
#guard sameTriples (csv2rdf .minimal psr.group) (canonGraph psrMinimalTtl) = true

/- `psr_rdf_standard`: csv2rdf Example 24. -/
#guard sameTriples (csv2rdf .standard psr.group) (canonGraph psrStandardTtl) = true

/-- Example 22 (verbatim from the document). -/
def psrMinimalJson : String := "[{
  \"@id\": \"http://example.org/organization/hefce.ac.uk/post/90115\",
  \"dc:identifier\": \"90115\",
  \"org:heldBy\": {
    \"@id\": \"http://example.org/organization/hefce.ac.uk/person/1\",
    \"foaf:name\": \"Steve Egan\"
  },
  \"http://example.org/gov.uk/def/grade\": \"SCS1A\",
  \"http://example.org/gov.uk/def/job\": \"Deputy Chief Executive\",
  \"org:reportsTo\": \"http://example.org/organization/hefce.ac.uk/post/90334\",
  \"http://example.org/gov.uk/def/profession\": \"Finance\",
  \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
}, {
  \"@id\": \"http://example.org/organization/hefce.ac.uk/post/90334\",
  \"dc:identifier\": \"90334\",
  \"org:heldBy\": {
    \"@id\": \"http://example.org/organization/hefce.ac.uk/person/2\",
    \"foaf:name\": \"Sir Alan Langlands\"
  },
  \"http://example.org/gov.uk/def/grade\": \"SCS4\",
  \"http://example.org/gov.uk/def/job\": \"Chief Executive\",
  \"http://example.org/gov.uk/def/profession\": \"Policy\",
  \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
}, {
  \"org:reportsTo\": \"http://example.org/organization/hefce.ac.uk/post/90115\",
  \"http://example.org/gov.uk/def/grade\": \"4\",
  \"http://example.org/gov.uk/def/min_pay\": 17426,
  \"http://example.org/gov.uk/def/max_pay\": 20002,
  \"http://example.org/gov.uk/def/job\": \"Administrator\",
  \"http://example.org/gov.uk/def/number_of_posts\": 8.67,
  \"http://example.org/gov.uk/def/profession\": \"Operational Delivery\",
  \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
}, {
  \"org:reportsTo\": \"http://example.org/organization/hefce.ac.uk/post/90115\",
  \"http://example.org/gov.uk/def/grade\": \"5\",
  \"http://example.org/gov.uk/def/min_pay\": 19546,
  \"http://example.org/gov.uk/def/max_pay\": 22478,
  \"http://example.org/gov.uk/def/job\": \"Administrator\",
  \"http://example.org/gov.uk/def/number_of_posts\": 0.5,
  \"http://example.org/gov.uk/def/profession\": \"Operational Delivery\",
  \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
}]"

/-- Example 23 (verbatim from the document). -/
def psrStandardJson : String := "{
  \"tables\": [{
    \"url\": \"http://example.org/senior-roles.csv\",
    \"row\": [{
      \"url\": \"http://example.org/senior-roles.csv#row=2\",
      \"rownum\": 1,
      \"describes\": [{ 
        \"@id\": \"http://example.org/organization/hefce.ac.uk/post/90115\",
        \"dc:identifier\": \"90115\",
        \"org:heldBy\": {
          \"@id\": \"http://example.org/organization/hefce.ac.uk/person/1\",
          \"foaf:name\": \"Steve Egan\"
        },
        \"http://example.org/gov.uk/def/grade\": \"SCS1A\",
        \"http://example.org/gov.uk/def/job\": \"Deputy Chief Executive\",
        \"org:reportsTo\": \"http://example.org/organization/hefce.ac.uk/post/90334\",
        \"http://example.org/gov.uk/def/profession\": \"Finance\",
        \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
      }]
    }, {
      \"url\": \"http://example.org/senior-roles.csv#row=3\",
      \"rownum\": 2,
      \"describes\": [{ 
        \"@id\": \"http://example.org/organization/hefce.ac.uk/post/90334\",
        \"dc:identifier\": \"90334\",
        \"org:heldBy\": {
          \"@id\": \"http://example.org/organization/hefce.ac.uk/person/2\",
          \"foaf:name\": \"Sir Alan Langlands\"
        },
        \"http://example.org/gov.uk/def/grade\": \"SCS4\",
        \"http://example.org/gov.uk/def/job\": \"Chief Executive\",
        \"http://example.org/gov.uk/def/profession\": \"Policy\",
        \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
      }]
    }]
  }, {
    \"url\": \"http://example.org/junior-roles.csv\",
    \"row\": [{
      \"url\": \"http://example.org/junior-roles.csv#row=2\",
      \"rownum\": 1,
      \"describes\": [{ 
        \"org:reportsTo\": \"http://example.org/organization/hefce.ac.uk/post/90115\",
        \"http://example.org/gov.uk/def/grade\": \"4\",
        \"http://example.org/gov.uk/def/min_pay\": 17426,
        \"http://example.org/gov.uk/def/max_pay\": 20002,
        \"http://example.org/gov.uk/def/job\": \"Administrator\",
        \"http://example.org/gov.uk/def/number_of_posts\": 8.67,
        \"http://example.org/gov.uk/def/profession\": \"Operational Delivery\",
        \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
      }]
    }, {
      \"url\": \"http://example.org/junior-roles.csv#row=3\",
      \"rownum\": 2,
      \"describes\": [{ 
        \"org:reportsTo\": \"http://example.org/organization/hefce.ac.uk/post/90115\",
        \"http://example.org/gov.uk/def/grade\": \"5\",
        \"http://example.org/gov.uk/def/min_pay\": 19546,
        \"http://example.org/gov.uk/def/max_pay\": 22478,
        \"http://example.org/gov.uk/def/job\": \"Administrator\",
        \"http://example.org/gov.uk/def/number_of_posts\": 0.5,
        \"http://example.org/gov.uk/def/profession\": \"Operational Delivery\",
        \"org:postIn\": \"http://example.org/organization/hefce.ac.uk\"
      }]
    }]
  }]
}"

/- `psr_json_minimal`: csv2json Example 22 (the person objects nested by §4.4). -/
#guard jsonEquiv 20 (csv2jsonMinimal psr.group) (parseJson psrMinimalJson) = true

/- `psr_json_standard`: csv2json Example 23. -/
#guard jsonEquiv 20 (csv2jsonStandard psr.group) (parseJson psrStandardJson) = true

/-! ## csv2rdf Appendix A (non-normative): Relationship to RDB Direct Mapping -/

/-- Example 27 (verbatim from the document). -/
def appA1Meta : String := "{
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"tableSchema\": {
     \"url\" : \"http://foo.example.org/CSV/People\",
     \"aboutUrl\" : \"http://foo.example.org/CSV/People/ID={ID}\",
     \"columns\": [{
        \"name\": \"ID\",
        \"datatype\" : \"integer\"
      }, {
        \"name\": \"fname\",
      }, {
        \"name\": \"addr\",
        \"datatype\" : \"integer\"
      }, {
        \"name\": \"type\",
        \"virtual\": true,
        \"propertyUrl\": \"rdf:type\",
        \"valueUrl\" : \"http://foo.example.org/CSV/People\"
    }],
  }
}"

/-- Example 29 (verbatim from the document). -/
def appA2Meta : String := "{
    \"@context\": \"http://www.w3.org/ns/csvw\",
    \"resources\" : [{
      \"url\": \"http://foo.example.org/CSV/People\",
      \"aboutUrl\" : \"http://foo.example.org/CSV/People/ID={ID}\",
      \"tableSchema\": {
        \"columns\": [{
          \"name\": \"ID\",
          \"datatype\": \"integer\"
        }, {
          \"name\": \"fname\",
        }, {
          \"name\": \"addr\",
          \"datatype\": \"integer\"
        }, {
          \"name\": \"ref\",
          \"virtual\": true,
          \"propertyUrl\": \"http://foo.example.org/CSV/People#ref-addr\",
          \"valueUrl\" : \"http://foo.example.org/CSV/Addresses/ID={addr}\"
        }, {
          \"name\": \"type\",
          \"virtual\": true,
          \"propertyUrl\": \"rdf:type\",
          \"valueUrl\" : \"http://foo.example.org/CSV/People\"
        }],
      }
    }, {
      \"url\": \"http://foo.example.org/CSV/Addresses\",
      \"aboutUrl\" : \"http://foo.example.org/CSV/Addresses/ID={ID}\",
      \"tableSchema\": [{
        \"columns\": [{
          \"name\": \"ID\",
          \"datatype\": \"integer\"
        }, {
          \"name\": \"city\",
        }, {
          \"name\": \"state\",
        }, {
          \"name\": \"type\",
          \"virtual\": true,
          \"propertyUrl\": \"rdf:type\",
          \"valueUrl\" : \"http://foo.example.org/CSV/Addresses\"
        }],
    }]
}"

/- `appA_not_json` (Observation R4): the metadata of csv2rdf Examples 27 (A.1) and 29 (A.2) is
   not JSON (a comma before a closing brace; in Example 29 also unbalanced brackets), so neither
   can be processed as written. -/
#guard parseJson appA1Meta == .null ∧ parseJson appA2Meta == .null

end Owl2Verify.SemWeb.Full.Csvw.Examples2
