import Owl2Verify.SemWeb.Full.Csvw.Annotate
import Owl2Verify.SemWeb.Full.Csvw.JsonText

/-!
  Owl2Verify.SemWeb.Full.Csvw.ForeignKeyExamples

  Completion pass (December 2026): the examples of Metadata §5.5.2 (non-normative), run end to
  end and checked by `#guard` (compiled evaluation, not kernel proofs; see `Examples`).
  * §5.5.2.1 Foreign Key Reference Between Tables: Examples 25-27, run as written.
  * §5.5.2.2 Foreign Key Reference Between Schemas: Examples 28-32.  Example 32 elides the
    junior columns after the first with `...`; the elision is completed with one column
    description per remaining header cell of Example 29 (names chosen here, titles copied
    from the header), stated in `juniorSchema`.
  * §5.5.2.3 Weak Linking between Tables: Example 33 (and the foreign key of Example 34 added
    to it).
  Inputs are copied verbatim from the HTML of the document (`complete/scripts/ex.py`).
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Csvw.ForeignKeyExamples
open Owl2Verify.SemWeb.Full.Csvw

/-- Example 25 (verbatim from the document). -/
def countriesCsv : String := "countryCode,latitude,longitude,name
AD,42.5,1.6,Andorra
AE,23.4,53.8,\"United Arab Emirates\"
AF,33.9,67.7,Afghanistan"

/-- Example 26 (verbatim from the document). -/
def sliceCsv : String := "countryRef,year,population
AF,1960,9616353
AF,1961,9799379
AF,1962,9989846"

/-- Example 27 (verbatim from the document). -/
def countriesMeta : String := "{
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"tables\": [{
    \"url\": \"http://example.org/countries.csv\",
    \"tableSchema\": {
      \"columns\": [{
        \"name\": \"countryCode\",
        \"datatype\": \"string\",
        \"propertyUrl\": \"http://www.geonames.org/ontology{#_name}\"
      }, {
        \"name\": \"latitude\",
        \"datatype\": \"number\"
      }, {
        \"name\": \"longitude\",
        \"datatype\": \"number\"
      }, {
        \"name\": \"name\",
        \"datatype\": \"string\"
      }],
      \"aboutUrl\": \"http://example.org/countries.csv{#countryCode}\",
      \"propertyUrl\": \"http://schema.org/{_name}\",
      \"primaryKey\": \"countryCode\"
    }
  }, {
    \"url\": \"http://example.org/country_slice.csv\",
    \"tableSchema\": {
      \"columns\": [{
        \"name\": \"countryRef\",
        \"valueUrl\": \"http://example.org/countries.csv{#countryRef}\"
      }, {
        \"name\": \"year\",
        \"datatype\": \"gYear\"
      }, {
        \"name\": \"population\",
        \"datatype\": \"integer\"
      }],
      \"foreignKeys\": [{
        \"columnReference\": \"countryRef\",
        \"reference\": {
          \"resource\": \"http://example.org/countries.csv\",
          \"columnReference\": \"countryCode\"
        }
      }]
    }
  }]
}"

/-- Example 28 (verbatim from the document). -/
def seniorCsv : String := "Post Unique Reference,              Name,Grade,             Job Title,Reports to Senior Post
                90115,        Steve Egan,SCS1A,Deputy Chief Executive,                 90334
                90250,     David Sweeney,SCS1A,              Director,                 90334
                90284,       Heather Fry,SCS1A,              Director,                 90334
                90334,Sir Alan Langlands, SCS4,       Chief Executive,                    xx"

/-- Example 29 (verbatim from the document). -/
def juniorCsv : String := "Reporting Senior Post,Grade,Payscale Minimum (£),Payscale Maximum (£),Generic Job Title,Number of Posts in FTE,          Profession
                90284,    4,               17426,               20002,    Administrator,                     2,Operational Delivery
                90284,    5,               19546,               22478,    Administrator,                     1,Operational Delivery
                90115,    4,               17426,               20002,    Administrator,                  8.67,Operational Delivery
                90115,    5,               19546,               22478,    Administrator,                   0.5,Operational Delivery"

/-- Example 30 (verbatim from the document). -/
def hefceMeta : String := "{
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"tables\": [{
    \"url\": \"HEFCE_organogram_senior_data_31032011.csv\",
    \"tableSchema\": \"http://example.org/schema/senior-roles.json\"
  }, {
    \"url\": \"HEFCE_organogram_junior_data_31032011.csv\",
    \"tableSchema\": \"http://example.org/schema/junior-roles.json\"
  }]
}"

/-- Example 31 (verbatim from the document). -/
def seniorSchema : String := "{
  \"@id\": \"http://example.org/schema/senior-roles.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"columns\": [{
    \"name\": \"ref\",
    \"titles\": \"Post Unique Reference\"
  }, {
    \"name\": \"name\",
    \"titles\": \"Name\"
  }, {
    \"name\": \"grade\",
    \"titles\": \"Grade\"
  }, {
    \"name\": \"job\",
    \"titles\": \"Job Title\"
  }, {
    \"name\": \"reportsTo\",
    \"titles\": \"Reports to Senior Post\"
  }],
  \"primaryKey\": \"ref\"
}"

/-- Example 32 (verbatim from the document). -/
def juniorSchemaDoc : String := "{
  \"@id\": \"http://example.org/schema/junior-roles.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"columns\": [{
    \"name\": \"reportsTo\",
    \"titles\": \"Reporting Senior Post\"
  },
  ...
  ],
  \"foreignKeys\": [{
    \"columnReference\": \"reportsTo\",
    \"reference\": {
      \"schemaReference\": \"http://example.org/schema/senior-roles.json\",
      \"columnReference\": \"ref\"
    }
  }]
}"

/-- Example 33 (verbatim from the document). -/
def seniorSchemaWeak : String := "{
  \"@id\": \"http://example.org/schema/senior-roles.json\",
  \"@context\": \"http://www.w3.org/ns/csvw\",
  \"aboutUrl\": \"#role-{ref}\",
  \"columns\": [{
    \"name\": \"ref\",
    \"titles\": \"Post Unique Reference\"
  }, {
    \"name\": \"name\",
    \"titles\": \"Name\"
  }, {
    \"name\": \"grade\",
    \"titles\": \"Grade\"
  }, {
    \"name\": \"job\",
    \"titles\": \"Job Title\"
  }, {
    \"name\": \"reportsTo\",
    \"titles\": \"Reports to Senior Post\",
    \"valueUrl\": \"#role-{reportsTo}\"
  }],
  \"primaryKey\": \"ref\"
}"

/-- Example 34 (verbatim from the document). -/
def fkSnippet : String := "\"foreignKeys\": [{
  \"columnReference\": \"reportsTo\",
  \"reference\": {
    \"schemaReference\": \"http://example.org/schema/senior-roles.json\",
    \"columnReference\": \"ref\"
  }
}]"

/-! ## §5.5.2.1 Foreign Key Reference Between Tables -/

def web1 : Web := { fetchText := fun u =>
  if u = "http://example.org/countries.csv" then some countriesCsv
  else if u = "http://example.org/country_slice.csv" then some sliceCsv else none }

/-- Example 27 run by a validator (Model §6.1 step 3.5 "if TM is not compatible with EM
    validators MUST raise an error"). -/
def fk1v : Processed := processFromMetadata sampleParams web1 true "http://example.org/countries.json" (parseJson countriesMeta)

/-- Example 27 run by a processor that is not a validator. -/
def fk1 : Processed := processFromMetadata sampleParams web1 false "http://example.org/countries.json" (parseJson countriesMeta)

/- `fk_tables_validator_incompatible` (Observation M10): the columns of Example 27 have a name
   and no titles, the embedded metadata of Examples 25 and 26 has titles and no name; §5.5.1
   relaxes this only "If not validating", so a validator raises a compatibility error for each
   table (the foreign key check itself passes). -/
#guard fk1v.diag.errors = ["table description not compatible with embedded metadata",
    "table description not compatible with embedded metadata"] ∧ validationErrors fk1v.group = []

/- `fk_tables_valid`: a processor that is not a validator gets no error, and the check of
   Model §6.6 passes: "every countryRef within country_slice.csv has a matching countryCode
   within countries.csv". -/
#guard fk1.diag.errors = [] ∧ validationErrors fk1.group = []

/- `fk_tables_primary_key`: "each row will have a primary key annotation whose value is a list
   containing the cell from the first column of that row (countryCode)". -/
#guard (fk1.group.tables.headD default).rows.map (·.primaryKey) = [[1], [1], [1]]

/- `fk_tables_annotation`: "a foreign keys annotation whose value is a list containing a single
   foreign key referencing the first column from the table generated from country_slice.csv
   (countryRef) and the first column from the table generated from countries.csv
   (countryCode). Each row within that table will have a referenced row annotation referencing
   this foreign key and the third row in the table generated from countries.csv." -/
#guard ((fk1.group.tables.getD 1 default).foreignKeys.map fun fk => (fk.columns, fk.refTable, fk.refColumns)) = [([1], 1, [1])] ∧
  (fk1.group.tables.getD 1 default).rows.map (·.referencedRows) = [[(1, (1, 3))], [(1, (1, 3))], [(1, (1, 3))]]

/-! ## §5.5.2.2 Foreign Key Reference Between Schemas -/

/-- The completion of Example 32 (its `...` replaced by descriptions of the six remaining
    columns of Example 29). -/
def juniorSchema : String :=
  juniorSchemaDoc.replace "  },\n  ...\n  ],"
    "  }, {\"name\": \"grade\", \"titles\": \"Grade\"}, {\"name\": \"min_pay\", \"titles\": \"Payscale Minimum (£)\"}, {\"name\": \"max_pay\", \"titles\": \"Payscale Maximum (£)\"}, {\"name\": \"job\", \"titles\": \"Generic Job Title\"}, {\"name\": \"number\", \"titles\": \"Number of Posts in FTE\"}, {\"name\": \"profession\", \"titles\": \"Profession\"}],"

#guard juniorSchema ≠ juniorSchemaDoc

def web2 : Web := { fetchText := fun u =>
  if u = "http://example.org/HEFCE_organogram_senior_data_31032011.csv" then some seniorCsv
  else if u = "http://example.org/HEFCE_organogram_junior_data_31032011.csv" then some juniorCsv else none }

def params2 (senior : String) : Params := { sampleParams with fetchJson := fun u =>
  if u = "http://example.org/schema/senior-roles.json" then some (parseJson senior)
  else if u = "http://example.org/schema/junior-roles.json" then some (parseJson juniorSchema) else none }

/-- Example 30 run as written by a validator. -/
def fk2 : Processed := processFromMetadata (params2 seniorSchema) web2 true "http://example.org/csv-metadata.json" (parseJson hefceMeta)

/-- Example 30 with `"dialect": {"trim": true}` added to the group. -/
def hefceMetaTrim : String := hefceMeta.replace "\"tables\": [{" "\"dialect\": {\"trim\": true}, \"tables\": [{"

def fk2t : Processed := processFromMetadata (params2 seniorSchema) web2 true "http://example.org/csv-metadata.json" (parseJson hefceMetaTrim)

/- `fk_schemas_untrimmed_incompatible` (Observation M3): Example 30 gives no dialect, so the
   default dialect description applies, whose `"trim": false` keeps the padding of the header
   cells of Examples 28 and 29 ("              Name"); the titles then do not match those of
   Examples 31 and 32 and both tables are incompatible with their metadata. -/
#guard fk2.diag.errors = ["table description not compatible with embedded metadata",
    "table description not compatible with embedded metadata"]

/- `fk_schemas_valid`: with trimming (the `trim` property's own default, true) the metadata is
   compatible, validation passes, and "in the first line of
   HEFCE_organogram_junior_data_31032011.csv, the reportsTo (Reporting Senior Post) column
   contains the value 90284 ... there is a single row within the table generated from
   HEFCE_organogram_senior_data_31032011.csv whose ref column contains the value 90284": the
   junior rows reference senior rows 3, 3, 1, 1. -/
#guard fk2t.diag.errors = [] ∧ validationErrors fk2t.group = [] ∧
  (fk2t.group.tables.getD 1 default).rows.map (·.referencedRows) = [[(1, (1, 3))], [(1, (1, 3))], [(1, (1, 1))], [(1, (1, 1))]]

/-! ## §5.5.2.3 Weak Linking between Tables -/

/-- Example 33 as the senior schema (trimming as above). -/
def fk3 : Processed := processFromMetadata (params2 seniorSchemaWeak) web2 true "http://example.org/csv-metadata.json" (parseJson hefceMetaTrim)

/-- Example 33 with the foreign key of Example 34 added. -/
def seniorSchemaStrong : String :=
  seniorSchemaWeak.replace "  \"primaryKey\": \"ref\"\n}" ("  \"primaryKey\": \"ref\",\n" ++ fkSnippet ++ "\n}")

def fk3s : Processed := processFromMetadata (params2 seniorSchemaStrong) web2 true "http://example.org/csv-metadata.json" (parseJson hefceMetaTrim)

/- `weak_linking`: "There will be no validation error, however, if there is a value in the
   reportsTo column that does not match a value in the ref column" (row 4 has "xx"; its value
   URL `#role-xx` is generated all the same) ... -/
#guard fk3.diag.errors = [] ∧ validationErrors fk3.group = [] ∧
  (((fk3.group.tables.headD default).rows.getD 3 default).cells.getD 4 default).valueUrl =
    some "http://example.org/HEFCE_organogram_senior_data_31032011.csv#role-xx"

/- `strong_linking`: "... In contrast, if a foreign key had been specified with [Example 34] then
   validators would raise an error if a value in the reportsTo column did not match any value in
   the ref column": exactly row 4 has no referenced row. -/
#guard seniorSchemaStrong ≠ seniorSchemaWeak ∧ fk3s.diag.errors = [] ∧
  validationErrors fk3s.group = ["row 4 has no unique referenced row"]

end Owl2Verify.SemWeb.Full.Csvw.ForeignKeyExamples
