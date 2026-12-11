import Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf
import Owl2Verify.SemWeb.Full.Csvw.Csv2Json
import Owl2Verify.SemWeb.Full.Csvw.JsonText

/-!
  Owl2Verify.SemWeb.Full.Csvw.Examples

  The worked examples of the documents, run end to end (CSV text and metadata text in,
  annotated tables, RDF and JSON out) and checked by `#guard` (evaluation by the compiled code at build time, not kernel proofs: metadata processing (`processObject`) is compiled by well-founded recursion, which the kernel does not evaluate in reasonable memory):
  * csv2rdf §7.1 / csv2json §6.1 / Model §5 "countries" (no metadata: located metadata absent,
    embedded metadata used): Examples 4 and 5 of csv2rdf, Examples 3 and 4 of csv2json;
  * csv2rdf §7.3 / csv2json §6.3 "events-listing" (user metadata with virtual columns, URI
    templates, prefixed names, a datetime format, nesting in JSON): Example 12 of csv2rdf and
    Example 11 of csv2json (with Observation J1).
  The CSV and metadata texts are transcribed verbatim from the documents (the line of
  csv2rdf Example 10 / csv2json Example 9 broken after "https://www.etix.com/" by the
  rendering is joined).  Blank nodes of the expected Turtle are renamed to the numbers the
  algorithm allocates.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.Csvw.Examples
open Owl2Verify.SemWeb.Full.Csvw

/-! ## countries -/

def countriesCsv : String :=
  "countryCode,latitude,longitude,name\nAD,42.5,1.6,Andorra\nAE,23.4,53.8,\"United Arab Emirates\"\nAF,33.9,67.7,Afghanistan\n"

def webC : Web := { fetchText := fun u => if u = "http://example.org/countries.csv" then some countriesCsv else none }

/-- Model §6.1 starting from the tabular data file: no metadata is located (no Link header,
    no /.well-known/csvm, the default locations do not resolve), so embedded metadata is used. -/
def countries : Processed := processFromCsv sampleParams webC false none "http://example.org/countries.csv"

def cU (n : String) : Term := .iri ("http://example.org/countries.csv#" ++ n)
def s (v : String) : Term := .lit v xsdString none

/-- csv2rdf Example 4 (countries-minimal.ttl); blank nodes _:8228a149…, _:ec59dcfc…,
    _:e8f2e8e9… renamed to 3, 5, 7. -/
def countriesMinimalTtl : Graph :=
  [⟨.bnode 3, cU "countryCode", s "AD"⟩, ⟨.bnode 3, cU "latitude", s "42.5"⟩,
   ⟨.bnode 3, cU "longitude", s "1.6"⟩, ⟨.bnode 3, cU "name", s "Andorra"⟩,
   ⟨.bnode 5, cU "countryCode", s "AE"⟩, ⟨.bnode 5, cU "latitude", s "23.4"⟩,
   ⟨.bnode 5, cU "longitude", s "53.8"⟩, ⟨.bnode 5, cU "name", s "United Arab Emirates"⟩,
   ⟨.bnode 7, cU "countryCode", s "AF"⟩, ⟨.bnode 7, cU "latitude", s "33.9"⟩,
   ⟨.bnode 7, cU "longitude", s "67.7"⟩, ⟨.bnode 7, cU "name", s "Afghanistan"⟩]

/-- csv2rdf Example 5 (countries-standard.ttl): the group, table and row triples, with the
    group _:d4f8e548… = 0, the table = 1, the rows = 2, 4, 6. -/
def countriesStandardTtl : Graph :=
  let row (r k : Nat) (subj : Nat) : List Triple :=
    [⟨.bnode 1, csvwT "row", .bnode r⟩, ⟨.bnode r, rdfType, csvwT "Row"⟩,
     ⟨.bnode r, csvwT "rownum", .lit (natToStr k) (nsXsd ++ "integer") none⟩,
     ⟨.bnode r, csvwT "url", .iri ("http://example.org/countries.csv#row=" ++ natToStr (k + 1))⟩,
     ⟨.bnode r, csvwT "describes", .bnode subj⟩]
  [⟨.bnode 0, rdfType, csvwT "TableGroup"⟩, ⟨.bnode 0, csvwT "table", .bnode 1⟩,
   ⟨.bnode 1, rdfType, csvwT "Table"⟩, ⟨.bnode 1, csvwT "url", .iri "http://example.org/countries.csv"⟩] ++
  row 2 1 3 ++ row 4 2 5 ++ row 6 3 7 ++ countriesMinimalTtl

/- `countries_no_errors` -/
#guard countries.diag.errors = []

/- `countries_rdf_minimal` -/
#guard sameTriples (csv2rdf .minimal countries.group) countriesMinimalTtl = true

/- `countries_rdf_standard` -/
#guard sameTriples (csv2rdf .standard countries.group) countriesStandardTtl = true

/-- csv2json Example 3 (countries-minimal.json). -/
def countriesMinimalJson : String := "[{
  \"countryCode\": \"AD\",
  \"latitude\": \"42.5\",
  \"longitude\": \"1.6\",
  \"name\": \"Andorra\"
}, {
  \"countryCode\": \"AE\",
  \"latitude\": \"23.4\",
  \"longitude\": \"53.8\",
  \"name\": \"United Arab Emirates\"
}, {
  \"countryCode\": \"AF\",
  \"latitude\": \"33.9\",
  \"longitude\": \"67.7\",
  \"name\": \"Afghanistan\"
}]"

/-- csv2json Example 4 (countries-standard.json). -/
def countriesStandardJson : String := "{
  \"tables\": [{
    \"url\": \"http://example.org/countries.csv\",
    \"row\": [{
      \"url\": \"http://example.org/countries.csv#row=2\",
      \"rownum\": 1,
      \"describes\": [{
        \"countryCode\": \"AD\",
        \"latitude\": \"42.5\",
        \"longitude\": \"1.6\",
        \"name\": \"Andorra\"
      }]
    }, {
      \"url\": \"http://example.org/countries.csv#row=3\",
      \"rownum\": 2,
      \"describes\": [{
        \"countryCode\": \"AE\",
        \"latitude\": \"23.4\",
        \"longitude\": \"53.8\",
        \"name\": \"United Arab Emirates\"
      }]
    }, {
      \"url\": \"http://example.org/countries.csv#row=4\",
      \"rownum\": 3,
      \"describes\": [{
        \"countryCode\": \"AF\",
        \"latitude\": \"33.9\",
        \"longitude\": \"67.7\",
        \"name\": \"Afghanistan\"
      }]
    }]
  }]
}"

/- `countries_json_minimal` -/
#guard jsonEquiv 20 (csv2jsonMinimal countries.group) (parseJson countriesMinimalJson) = true

/- `countries_json_standard` -/
#guard jsonEquiv 20 (csv2jsonStandard countries.group) (parseJson countriesStandardJson) = true

/-! ## events-listing (virtual columns, several subjects per row) -/

def eventsCsv : String := "Name, Start Date, Location Name, Location Address, Ticket Url\nB.B. King,2014-04-12T19:30,\"Lupo’s Heartbreak Hotel\",\"79 Washington St., Providence, RI\",https://www.etix.com/ticket/1771656\nB.B. King,2014-04-13T20:00,\"Lynn Auditorium\",\"Lynn, MA, 01901\",http://frontgatetickets.com/venue.php?id=11766\n"
def eventsMeta : String := "{
  \"@context\": [\"http://www.w3.org/ns/csvw\", {\"@language\": \"en\"}],
  \"url\": \"events-listing.csv\",
  \"dialect\": {\"trim\": true},
  \"tableSchema\": {
    \"columns\": [{
      \"name\": \"name\",
      \"titles\": \"Name\",
      \"aboutUrl\": \"#event-{_row}\",
      \"propertyUrl\": \"schema:name\"
    }, {
      \"name\": \"start_date\",
      \"titles\": \"Start Date\",
      \"datatype\": {
        \"base\": \"datetime\",
        \"format\": \"yyyy-MM-ddTHH:mm\"
      },
      \"aboutUrl\": \"#event-{_row}\",
      \"propertyUrl\": \"schema:startDate\"
    }, {
      \"name\": \"location_name\",
      \"titles\": \"Location Name\",
      \"aboutUrl\": \"#place-{_row}\",
      \"propertyUrl\": \"schema:name\"
    }, {
      \"name\": \"location_address\",
      \"titles\": \"Location Address\",
      \"aboutUrl\": \"#place-{_row}\",
      \"propertyUrl\": \"schema:address\"
    }, {
      \"name\": \"ticket_url\",
      \"titles\": \"Ticket Url\",
      \"datatype\": \"anyURI\",
      \"aboutUrl\": \"#offer-{_row}\",
      \"propertyUrl\": \"schema:url\"
    }, {
      \"name\": \"type_event\",
      \"virtual\": true,
      \"aboutUrl\": \"#event-{_row}\",
      \"propertyUrl\": \"rdf:type\",
      \"valueUrl\": \"schema:MusicEvent\"
    }, {
      \"name\": \"type_place\",
      \"virtual\": true,
      \"aboutUrl\": \"#place-{_row}\",
      \"propertyUrl\": \"rdf:type\",
      \"valueUrl\": \"schema:Place\"
    }, {
      \"name\": \"type_offer\",
      \"virtual\": true,
      \"aboutUrl\": \"#offer-{_row}\",
      \"propertyUrl\": \"rdf:type\",
      \"valueUrl\": \"schema:Offer\"
    }, {
      \"name\": \"location\",
      \"virtual\": true,
      \"aboutUrl\": \"#event-{_row}\",
      \"propertyUrl\": \"schema:location\",
      \"valueUrl\": \"#place-{_row}\"
    }, {
      \"name\": \"offers\",
      \"virtual\": true,
      \"aboutUrl\": \"#event-{_row}\",
      \"propertyUrl\": \"schema:offers\",
      \"valueUrl\": \"#offer-{_row}\"
    }]
  }
}"


def webE : Web := { fetchText := fun u => if u = "http://example.org/events-listing.csv" then some eventsCsv else none }

/-- Model §6.1 starting from the metadata file (user metadata). -/
def events : Processed :=
  processFromMetadata sampleParams webE false "http://example.org/events-listing.csv-metadata.json" (parseJson eventsMeta)

def eU (n : String) : Term := .iri ("http://example.org/events-listing.csv#" ++ n)
def sch (n : String) : Term := .iri ("http://schema.org/" ++ n)

/-- csv2rdf Example 12 (events-listing-minimal.ttl). -/
def eventsMinimalTtl : Graph :=
  let one (k : String) (name date place addr ticket : String) : List Triple :=
    [⟨eU ("event-" ++ k), rdfType, sch "MusicEvent"⟩, ⟨eU ("event-" ++ k), sch "name", s name⟩,
     ⟨eU ("event-" ++ k), sch "startDate", .lit date (nsXsd ++ "dateTime") none⟩,
     ⟨eU ("event-" ++ k), sch "location", eU ("place-" ++ k)⟩,
     ⟨eU ("event-" ++ k), sch "offers", eU ("offer-" ++ k)⟩,
     ⟨eU ("place-" ++ k), rdfType, sch "Place"⟩, ⟨eU ("place-" ++ k), sch "name", s place⟩,
     ⟨eU ("place-" ++ k), sch "address", s addr⟩,
     ⟨eU ("offer-" ++ k), rdfType, sch "Offer"⟩,
     ⟨eU ("offer-" ++ k), sch "url", .lit ticket (nsXsd ++ "anyURI") none⟩]
  one "1" "B.B. King" "2014-04-12T19:30:00" "Lupo’s Heartbreak Hotel" "79 Washington St., Providence, RI"
    "https://www.etix.com/ticket/1771656" ++
  one "2" "B.B. King" "2014-04-13T20:00:00" "Lynn Auditorium" "Lynn, MA, 01901"
    "http://frontgatetickets.com/venue.php?id=11766"

/- `events_no_diagnostics` -/
#guard events.diag.errors = [] ∧ events.diag.warnings = []

/- `events_rdf_minimal` -/
#guard sameTriples (csv2rdf .minimal events.group) eventsMinimalTtl = true

/-- csv2json Example 11 (events-listing-minimal.json), verbatim. -/
def eventsMinimalJson : String := "[{
  \"@id\": \"http://example.org/events-listing.csv#event-1\",
  \"@type\": \"schema:MusicEvent\",
  \"schema:name\": \"B.B. King\",
  \"schema:startDate\": \"2014-04-12T19:30:00\",
  \"schema:location\": {
    \"@id\": \"http://example.org/events-listing.csv#place-1\",
    \"@type\": \"schema:Place\",
    \"schema:name\": \"Lupo’s Heartbreak Hotel\",
    \"schema:address\": \"79 Washington St., Providence, RI\"
  },
  \"schema:offer\": {
    \"@id\": \"http://example.org/events-listing.csv#offer-1\",
    \"@type\": \"schema:Offer\",
    \"schema:offer\": \"https://www.etix.com/ticket/1771656\"
  }
}, {
  \"@id\": \"http://example.org/events-listing.csv#event-2\",
  \"@type\": \"schema:MusicEvent\",
  \"schema:name\": \"B.B. King\",
  \"schema:startDate\": \"2014-04-13T20:00:00\",
  \"schema:location\": {
    \"@id\": \"http://example.org/events-listing.csv#place-2\",
    \"@type\": \"schema:Place\",
    \"schema:name\": \"Lynn Auditorium\",
    \"schema:address\": \"Lynn, MA, 01901\"
  },
  \"schema:offer\": {
    \"@id\": \"http://example.org/events-listing.csv#offer-2\",
    \"@type\": \"schema:Offer\",
    \"schema:offer\": \"http://frontgatetickets.com/venue.php?id=11766\"
  }
}]"

/-- Rename the members "schema:offer" of the expected output to the names the metadata
    (csv2json Example 10) specifies: "schema:offers" for the event's link to the offer and
    "schema:url" for the ticket URL. -/
def fixOffer : Nat → Json → Json
  | 0, j => j
  | f + 1, .arr xs => .arr (xs.map (fixOffer f))
  | f + 1, .obj kvs =>
    let isOffer := kvs.any (fun (k, v) => k = "@type" && v == .str "schema:Offer")
    .obj (kvs.map fun (k, v) =>
      (if k = "schema:offer" then (if isOffer then "schema:url" else "schema:offers") else k, fixOffer f v))
  | _ + 1, j => j

/- `events_json_minimal_differs`: Observation J1: csv2json Example 11 is not the output of the algorithm for the metadata of
    Example 10 (it uses "schema:offer" where the metadata says "schema:offers" and
    "schema:url")... -/
#guard jsonEquiv 20 (csv2jsonMinimal events.group) (parseJson eventsMinimalJson) = false

/- `events_json_minimal`: ... and is the output once those two names are corrected; the nesting of §4.4 (place and
    offer objects nested in the event object) is as shown. -/
#guard jsonEquiv 20 (csv2jsonMinimal events.group) (fixOffer 10 (parseJson eventsMinimalJson)) = true

end Owl2Verify.SemWeb.Full.Csvw.Examples
