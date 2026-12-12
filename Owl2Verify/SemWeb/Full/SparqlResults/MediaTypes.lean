import Owl2Verify.SemWeb.Full.SparqlResults.Core

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.MediaTypes

  Internet media types, file extensions and Macintosh file types: XML section 5, JSON
  section 6, CSV/TSV section 2.  (Registration forms are data, not behaviour; the security and
  interoperability paragraphs are prose and are not transcribed.)
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

/-- A media type registration (the fields with formal content). -/
structure MediaType where
  typeName : String
  subtype : String
  extension : String
  macType : String
  /-- optional parameters named by the registration. -/
  params : List String
  deriving DecidableEq, Repr

/-- XML 5: "application/sparql-results+xml", ".srx", "TEXT"; optional parameter "charset". -/
def xmlMediaType : MediaType :=
  ⟨"application", "sparql-results+xml", ".srx", "TEXT", ["charset"]⟩

/-- JSON 6: "application/sparql-results+json", ".srj", "TEXT"; no parameters. -/
def jsonMediaType : MediaType :=
  ⟨"application", "sparql-results+json", ".srj", "TEXT", []⟩

/-- CSV/TSV 2: content types text/csv and text/tab-separated-values; "The charset parameter
should be used ... UTF-8 is recommended"; for CSV, if the `header` parameter is used it must be
`header=present` (3.1).  (No extension or Macintosh type is given by the document.) -/
def csvContentType : String := "text/csv; charset=utf-8"
def tsvContentType : String := "text/tab-separated-values; charset=utf-8"

/-- 3.1: the only admissible value of the `header` parameter. -/
def csvHeaderParam : String := "header=present"

/-- Section 2: end-of-line in CSV is CRLF (code points 13, 10); in TSV it is LF (code point 10). -/
def csvEol : List Char := [Char.ofNat 13, Char.ofNat 10]
def tsvEol : List Char := [Char.ofNat 10]

theorem csvEol_eq : csvEol = ['\r', '\n'] := by decide
theorem tsvEol_eq : tsvEol = ['\n'] := by decide

/-! ## The registration forms, field by field (XML 5, JSON 6)

Every field of the two "Internet Media Type Registration" forms, as data.  Fields whose content
is a pointer to another document keep that pointer; prose fields keep their text. -/

/-- A media type registration form (the field names of the forms in XML 5 and JSON 6). -/
structure Registration where
  typeName : String
  subtypeName : String
  requiredParameters : List String
  optionalParameters : List String
  encodingConsiderations : String
  securityConsiderations : List String
  interoperabilityConsiderations : String
  publishedSpecification : String
  applications : String
  magicNumbers : String
  fileExtensions : List String
  /-- XML only. -/
  fragmentIdentifiers : Option String
  /-- XML only. -/
  baseUri : Option String
  macFileTypes : List String
  contact : String
  intendedUsage : String
  restrictions : String
  changeController : String
  deriving DecidableEq, Repr

/-- XML 5, "Internet Media Type Registration Form". -/
def xmlRegistration : Registration where
  typeName := "application"
  subtypeName := "sparql-results+xml"
  requiredParameters := []
  optionalParameters := ["charset"]
  encodingConsiderations := "Identical to those of \"application/xml\" as specified in [RFC3023], section 3.2."
  securityConsiderations := ["See Section 7 of [RFC3986]", "See Section 8 of [RFC3987]",
    "RFC 3023, section 10 (the +xml convention)"]
  interoperabilityConsiderations := "There are no known interoperability issues."
  publishedSpecification := "This specification."
  applications := "No known applications currently use this media type."
  magicNumbers := "As specified for \"application/xml\" in [RFC3023], section 3.2."
  fileExtensions := [".srx"]
  fragmentIdentifiers := some "Identical to that of \"application/xml\" as described in RFC 3023 [RFC3023], section 5."
  baseUri := some "As specified in [RFC3023], section 6."
  macFileTypes := ["TEXT"]
  contact := "Dave Beckett, Eric Prud'hommeaux <public-rdf-dawg-comments@w3.org>"
  intendedUsage := "COMMON"
  restrictions := "None"
  changeController := "The W3C has change control over these specifications."

/-- JSON 6, the registration information "intended to be submitted to the IESG". -/
def jsonRegistration : Registration where
  typeName := "application"
  subtypeName := "sparql-results+json"
  requiredParameters := []
  optionalParameters := []
  encodingConsiderations := "identical to those of the \"application/json\" as specified in [JSON-RFC]"
  securityConsiderations := ["See Section 7 of [RFC3986]", "See Section 8 of [RFC3987]",
    "identical to those of the \"application/json\" as specified in [JSON-RFC]"]
  interoperabilityConsiderations := "There are no known interoperability issues."
  publishedSpecification := "http://www.w3.org/TR/sparql11-results-json/"
  applications := "No known applications currently use this media type."
  magicNumbers := "n/a"
  fileExtensions := [".srj"]
  fragmentIdentifiers := none
  baseUri := none
  macFileTypes := ["TEXT"]
  contact := "Andy Seaborne <public-rdf-dawg-comments@w3.org>"
  intendedUsage := "COMMON"
  restrictions := "None"
  changeController := "The W3C has change control over these specifications."

/-- The forms agree with the summary records above. -/
theorem xmlRegistration_agrees :
    xmlRegistration.typeName = xmlMediaType.typeName ∧
    xmlRegistration.subtypeName = xmlMediaType.subtype ∧
    xmlRegistration.fileExtensions = [xmlMediaType.extension] ∧
    xmlRegistration.macFileTypes = [xmlMediaType.macType] ∧
    xmlRegistration.optionalParameters = xmlMediaType.params := by decide
theorem jsonRegistration_agrees :
    jsonRegistration.typeName = jsonMediaType.typeName ∧
    jsonRegistration.subtypeName = jsonMediaType.subtype ∧
    jsonRegistration.fileExtensions = [jsonMediaType.extension] ∧
    jsonRegistration.macFileTypes = [jsonMediaType.macType] ∧
    jsonRegistration.optionalParameters = jsonMediaType.params := by decide

/-! ## Content types of CSV/TSV section 2, with their parameters -/

/-- A content type with parameters (name, value). -/
structure ContentType where
  typeName : String
  subtype : String
  params : List (String × String)
  deriving DecidableEq, Repr

/-- Section 2: "the content types for CSV is text/csv and for TSV text/tab-separated-values";
"Being text/*, the default character set is US-ASCII"; "UTF-8 is recommended"; 3.1 "If the
content type parameter header is used, it must be header=present". -/
def csvCT (charset : Option String) (header : Bool) : ContentType :=
  ⟨"text", "csv",
   (match charset with | some c => [("charset", c)] | none => []) ++
   (if header then [("header", "present")] else [])⟩
def tsvCT (charset : Option String) : ContentType :=
  ⟨"text", "tab-separated-values", match charset with | some c => [("charset", c)] | none => []⟩

/-- The charset in effect: the parameter, or US-ASCII for `text/*` without one. -/
def ContentType.charset (t : ContentType) : String :=
  match t.params.find? (fun p => p.1 == "charset") with
  | some p => p.2
  | none => "US-ASCII"

/-- 3.1: the `header` parameter, if present, has the value `present`. -/
def ContentType.CsvHeaderOk (t : ContentType) : Prop :=
  ∀ p ∈ t.params, p.1 = "header" → p.2 = "present"

theorem csv_default_charset : (csvCT none false).charset = "US-ASCII" := by decide
theorem csv_recommended : (csvCT (some "utf-8") false).charset = "utf-8" := by decide
theorem tsv_recommended : (tsvCT (some "utf-8")).charset = "utf-8" := by decide
theorem csvCT_headerOk (c : Option String) (h : Bool) : (csvCT c h).CsvHeaderOk := by
  intro p hp hn
  obtain ⟨a, b⟩ := p
  simp only at hn
  subst hn
  cases c <;> cases h <;> simp [csvCT] at hp ⊢ <;> simp_all

end Owl2Verify.SemWeb.Full.SparqlResults
