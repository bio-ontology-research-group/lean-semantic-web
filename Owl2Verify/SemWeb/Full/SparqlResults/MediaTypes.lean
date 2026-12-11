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

end Owl2Verify.SemWeb.Full.SparqlResults
