import Owl2Verify.SemWeb.Full.SparqlResults.Csv

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.CsvExamples

  The CSV example of section 3.3 (for the table of section 1.1), checks of the quoting rules of
  3.2, and the theorems showing that the CSV encoding is lossy (section 1, 3.2).
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

set_option maxRecDepth 20000

/-- 3.3 "Example of CSV-Serialized Results", with CRLF line ends (section 2). -/
def csvExample33 : String :=
  "x,literal\r\n" ++
  "http://example/x,String\r\n" ++
  "http://example/x,\"String-with-dquote\"\"\"\r\n" ++
  "_:b0,Blank node\r\n" ++
  ",Missing 'x'\r\n" ++
  ",\r\n" ++
  "http://example/x,\r\n" ++
  "_:b1,String-with-lang\r\n" ++
  "_:b1,123\r\n"

/-- The serialiser reproduces the example of 3.3 for the table of 1.1. -/
theorem csv_example33 : csvWrite table11Vars table11Rows = csvExample33 := by decide

/-- The reader returns the fields of the example (and the same 9 records). -/
theorem csv_example33_read :
    csvRead csvExample33 = some
      ⟨["x", "literal"],
       [["http://example/x", "String"], ["http://example/x", "String-with-dquote\""],
        ["_:b0", "Blank node"], ["", "Missing 'x'"], ["", ""], ["http://example/x", ""],
        ["_:b1", "String-with-lang"], ["_:b1", "123"]]⟩ := by decide

/-- Round trip instance at the text layer. -/
theorem csv_example33_roundtrip :
    csvRead (csvWrite table11Vars table11Rows) = some (csvTable table11Vars table11Rows) :=
  csvRead_csvWrite _ _ (by decide)

/-! ### 3.2 quoting rules, one check per rule -/

/-- Fields are quoted when they contain `"`, `,`, LF or CR, and only then. -/
theorem quote_dquote : String.ofList (csvFieldC "a\"b".toList) = "\"a\"\"b\"" := by decide
theorem quote_comma : String.ofList (csvFieldC "a,b".toList) = "\"a,b\"" := by decide
theorem quote_lf : String.ofList (csvFieldC "a\nb".toList) = "\"a\nb\"" := by decide
theorem quote_cr : String.ofList (csvFieldC "a\rb".toList) = "\"a\rb\"" := by decide
theorem noquote_plain : String.ofList (csvFieldC "a b\tc".toList) = "a b\tc" := by decide
theorem noquote_empty : String.ofList (csvFieldC "".toList) = "" := by decide

/-- 3.2: "newlines do not end a CSV record" inside quotes: a literal with a newline is one field
of one record. -/
theorem newline_in_field :
    csvRead (csvWrite ["x"] [[("x", .lit "line1\nline2" .plain)]])
      = some ⟨["x"], [["line1\nline2"]]⟩ := by decide

/-- 3.1: an unbound variable and a bound empty-string literal give the same (empty) field,
also when it is the only column (the empty line is a record). -/
theorem unbound_single_column :
    csvWrite ["x"] [[]] = "x\r\n\r\n" := by decide

/-! ### The CSV format is lossy -/

/-- Section 1: "just gives a string without indicating the type of the term (IRI, Literal,
Literal with datatype, Literal with language, or blank node)". -/
theorem csv_iri_eq_literal :
    csvWrite ["x"] [[("x", .iri "http://a")]] = csvWrite ["x"] [[("x", .lit "http://a" .plain)]] := by
  decide
theorem csv_plain_eq_lang :
    csvWrite ["x"] [[("x", .lit "a" .plain)]] = csvWrite ["x"] [[("x", .lit "a" (.lang "en"))]] := by
  decide
theorem csv_plain_eq_typed :
    csvWrite ["x"] [[("x", .lit "123" .plain)]]
      = csvWrite ["x"] [[("x", .lit "123" (.typed xsdInteger))]] := by decide
theorem csv_iri_eq_bnode :
    csvWrite ["x"] [[("x", .iri "_:b")]] = csvWrite ["x"] [[("x", .bnode "b")]] := by decide

/-- 3.2: "uses the same representation for unbound variables as for variables bound to an empty
string literal". -/
theorem csv_unbound_eq_empty_literal :
    csvWrite ["x"] [[]] = csvWrite ["x"] [[("x", .lit "" .plain)]] := by decide

/-- The text of the CSV serialisation depends only on the table of cells. -/
theorem csvWrite_factors (vars : List String) (s₁ s₂ : SolutionSeq)
    (h : s₁.map (csvRowCells vars) = s₂.map (csvRowCells vars)) :
    csvWrite vars s₁ = csvWrite vars s₂ := by
  simp [csvWrite, csvTable, h]

/-- Conversely the text determines exactly the table of cells (for a nonempty header). -/
theorem csvWrite_determines_table (vars : List String) (hv : vars ≠ []) (s₁ s₂ : SolutionSeq)
    (h : csvWrite vars s₁ = csvWrite vars s₂) : csvTable vars s₁ = csvTable vars s₂ := by
  have h1 := csvRead_csvWrite vars s₁ hv
  have h2 := csvRead_csvWrite vars s₂ hv
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- No reader can recover the solutions from the CSV text: the CSV serialisation is not
injective on well-formed solution sequences, so it has no left inverse. -/
theorem csv_no_left_inverse :
    ¬ ∃ r : String → Option SolutionSeq, ∀ sols : SolutionSeq,
        (∀ μ ∈ sols, Solution.WF ["x"] μ) → r (csvWrite ["x"] sols) = some sols := by
  rintro ⟨r, hr⟩
  have wf1 : ∀ μ ∈ ([[("x", Term.iri "http://a")]] : SolutionSeq), Solution.WF ["x"] μ := by
    intro μ hμ
    simp at hμ; subst hμ
    exact ⟨by decide, by decide⟩
  have wf2 : ∀ μ ∈ ([[("x", Term.lit "http://a" .plain)]] : SolutionSeq),
      Solution.WF ["x"] μ := by
    intro μ hμ
    simp at hμ; subst hμ
    exact ⟨by decide, by decide⟩
  have e1 := hr _ wf1
  have e2 := hr _ wf2
  rw [csv_iri_eq_literal, e2] at e1
  have := Option.some.inj e1
  simp at this

/-! ### RFC 4180 grammar (section 2) -/

/-- The 3.3 example conforms to RFC 4180 with TEXTDATA as the RFC writes it (US-ASCII). -/
theorem csv_example33_rfc4180_strict : Rfc4180File rfcTextdata csvExample33.toList :=
  ⟨csvRecs (csvTable table11Vars table11Rows), by decide, by decide, Or.inr (by decide)⟩

/-- A field with a tab, or with a non-ASCII character, is neither `escaped` nor `non-escaped`
under the RFC's TEXTDATA (`%x20-21 / %x23-2B / %x2D-7E`), quoted or not; it conforms only with
TEXTDATA widened as RFC 4180 section 3 allows (Observation 28). -/
theorem tab_field_not_strict :
    fieldAbnf rfcTextdata (csvFieldC "a\tb".toList) = false ∧
    fieldAbnf rfcTextdata ['"', 'a', '\t', 'b', '"'] = false := by decide
theorem tab_field_wide : fieldAbnf wideTextdata (csvFieldC "a\tb".toList) = true := by decide
theorem nonascii_field_not_strict : fieldAbnf rfcTextdata (csvFieldC "caf\u00e9".toList) = false := by
  decide

/-- RFC 4180 2.5: "If fields are not enclosed with double quotes, then double quotes may not
appear inside the fields"; the grammar rejects such a field, the lenient reader accepts it. -/
theorem bare_quote_not_rfc4180 : fieldAbnf wideTextdata "a\"b".toList = false := by decide
theorem bare_quote_read : csvRead "x\r\na\"b\r\n" = some ⟨["x"], [["a\"b"]]⟩ := by decide

/-! ### 3.1 header (review of Observation 17) -/

/-- A header name needs no quoting when it contains none of `"`, `,`, LF, CR, which holds for
every SPARQL VARNAME (review NSPF-42: VARNAME has no such character); the writer then prints
the name unchanged. -/
theorem header_name_unquoted (v : String) (h : csvNeedsQuote v.toList = false) :
    csvFieldC v.toList = v.toList := by
  simp [csvFieldC, h]

/-! ### Test suite: W3C rdf-tests `sparql/sparql11/csv-tsv-res` -/

/-- csvtsv04.csv ("As csv03, with every line of the expected result ending in CRLF"). -/
def csvtsv04 : List Char := linesCRLF [
    "s,p,o",
    "http://example.org/s1,http://example.org/p1,1",
    "http://example.org/s2,http://example.org/p2,2.2",
    "http://example.org/s3,http://example.org/p3,-3",
    "http://example.org/s4,http://example.org/p4,\"4,4\"",
    "http://example.org/s5,http://example.org/p5,\"5,5\"",
    "http://example.org/s6,http://example.org/p6,1.0E6",
    "http://example.org/s7,http://example.org/p7,a7"]

/-- The writer produces the expected result of csv04 character for character. -/
theorem csv04_written :
    (csvWrite ["s", "p", "o"] testData2Sols).toList = csvtsv04 := by decide +kernel

/-- csvtsv01.csv (LF line ends, which section 2 asks readers to accept). -/
def csvtsv01 : List Char := linesLF [
    "s,p,o",
    "http://example.org/s1,http://example.org/p1,http://example.org/s2",
    "http://example.org/s2,http://example.org/p2,foo",
    "http://example.org/s3,http://example.org/p3,bar",
    "http://example.org/s4,http://example.org/p4,4",
    "http://example.org/s5,http://example.org/p5,5.5",
    "http://example.org/s6,http://example.org/p6,_:a"]

/-- The reader returns, for csv01, exactly the table of cells of the query's solutions. -/
theorem csv01_read :
    (csvParseC csvtsv01).map (fun rs => rs.map (fun r => r.map String.ofList))
      = some ((csvTable ["s", "p", "o"] (testData1Sols "a")).header ::
              (csvTable ["s", "p", "o"] (testData1Sols "a")).rows) := by decide +kernel

/-- ... and the writer's text differs from the file only in the line ends (CRLF, section 2). -/
theorem csv01_written :
    (csvWrite ["s", "p", "o"] (testData1Sols "a")).toList = linesCRLF [
      "s,p,o",
      "http://example.org/s1,http://example.org/p1,http://example.org/s2",
      "http://example.org/s2,http://example.org/p2,foo",
      "http://example.org/s3,http://example.org/p3,bar",
      "http://example.org/s4,http://example.org/p4,4",
      "http://example.org/s5,http://example.org/p5,5.5",
      "http://example.org/s6,http://example.org/p6,_:a"] := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlResults
