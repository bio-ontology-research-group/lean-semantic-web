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

end Owl2Verify.SemWeb.Full.SparqlResults
