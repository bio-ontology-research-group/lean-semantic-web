import Owl2Verify.SemWeb.Full.SparqlResults.Tsv

/-!
  Owl2Verify.SemWeb.Full.SparqlResults.TsvExamples

  The TSV example of section 4.3, checks of the term syntax of 4.2 (IRIs, literals, language
  tags, datatypes, abbreviated numbers, blank nodes, escapes, no triple quotes), the LF/CRLF
  tolerance of section 2, and the round trip on the table of section 1.1.
-/

namespace Owl2Verify.SemWeb.Full.SparqlResults

set_option maxRecDepth 20000

/-- The solutions of the TSV example (4.3): the rows of table 1.1 with the labels `blank0`,
`blank1` used there. -/
def table43Rows : SolutionSeq :=
  [ [("x", .iri "http://example/x"), ("literal", .lit "String" .plain)],
    [("x", .iri "http://example/x"), ("literal", .lit "String-with-dquote\"" .plain)],
    [("x", .bnode "blank0"), ("literal", .lit "Blank node" .plain)],
    [("literal", .lit "Missing 'x'" .plain)],
    [],
    [("x", .iri "http://example/x")],
    [("x", .bnode "blank1"), ("literal", .lit "String-with-lang" (.lang "en"))],
    [("x", .bnode "blank1"), ("literal", .lit "123" (.typed xsdInteger))] ]

/-- 4.3 "Example of TSV-Serialized Results" (`<TAB>` written as a raw tab). -/
def tsvExample43 : String :=
  "?x\t?literal\n" ++
  "<http://example/x>\t\"String\"\n" ++
  "<http://example/x>\t\"String-with-dquote\\\"\"\n" ++
  "_:blank0\t\"Blank node\"\n" ++
  "\t\"Missing 'x'\"\n" ++
  "\t\n" ++
  "<http://example/x>\t\n" ++
  "_:blank1\t\"String-with-lang\"@en\n" ++
  "_:blank1\t123\n"

theorem tsv_example43 : tsvWrite table11Vars table43Rows = tsvExample43 := by decide

theorem tsv_example43_read :
    tsvRead tsvExample43 = some (table11Vars, table43Rows) := by decide

/-- The same table with the labels of the CSV example (1.1) round-trips (up to header order of
bindings, which the table already has). -/
theorem table11_safe : ∀ μ ∈ table11Rows, ∀ p ∈ μ, TsvSafeTerm p.2 := by decide

theorem tsv_table11_roundtrip :
    tsvRead (tsvWrite table11Vars table11Rows)
      = some (table11Vars, table11Rows.map (Solution.canon table11Vars)) :=
  tsvRead_tsvWrite _ _ (by decide) (fun μ hμ => Solution.tsvSafe_of_pairs (table11_safe μ hμ) _)

theorem table11_canonical : table11Rows.map (Solution.canon table11Vars) = table11Rows := by
  decide

/-! ### 4.2 term syntax -/

private def tt (t : Term) : String := String.ofList (termTsvC t)

theorem t_iri : tt (.iri "http://example/x") = "<http://example/x>" := by decide
theorem t_plain : tt (.lit "a b" .plain) = "\"a b\"" := by decide
theorem t_lang : tt (.lit "chat" (.lang "fr")) = "\"chat\"@fr" := by decide
theorem t_typed : tt (.lit "2013-03-21" (.typed "http://www.w3.org/2001/XMLSchema#date"))
    = "\"2013-03-21\"^^<http://www.w3.org/2001/XMLSchema#date>" := by decide
theorem t_bnode : tt (.bnode "b7") = "_:b7" := by decide

/-- 4.2: abbreviated forms for XSD integers, decimals and doubles. -/
theorem t_integer : tt (.lit "-42" (.typed xsdInteger)) = "-42" := by decide
theorem t_decimal : tt (.lit "3.14" (.typed xsdDecimal)) = "3.14" := by decide
theorem t_decimal2 : tt (.lit ".5" (.typed xsdDecimal)) = ".5" := by decide
theorem t_double : tt (.lit "1.5e3" (.typed xsdDouble)) = "1.5e3" := by decide
theorem t_double2 : tt (.lit "1E-2" (.typed xsdDouble)) = "1E-2" := by decide
/-- A lexical form that is not of the declared numeric type is not abbreviated. -/
theorem t_not_abbrev : tt (.lit "5" (.typed xsdDecimal))
    = "\"5\"^^<http://www.w3.org/2001/XMLSchema#decimal>" := by decide
theorem t_not_abbrev2 : tt (.lit "abc" (.typed xsdInteger))
    = "\"abc\"^^<http://www.w3.org/2001/XMLSchema#integer>" := by decide
/-- The abbreviated forms are read back as the typed literals. -/
theorem r_integer : parseTermC "-42".toList = some (.lit "-42" (.typed xsdInteger)) := by decide
theorem r_decimal : parseTermC "3.14".toList = some (.lit "3.14" (.typed xsdDecimal)) := by decide
theorem r_double : parseTermC "1.5e3".toList = some (.lit "1.5e3" (.typed xsdDouble)) := by decide

/-- 4.2: "Tab, newline and carriage return characters ... are encoded in strings as \t, \n and
\r"; quote and backslash are escaped. -/
theorem t_escapes : tt (.lit "a\tb\nc\rd\"e\\f" .plain) = "\"a\\tb\\nc\\rd\\\"e\\\\f\"" := by
  decide

theorem t_escapes_read :
    parseTermC "\"a\\tb\\nc\\rd\\\"e\\\\f\"".toList = some (.lit "a\tb\nc\rd\"e\\f" .plain) := by
  decide

/-- No raw tab, newline or carriage return remains in the written field. -/
theorem t_no_raw_ctl : (termTsvC (.lit "a\tb\nc\rd" .plain)).all notCtl = true := by decide

/-- 4: "The long string forms using triple quotes ... must not be used": the reader rejects
them. -/
theorem triple_quote_rejected : parseTermC "\"\"\"abc\"\"\"".toList = none := by decide
theorem triple_single_rejected : parseTermC "'''abc'''".toList = none := by decide

/-- The reader also accepts single-quoted literals (4.2: "double quotes "..." or single quotes
'...'") and UCHAR escapes. -/
theorem adjacent_quotes_rejected : parseTermC "'it''s'".toList = none := by decide
theorem single_quote_ok : parseTermC "'abc'@en".toList = some (.lit "abc" (.lang "en")) := by
  decide
theorem uchar_read : parseTermC "\"\\u0041\\U00000042\"".toList = some (.lit "AB" .plain) := by
  decide

/-! ### Section 2: LF and CRLF -/

/-- Readers cope with CRLF line ends. -/
theorem crlf_tolerated :
    tsvRead "?x\r\n<http://a>\r\n\r\n" = some (["x"], [[("x", .iri "http://a")], []]) := by
  decide

/-- A missing final line end is tolerated. -/
theorem no_final_eol :
    tsvRead "?x\n<http://a>" = some (["x"], [[("x", .iri "http://a")]]) := by decide

/-- "Each row must have the same number of fields": a short row is rejected. -/
theorem short_row_rejected : tsvRead "?x\t?y\n<http://a>\n" = none := by decide

/-- 4.1: variables are written with a leading `?`; a header field without it is rejected. -/
theorem header_needs_question_mark : tsvRead "x\n<http://a>\n" = none := by decide

/-- The TSV format keeps the distinction between unbound and empty string (unlike CSV). -/
theorem tsv_keeps_unbound :
    tsvWrite ["x"] [[]] ≠ tsvWrite ["x"] [[("x", .lit "" .plain)]] := by decide

/-- ... and between an IRI and a literal with the same characters. -/
theorem tsv_keeps_kind :
    tsvWrite ["x"] [[("x", .iri "http://a")]] ≠ tsvWrite ["x"] [[("x", .lit "http://a" .plain)]] := by
  decide

/-! ### Escapes of the other control characters (2008 Turtle `character` starts at 0x20) -/

theorem t_ctl_escaped : tt (.lit "a\u0001b" .plain) = "\"a\\u0001b\"" := by decide
theorem t_ctl_read : parseTermC "\"a\\u0001b\"".toList = some (.lit "a\u0001b" .plain) := by
  decide

/-! ### Language tags -/

/-- SPARQL's LANGTAG admits upper case and digits after the first subtag. -/
theorem lang_mixed_case : parseTermC "\"x\"@en-US".toList = some (.lit "x" (.lang "en-US")) := by
  decide
theorem lang_digit_first_rejected : parseTermC "\"x\"@1en".toList = none := by decide
theorem lang_empty_rejected : parseTermC "\"x\"@".toList = none := by decide
theorem lang_trailing_dash_rejected : parseTermC "\"x\"@en-".toList = none := by decide
/-- The 2008 Turtle `language` production (the normative reference) is lowercase-only, so the
tag `en-US` is not 2008 Turtle (Observation 30). -/
theorem turtle08_lang_lower : isTurtle08Language "en-us".toList = true := by decide
theorem turtle08_lang_upper : isTurtle08Language "en-US".toList = false := by decide

/-! ### Blank node labels: 2008 Turtle `name` -/

theorem label_b0 : isTurtle08Name "b0".toList = true := by decide
theorem label_blank1 : isTurtle08Name "blank1".toList = true := by decide
/-- A label starting with a digit is SPARQL syntax only (the 2008 note "SPARQL allows digits in
the first character"). -/
theorem label_digit_first : isTurtle08Name "0b".toList = false := by decide

/-! ### Other Turtle term forms -/

/-- Prefixed names cannot be resolved (a TSV result has no prologue) and are rejected; so is
the keyword `a` (Observation 31). -/
theorem prefixed_name_rejected : parseTermC "ex:a".toList = none := by decide
theorem keyword_a_rejected : parseTermC "a".toList = none := by decide
/-- Turtle's `boolean` is read; the writer does not abbreviate booleans (4.2 asks for the
abbreviated forms of numbers only). -/
theorem boolean_read : parseTermC "true".toList = some (.lit "true" (.typed xsdBoolean)) := by
  decide
theorem boolean_written : tt (.lit "true" (.typed xsdBoolean))
    = "\"true\"^^<http://www.w3.org/2001/XMLSchema#boolean>" := by decide

/-! ### IANA TSV (section 2) -/

/-- The document's own example 4.3 is not IANA tab-separated-values: it has empty fields for
unbound variables, which `field ::= [character]+` excludes (Observation 29). -/
theorem tsv_example43_not_iana : ianaTsvCheck tsvExample43.toList = false := by decide

/-! ### Test suite: W3C rdf-tests `sparql/sparql11/csv-tsv-res` -/

/-- csvtsv01.tsv. -/
def csvtsv01T : List Char := linesLF [
    "?s\t?p\t?o",
    "<http://example.org/s1>\t<http://example.org/p1>\t<http://example.org/s2>",
    "<http://example.org/s2>\t<http://example.org/p2>\t\"foo\"",
    "<http://example.org/s3>\t<http://example.org/p3>\t\"bar\"",
    "<http://example.org/s4>\t<http://example.org/p4>\t4",
    "<http://example.org/s5>\t<http://example.org/p5>\t5.5",
    "<http://example.org/s6>\t<http://example.org/p6>\t_:b0"]

/-- tsv01 is read as the query's solutions, up to the RDF 1.1 identity of `"bar"` and
`"bar"^^xsd:string` (Observation 6). -/
theorem tsv01_read :
    (tsvReadC csvtsv01T).map (fun p => (p.1, p.2.map Solution.rdf11))
      = some (["s", "p", "o"], (testData1Sols "b0").map Solution.rdf11) := by decide +kernel

/-- Every field of tsv01 is bound, so this file is also IANA tab-separated-values. -/
theorem tsv01_iana : ianaTsvCheck csvtsv01T = true := by decide +kernel

/-- csvtsv03.tsv ("some corner cases of typed literals"). -/
def csvtsv03T : List Char := linesLF [
    "?s\t?p\t?o",
    "<http://example.org/s1>\t<http://example.org/p1>\t\"1\"",
    "<http://example.org/s2>\t<http://example.org/p2>\t2.2",
    "<http://example.org/s3>\t<http://example.org/p3>\t\"-3\"^^<http://www.w3.org/2001/XMLSchema#negativeInteger>",
    "<http://example.org/s4>\t<http://example.org/p4>\t\"4,4\"",
    "<http://example.org/s5>\t<http://example.org/p5>\t\"5,5\"^^<http://example.org/myCustomDatatype>",
    "<http://example.org/s6>\t<http://example.org/p6>\t1.0e6",
    "<http://example.org/s7>\t<http://example.org/p7>\t\"a7\"^^<http://www.w3.org/2001/XMLSchema#hexBinary>"]

/-- The writer's text for the data2 solutions differs from the expected file in exactly two
lines: `"1"^^<...#string>` versus `"1"` (the same term under RDF 1.1), and `1.0E6` versus
`1.0e6`: the expected file changes the lexical form of the double `"1.0E6"` in data2.ttl
(Observation 32). -/
theorem tsv03_written :
    tsvWriteC ["s", "p", "o"] testData2Sols = linesLF [
    "?s\t?p\t?o",
    "<http://example.org/s1>\t<http://example.org/p1>\t\"1\"^^<http://www.w3.org/2001/XMLSchema#string>",
    "<http://example.org/s2>\t<http://example.org/p2>\t2.2",
    "<http://example.org/s3>\t<http://example.org/p3>\t\"-3\"^^<http://www.w3.org/2001/XMLSchema#negativeInteger>",
    "<http://example.org/s4>\t<http://example.org/p4>\t\"4,4\"^^<http://www.w3.org/2001/XMLSchema#string>",
    "<http://example.org/s5>\t<http://example.org/p5>\t\"5,5\"^^<http://example.org/myCustomDatatype>",
    "<http://example.org/s6>\t<http://example.org/p6>\t1.0E6",
    "<http://example.org/s7>\t<http://example.org/p7>\t\"a7\"^^<http://www.w3.org/2001/XMLSchema#hexBinary>"] := by
  decide +kernel

/-- Reading tsv03 gives the data2 solutions up to RDF 1.1 identity, except for the double,
whose lexical form `1.0e6` is not that of the data (`1.0E6`): a different RDF term. -/
theorem tsv03_read :
    (tsvReadC csvtsv03T).map (fun p => (p.1, p.2.map Solution.rdf11))
      = some (["s", "p", "o"], (testData2Sols.map Solution.rdf11).map (fun μ =>
          μ.map (fun q => if q.2 = .lit "1.0E6" (.typed xsdDouble)
                          then (q.1, Term.lit "1.0e6" (.typed xsdDouble)) else q))) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlResults
