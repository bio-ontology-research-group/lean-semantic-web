import LeanSemanticWeb.Specs.Csvw

/-!
  LeanSemanticWeb.Specs.Csvw.DefectProofs

  Lean statements of defects in the CSVW documents (batch d4: NDW-36, 37, 38, 39, 40, 42, 52, 55;
  NDW-48 is editorial and has no statement).  The Model §8 algorithm is transcribed in `Parsing`
  with the repairs of the observations P1 to P7; where a statement needs the literal reading of a
  step, the literal reading is defined here as a small variation of the module's definition and
  named as such.
-/

namespace LeanSemanticWeb.Specs.Csvw.DefectProofs

open LeanSemanticWeb.Specs.Csvw

set_option maxRecDepth 100000

/-! ## NDW-36: a quoted last field raises an error (Model §8, "parse a row" step 3.3.2) -/

/-- NDW-36 (Model §8, parse a row): the step "If the remaining string does not start with the
delimiter, raise an error" fires for a row whose last field is quoted (`a,"b"`), although a quoted
field followed by the end of the row is ordinary CSV; the same field followed by a delimiter, or an
unquoted last field, raises nothing.  Uses the module's `parseTabular` (literal step 3.3.2). -/
theorem ndw_36_quoted_last_field :
    (parseTabular { headerRowCount := 0 } false none "a,\"b\"\n").errors =
      ["closing quote not followed by the delimiter"] ∧
    (parseTabular { headerRowCount := 0 } false none "\"a\",b\n").errors = [] ∧
    (parseTabular { headerRowCount := 0 } false none "a,b\n").errors = [] := by
  decide +kernel

/-! ## NDW-37: an empty header cell makes later titles drift (step 7.3.2) -/

/-- The LITERAL reading of step 7.3.2.2/3 (own definition, a variation of `addTitle`): "if there is
no column description object at index i, create a new one" is read as appending a new description
at the end of the list; "otherwise add the value to the existing one". -/
def addTitleLit (cols : List (List String)) (i : Nat) (v : String) : List (List String) :=
  if i < cols.length then cols.set i (cols.getD i [] ++ [v]) else cols ++ [[v]]

/-- The header-row loop of step 7.3.2 with the literal `addTitleLit` (own definition): empty or
whitespace-only values are skipped (step 7.3.2.1). -/
def addTitlesLit (cols : List (List String)) : Nat → List (List Char) → List (List String)
  | _, [] => cols
  | i, v :: vs =>
    let cols := if (trimL v).isEmpty then cols else addTitleLit cols i (String.ofList v)
    addTitlesLit cols (i + 1) vs

/-- The header row `a,,c` as the list of cell values of step 7.3. -/
def hdrABC : List (List Char) := [chars "a", chars "", chars "c"]

/-- NDW-37 (Model §8 step 7.3.2): for the header row `a,,c`, the literal step puts the title `c`
(the value at index 2) into the column description at index 1 and creates only two descriptions for
a three-column file, so the third column has no title and the title of the third column is attached
to the second; the module's padded reading keeps `c` at index 2.  Depends on the literal reading
`addTitlesLit` (own definition); the padded reading is the module's `addTitles`. -/
theorem ndw_37_empty_header_cell_drift :
    addTitlesLit [] 0 hdrABC = [["a"], ["c"]] ∧
    addTitles [] 0 hdrABC = [["a"], [], ["c"]] ∧
    (parseTabular {} false none "a,,c\n1,2,3\n").table.columns.length = 3 ∧
    colTitlesOf (parseTabular {} false none "a,,c\n1,2,3\n").embedded = [["a"], [], ["c"]] := by
  decide +kernel

/-! ## NDW-38: the row number is never incremented (step 9, step 10.4.2) -/

/-- The LITERAL reading of step 10 (own definition): one iteration of the data-row loop exactly as
the module's `dataOneRow`, except that the row number is not changed, because no step of the text
increments it. -/
def dataOneRowLit (fl : Flags) (lit : Bool) (st : PState) : PState :=
  { dataOneRow fl lit st with rowNumber := st.rowNumber }

/-- NDW-38 (Model §8 steps 9, 10.4.2): read literally ("Set row number to 1" once, "number set to
row number" for every row), two data rows both get number 1, and the resulting table violates the
well-formedness conditions of Model §4.4 (the row numbers are the positions 1, 2, ...); the
module's `parseTabular` numbers them 1 and 2 and its table is well formed.  Depends on the literal
reading `dataOneRowLit` (own definition). -/
theorem ndw_38_row_number_never_incremented :
    let st := iterate (dataOneRowLit { headerRowCount := 0 } false) 2 { rest := chars "a\nb\n" }
    st.rows.map (·.number) = [1, 1] ∧
    ({ columns := st.columns, rows := st.rows } : Table).wf true = false ∧
    (parseTabular { headerRowCount := 0 } false none "a\nb\n").table.rows.map (·.number) = [1, 2] ∧
    (parseTabular { headerRowCount := 0 } false none "a\nb\n").table.wf true = true := by
  decide +kernel

/-! ## NDW-39: "the current row" when the header row count is 0 (step 8) -/

/-- The rows read from the input by `n` successive applications of "read a row" (own helper). -/
def rowsRead (fl : Flags) (lit : Bool) : Nat → List Char → List (List Char)
  | 0, _ => []
  | n + 1, s => (readRow fl lit s).1 :: rowsRead fl lit n (readRow fl lit s).2

/-- Number of cell values of a row after skipping `skip columns` (own helper). -/
def colCount (fl : Flags) (row : List Char) : Nat := ((parseRow fl row).1.drop fl.skipColumns).length

/-- Reading A of "the current row" in step 8 (the module's): the next row of the input, read without
consuming it.  Own definition, as the number of columns it gives. -/
def currentRowNext (fl : Flags) (lit : Bool) (s : List Char) : Option Nat :=
  ((rowsRead fl lit (fl.skipRows + fl.headerRowCount + 1) s).getLast?).map (colCount fl)

/-- Reading B of "the current row" in step 8: the row most recently read by the steps before it
(the last skipped or header row), if any.  Own definition, as the number of columns it gives. -/
def currentRowLast (fl : Flags) (lit : Bool) (s : List Char) : Option Nat :=
  if fl.skipRows + fl.headerRowCount = 0 then none
  else ((rowsRead fl lit (fl.skipRows + fl.headerRowCount) s).getLast?).map (colCount fl)

/-- NDW-39 (Model §8 step 8): with header row count 0 and nothing skipped no row has been read yet,
so reading B gives no row and no column count; with one skipped row reading B takes the skipped row
(one column) where reading A takes the first data row (three columns); the module follows reading A
(three empty column descriptions).  Depends on the two readings `currentRowNext`, `currentRowLast`
(own definitions). -/
theorem ndw_39_current_row_undefined :
    currentRowLast { headerRowCount := 0 } false (chars "a,b,c\n1,2,3\n") = none ∧
    currentRowNext { headerRowCount := 0 } false (chars "a,b,c\n1,2,3\n") = some 3 ∧
    currentRowLast { headerRowCount := 0, skipRows := 1 } false (chars "x\na,b,c\n") = some 1 ∧
    currentRowNext { headerRowCount := 0, skipRows := 1 } false (chars "x\na,b,c\n") = some 3 ∧
    (colTitlesOf (parseTabular { headerRowCount := 0, skipRows := 1 } false none "x\na,b,c\n").embedded).length = 3 := by
  decide +kernel

/-! ## NDW-40: `notes` "set to false" and the property "title" (steps 1 and 7.3.2.2) -/

/-- NDW-40 (Model §8 steps 1 and 7.3.2.2, with Model §4.2 and Metadata §5): step 1 sets the table's
`notes` annotation to false, but `notes` is a list (the module's `Table.notes : List Json`, default
empty) and an array-typed property in the metadata vocabulary, and the value false is not an array;
step 7.3.2.2 writes the property `title` into a column description, but the column properties of
the vocabulary contain `titles` and no `title` (and Example 15 of the document writes `titles`).
Uses the module's `ownProps`/`findProp` (Metadata §5 catalogue) and `Table`. -/
theorem ndw_40_notes_false_and_title :
    (findProp .table "notes").map (·.ptype) = some (.array .table) ∧
    (findProp .column "notes").isNone = true ∧
    (match Json.bool false with | .arr _ => true | _ => false) = false ∧
    ({ columns := [], rows := [] } : Table).notes = [] ∧
    (findProp .column "title").isNone = true ∧
    (findProp .column "titles").map (·.ptype) = some .natLang := by
  decide +kernel

/-! ## NDW-42: "set the list annotation on the cell to true" (§6.4 step 5) -/

/-- The core annotations of a cell, Model §4.5 (transcribed names, in the document's order). -/
def cellCoreAnnotations : List String :=
  ["about URL", "column", "errors", "ordered", "property URL", "row", "string value", "table",
   "text direction", "value", "value URL"]

/-- NDW-42 (Model §6.4 step 5): the step sets a "list" annotation on the cell, but the core
annotations of a cell (§4.5) are eleven and none is called "list"; the module's parser sets its
`isList` flag exactly for cells whose column has a separator.  Uses the module's `parseCell`; the
table `cellCoreAnnotations` is a transcription of the §4.5 list. -/
theorem ndw_42_list_annotation :
    cellCoreAnnotations.length = 11 ∧ cellCoreAnnotations.contains "list" = false ∧
    (parseCell sampleParams { intSpec with separator := some " " } "1 5").isList = true ∧
    (parseCell sampleParams intSpec "1").isList = false := by
  decide +kernel

/-! ## NDW-52: "(U+0040)" for the colon (Metadata Appendix A.1) -/

/-- NDW-52 (Metadata A.1): the text writes the separator of a prefixed name as ": (U+0040)", but
U+0040 is the commercial at; the module's prefixed-name split (Metadata §5.8.1) uses the colon,
U+003A, and does not split at U+0040. -/
theorem ndw_52_colon_code_point :
    ':'.toNat = 0x3A ∧ '@'.toNat = 0x40 ∧ Char.ofNat 0x40 = '@' ∧
    splitColon "csvw:Table" = some ("csvw", "Table") ∧
    splitColon ("csvw" ++ String.singleton (Char.ofNat 0x40) ++ "Table") = none := by
  decide +kernel

/-! ## NDW-55: "exmple.org" in the csv2rdf §7.2 note -/

/-- The `@id` of the table description of csv2rdf Example 7 (`"@id": "http://example.org/tree-ops-ext"`,
the module's `Examples2.treeOpsExtMeta`), transcribed as a string (the module's own copy of the whole
example is too large for the kernel to scan). -/
def example7TableId : String := "http://example.org/tree-ops-ext"

/-- The identifier the note of csv2rdf §7.2 gives for the explicitly identified table
(`{ "@id": "<http://exmple.org/tree-ops-ext>"}`), without the angle brackets. -/
def note72TableId : String := "http://exmple.org/tree-ops-ext"

/-- NDW-55 (csv2rdf §7.2 note): the note says table T was identified by `{"@id": ...}`, but the
identifier it prints is not the `@id` of Example 7, whose table it describes: it is that identifier
with the letter `a` of `example` missing, in the host `exmple.org`.  Compares two transcribed
strings (`example7TableId` from Example 7, `note72TableId` from the note). -/
theorem ndw_55_exmple_org :
    note72TableId ≠ example7TableId ∧
    note72TableId.length + 1 = example7TableId.length ∧
    String.ofList (note72TableId.toList.take 9 ++ 'a' :: note72TableId.toList.drop 9) = example7TableId := by
  decide +kernel

end LeanSemanticWeb.Specs.Csvw.DefectProofs
