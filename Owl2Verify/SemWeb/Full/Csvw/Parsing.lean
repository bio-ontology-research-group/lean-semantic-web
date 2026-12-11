import Owl2Verify.SemWeb.Full.Csvw.Model

/-!
  Owl2Verify.SemWeb.Full.Csvw.Parsing

  Model §7.5 (the best-practice CSV grammar, as a recogniser) and Model §8 "Parsing Tabular
  Data" (non-normative in the document, transcribed step by step as requested): the dialect
  flags, the main algorithm producing the basic table T and the embedded metadata M, and the
  sub-algorithms "read a row", "read a quoted value", "parse a row" and "conditionally trim".

  All loops run on character lists with fuel `input.length + 1`; each iteration of every loop
  consumes at least one character, so the fuel never runs out on a terminating run.

  Two readings of "read a quoted value" are provided (Observation P1): `literal := true`
  follows the text exactly (the closing quote is consumed and not copied to the row content),
  `literal := false` copies it (the reading under which the §8.2 examples come out right).
-/

namespace Owl2Verify.SemWeb.Full.Csvw

set_option maxRecDepth 100000

/-! ## Model §7.5 Grammar (recogniser) -/

/-- [9] `WS ::= [#x20#x09]` -/
def g_WS (c : Char) : Bool := c = ' ' || c = '\t'
/-- [8] `SCHAR ::= [^",#x0A#x0D]` -/
def g_SCHAR (c : Char) : Bool := c ≠ '"' && c ≠ ',' && c ≠ '\n' && c ≠ '\r'

/-- [7] `QCHAR ::= [^"] | '""'`: consume QCHAR* and the closing quote. -/
def g_qchars : Nat → List Char → Option (List Char)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, '"' :: '"' :: r => g_qchars f r
  | _ + 1, '"' :: r => some r
  | f + 1, _ :: r => g_qchars f r

/-- [5] `field ::= WS* rawfield WS*`, [6] `rawfield ::= '"' QCHAR* '"' | SCHAR*`. -/
def g_field (fuel : Nat) (l : List Char) : Option (List Char) :=
  let l := l.dropWhile g_WS
  let afterRaw := match l with
    | '"' :: r => g_qchars fuel r
    | _ => some (l.dropWhile g_SCHAR)
  afterRaw.map (·.dropWhile g_WS)

/-- [4] `fields ::= field ("," fields)*` -/
def g_fields : Nat → List Char → Option (List Char)
  | 0, _ => none
  | f + 1, l => match g_field (f + 1) l with
    | some (',' :: r) => g_fields f r
    | some r => some r
    | none => none

/-- [3] `record ::= fields #x0D? #x0A` -/
def g_record (fuel : Nat) (l : List Char) : Option (List Char) :=
  match g_fields fuel l with
  | some ('\r' :: '\n' :: r) => some r
  | some ('\n' :: r) => some r
  | _ => none

/-- `record+` until the input is exhausted; returns the number of records. -/
def g_records : Nat → List Char → Option Nat
  | 0, _ => none
  | _ + 1, [] => some 0
  | f + 1, l => match g_record (l.length + 1) l with
    | some r => if r.length < l.length then (g_records f r).map (· + 1) else none
    | none => none

/-- [1] `csv ::= header record+`, [2] `header ::= record` -/
def g_csv (s : String) : Bool :=
  match g_records (slen s + 1) (chars s) with
  | some n => n ≥ 2
  | none => false

/-! ## Model §8 the dialect flags -/

/-- The trim flag: "may be true, false, start, or end". -/
inductive TrimFlag where
  | yes | no | start | stop
  deriving DecidableEq, Repr, Inhabited

/-- Model §8: the parsing flags with their stated defaults. -/
structure Flags where
  /-- "comment prefix ... The default is null" -/
  commentPrefix : Option String := none
  /-- "delimiter ... The default is ," -/
  delimiter : String := ","
  /-- "encoding ... The default is utf-8" -/
  encoding : String := "utf-8"
  /-- "escape character ... The default is \"" -/
  escapeChar : Option String := some "\""
  /-- "header row count ... The default is 1" -/
  headerRowCount : Nat := 1
  /-- "line terminators ... The default is [CRLF, LF]" -/
  lineTerminators : List String := ["\r\n", "\n"]
  /-- "quote character ... The default is \"" -/
  quoteChar : Option String := some "\""
  /-- "skip blank rows ... The default is false" -/
  skipBlankRows : Bool := false
  /-- "skip columns ... The default is 0" -/
  skipColumns : Nat := 0
  /-- "skip rows ... The default is 0" -/
  skipRows : Nat := 0
  /-- "trim ... The default is true" -/
  trim : TrimFlag := .yes
  deriving Inhabited

def optL (o : Option String) : List Char := (o.map chars).getD []

/-- "If the string starts with the escape character followed by the quote character". -/
def escQuote? (fl : Flags) (s : List Char) : Option (List Char) :=
  match fl.escapeChar, fl.quoteChar with
  | some e, some q => if e.isEmpty || q.isEmpty then none else dropPrefixL ((chars e) ++ (chars q)) s
  | _, _ => none

/-- "if the string starts with the escape character and the escape character is not the
    same as the quote character": returns the character following it and the rest. -/
def escOther? (fl : Flags) (s : List Char) : Option (Char × List Char) :=
  match fl.escapeChar with
  | some e =>
    if e.isEmpty || fl.quoteChar = some e then none else
    match dropPrefixL (chars e) s with
    | some (c :: r) => some (c, r)
    | _ => none
  | none => none

def quote? (fl : Flags) (s : List Char) : Option (List Char) :=
  match fl.quoteChar with
  | some q => if q.isEmpty then none else dropPrefixL (chars q) s
  | none => none

def lineTerm? (fl : Flags) (s : List Char) : Option (List Char) :=
  fl.lineTerminators.findSome? fun t => if t.isEmpty then none else dropPrefixL (chars t) s

/-- "To read a quoted value to provide a quoted value": `s` starts after the initial quote;
    `acc` (kept REVERSED, for linear cost) already holds the added quote character.  Returns
    (reversed quoted value, rest).  With `literal = true` the closing quote is not added (the
    text); otherwise it is. -/
def readQuotedAux (fl : Flags) (literal : Bool) : Nat → List Char → List Char → List Char × List Char
  | 0, acc, s => (acc, s)
  | _ + 1, acc, [] => (acc, [])
  | f + 1, acc, s@(c :: cs) =>
    match escQuote? fl s with
    | some r => readQuotedAux fl literal f ((optL fl.escapeChar ++ optL fl.quoteChar).reverse ++ acc) r
    | none => match escOther? fl s with
      | some (d, r) => readQuotedAux fl literal f (d :: (optL fl.escapeChar).reverse ++ acc) r
      | none => match quote? fl s with
        | some r => (if literal then acc else (optL fl.quoteChar).reverse ++ acc, r)
        | none => readQuotedAux fl literal f (c :: acc) cs

/-- Returns the reversed quoted value and the rest. -/
def readQuoted (fl : Flags) (literal : Bool) (s : List Char) : List Char × List Char :=
  match quote? fl s with
  | some r => readQuotedAux fl literal (s.length + 1) (optL fl.quoteChar).reverse r
  | none => ([], s)

/-- "To read a row to provide row content" (`acc` reversed).  Returns (reversed row
    content, rest of input). -/
def readRowAux (fl : Flags) (literal : Bool) : Nat → List Char → List Char → List Char × List Char
  | 0, acc, s => (acc, s)
  | _ + 1, acc, [] => (acc, [])
  | f + 1, acc, s@(c :: cs) =>
    match escQuote? fl s with
    | some r => readRowAux fl literal f ((optL fl.escapeChar ++ optL fl.quoteChar).reverse ++ acc) r
    | none => match escOther? fl s with
      | some (d, r) => readRowAux fl literal f (d :: (optL fl.escapeChar).reverse ++ acc) r
      | none => match quote? fl s with
        | some _ =>
          match readQuoted fl literal s with
          | (qv, r) => readRowAux fl literal f (qv ++ acc) r
        | none => match lineTerm? fl s with
          | some r => (acc, r)
          | none => readRowAux fl literal f (c :: acc) cs

/-- Read a row: (row content, rest of input). -/
def readRow (fl : Flags) (literal : Bool) (s : List Char) : List Char × List Char :=
  match readRowAux fl literal (s.length + 1) [] s with
  | (acc, r) => (acc.reverse, r)

/-- "To conditionally trim a cell value". -/
def condTrim (fl : Flags) (v : List Char) : List Char :=
  let v := if fl.trim = .yes || fl.trim = .start then trimStartL v else v
  if fl.trim = .yes || fl.trim = .stop then trimEndL v else v

/-- "To parse a row to provide a list of cell values" (the current cell value `cur` is kept
    reversed).  Returns (cell values, errors). -/
def parseRowAux (fl : Flags) : Nat → List (List Char) → List Char → Bool → List String →
    List Char → List (List Char) × List String
  | 0, cells, cur, _, errs, _ => (cells ++ [condTrim fl cur.reverse], errs)
  | _ + 1, cells, cur, _, errs, [] => (cells ++ [condTrim fl cur.reverse], errs)
  | f + 1, cells, cur, quoted, errs, s@(c :: cs) =>
    match escQuote? fl s with
    | some r => parseRowAux fl f cells ((optL fl.quoteChar).reverse ++ cur) quoted errs r
    | none => match escOther? fl s with
      | some (d, r) => parseRowAux fl f cells (d :: cur) quoted errs r
      | none => match quote? fl s with
        | some r =>
          if !quoted then
            parseRowAux fl f cells cur true
              (if cur.isEmpty then errs else errs ++ ["quote character inside an unquoted cell value"]) r
          else
            parseRowAux fl f cells cur false
              (if startsWithL (chars fl.delimiter) r then errs
               else errs ++ ["closing quote not followed by the delimiter"]) r
        | none => match (if fl.delimiter.isEmpty then none else dropPrefixL (chars fl.delimiter) s) with
          | some r =>
            if quoted then parseRowAux fl f cells ((chars fl.delimiter).reverse ++ cur) quoted errs r
            else parseRowAux fl f (cells ++ [condTrim fl cur.reverse]) [] false errs r
          | none => parseRowAux fl f cells (c :: cur) quoted errs cs

def parseRow (fl : Flags) (s : List Char) : List (List Char) × List String :=
  parseRowAux fl (s.length + 1) [] [] false [] s

/-- "If the comment prefix is not null and the row content begins with the comment prefix":
    the row content with the prefix stripped. -/
def commentOf? (fl : Flags) (row : List Char) : Option (List Char) :=
  match fl.commentPrefix with
  | some p => if p.isEmpty then none else dropPrefixL (chars p) row
  | none => none

/-! ## Model §8 the main parsing algorithm -/

/-- The state of the algorithm. -/
structure PState where
  rest : List Char
  comments : List String := []
  /-- M.tableSchema.columns, as the list of titles of each column description -/
  colTitles : List (List String) := []
  columns : List Column := []
  rows : List Row := []
  sourceRow : Nat := 1
  rowNumber : Nat := 1
  errors : List String := []
  deriving Inhabited

/-- Step 6: one skipped row. -/
def skipOneRow (fl : Flags) (lit : Bool) (st : PState) : PState :=
  let (row, rest) := readRow fl lit st.rest
  let comments := match commentOf? fl row with
    | some c => st.comments ++ [String.ofList c]
    | none => if row.isEmpty then st.comments else st.comments ++ [String.ofList row]
  { st with rest := rest, comments := comments, sourceRow := st.sourceRow + 1 }

/-- Step 7.3.2: add the header value at index `i` (0-based) to the column descriptions.
    "if there is no column description object at index i ... create a new one"; MODELLING
    NOTE: missing descriptions before index `i` are created empty (Observation P4). -/
def addTitle (cols : List (List String)) (i : Nat) (v : String) : List (List String) :=
  let cols := cols ++ List.replicate (i + 1 - cols.length) []
  cols.set i ((cols.getD i []) ++ [v])

def addTitles (cols : List (List String)) : Nat → List (List Char) → List (List String)
  | _, [] => cols
  | i, v :: vs =>
    let cols := if (trimL v).isEmpty then cols else addTitle cols i (String.ofList v)
    addTitles cols (i + 1) vs

/-- Step 7: one header row. -/
def headerOneRow (fl : Flags) (lit : Bool) (st : PState) : PState :=
  let (row, rest) := readRow fl lit st.rest
  match commentOf? fl row with
  | some c => { st with rest := rest, comments := st.comments ++ [String.ofList c], sourceRow := st.sourceRow + 1 }
  | none =>
    let (vals, errs) := parseRow fl row
    let vals := vals.drop fl.skipColumns
    { st with rest := rest, colTitles := addTitles st.colTitles 0 vals, sourceRow := st.sourceRow + 1,
              errors := st.errors ++ errs }

/-- Step 10.4.5.1.1: a new column with the stated annotations (number i, source number,
    name null, titles empty, virtual false, suppress output false, datatype string, default
    "", lang und, null "", ordered false, required false, separator null, text direction
    auto, about/property/value URL null). -/
def newColumn (i src : Nat) : Column := { number := i, sourceNumber := some src }

/-- Step 10.4.5: the cells of a data row (index i starting at 1, source column number). -/
def addCells (rowNum : Nat) : List Column → List Cell → Nat → Nat → List (List Char) → List Column × List Cell
  | cols, cells, _, _, [] => (cols, cells)
  | cols, cells, i, src, v :: vs =>
    let cols := if cols.length < i then cols ++ [newColumn i src] else cols
    let s := String.ofList v
    let d : Cell := { column := i, row := rowNum, stringValue := s, value := .one (.val s .string none none) }
    addCells rowNum cols (cells ++ [d]) (i + 1) (src + 1) vs

/-- Step 10: one iteration of "While it is possible to read another row".  MODELLING NOTE:
    the text never increments the row number (Observation P5); we increment it for each row
    created, as the examples require. -/
def dataOneRow (fl : Flags) (lit : Bool) (st : PState) : PState :=
  let (row, rest) := readRow fl lit st.rest
  match commentOf? fl row with
  | some c => { st with rest := rest, comments := st.comments ++ [String.ofList c], sourceRow := st.sourceRow + 1 }
  | none =>
    let (vals, errs) := parseRow fl row
    if fl.skipBlankRows && vals.all List.isEmpty then
      { st with rest := rest, sourceRow := st.sourceRow + 1, errors := st.errors ++ errs }
    else
      let vals' := vals.drop fl.skipColumns
      let (cols, cells) := addCells st.rowNumber st.columns [] 1 (1 + fl.skipColumns) vals'
      let r : Row := { cells := cells, number := st.rowNumber, sourceNumber := some st.sourceRow }
      { st with rest := rest, columns := cols, rows := st.rows ++ [r], sourceRow := st.sourceRow + 1,
                rowNumber := st.rowNumber + 1, errors := st.errors ++ errs }

def iterate (f : PState → PState) : Nat → PState → PState
  | 0, st => st
  | n + 1, st => iterate f n (f st)

/-- Step 10 loop, with fuel: stops when no input is left. -/
def dataRows (fl : Flags) (lit : Bool) : Nat → PState → PState
  | 0, st => st
  | f + 1, st => if st.rest.isEmpty then st else
    let st' := dataOneRow fl lit st
    if st'.rest.length < st.rest.length then dataRows fl lit f st' else st'

/-- Steps 2, 3 and 11: the embedded metadata M. -/
def embeddedMetadata (url : Option String) (comments : List String) (cols : List (List String)) : Json :=
  let columns := Json.arr (cols.map fun ts => if ts.isEmpty then .obj [] else .obj [("titles", .arr (ts.map .str))])
  let base : List (String × Json) := [("@context", .str "http://www.w3.org/ns/csvw")]
  let cm : List (String × Json) := if comments.isEmpty then [] else [("rdfs:comment", .arr (comments.map .str))]
  let u : List (String × Json) := match url with | some u => [("url", .str u)] | none => []
  .obj (base ++ cm ++ [("tableSchema", .obj [("columns", columns)])] ++ u)

/-- The result of Model §8: the table T, the embedded metadata M, and the errors raised by
    "parse a row". -/
structure ParseResult where
  table : Table
  embedded : Json
  errors : List String
  deriving Inhabited

/-- Model §8, the algorithm "for using these flags to parse a document containing tabular
    data to create a basic annotated tabular data model and to extract embedded metadata".
    Step 5 (decoding with the encoding) is outside the model: the input is already a string
    of Unicode characters.  `literal` selects the reading of "read a quoted value". -/
def parseTabular (fl : Flags) (literal : Bool) (url : Option String) (input : String) : ParseResult :=
  -- Steps 1-4
  let st0 : PState := { rest := (chars input) }
  -- Step 6: skip rows
  let st := iterate (skipOneRow fl literal) fl.skipRows st0
  -- Step 7: header rows
  let st := iterate (headerOneRow fl literal) fl.headerRowCount st
  -- Step 8: "If header row count is zero, create an empty column description object in
  -- M.tableSchema.columns for each column in the current row after skip columns" (the next
  -- row, read without consuming it; Observation P6)
  let st := if fl.headerRowCount = 0 then
      let (row, _) := readRow fl literal st.rest
      let (vals, _) := parseRow fl row
      { st with colTitles := List.replicate (vals.drop fl.skipColumns).length [] }
    else st
  -- Steps 9-10
  let st := dataRows fl literal (st.rest.length + 1) st
  -- Steps 11-12
  { table := { columns := st.columns, rows := st.rows, url := url }
    embedded := embeddedMetadata url st.comments st.colTitles
    errors := st.errors }

end Owl2Verify.SemWeb.Full.Csvw
