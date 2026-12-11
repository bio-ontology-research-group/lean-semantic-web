import Owl2Verify.SemWeb.Full.Csvw.Datatypes

/-!
  Owl2Verify.SemWeb.Full.Csvw.Model

  Model for Tabular Data and Metadata on the Web, §4 "Tabular Data Models": table groups
  (§4.1), tables (§4.2), columns (§4.3), rows (§4.4) and cells (§4.5), with all their core
  annotations and room for other annotations, and the MUST-conditions of the prose as a
  Boolean well-formedness check.

  MODELLING NOTE: the model is cyclic (a cell has its column, its row and its table; a column
  has its cells and its table).  We store each component once and represent the back
  references by position: a cell records the number of its column and of its row, a table is
  identified by its position in the group, and "the cells of a column" is a derived function
  (`Table.columnCells`).  The well-formedness check states that these positions agree.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-- Model §4.2 table direction / §4.3 text direction values (Metadata §5.3.2, §5.7). -/
inductive Direction where
  | ltr | rtl | auto | inherit
  deriving DecidableEq, Repr, Inhabited

def Direction.ofString? (s : String) : Option Direction :=
  if s = "ltr" then some .ltr else if s = "rtl" then some .rtl
  else if s = "auto" then some .auto else if s = "inherit" then some .inherit else none

/-- An atomic semantic value of a cell (Model §4.5 "value ... MAY be a list of values, each
    of which MAY have a datatype other than a string, MAY have a language and MAY be null"):
    the canonical lexical form, the datatype annotation and the optional language. -/
inductive Atom where
  | null
  | val (lex : String) (dt : Builtin) (dtId : Option String) (lang : Option String)
  deriving DecidableEq, Repr, Inhabited

/-- Model §4.5 value: null (as a single null atom), a single value, or a sequence. -/
inductive CellValue where
  | one (a : Atom)
  | list (as : List Atom)
  deriving DecidableEq, Repr, Inhabited

def CellValue.isNull : CellValue → Bool
  | .one .null => true
  | _ => false

def CellValue.atoms : CellValue → List Atom
  | .one a => [a]
  | .list as => as

/-- Model §4.5 Cells: the core annotations.  `column` and `row` are the 1-based numbers of
    the column and row (back references); the table is the one containing the row. -/
structure Cell where
  column : Nat
  row : Nat
  aboutUrl : Option String := none
  errors : List String := []
  ordered : Bool := false
  propertyUrl : Option String := none
  stringValue : String
  textDirection : Direction := .auto
  value : CellValue
  valueUrl : Option String := none
  others : List (String × Json) := []
  deriving Inhabited

/-- Model §4.3 Columns: the core annotations (the cells are derived from the rows; the table
    is the containing table). -/
structure Column where
  aboutUrl : Option String := none
  datatype : Datatype := Datatype.ofBuiltin .string
  default : String := ""
  lang : String := "und"
  name : Option String := none
  null : List String := [""]
  number : Nat
  ordered : Bool := false
  propertyUrl : Option String := none
  required : Bool := false
  separator : Option String := none
  sourceNumber : Option Nat := none
  suppressOutput : Bool := false
  textDirection : Direction := .auto
  /-- titles with their language tags (value, language) -/
  titles : List (String × String) := []
  valueUrl : Option String := none
  virtual : Bool := false
  others : List (String × Json) := []
  deriving Inhabited

/-- A foreign key of the annotated model (Metadata §5.5 `foreignKeys`): "a list of columns
    in the table and a list of columns in the referenced table" (column numbers), with the
    referenced table given by its position in the group (1-based). -/
structure ForeignKey where
  columns : List Nat
  refTable : Nat
  refColumns : List Nat
  deriving DecidableEq, Repr, Inhabited

/-- Model §4.4 Rows: the core annotations.  `primaryKey` lists column numbers of the cells
    in the primary key; `referencedRows` lists pairs (foreign key index, (table, row)). -/
structure Row where
  cells : List Cell
  number : Nat
  primaryKey : List Nat := []
  titles : List (String × String) := []
  referencedRows : List (Nat × (Nat × Nat)) := []
  sourceNumber : Option Nat := none
  others : List (String × Json) := []
  deriving Inhabited

/-- Model §4.2 Tables: the core annotations. -/
structure Table where
  columns : List Column
  tableDirection : Direction := .auto
  foreignKeys : List ForeignKey := []
  id : Option String := none
  notes : List Json := []
  rows : List Row
  schema : Option String := none
  suppressOutput : Bool := false
  transformations : List Json := []
  url : Option String := none
  /-- non-core annotations (common properties) -/
  others : List (String × Json) := []
  deriving Inhabited

/-- Model §4.1 Table groups: the core annotations. -/
structure TableGroup where
  id : Option String := none
  notes : List Json := []
  tables : List Table
  others : List (String × Json) := []
  deriving Inhabited

/-- Model §4.3 "cells — the list of cells in the column ... The order of the cells in the
    list MUST match the order of the rows": derived from the rows. -/
def Table.columnCells (t : Table) (n : Nat) : List Cell :=
  t.rows.filterMap fun r => r.cells.find? (·.column = n)

/-- The cell of a row in the column with number `n`. -/
def Row.cell? (r : Row) (n : Nat) : Option Cell := r.cells.find? (·.column = n)

def Table.column? (t : Table) (n : Nat) : Option Column := t.columns.find? (·.number = n)

/-- Well-formedness of a table: the MUST-conditions of §4.2-§4.5.
    * §4.2 "A table MUST have one or more columns" and "MUST have one or more rows"
      (`requireRows`; see Observations: the parsing algorithm can produce zero rows);
    * §4.3 "number — the position of the column ... starting from 1";
    * §4.4 "A row MUST contain one cell from each column in the table. The order of the
      cells in the list MUST match the order of the columns"; "number — the position of the
      row ... starting from 1";
    * §4.5 "the cell MUST be in the cells for that column / row" (cell.row and cell.column
      agree with its position);
    * §4.4 primary key cells and referenced rows refer to existing columns. -/
def Table.wf (requireRows : Bool) (t : Table) : Bool :=
  !t.columns.isEmpty && (!requireRows || !t.rows.isEmpty) &&
  (enum1 t.columns).all (fun (i, c) => c.number = i) &&
  (enum1 t.rows).all (fun (i, r) =>
    r.number = i && r.cells.length = t.columns.length &&
    (enum1 r.cells).all (fun (j, c) => c.column = j && c.row = i) &&
    r.primaryKey.all (fun k => decide (1 ≤ k ∧ k ≤ t.columns.length)))

/-- §4.1 "A group of tables MUST have one or more tables"; every table well-formed; foreign
    keys refer to existing tables and columns. -/
def TableGroup.wf (requireRows : Bool) (g : TableGroup) : Bool :=
  !g.tables.isEmpty && g.tables.all (Table.wf requireRows) &&
  g.tables.all (fun t => t.foreignKeys.all (fun fk =>
    match g.tables[fk.refTable - 1]? with
    | some rt => fk.columns.length = fk.refColumns.length && !fk.columns.isEmpty &&
                 fk.columns.all (fun k => decide (1 ≤ k ∧ k ≤ t.columns.length)) &&
                 fk.refColumns.all (fun k => decide (1 ≤ k ∧ k ≤ rt.columns.length))
    | none => false))

/-- Model §4.3 `virtual`: Metadata §5.6 "If present, a virtual column MUST appear after all
    other non-virtual column definitions." -/
def virtualLast : List Column → Bool
  | [] => true
  | c :: cs => (if c.virtual then cs.all (·.virtual) else true) && virtualLast cs

/-- Model §4 "String values within the tabular data model (such as column titles or cell
    string values) MUST contain only Unicode characters."  Lean `Char` values are Unicode
    scalar values, so this holds by construction. -/
theorem strings_are_unicode (s : String) : (chars s).all (fun c => c.toNat < 0x110000) = true := by
  simp only [List.all_eq_true]
  intro c _
  have := c.valid
  have e : c.toNat = c.val.toNat := rfl
  simp only [decide_eq_true_eq]
  rcases this with h | h <;> omega

end Owl2Verify.SemWeb.Full.Csvw
