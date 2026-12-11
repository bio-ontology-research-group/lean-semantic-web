import Owl2Verify.SemWeb.Full.Csvw.Parsing

/-!
  Owl2Verify.SemWeb.Full.Csvw.ParsingExamples

  Checks of Model §7.5 (grammar) and Model §8 (parsing) on the examples of §8.2.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

set_option maxRecDepth 100000

/-! ## Model §7.5 grammar -/

theorem g_csv_tree_ops :
    g_csv "GID,On Street,Species,Trim Cycle,Inventory Date\n1,ADDISON AV,Celtis australis,Large Tree Routine Prune,10/18/2010\n2,EMERSON ST,Liquidambar styraciflua,Large Tree Routine Prune,6/2/2010\n" = true := by decide +kernel
theorem g_csv_quoted : g_csv "a,b\r\n\"x,\"\"y\",z\r\n" = true := by decide +kernel
theorem g_csv_bad_quote : g_csv "a,b\nx\"y,z\n" = false := by decide +kernel

/-! ## Model §8.2 examples -/

def treeOpsCsv : String :=
  "GID,On Street,Species,Trim Cycle,Inventory Date\n1,ADDISON AV,Celtis australis,Large Tree Routine Prune,10/18/2010\n2,EMERSON ST,Liquidambar styraciflua,Large Tree Routine Prune,6/2/2010\n"

def cellStrings (t : Table) : List (List String) := t.rows.map (·.cells.map (·.stringValue))
def colTitlesOf (m : Json) : List (List String) :=
  match (m.get? "tableSchema").bind (·.get? "columns") with
  | some (.arr cs) => cs.map fun c => match c.get? "titles" with
      | some (.arr ts) => ts.filterMap Json.str?
      | _ => []
  | _ => []

/-- Model §8.2.1 Simple Example: five columns, two rows; the column and row tables
    (number, source number), the cell string values, and the embedded metadata (Example 15:
    titles GID, On Street, Species, Trim Cycle, Inventory Date). -/
theorem ex_8_2_1 :
    let r := parseTabular {} false (some "http://example.org/tree-ops.csv") treeOpsCsv
    r.table.columns.map (fun c => (c.number, c.sourceNumber)) =
      [(1, some 1), (2, some 2), (3, some 3), (4, some 4), (5, some 5)] ∧
    r.table.rows.map (fun x => (x.number, x.sourceNumber)) = [(1, some 2), (2, some 3)] ∧
    cellStrings r.table = [["1", "ADDISON AV", "Celtis australis", "Large Tree Routine Prune", "10/18/2010"],
                           ["2", "EMERSON ST", "Liquidambar styraciflua", "Large Tree Routine Prune", "6/2/2010"]] ∧
    colTitlesOf r.embedded = [["GID"], ["On Street"], ["Species"], ["Trim Cycle"], ["Inventory Date"]] ∧
    r.errors = [] ∧ r.table.wf true = true := by decide +kernel

def emptyQuotedCsv : String :=
  "GID,On Street,Species,Trim Cycle,Inventory Date\n1,ADDISON AV,\"Celtis australis\",\"Large Tree Routine Prune\",10/18/2010\n2,,\"Liquidambar styraciflua\",\"Large Tree Routine Prune\",\n"

/-- Model §8.2.2 (Example 20), with the closing quote copied (`literal := false`): the string
    values are as in the table of §8.2.2; C2.2 and C2.5 are empty.  The "parse a row" step
    3.3.2 raises an error for every closing quote that ends a row ... none here, since the
    quoted cells are followed by delimiters. -/
theorem ex_8_2_2 :
    let r := parseTabular {} false none emptyQuotedCsv
    cellStrings r.table = [["1", "ADDISON AV", "Celtis australis", "Large Tree Routine Prune", "10/18/2010"],
                           ["2", "", "Liquidambar styraciflua", "Large Tree Routine Prune", ""]] ∧
    r.errors = [] := by decide +kernel

/-- Observation P1: read literally (closing quote not copied), "read a quoted value" breaks
    Example 20: the first data row comes out with four cells and an error. -/
theorem ex_8_2_2_literal :
    let r := parseTabular {} true none emptyQuotedCsv
    (r.table.rows.map (·.cells.length)) = [4, 4] ∧ r.errors ≠ [] := by decide +kernel

/-- Observation P2: "parse a row" step 3.1 turns an empty quoted cell `""` into a cell holding
    one quote character, although Model §4.5 says "there is no distinction in the model
    between the second value in a,,z and the second value in a,"",z". -/
theorem empty_quoted_cell :
    (parseTabular { headerRowCount := 0 } false none "a,\"\",z\n").table.rows.map (·.cells.map (·.stringValue))
      = [["a", "\"", "z"]] := by decide +kernel

/-- Observation P3: a quoted value at the end of a row raises the error of step 3.3.2
    ("If the remaining string does not start with the delimiter, raise an error"). -/
theorem quoted_last_cell_error :
    (parseTabular { headerRowCount := 0 } false none "a,\"b\"\n").errors ≠ [] := by decide +kernel

def treeOpsTsv : String :=
  "#\tpublisher\tCity of Palo Alto\n#\tupdated\t12/31/2010\n#name\tGID\ton_street\tspecies\ttrim_cycle\tinventory_date\n#datatype\tstring\tstring\tstring\tstring\tdate:M/D/YYYY\n\tGID\tOn Street\tSpecies\tTrim Cycle\tInventory Date\n\t1\tADDISON AV\tCeltis australis\tLarge Tree Routine Prune\t10/18/2010\n\t2\tEMERSON ST\tLiquidambar styraciflua\tLarge Tree Routine Prune\t6/2/2010\n"

/-- Model §8.2.3.1 Naive Parsing: comma delimiter, a single column; the first line is the
    header and the six other lines are rows R1-R6 with source numbers 2-7. -/
theorem ex_8_2_3_1 :
    let r := parseTabular {} false none treeOpsTsv
    r.table.columns.length = 1 ∧
    r.table.rows.map (fun x => (x.number, x.sourceNumber)) =
      [(1, some 2), (2, some 3), (3, some 4), (4, some 5), (5, some 6), (6, some 7)] := by decide +kernel

/-- Model §8.2.3.2 Parsing with Flags (Example 22: delimiter tab, skipRows 4, skipColumns 1,
    commentPrefix #): four comments, column source numbers 2-6, row source numbers 6 and 7,
    the same cells as §8.2.1. -/
theorem ex_8_2_3_2 :
    let r := parseTabular { delimiter := "\t", skipRows := 4, skipColumns := 1, commentPrefix := some "#" }
      false none treeOpsTsv
    (match r.embedded.get? "rdfs:comment" with | some (.arr cs) => cs.length | _ => 0) = 4 ∧
    r.table.columns.map (fun c => (c.number, c.sourceNumber)) =
      [(1, some 2), (2, some 3), (3, some 4), (4, some 5), (5, some 6)] ∧
    r.table.rows.map (fun x => (x.number, x.sourceNumber)) = [(1, some 6), (2, some 7)] ∧
    cellStrings r.table = [["1", "ADDISON AV", "Celtis australis", "Large Tree Routine Prune", "10/18/2010"],
                           ["2", "EMERSON ST", "Liquidambar styraciflua", "Large Tree Routine Prune", "6/2/2010"]] ∧
    colTitlesOf r.embedded = [["GID"], ["On Street"], ["Species"], ["Trim Cycle"], ["Inventory Date"]] := by decide +kernel

def multiHeaderCsv : String :=
  "Who,What,,Where,\nOrganization,Sector,Subsector,Department,Municipality\n#org,#sector,#subsector,#adm1,#adm2\nUNICEF,Education,Teacher training,Chocó,Quidbó\nUNICEF,Education,Teacher training,Chocó,Bojayá\n"

/-- Model §8.2.4 (Example 25: skipRows 1, headerRowCount 2): five columns with two titles
    each (Example 26), two rows. -/
theorem ex_8_2_4 :
    let r := parseTabular { skipRows := 1, headerRowCount := 2 } false none multiHeaderCsv
    colTitlesOf r.embedded = [["Organization", "#org"], ["Sector", "#sector"], ["Subsector", "#subsector"],
                          ["Department", "#adm1"], ["Municipality", "#adm2"]] ∧
    r.table.rows.length = 2 ∧ r.table.columns.length = 5 := by decide +kernel

end Owl2Verify.SemWeb.Full.Csvw
