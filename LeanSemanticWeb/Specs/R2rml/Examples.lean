import LeanSemanticWeb.Specs.R2rml.Graph
import LeanSemanticWeb.Logic.RdfModel

/-!
  LeanSemanticWeb.Specs.R2rml.Examples

  R2RML translation, part 5 of 5: validation.  The worked examples of the specification
  (§2, §5, §6.2, §7.1–§7.7, §8, §9, §10.3) are run through the translation by kernel
  evaluation (`decide`).  The parameters are instantiated with a small concrete model:
  SQL values are integers, strings, booleans and intervals; the SQL connection is a toy
  evaluator over in-memory tables (R2RML views are given by their recorded results); IRI and
  language-tag syntax use the approximate checks of `Core`.
-/

namespace LeanSemanticWeb.Specs.R2rml.Examples

open LeanSemanticWeb.Specs.R2rml

/-! ## A concrete instance of the parameters -/

inductive Val where
  | int (n : Int)
  | str (s : String)
  | bool (b : Bool)
  | interval (s : String)
  deriving DecidableEq, Repr

def escapeQuotes : List Char → List Char
  | [] => []
  | '\'' :: cs => '\'' :: '\'' :: escapeQuotes cs
  | c :: cs => c :: escapeQuotes cs

/-- Integers map to INTEGER, strings to CHARACTER VARYING, booleans to BOOLEAN, intervals to
    INTERVAL.  Lexical forms are canonical. -/
def valEnv : SqlValueEnv Val where
  typeOf | .int _ => .integer | .str _ => .characterVarying | .bool _ => .boolean
         | .interval _ => .interval
  castToString | .int n => some (toString n) | .str s => some s
               | .bool b => some (if b then "TRUE" else "FALSE") | .interval s => some s
  lexicalForm | .int n => toString n | .str s => s | .bool b => if b then "true" else "false"
              | .interval s => s
  canonicalLexical | .int n => toString n | .str s => s | .bool b => if b then "true" else "false"
                   | .interval s => s
  sameValue a b := a == b
  quoteAndEscape | .int n => toString n | .str s => "'" ++ String.ofList (escapeQuotes s.toList) ++ "'"
                 | .bool b => if b then "TRUE" else "FALSE" | .interval s => "INTERVAL '" ++ s ++ "'"

theorem valEnv_consistent : valEnv.Consistent := by
  intro v w _ _ h
  have : v = w := by simpa [valEnv] using h
  subst this; rfl

theorem valEnv_canonical : valEnv.ChoosesCanonical := by
  intro v; cases v <;> rfl

def isDigitsL (l : List Char) : Bool := !l.isEmpty && l.all Char.isDigit

/-- XSD lexical spaces for the datatypes the examples use; all others accepted. -/
def xsdLex (dt lex : String) : Bool :=
  if dt = xsd "boolean" then ["true", "false", "1", "0"].contains lex
  else if dt = xsd "integer" then
    match lex.toList with
    | '+' :: r => isDigitsL r
    | '-' :: r => isDigitsL r
    | r => isDigitsL r
  else true

def xsdEnv0 : XsdEnv := ⟨fun d => naturalTableDatatypes.contains d, xsdLex⟩

theorem xsdEnv0_includesTable : xsdEnv0.IncludesTable := by
  intro d hd; simp [xsdEnv0, hd]

/-- Toy input database: base tables and the recorded results of R2RML views. -/
structure ToyDB where
  tables : List (String × ResultSet Val)
  views : List (String × ResultSet Val)

def colIndex (cols : List String) (c : String) : Option Nat :=
  cols.findIdx? (identEq asciiIdentClasses c)

/-- SQL `=` in a join: NULL never matches. -/
def sqlEqAt (rc rp : List String) (a b : List (Option Val)) (cond : String × String) : Bool :=
  match colIndex rc cond.1, colIndex rp cond.2 with
  | some i, some j =>
    match a[i]?, b[j]? with
    | some (some x), some (some y) => x == y
    | _, _ => false
  | _, _ => false

/-- A toy SQL connection: `SELECT * FROM t`, R2RML views (recorded), the joint queries of
    §8 (cross product filtered by the join conditions); §7.7 queries are not supported. -/
def toyExec (db : ToyDB) : SqlQuery → Except String (ResultSet Val)
  | .selectStarFrom t =>
    match db.tables.find? (fun p => identEq asciiIdentClasses p.1 t) with
    | some (_, rs) => .ok rs
    | none => .error ("no table " ++ t)
  | .text q =>
    match db.views.find? (fun p => p.1 == q) with
    | some (_, rs) => .ok rs
    | none => .error "query not recorded"
  | .selectFromTmp c => toyExec db c
  | .joint c p conds =>
    match toyExec db c, toyExec db p with
    | .ok rc, .ok rp =>
      .ok ⟨rc.columns ++ rp.columns,
        rc.rows.flatMap fun a => (rp.rows.filter fun b =>
          conds.all (sqlEqAt rc.columns rp.columns a b)).map (a ++ ·)⟩
    | .error e, _ => .error e
    | _, .error e => .error e
  | .selectWhere _ _ => .error "not supported by the toy connection"

def conn (db : ToyDB) : SqlConnection Val := ⟨toyExec db, "CAT", "SCOTT"⟩

def env (base : String) : TermEnv Val :=
  { vals := valEnv, xsdEnv := xsdEnv0, idents := asciiIdentClasses, syntaxEnv := approxSyntax,
    baseIRI := base }

def env0 : TermEnv Val := env "http://data.example.com/"

/-! ### Dataset comparison (as sets) -/

def graphEq (a b : Graph) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

def datasetEq (a b : Dataset) : Bool :=
  graphEq a.dflt b.dflt &&
  a.named.all (fun (n, g) => b.named.any fun (n', g') => n == n' && graphEq g g') &&
  b.named.all (fun (n, g) => a.named.any fun (n', g') => n == n' && graphEq g g')

def outputIs (r : Except (List DataError × List Undef) Dataset) (d : Dataset) : Bool :=
  match r with
  | .ok ds => datasetEq ds d
  | .error _ => false

/-! ## Vocabulary helpers for writing mapping graphs -/

def ex (l : String) : String := "http://example.com/ns#" ++ l
def mp (l : String) : Term := .iri ("http://example.com/mapping#" ++ l)
def I (s : String) : Term := .iri s
def L (s : String) : Term := .plain s none
def B (s : String) : Term := .bnode s
def tr (s : Term) (p : String) (o : Term) : Triple := ⟨s, .iri p, o⟩

/-! ## §2.1 Example input database -/

def empRS : ResultSet Val :=
  ⟨["EMPNO", "ENAME", "JOB", "DEPTNO"],
   [[some (.int 7369), some (.str "SMITH"), some (.str "CLERK"), some (.int 10)]]⟩

def deptRS : ResultSet Val :=
  ⟨["DEPTNO", "DNAME", "LOC"], [[some (.int 10), some (.str "APPSERVER"), some (.str "NEW YORK")]]⟩

/-- §2.4 R2RML view text (white space as in the specification, normalised). -/
def deptViewQuery : String :=
  "SELECT DEPTNO, DNAME, LOC, (SELECT COUNT(*) FROM EMP WHERE EMP.DEPTNO=DEPT.DEPTNO) AS STAFF FROM DEPT;"

/-- The result of the §2.4 view on the §2.1 database (one employee in department 10). -/
def deptViewRS : ResultSet Val :=
  ⟨["DEPTNO", "DNAME", "LOC", "STAFF"],
   [[some (.int 10), some (.str "APPSERVER"), some (.str "NEW YORK"), some (.int 1)]]⟩

def db21 : ToyDB := ⟨[("EMP", empRS), ("DEPT", deptRS)], [(deptViewQuery, deptViewRS)]⟩

/-! ## §2.3–§2.5 The example mapping document, as an RDF graph -/

def mapping25 : Graph :=
  [ -- §2.3 <#TriplesMap1>
    tr (mp "TriplesMap1") (rr "logicalTable") (B "lt1"),
    tr (B "lt1") (rr "tableName") (L "EMP"),
    tr (mp "TriplesMap1") (rr "subjectMap") (B "sm1"),
    tr (B "sm1") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (B "sm1") (rr "class") (I (ex "Employee")),
    tr (mp "TriplesMap1") (rr "predicateObjectMap") (B "pom1"),
    tr (B "pom1") (rr "predicate") (I (ex "name")),
    tr (B "pom1") (rr "objectMap") (B "om1"),
    tr (B "om1") (rr "column") (L "ENAME"),
    -- §2.4 <#DeptTableView> and <#TriplesMap2>
    tr (mp "DeptTableView") (rr "sqlQuery") (L deptViewQuery),
    tr (mp "TriplesMap2") (rr "logicalTable") (mp "DeptTableView"),
    tr (mp "TriplesMap2") (rr "subjectMap") (B "sm2"),
    tr (B "sm2") (rr "template") (L "http://data.example.com/department/{DEPTNO}"),
    tr (B "sm2") (rr "class") (I (ex "Department")),
    tr (mp "TriplesMap2") (rr "predicateObjectMap") (B "pom2a"),
    tr (B "pom2a") (rr "predicate") (I (ex "name")),
    tr (B "pom2a") (rr "objectMap") (B "om2a"),
    tr (B "om2a") (rr "column") (L "DNAME"),
    tr (mp "TriplesMap2") (rr "predicateObjectMap") (B "pom2b"),
    tr (B "pom2b") (rr "predicate") (I (ex "location")),
    tr (B "pom2b") (rr "objectMap") (B "om2b"),
    tr (B "om2b") (rr "column") (L "LOC"),
    tr (mp "TriplesMap2") (rr "predicateObjectMap") (B "pom2c"),
    tr (B "pom2c") (rr "predicate") (I (ex "staff")),
    tr (B "pom2c") (rr "objectMap") (B "om2c"),
    tr (B "om2c") (rr "column") (L "STAFF"),
    -- §2.5 the added predicate-object map of <#TriplesMap1>
    tr (mp "TriplesMap1") (rr "predicateObjectMap") (B "pom1b"),
    tr (B "pom1b") (rr "predicate") (I (ex "department")),
    tr (B "pom1b") (rr "objectMap") (B "om1b"),
    tr (B "om1b") (rr "parentTriplesMap") (mp "TriplesMap2"),
    tr (B "om1b") (rr "joinCondition") (B "j1"),
    tr (B "j1") (rr "child") (L "DEPTNO"),
    tr (B "j1") (rr "parent") (L "DEPTNO") ]

def emp7369 : Term := I "http://data.example.com/employee/7369"
def dept10 : Term := I "http://data.example.com/department/10"

/-- §2.2 "The desired RDF triples to be produced from this database". -/
def desired22 : Dataset :=
  ⟨[ ⟨emp7369, I rdfType, I (ex "Employee")⟩,
     ⟨emp7369, I (ex "name"), L "SMITH"⟩,
     ⟨emp7369, I (ex "department"), dept10⟩,
     ⟨dept10, I rdfType, I (ex "Department")⟩,
     ⟨dept10, I (ex "name"), L "APPSERVER"⟩,
     ⟨dept10, I (ex "location"), L "NEW YORK"⟩,
     ⟨dept10, I (ex "staff"), .typed "1" (xsd "integer")⟩ ], []⟩

def runGraph (rd : Reading) (base : String) (db : ToyDB) (g : Graph) :
    Except (List DataError × List Undef) Dataset :=
  match readMapping g with
  | .ok m => outputDataset (env base) (conn db) rd m
  | .error e => .error ([], [.notATerm e])

/-- §2.5 "This completes the R2RML mapping document. An R2RML processor will generate the
    triples listed above from this mapping document."  Checked under the intended reading. -/
theorem example_2_complete :
    outputIs (runGraph .intended "http://data.example.com/" db21 mapping25) desired22 = true := by
  decide

/-- Under the literal text of §11.1 the class triples go to a named graph
    `rr:defaultgraph` (lower-case g), so the §2.2 output is not produced (Observation O1). -/
theorem example_2_literal_reading_differs :
    outputIs (runGraph .literal "http://data.example.com/" db21 mapping25) desired22 = false := by
  decide

/-- The mapping of §2.3–§2.5 satisfies every MUST clause checked by `checkMapping`, and no
    §4.1 SHOULD is violated. -/
theorem example_2_conforms :
    (match readMapping mapping25 with
     | .ok m => checkMapping env0 (conn db21) m == [] && shouldWarnings env0 m == []
     | .error _ => false) = true := by decide

theorem example_2_graph_shoulds :
    undefinedRrIRIs mapping25 = [] ∧ disallowedRrUses mapping25 = [] ∧
    unusedComponents mapping25 = [] ∧ badTypings mapping25 = [] ∧
    disjointnessViolations mapping25 = [] := by decide

/-! ## §2.3 alone: the partial mapping produces the two EMP triples -/

def mapping23 : Graph := mapping25.take 9

theorem example_2_3 :
    outputIs (runGraph .intended "" db21 mapping23)
      ⟨[⟨emp7369, I rdfType, I (ex "Employee")⟩, ⟨emp7369, I (ex "name"), L "SMITH"⟩], []⟩
      = true := by decide

/-! ## §2.6 Many-to-many tables -/

def emp2deptRS : ResultSet Val :=
  ⟨["EMPNO", "DEPTNO"], [[some (.int 7369), some (.int 10)], [some (.int 7369), some (.int 20)],
    [some (.int 7400), some (.int 10)]]⟩

def db26 : ToyDB := ⟨[("EMP2DEPT", emp2deptRS)], []⟩

def mapping26a : Graph :=
  [ tr (mp "TriplesMap3") (rr "logicalTable") (B "lt"),
    tr (B "lt") (rr "tableName") (L "EMP2DEPT"),
    tr (mp "TriplesMap3") (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://data.example.com/employee={EMPNO}/department={DEPTNO}"),
    tr (mp "TriplesMap3") (rr "predicateObjectMap") (B "p1"),
    tr (B "p1") (rr "predicate") (I (ex "employee")),
    tr (B "p1") (rr "objectMap") (B "o1"),
    tr (B "o1") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (mp "TriplesMap3") (rr "predicateObjectMap") (B "p2"),
    tr (B "p2") (rr "predicate") (I (ex "department")),
    tr (B "p2") (rr "objectMap") (B "o2"),
    tr (B "o2") (rr "template") (L "http://data.example.com/department/{DEPTNO}") ]

def link (e d : Nat) : Term :=
  I ("http://data.example.com/employee=" ++ toString e ++ "/department=" ++ toString d)
def empI (e : Nat) : Term := I ("http://data.example.com/employee/" ++ toString e)
def deptI (d : Nat) : Term := I ("http://data.example.com/department/" ++ toString d)

theorem example_2_6_a :
    outputIs (runGraph .intended "" db26 mapping26a)
      ⟨[⟨link 7369 10, I (ex "employee"), empI 7369⟩, ⟨link 7369 10, I (ex "department"), deptI 10⟩,
        ⟨link 7369 20, I (ex "employee"), empI 7369⟩, ⟨link 7369 20, I (ex "department"), deptI 20⟩,
        ⟨link 7400 10, I (ex "employee"), empI 7400⟩, ⟨link 7400 10, I (ex "department"), deptI 10⟩],
       []⟩ = true := by decide

def mapping26b : Graph :=
  [ tr (mp "TriplesMap3") (rr "logicalTable") (B "lt"),
    tr (B "lt") (rr "tableName") (L "EMP2DEPT"),
    tr (mp "TriplesMap3") (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (mp "TriplesMap3") (rr "predicateObjectMap") (B "p2"),
    tr (B "p2") (rr "predicate") (I (ex "department")),
    tr (B "p2") (rr "objectMap") (B "o2"),
    tr (B "o2") (rr "template") (L "http://data.example.com/department/{DEPTNO}") ]

theorem example_2_6_b :
    outputIs (runGraph .intended "" db26 mapping26b)
      ⟨[⟨empI 7369, I (ex "department"), deptI 10⟩, ⟨empI 7369, I (ex "department"), deptI 20⟩,
        ⟨empI 7400, I (ex "department"), deptI 10⟩], []⟩ = true := by decide

/-! ## §2.7 Translating database type codes to IRIs (R2RML view with CASE) -/

def roleQuery : String := "SELECT EMP.*, (CASE JOB WHEN 'CLERK' THEN 'general-office' WHEN 'NIGHTGUARD' THEN 'security' WHEN 'ENGINEER' THEN 'engineering' END) ROLE FROM EMP"

def roleRS : ResultSet Val :=
  ⟨["EMPNO", "ENAME", "JOB", "DEPTNO", "ROLE"],
   [[some (.int 7369), some (.str "SMITH"), some (.str "CLERK"), some (.int 10),
     some (.str "general-office")]]⟩

def mapping27 : Graph :=
  [ tr (mp "TriplesMap1") (rr "logicalTable") (B "lt"),
    tr (B "lt") (rr "sqlQuery") (L roleQuery),
    tr (mp "TriplesMap1") (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (mp "TriplesMap1") (rr "predicateObjectMap") (B "p"),
    tr (B "p") (rr "predicate") (I (ex "role")),
    tr (B "p") (rr "objectMap") (B "o"),
    tr (B "o") (rr "template") (L "http://data.example.com/roles/{ROLE}") ]

set_option maxRecDepth 8000 in
theorem example_2_7 :
    outputIs (runGraph .intended "" ⟨[], [(roleQuery, roleRS)]⟩ mapping27)
      ⟨[⟨emp7369, I (ex "role"), I "http://data.example.com/roles/general-office"⟩], []⟩ = true := by
  decide

/-! ## §5 SQL identifiers and schema-qualified names -/

/-- §5 "Five examples of valid column names: deptno, dept_no, "dept_no", "Department Number",
    "Identifier ""with quotes""". -/
theorem example_5_valid_names :
    ["deptno", "dept_no", "\"dept_no\"", "\"Department Number\"",
     "\"Identifier \"\"with quotes\"\"\""].all (isValidIdent asciiIdentClasses) = true := by decide

/-- §5 "deptno and "deptno" are not equivalent"; "DEPTNO and "DEPTNO" are equivalent". -/
theorem example_5_equivalence :
    identEq asciiIdentClasses "deptno" "\"deptno\"" = false ∧
    identEq asciiIdentClasses "DEPTNO" "\"DEPTNO\"" = true ∧
    identEq asciiIdentClasses "deptno" "DEPTNO" = true := by decide

theorem example_5_delimited_body :
    parseIdent asciiIdentClasses "\"Identifier \"\"with quotes\"\"\"" =
      some (.delimited "Identifier \"with quotes\"") := by decide

/-- §5.1 `[] rr:tableName "SCOTT.DEPT".` and `[] rr:tableName "DEPT".` (default schema). -/
theorem example_5_1 :
    (parseSchemaQualified asciiIdentClasses "SCOTT.DEPT").map (resolveSchemaQualified "CAT" "SCOTT")
      = some ("CAT", "SCOTT", "DEPT") ∧
    (parseSchemaQualified asciiIdentClasses "DEPT").map (resolveSchemaQualified "CAT" "SCOTT")
      = some ("CAT", "SCOTT", "DEPT") ∧
    (parseSchemaQualified asciiIdentClasses "A.B.C.D") = none := by decide

/-- §5.1 effective SQL query "SELECT * FROM {table}". -/
theorem example_5_1_effective :
    (LogicalTable.baseTableOrView "SCOTT.DEPT").effectiveSqlQuery.render = "SELECT * FROM SCOTT.DEPT" := by
  decide

/-- §5.2 "the following SELECT query is not a valid R2RML SQL query because the result contains
    a duplicate column name DEPTNO: SELECT EMP.DEPTNO, 1 AS DEPTNO FROM EMP;" -/
theorem example_5_2_duplicate :
    (checkLogicalTable env0 (conn ⟨[], [("SELECT EMP.DEPTNO, 1 AS DEPTNO FROM EMP;",
        ⟨["DEPTNO", "DEPTNO"], [[some (.int 10), some (.int 1)]]⟩)]⟩)
      (.r2rmlView "SELECT EMP.DEPTNO, 1 AS DEPTNO FROM EMP;" [])).length = 1 := by decide

/-! ## §6.2 rr:class -/

def mapping62 : Graph :=
  [ tr (mp "T") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "EMP"),
    tr (mp "T") (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (B "sm") (rr "class") (I (ex "Employee")) ]

/-- §6.2 states the triple `<http://data.example.com/emp/7369> rdf:type ex:Employee.` for the
    template `http://data.example.com/employee/{EMPNO}`; the template actually yields
    `.../employee/7369` (Observation O5). -/
theorem example_6_2 :
    outputIs (runGraph .intended "" db21 mapping62) ⟨[⟨emp7369, I rdfType, I (ex "Employee")⟩], []⟩
      = true ∧
    outputIs (runGraph .intended "" db21 mapping62)
      ⟨[⟨I "http://data.example.com/emp/7369", I rdfType, I (ex "Employee")⟩], []⟩ = false := by
  decide

/-! ## §7.1 Constant shortcut properties -/

/-- §7.1 "[] rr:predicateMap [ rr:constant rdf:type ]; rr:objectMap [ rr:constant ex:Employee ]."
    and "[] rr:predicate rdf:type; rr:object ex:Employee." are equivalent: they read to the
    same abstract mapping, and add `?x rdf:type ex:Employee` to every subject. -/
def map71 (useShortcut : Bool) : Graph :=
  [ tr (mp "T") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "EMP"),
    tr (mp "T") (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (mp "T") (rr "predicateObjectMap") (B "pom") ] ++
  (if useShortcut then
    [tr (B "pom") (rr "predicate") (I rdfType), tr (B "pom") (rr "object") (I (ex "Employee"))]
   else
    [tr (B "pom") (rr "predicateMap") (B "x"), tr (B "x") (rr "constant") (I rdfType),
     tr (B "pom") (rr "objectMap") (B "y"), tr (B "y") (rr "constant") (I (ex "Employee"))])

theorem example_7_1 :
    outputIs (runGraph .intended "" db21 (map71 true)) ⟨[⟨emp7369, I rdfType, I (ex "Employee")⟩], []⟩
      = true ∧
    outputIs (runGraph .intended "" db21 (map71 false)) ⟨[⟨emp7369, I rdfType, I (ex "Employee")⟩], []⟩
      = true := by decide

/-! ## §7.2 / §7.3 column and template values -/

def deptRow : Row Val := ⟨deptRS.columns, [some (.int 10), some (.str "APPSERVER"), some (.str "NEW YORK")]⟩

/-- §7.2 "the column value of the object map would be “APPSERVER”"; the generated term is the
    plain literal "APPSERVER". -/
theorem example_7_2 :
    columnValue env0 "DNAME" deptRow = some (some (.str "APPSERVER")) ∧
    generatedRdfTerm env0 .object { value := .column "DNAME" } deptRow = .term (L "APPSERVER") := by
  decide

/-- §7.3 "the template value of the subject map would be: http://data.example.com/department/10"
    and ".../site/NEW%20YORK". -/
theorem example_7_3_values :
    (match templateValue env0 .subject { value := .template "http://data.example.com/department/{DEPTNO}" }
      "http://data.example.com/department/{DEPTNO}" deptRow with
     | .ok (some v) => v == "http://data.example.com/department/10"
     | _ => false) = true ∧
    generatedRdfTerm env0 .subject { value := .template "http://data.example.com/site/{LOC}" } deptRow
      = .term (I "http://data.example.com/site/NEW%20YORK") := by decide

/-- §7.3 table "examples of strings and their IRI-safe versions". -/
theorem example_7_3_iri_safe :
    iriSafe "42" = "42" ∧ iriSafe "Hello World!" = "Hello%20World%21" ∧
    iriSafe "2011-08-23T22:17:00Z" = "2011-08-23T22%3A17%3A00Z" ∧
    iriSafe "~A_17.1-2" = "~A_17.1-2" ∧ iriSafe "葉篤正" = "葉篤正" := by decide

/-- §7.3 "any single character that is legal in an IRI, but percent-encoded in the IRI-safe
    version of a data value, is a safe separator. This includes in particular the eleven
    sub-delim characters": each is percent-encoded. -/
theorem example_7_3_subdelims :
    "!$&'()*+,;=".toList.all (fun c => iriSafe c.toString != c.toString) = true := by decide

/-- §7.3 backslash escapes: the Turtle string
    `"\\{\\{\\{ \\\\o/ {TITLE} \\\\o/ \\}\\}\\}"` (template text `\{\{\{ \\o/ {TITLE} \\o/ \}\}\}`)
    with term type rr:Literal yields `{{{ \o/ Hello World! \o/ }}}`. -/
theorem example_7_3_escapes :
    generatedRdfTerm env0 .object
      { value := .template "\\{\\{\\{ \\\\o/ {TITLE} \\\\o/ \\}\\}\\}", termType := some (rr "Literal") }
      ⟨["TITLE"], [some (.str "Hello World!")]⟩
      = .term (L "{{{ \\o/ Hello World! \\o/ }}}") := by decide

theorem example_7_3_syntax :
    isValidTemplate asciiIdentClasses "a{B}c" = true ∧
    isValidTemplate asciiIdentClasses "a{B" = false ∧
    isValidTemplate asciiIdentClasses "a}b" = false ∧
    isValidTemplate asciiIdentClasses "a\\b" = false ∧
    isValidTemplate asciiIdentClasses "{\"x\\}y\"}" = true := by decide

/-- §7.3 safe separators on the §2.6 data: "=" separated by "/department=" is safe; two
    adjacent column references are not. -/
theorem example_7_3_safe_separator :
    safeSeparatorsOk [.col "EMPNO", .lit "/department=", .col "DEPTNO"]
      (fun _ => ["7369", "7400", "10", "20"]) = true ∧
    safeSeparatorsOk [.col "EMPNO", .col "DEPTNO"] (fun _ => []) = false ∧
    safeSeparatorsOk [.col "A", .lit "-", .col "B"] (fun _ => ["x-y"]) = false := by decide

/-! ## §7.4 Term types -/

theorem example_7_4_defaults :
    ({ value := .column "C" } : TermMap).hasTermType .object .Literal = true ∧
    ({ value := .template "x{C}" } : TermMap).hasTermType .object .IRI = true ∧
    ({ value := .template "x{C}", language := some "en" } : TermMap).hasTermType .object .Literal = true ∧
    ({ value := .column "C" } : TermMap).hasTermType .subject .IRI = true ∧
    ({ value := .constant (L "x") } : TermMap).termTypeOf .object = none := by decide

/-- §7.4 "Term maps with term type rr:IRI cause data errors if the value is not a valid IRI":
    rr:column "LOC" as a subject map on "NEW YORK" (no percent-encoding). -/
theorem example_7_4_data_error :
    generatedRdfTerm env0 .subject { value := .column "LOC" } deptRow
      = .dataError (.invalidIRI "http://data.example.com/NEW YORK") := by decide

/-- §11.2 relative IRIs are made absolute by prepending the base IRI. -/
theorem example_relative_iri :
    generatedRdfTerm env0 .subject { value := .template "department/{DEPTNO}" } deptRow
      = .term dept10 := by decide

/-- §11.2 rr:BlankNode: "a blank node that is unique to the natural RDF lexical form". -/
theorem example_blank_node :
    generatedRdfTerm env0 .subject { value := .column "DEPTNO", termType := some (rr "BlankNode") }
      deptRow = .term (B "10") := by decide

/-! ## §7.5, §7.6 language tags and datatypes -/

/-- §7.5 `[] rr:objectMap [ rr:column "DNAME"; rr:language "en-us" ].` -/
theorem example_7_5 :
    generatedRdfTerm env0 .object { value := .column "DNAME", language := some "en-us" } deptRow
      = .term (.plain "APPSERVER" (some "en-us")) := by decide

def empRow : Row Val := ⟨empRS.columns, [some (.int 7369), some (.str "SMITH"), some (.str "CLERK"), some (.int 10)]⟩

/-- §7.6 `[] rr:objectMap [ rr:column "EMPNO"; rr:datatype xsd:positiveInteger ].`
    "A datatype-override RDF literal of that datatype will be generated". -/
theorem example_7_6 :
    generatedRdfTerm env0 .object { value := .column "EMPNO", datatype := some (xsd "positiveInteger") }
      empRow = .term (.typed "7369" (xsd "positiveInteger")) := by decide

/-- §7.6 natural RDF literal from an INTEGER column, and "To generate [a plain literal] from a
    non-string column, a template-valued term map with a template such as "{MY_COLUMN}" and a
    term type of rr:Literal can be used." -/
theorem example_7_6_natural :
    generatedRdfTerm env0 .object { value := .column "EMPNO" } empRow
      = .term (.typed "7369" (xsd "integer")) ∧
    generatedRdfTerm env0 .object { value := .template "{EMPNO}", termType := some (rr "Literal") } empRow
      = .term (L "7369") := by decide

/-- §7.6 "A term map that is not a datatypeable term map MUST NOT have an rr:datatype property"
    (here: with a language tag). -/
theorem example_7_6_must_not :
    (checkTermMap env0 .object ["DNAME"]
      { value := .column "DNAME", language := some "en", datatype := some (xsd "string") }).length = 1 := by
  decide

/-! ## §7.7 Inverse expressions -/

/-- §7.7 `rr:column "DEPTID"; rr:inverseExpression "{DEPTNO} = SUBSTRING({DEPTID},
    CHARACTER_LENGTH('Department')+1)"`: DEPTID is a referenced column (replaced by its quoted
    value), DEPTNO is not (replaced by its name). -/
theorem example_7_7 :
    instantiation env0 { value := .column "DEPTID" }
      "{DEPTNO} = SUBSTRING({DEPTID}, CHARACTER_LENGTH('Department')+1)"
      ⟨["DEPTID", "DEPTNO"], [some (.str "Department10"), some (.int 10)]⟩
      = some "DEPTNO = SUBSTRING('Department10', CHARACTER_LENGTH('Department')+1)" ∧
    (sameTermQuery env0 (.r2rmlView "Q" []) { value := .column "DEPTID" } "{DEPTNO} = 1"
      ⟨["DEPTID", "DEPTNO"], [some (.str "Department10"), some (.int 10)]⟩).map SqlQuery.render
      = some "SELECT * FROM (Q) AS tmp WHERE DEPTNO = 1" := by decide

/-- §7.7 quoted and escaped data values: `27`, `'foo'`, `'foo''bar'`, `TRUE`. -/
theorem example_7_7_quoting :
    valEnv.quoteAndEscape (.int 27) = "27" ∧ valEnv.quoteAndEscape (.str "foo") = "'foo'" ∧
    valEnv.quoteAndEscape (.str "foo'bar") = "'foo''bar'" ∧ valEnv.quoteAndEscape (.bool true) = "TRUE" := by
  decide

/-! ## §8 Referencing object maps -/

/-- §8 the joint SQL query of the §2.5 referencing object map; "this would result in a join
    between these two tables with the condition EMP.DEPTNO = DEPT.DEPTNO". -/
theorem example_8_joint :
    (jointSqlQuery (.selectStarFrom "EMP") (.selectStarFrom "DEPT")
      ⟨mp "TriplesMap2", [⟨"DEPTNO", "DEPTNO"⟩]⟩).render =
      "SELECT * FROM (SELECT * FROM EMP) AS child, (SELECT * FROM DEPT) AS parent WHERE child.DEPTNO=parent.DEPTNO" ∧
    (jointSqlQuery (.selectStarFrom "DEPT") (.selectStarFrom "DEPT") ⟨mp "S", []⟩).render =
      "SELECT * FROM (SELECT * FROM DEPT) AS tmp" := by decide

/-- §8 second example, <#DeptTriplesMap> and <#SiteTriplesMap> without join condition.  The
    published text writes `rr:objectMap [ ex:column "LOC" ]` (Observation O4); `fixed` uses
    rr:column. -/
def mapping8 (fixed : Bool) : Graph :=
  [ tr (mp "DeptTriplesMap") (rr "logicalTable") (B "lt1"),
    tr (B "lt1") (rr "tableName") (L "DEPT"),
    tr (mp "DeptTriplesMap") (rr "subjectMap") (B "sm1"),
    tr (B "sm1") (rr "template") (L "department/{DEPTNO}"),
    tr (B "sm1") (rr "class") (I (ex "Department")),
    tr (mp "DeptTriplesMap") (rr "predicateObjectMap") (B "p1"),
    tr (B "p1") (rr "predicate") (I (ex "location")),
    tr (B "p1") (rr "objectMap") (B "o1"),
    tr (B "o1") (rr "parentTriplesMap") (mp "SiteTriplesMap"),
    tr (mp "SiteTriplesMap") (rr "logicalTable") (B "lt2"),
    tr (B "lt2") (rr "tableName") (L "DEPT"),
    tr (mp "SiteTriplesMap") (rr "subjectMap") (B "sm2"),
    tr (B "sm2") (rr "template") (L "site/{LOC}"),
    tr (B "sm2") (rr "class") (I (ex "Site")),
    tr (mp "SiteTriplesMap") (rr "predicateObjectMap") (B "p2"),
    tr (B "p2") (rr "predicate") (I (ex "siteName")),
    tr (B "p2") (rr "objectMap") (B "o2"),
    ⟨B "o2", I (if fixed then rr "column" else ex "column"), L "LOC"⟩ ]

def site : Term := I "http://data.example.com/site/NEW%20YORK"

/-- §8 "this mapping would result in four triples (assuming an appropriate base IRI)". -/
def four8 : Dataset :=
  ⟨[⟨dept10, I rdfType, I (ex "Department")⟩, ⟨dept10, I (ex "location"), site⟩,
    ⟨site, I rdfType, I (ex "Site")⟩, ⟨site, I (ex "siteName"), L "NEW YORK"⟩], []⟩

/-- With rr:column and the intended reading the four triples are produced. -/
theorem example_8_no_join_intended :
    outputIs (runGraph .intended "http://data.example.com/" db21 (mapping8 true)) four8 = true := by
  decide

/-- Under the literal §11.1 text, `parent_row` is empty when there is no join condition, so the
    parent subject map cannot be applied and the `ex:location` triple is missing
    (Observation O2). -/
theorem example_8_no_join_literal :
    outputIs (runGraph .literal "http://data.example.com/" db21 (mapping8 true)) four8 = false ∧
    outputIs (runGraph ⟨rr "defaultGraph", false⟩ "http://data.example.com/" db21 (mapping8 true))
      four8 = false := by decide

/-- As published (`ex:column`), the object map `[ ex:column "LOC" ]` is not a term map, so the
    graph is not a valid mapping graph (Observation O4). -/
theorem example_8_as_published :
    (match readMapping (mapping8 false) with | .ok _ => false | .error _ => true) = true := by decide

/-! ## §9 Named graphs -/

def mapping9 (gm : List Triple) : Graph :=
  [ tr (mp "T") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "EMP"),
    tr (mp "T") (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://data.example.com/employee/{EMPNO}"),
    tr (mp "T") (rr "predicateObjectMap") (B "p"),
    tr (B "p") (rr "predicate") (I (ex "name")),
    tr (B "p") (rr "objectMap") (B "o"), tr (B "o") (rr "column") (L "ENAME") ] ++ gm

/-- §9 "RDF triples are placed into named graphs according to the job title of employees ...
    <http://data.example.com/jobgraph/CLERK>". -/
theorem example_9_job_graph :
    outputIs (runGraph .intended "" db21 (mapping9
      [tr (B "sm") (rr "graphMap") (B "g"), tr (B "g") (rr "template") (L "http://data.example.com/jobgraph/{JOB}")]))
      ⟨[], [("http://data.example.com/jobgraph/CLERK", [⟨emp7369, I (ex "name"), L "SMITH"⟩])]⟩ = true := by
  decide

/-- §9 `rr:graphMap [ rr:constant ex:DepartmentGraph ]` "is equivalent to" `rr:graph
    ex:DepartmentGraph`. -/
theorem example_9_shortcut :
    outputIs (runGraph .intended "" db21 (mapping9 [tr (B "sm") (rr "graph") (I (ex "DepartmentGraph"))]))
      ⟨[], [(ex "DepartmentGraph", [⟨emp7369, I (ex "name"), L "SMITH"⟩])]⟩ = true ∧
    outputIs (runGraph .intended "" db21 (mapping9
      [tr (B "sm") (rr "graphMap") (B "g"), tr (B "g") (rr "constant") (I (ex "DepartmentGraph"))]))
      ⟨[], [(ex "DepartmentGraph", [⟨emp7369, I (ex "name"), L "SMITH"⟩])]⟩ = true := by decide

/-- §9 "If a graph map generates the special IRI rr:defaultGraph, then the target graph is the
    default graph"; graphs of subject map and predicate-object map are united. -/
theorem example_9_default_graph :
    outputIs (runGraph .intended "" db21 (mapping9
      [tr (B "sm") (rr "graph") (I (rr "defaultGraph")), tr (B "p") (rr "graph") (I (ex "G"))]))
      ⟨[⟨emp7369, I (ex "name"), L "SMITH"⟩], [(ex "G", [⟨emp7369, I (ex "name"), L "SMITH"⟩])]⟩
      = true := by decide

/-- §9.1: triples from one row with a blank-node subject placed in two graphs: the subject
    identifier is the same, but by graph scoping the two blank nodes are distinct; the output
    keeps the two graphs separate. -/
theorem example_9_1 :
    outputIs (runGraph .intended "" db21
      [ tr (mp "T") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "EMP"),
        tr (mp "T") (rr "subjectMap") (B "sm"), tr (B "sm") (rr "column") (L "EMPNO"),
        tr (B "sm") (rr "termType") (I (rr "BlankNode")),
        tr (mp "T") (rr "predicateObjectMap") (B "p"),
        tr (B "p") (rr "predicate") (I (ex "name")),
        tr (B "p") (rr "objectMap") (B "o"), tr (B "o") (rr "column") (L "ENAME"),
        tr (B "p") (rr "graph") (I (ex "G1")), tr (B "p") (rr "graph") (I (ex "G2")) ])
      ⟨[], [(ex "G1", [⟨B "7369", I (ex "name"), L "SMITH"⟩]), (ex "G2", [⟨B "7369", I (ex "name"), L "SMITH"⟩])]⟩
      = true := by decide

/-- §9 "Each triple generated from an R2RML mapping is placed into one or more graphs" versus
    §11.1 "Target graphs: If sgm is empty: ...; otherwise: subject_graphs": when the only graph
    map yields NULL, the target set is empty and the triple is placed in no graph
    (Observation O11). -/
theorem example_null_graph_drops_triple :
    outputIs (runGraph .intended "" ⟨[("T", ⟨["A", "G"], [[some (.int 1), none]]⟩)], []⟩
      [ tr (mp "T") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "T"),
        tr (mp "T") (rr "subjectMap") (B "sm"), tr (B "sm") (rr "template") (L "http://x/{A}"),
        tr (B "sm") (rr "graphMap") (B "g"), tr (B "g") (rr "template") (L "http://g/{G}"),
        tr (mp "T") (rr "predicateObjectMap") (B "p"), tr (B "p") (rr "predicate") (I (ex "p")),
        tr (B "p") (rr "objectMap") (B "o"), tr (B "o") (rr "column") (L "A") ])
      ⟨[], []⟩ = true := by decide

/-- §11.2 rr:BlankNode "a blank node that is unique to the natural RDF lexical form": two
    different triples maps over different tables (EMP.DEPTNO and DEPT.DEPTNO, both 10) yield the
    same blank node in the same graph.  This is what the text says and what the working group
    intended (W3C test R2RMLTC0012a, "Duplicate tuples generate same blank node"); the review
    refuted Observation O8 as a defect, and four implementations behave this way. -/
theorem example_blank_node_shared :
    outputIs (runGraph .intended "" db21
      [ tr (mp "E") (rr "logicalTable") (B "lt1"), tr (B "lt1") (rr "tableName") (L "EMP"),
        tr (mp "E") (rr "subjectMap") (B "s1"), tr (B "s1") (rr "column") (L "DEPTNO"),
        tr (B "s1") (rr "termType") (I (rr "BlankNode")), tr (B "s1") (rr "class") (I (ex "A")),
        tr (mp "D") (rr "logicalTable") (B "lt2"), tr (B "lt2") (rr "tableName") (L "DEPT"),
        tr (mp "D") (rr "subjectMap") (B "s2"), tr (B "s2") (rr "column") (L "DEPTNO"),
        tr (B "s2") (rr "termType") (I (rr "BlankNode")), tr (B "s2") (rr "class") (I (ex "B")) ])
      ⟨[⟨B "10", I rdfType, I (ex "A")⟩, ⟨B "10", I rdfType, I (ex "B")⟩], []⟩ = true := by decide

/-! ## §10 Datatype conversions -/

/-- §10.3 ""X"^^xsd:boolean is ill-typed because xsd:boolean is a validatable RDF datatype in
    R2RML, and “X” is not in the lexical space of xsd:boolean" → a data error. -/
theorem example_10_3 :
    xsdEnv0.illTyped "X" (xsd "boolean") = true ∧
    generatedRdfTerm env0 .object { value := .column "C", datatype := some (xsd "boolean") }
      ⟨["C"], [some (.str "X")]⟩ = .dataError (.illTyped "X" (xsd "boolean")) := by decide

/-- §10.2 table rows: BOOLEAN → xsd:boolean with lower-case lexical form; INTERVAL undefined. -/
theorem example_10_2 :
    (match naturalRdfLiteral valEnv (.bool true) with
     | .ok t => t == .typed "true" (xsd "boolean") | .error _ => false) = true ∧
    (match naturalRdfLiteral valEnv (.interval "1 DAY") with
     | .error .intervalUndefined => true | _ => false) = true ∧
    naturalRdfDatatype .characterVarying = none ∧
    naturalRdfDatatype .timestamp = some (xsd "dateTime") := by decide

/-- §4.3 / §4: a data error is reported by the data validator and makes the processor abort;
    the partial dataset still holds the error-free triples. -/
theorem example_data_validator :
    let g : Graph :=
      [ tr (mp "T") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "DEPT"),
        tr (mp "T") (rr "subjectMap") (B "sm"), tr (B "sm") (rr "column") (L "LOC"),
        tr (mp "U") (rr "logicalTable") (B "lt2"), tr (B "lt2") (rr "tableName") (L "DEPT"),
        tr (mp "U") (rr "subjectMap") (B "sm2"), tr (B "sm2") (rr "template") (L "department/{DEPTNO}"),
        tr (B "sm2") (rr "class") (I (ex "Department")),
        tr (B "sm") (rr "class") (I (ex "Site")) ]
    (match readMapping g with
     | .ok m =>
       dataValidator env0 (conn db21) .intended m == [.invalidIRI "http://data.example.com/NEW YORK"] &&
       (match outputDataset env0 (conn db21) .intended m with | .error _ => true | .ok _ => false) &&
       datasetEq (generate env0 (conn db21) .intended m).ds ⟨[⟨dept10, I rdfType, I (ex "Department")⟩], []⟩
     | .error _ => false) = true := by decide

/-! ## Appendix B -/

/-- B.1 minimum conditions on the §2 mapping graph. -/
theorem example_B1 :
    meetsClass mapping25 (mp "TriplesMap1") .TriplesMap = true ∧
    meetsClass mapping25 (mp "DeptTableView") .R2RMLView = true ∧
    meetsClass mapping25 (B "om1b") .RefObjectMap = true ∧
    meetsClass mapping25 (B "om1b") .TermMap = false ∧
    meetsClass mapping25 (B "j1") .Join = true ∧
    meetsClass mapping25 (B "sm1") .SubjectMap = true := by decide

/-- §4.1 typing with an R2RML class has no effect, and a wrong typing is reported. -/
theorem example_4_1_typing :
    badTypings (mapping25 ++ [tr (B "j1") rdfType (I (RrClass.TermMap.iri))]) = [(B "j1", .TermMap)] ∧
    undefinedRrIRIs [tr (B "x") (rr "colum") (L "A")] = [rr "colum"] := by decide

/-! ## Cross-check with the earlier fragment module `LeanSemanticWeb.Logic.RdfModel`

  The earlier audit implemented the §7.3 IRI-safe version for ASCII only and left every
  character ≥ U+0080 unchanged (`Logic.RdfModel.ue`).  The full translation agrees with it on all
  ASCII characters, and on the ASCII examples of the §7.3 table; it differs on characters that
  RFC 3987 `iunreserved` does not contain, e.g. private-use U+E000 (in `iprivate`, not
  `ucschar`), which the specification percent-encodes. -/

theorem iriSafe_agrees_with_RdfModel_on_ascii :
    (List.range 128).all (fun n => iriSafe (Char.ofNat n).toString ==
      LeanSemanticWeb.Logic.RdfModel.ue (Char.ofNat n).toString) = true := by decide

theorem iriSafe_agrees_with_RdfModel_on_table :
    ["42", "Hello World!", "2011-08-23T22:17:00Z", "~A_17.1-2", "ref-addr"].all
      (fun s => iriSafe s == LeanSemanticWeb.Logic.RdfModel.ue s) = true := by decide

theorem iriSafe_differs_from_RdfModel_on_private_use :
    iriSafe (Char.ofNat 0xE000).toString = "%EE%80%80" ∧
    LeanSemanticWeb.Logic.RdfModel.ue (Char.ofNat 0xE000).toString = (Char.ofNat 0xE000).toString := by
  decide

end LeanSemanticWeb.Specs.R2rml.Examples
