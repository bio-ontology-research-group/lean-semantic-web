import Owl2Verify.SemWeb.Full.R2rml.Examples
import Owl2Verify.SemWeb.Full.R2rml.Resolve

/-!
  Owl2Verify.SemWeb.Full.R2rml.Completion

  R2RML translation, completion pass (December 2026): items that were omitted or simplified
  in the first translation, items found on re-inventory, and further validation.
  * §4.4 default mapping generators (with the Direct Graph as a PARAMETER);
  * §5.2 SQL query text: optional trailing semicolon and surrounding white space; the
    `<direct select statement: multiple rows>` grammar and the "derived columns SHOULD be
    named" analysis as PARAMETERS;
  * §10.2 extension rows (parameter field `SqlValueEnv.extensionRow`, checked here);
  * §10.2 / §10.5 lexical transformations (informative column), as functions;
  * §10.4 non-string columns in string contexts (SHOULD NOT), as a data-dependent check;
  * §11 blank-node renaming and portable blank node identifiers;
  * §4.1 explicit typing has no effect (end-to-end check), refined disallowed-use check;
  * §5 reserved words (parameter field `IdentClasses.isReserved`, checked here);
  * a sample of the W3C R2RML test cases (R2RMLTC0000, 0001a, 0001b, 0012a, 0012b, 0013a),
    transcribed by hand from the downloaded files.
-/

namespace Owl2Verify.SemWeb.Full.R2rml.Completion

open Owl2Verify.SemWeb.Full.R2rml
open Owl2Verify.SemWeb.Full.R2rml.Examples

/-! ## §11 Blank-node renaming and blank node identifiers -/

def renameTerm (f : String → String) : Term → Term
  | .bnode l => .bnode (f l)
  | t => t

def renameTriple (f : String → String) (t : Triple) : Triple :=
  ⟨renameTerm f t.s, renameTerm f t.p, renameTerm f t.o⟩

def renameGraph (f : String → String) (g : Graph) : Graph := g.map (renameTriple f)

/-- Rename every blank node of a dataset by `f` (graph by graph; §9.1 scoping is kept since
    graphs stay separate). -/
def renameDataset (f : String → String) (d : Dataset) : Dataset :=
  ⟨renameGraph f d.dflt, d.named.map fun x => (x.1, renameGraph f x.2)⟩

def graphLabels (g : Graph) : List String :=
  (g.flatMap fun t => [t.s, t.o]).filterMap fun | .bnode l => some l | _ => none

/-- `f` is injective on the labels `l`. -/
def injectiveOn (f : String → String) (l : List String) : Bool :=
  l.all fun a => l.all fun b => f a != f b || a == b

/-- §11 "Conforming R2RML processors MAY rename blank nodes when providing access to the
    output dataset. This means that client applications may see actual blank node
    identifiers that differ from those produced by the R2RML mapping."  A renaming must not
    merge distinct blank nodes of one graph (the text speaks of a "bijective mapping
    function"), so `f` is injective on the labels of each graph.  `d'` is what the client
    sees. -/
def IsBlankRenaming (f : String → String) (d d' : Dataset) : Bool :=
  injectiveOn f (graphLabels d.dflt) && d.named.all (fun (_, g) => injectiveOn f (graphLabels g)) &&
  datasetEq (renameDataset f d) d'

/-- §11 "Strings matching the regular expression [a-zA-Z_][a-zA-Z_0-9-]* are valid blank
    node identifiers in all W3C-recommended RDF syntaxes". -/
def isPortableBNodeLabel (s : String) : Bool :=
  let isL : Char → Bool := fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || c == '_'
  match s.toList with
  | c :: cs => isL c && cs.all fun d => isL d || ('0' ≤ d && d ≤ '9') || d == '-'
  | [] => false

/-- §11 "a bijective mapping function from values to valid blank node identifiers may be
    required": the property such a function must have (stated, not instantiated). -/
def LabelFunctionOk (f : String → String) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ ∀ s, isPortableBNodeLabel (f s) = true

theorem portable_label_examples :
    isPortableBNodeLabel "BobSmith30" = true ∧ isPortableBNodeLabel "_a-1" = true ∧
    isPortableBNodeLabel "Bob_Smith_3.0E1" = false ∧ isPortableBNodeLabel "10" = false ∧
    isPortableBNodeLabel "" = false := by decide

/-- Renaming preserves the §11 property that no named graph is empty. -/
theorem renameDataset_noEmpty (f : String → String) (d : Dataset) (h : d.NoEmptyNamed) :
    (renameDataset f d).NoEmptyNamed := by
  intro p hp
  simp only [renameDataset, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  intro hnil
  apply h q hq
  simpa [renameGraph] using hnil

/-! ## §4.4 Default mappings (PARAMETER: the Direct Mapping) -/

/-- §4.4 "An R2RML default mapping generator ... introspects the schema of the input
    database and generates an R2RML mapping, possibly in the form of an R2RML mapping
    document".  `DB` is the input database (schema and data), `generate` produces the
    mapping graph.  "R2RML default mapping generators that provide default mappings based on
    the Direct Graph MUST document whether the generated default mapping preserves duplicate
    rows or not": the documented answer is the field `preservesDuplicateRows`. -/
structure DefaultMappingGenerator (DB : Type) where
  generate : DB → Graph
  preservesDuplicateRows : Bool

/-- §4.4 "The default mapping SHOULD be such that its output is the Direct Graph [DM]
    corresponding to the input database."  PARAMETERS: `run` runs a mapping graph on a
    database (an R2RML processor); `directGraph` is the Direct Mapping [DM].  Blank nodes
    are compared up to a relabelling `f` from Direct Graph labels to output labels; the
    "Duplicate row preservation" relaxation ("They MAY reuse the same blank node for multiple
    duplicate rows") allows `f` to merge labels only when the generator documents that it
    does not preserve duplicate rows. -/
def DefaultMappingGenerator.ShouldGiveDirectGraph {DB : Type} (G : DefaultMappingGenerator DB)
    (run : Graph → DB → Except (List DataError × List Undef) Dataset)
    (directGraph : DB → Graph) : Prop :=
  ∀ db, ∃ d f, run (G.generate db) db = .ok d ∧
    datasetEq (renameDataset f ⟨directGraph db, []⟩) d = true ∧
    (G.preservesDuplicateRows = true → injectiveOn f (graphLabels (directGraph db)) = true)

/-! ## §5.2 SQL query text -/

/-- Turtle white space `WS ::= #x20 | #x9 | #xD | #xA` ([TURTLE]; R2RML §5.2 "OPTIONAL
    surrounding white space (excluding comments) as defined in [TURTLE]"). -/
def turtleWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

def trimWS (l : List Char) : List Char :=
  ((l.dropWhile turtleWS).reverse.dropWhile turtleWS).reverse

/-- §5.2 "The string MUST conform to the production <direct select statement: multiple rows>
    in [SQL2] with an OPTIONAL trailing semicolon character and OPTIONAL surrounding white
    space": the part that must match the SQL production, after removing surrounding white
    space and one trailing semicolon (white space before the semicolon is SQL separator
    text and is removed as well). -/
def sqlQueryBody (q : String) : String :=
  let t := trimWS q.toList
  match t.reverse with
  | ';' :: rest => String.ofList (trimWS rest.reverse)
  | _ => String.ofList t

/-- PARAMETERS on SQL text that need an SQL parser: the [SQL2] production
    `<direct select statement: multiple rows>`, and the positions (1-based) of SELECT-list
    columns "derived by projecting an expression" that are not named (§5.2). -/
structure SqlSyntaxEnv where
  isDirectSelectMultipleRows : String → Bool
  unnamedDerivedColumns : String → List Nat

/-- §5.2 MUST: the query text conforms to the production (after `sqlQueryBody`). -/
def checkSqlQuerySyntax (Q : SqlSyntaxEnv) (q : String) : List String :=
  if Q.isDirectSelectMultipleRows (sqlQueryBody q) then []
  else ["§5.2 SQL query does not match <direct select statement: multiple rows>"]

/-- §5.2 "Any columns in the SELECT list derived by projecting an expression SHOULD be named,
    because otherwise they cannot be reliably referenced in the rest of the mapping." -/
def derivedColumnWarnings (Q : SqlSyntaxEnv) (m : Mapping) : List String :=
  m.triplesMaps.flatMap fun tmap =>
    match tmap.logicalTable with
    | .r2rmlView q _ => (Q.unnamedDerivedColumns (sqlQueryBody q)).map fun i =>
        "§5.2 unnamed derived column " ++ toString i ++ " in: " ++ sqlQueryBody q
    | .baseTableOrView _ => []

/-- A toy instance for the checks: a query is accepted if it starts with `SELECT` (any case);
    unnamed derived columns are recorded for the §5.2 COUNT example only. -/
def toySqlSyntax : SqlSyntaxEnv where
  isDirectSelectMultipleRows q := strStartsWith (String.ofList (q.toList.map Char.toUpper)) "SELECT"
  unnamedDerivedColumns q :=
    if q = "SELECT DEPTNO, COUNT(EMPNO) FROM EMP GROUP BY DEPTNO" then [2] else []

/-- §5.2 example `[] rr:sqlQuery """ Select ('Department' || DEPTNO) AS DEPTID ... from
    SCOTT.DEPT """; rr:sqlVersion rr:SQL2008.` (white space normalised): surrounding white
    space and the trailing semicolon of the §2.4 view are removed. -/
theorem example_5_2_body :
    sqlQueryBody "\n        Select ('Department' || DEPTNO) AS DEPTID , DEPTNO , DNAME , LOC from SCOTT.DEPT\n    "
      = "Select ('Department' || DEPTNO) AS DEPTID , DEPTNO , DNAME , LOC from SCOTT.DEPT" ∧
    sqlQueryBody "SELECT EMP.DEPTNO, 1 AS DEPTNO FROM EMP;" = "SELECT EMP.DEPTNO, 1 AS DEPTNO FROM EMP" ∧
    sqlQueryBody " SELECT 1 ; " = "SELECT 1" ∧
    checkSqlQuerySyntax toySqlSyntax deptViewQuery = [] := by decide +kernel

def deptIdQuery : String :=
  "\n        Select ('Department' || DEPTNO) AS DEPTID , DEPTNO , DNAME , LOC from SCOTT.DEPT\n    "

/-- §5.2 example, read from a mapping graph: an R2RML view with rr:sqlVersion rr:SQL2008,
    whose version identifier passes the "MUST be valid IRIs" check. -/
theorem example_5_2_sqlVersion :
    (match readLogicalTable [tr (B "v") (rr "sqlQuery") (L deptIdQuery),
                      tr (B "v") (rr "sqlVersion") (I (rr "SQL2008"))] (B "v") with
     | .ok lt => lt == .r2rmlView deptIdQuery [rr "SQL2008"] &&
         checkSqlQuerySyntax toySqlSyntax deptIdQuery == []
     | .error _ => false) = true := by decide +kernel

/-- §5.2 "the following SELECT query SHOULD NOT be used, because it contains an unnamed column
    derived from a COUNT expression: SELECT DEPTNO, COUNT(EMPNO) FROM EMP GROUP BY DEPTNO;" -/
theorem example_5_2_unnamed :
    (derivedColumnWarnings toySqlSyntax
      ⟨[{ node := mp "T", logicalTable := .r2rmlView "SELECT DEPTNO, COUNT(EMPNO) FROM EMP GROUP BY DEPTNO;" [],
          subjectMap := { tm := { value := .template "x/{DEPTNO}" } } }]⟩).length = 1 := by decide

/-! ## §5 reserved words (parameter field `IdentClasses.isReserved`) -/

/-- An ASCII instance with a few [SQL2] reserved words, for the check below. -/
def asciiWithReserved : IdentClasses :=
  { asciiIdentClasses with isReserved := fun w => ["SELECT", "FROM", "WHERE", "TABLE"].contains w }

/-- A reserved word is not a regular identifier (in any case), but may be used delimited. -/
theorem example_5_reserved :
    isValidIdent asciiWithReserved "select" = false ∧
    isValidIdent asciiWithReserved "\"SELECT\"" = true ∧
    isValidIdent asciiWithReserved "deptno" = true ∧
    isValidIdent asciiIdentClasses "select" = true := by decide

/-! ## A second value model: DOUBLE, a vendor type with an extension row, delimited names -/

inductive Val2 where
  | int (n : Int)
  | str (s : String)
  /-- DOUBLE, carried by its canonical XSD lexical form (§10.5: e.g. `3.0E1`) -/
  | dbl (canon : String)
  /-- a vendor-specific type `MONEY`, with an extension row to xsd:decimal -/
  | money (s : String)
  /-- a vendor-specific type `UUID`, without extension row (cast to string) -/
  | uuid (s : String)
  deriving DecidableEq, Repr

def valEnv2 : SqlValueEnv Val2 where
  typeOf | .int _ => .integer | .str _ => .characterVarying | .dbl _ => .doublePrecision
         | .money _ => .other "MONEY" | .uuid _ => .other "UUID"
  castToString | .int n => some (toString n) | .str s => some s | .dbl s => some s
               | .money s => some s | .uuid s => some s
  lexicalForm | .int n => toString n | .str s => s | .dbl s => s | .money s => s | .uuid s => s
  canonicalLexical | .int n => toString n | .str s => s | .dbl s => s | .money s => s | .uuid s => s
  sameValue a b := a == b
  quoteAndEscape | .int n => toString n | .str s => "'" ++ s ++ "'" | .dbl s => s
                 | .money s => s | .uuid s => "'" ++ s ++ "'"
  extensionRow | .other "MONEY" => some (xsd "decimal") | _ => none

theorem valEnv2_consistent : valEnv2.Consistent := by
  intro v w _ _ h
  have : v = w := by simpa [valEnv2] using h
  subst this; rfl

/-- §10.2 extension rows: a MONEY value becomes an xsd:decimal typed literal; a UUID value,
    without extension row, falls back on "cast to string" (plain literal); the natural RDF
    datatype of MONEY is xsd:decimal, of UUID none. -/
theorem example_10_2_extension :
    (match naturalRdfLiteral valEnv2 (.money "12.50") with
     | .ok t => t == .typed "12.50" (xsd "decimal") | .error _ => false) = true ∧
    (match naturalRdfLiteral valEnv2 (.uuid "a-b") with
     | .ok t => t == .plain "a-b" none | .error _ => false) = true ∧
    valEnv2.naturalRdfDatatypeE (.other "MONEY") = some (xsd "decimal") ∧
    valEnv2.naturalRdfDatatypeE (.other "UUID") = none ∧
    valEnv2.naturalRdfDatatypeE .doublePrecision = some (xsd "double") := by decide

/-- Review correction NRDB-O9: binary values always get an xsd:hexBinary literal (the cast
    to string, "undefined for ... binary types", is never used for them). -/
theorem example_binary_defined (E : SqlValueEnv Val2) (v : Val2) (h : E.typeOf v = .binary) :
    naturalRdfLiteral E v = .ok (.typed (E.lexicalForm v) (xsd "hexBinary")) :=
  naturalRdfLiteralWith_binary E E.lexicalForm v (Or.inl h)

structure ToyDB2 where
  tables : List (String × ResultSet Val2)

/-- Toy SQL connection for the test cases: `SELECT * FROM t` only. -/
def toyExec2 (db : ToyDB2) : SqlQuery → Except String (ResultSet Val2)
  | .selectStarFrom t =>
    match db.tables.find? (fun p => identEq asciiIdentClasses p.1 t) with
    | some (_, rs) => .ok rs
    | none => .error ("no table " ++ t)
  | _ => .error "not supported by the toy connection"

def conn2 (db : ToyDB2) : SqlConnection Val2 := ⟨toyExec2 db, "CAT", "PUBLIC"⟩

def env2 : TermEnv Val2 :=
  { vals := valEnv2, xsdEnv := xsdEnv0, idents := asciiIdentClasses, syntaxEnv := approxSyntax,
    baseIRI := "http://example.com/base/" }

def runGraph2 (db : ToyDB2) (g : Graph) : Except (List DataError × List Undef) Dataset :=
  match readMapping g with
  | .ok m => outputDataset env2 (conn2 db) .intended m
  | .error e => .error ([], [.notATerm e])

/-! ## A sample of the W3C R2RML test cases [TC]

  Transcribed by hand from `create.sql`, `r2rml*.ttl` and `mapped*.nq` of the RDB2RDF test
  suite (https://www.w3.org/2001/sw/rdb2rdf/test-cases/, files under
  dvcs.w3.org/hg/rdb2rdf-tests).  Column and table names are delimited identifiers, as in
  the test files.  The expected output is that of `mapped*.nq`; blank nodes are compared up
  to renaming (§11). -/

def foaf (l : String) : String := "http://xmlns.com/foaf/0.1/" ++ l
def exT (l : String) : String := "http://example.com/" ++ l
def tm1 : Term := .iri "http://example.com/base/TriplesMap1"
def tm2 : Term := .iri "http://example.com/base/TriplesMap2"

/-- D000/D001 `Student("Name")`; D000 has no rows. -/
def studentRS (rows : List (List (Option Val2))) : ResultSet Val2 := ⟨["\"Name\""], rows⟩

/-- R2RMLTC0000 / R2RMLTC0001a mapping (`r2rml.ttl` / `r2rmla.ttl`). -/
def tc0001a : Graph :=
  [ tr tm1 rdfType (I (RrClass.TriplesMap.iri)),
    tr tm1 (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "\"Student\""),
    tr tm1 (rr "subjectMap") (B "sm"), tr (B "sm") (rr "template") (L "http://example.com/{\"Name\"}"),
    tr tm1 (rr "predicateObjectMap") (B "pom"), tr (B "pom") (rr "predicate") (I (foaf "name")),
    tr (B "pom") (rr "objectMap") (B "om"), tr (B "om") (rr "column") (L "\"Name\"") ]

/-- R2RMLTC0000: one table, one column, zero rows: empty output (`mapped.nq` is empty). -/
theorem tc0000 :
    outputIs (runGraph2 ⟨[("\"Student\"", studentRS [])]⟩ tc0001a) ⟨[], []⟩ = true := by decide

/-- R2RMLTC0001a: `<http://example.com/Venus> <http://xmlns.com/foaf/0.1/name> "Venus" .` -/
theorem tc0001a_out :
    outputIs (runGraph2 ⟨[("\"Student\"", studentRS [[some (.str "Venus")]])]⟩ tc0001a)
      ⟨[⟨I "http://example.com/Venus", I (foaf "name"), L "Venus"⟩], []⟩ = true := by decide

/-- R2RMLTC0001b (`r2rmlb.ttl`): subject `rr:template "{\"Name\"}"; rr:termType rr:BlankNode`;
    expected `_:Venus <http://xmlns.com/foaf/0.1/name> "Venus" .` -/
def tc0001b : Graph :=
  [ tr tm1 rdfType (I (RrClass.TriplesMap.iri)),
    tr tm1 (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "\"Student\""),
    tr tm1 (rr "subjectMap") (B "sm"), tr (B "sm") (rr "template") (L "{\"Name\"}"),
    tr (B "sm") (rr "termType") (I (rr "BlankNode")),
    tr tm1 (rr "predicateObjectMap") (B "pom"), tr (B "pom") (rr "predicate") (I (foaf "name")),
    tr (B "pom") (rr "objectMap") (B "om"), tr (B "om") (rr "column") (L "\"Name\"") ]

theorem tc0001b_out :
    outputIs (runGraph2 ⟨[("\"Student\"", studentRS [[some (.str "Venus")]])]⟩ tc0001b)
      ⟨[⟨B "Venus", I (foaf "name"), L "Venus"⟩], []⟩ = true := by decide

/-- D012 `IOUs("fname","lname","amount" FLOAT)` with a duplicate row, and `Lives`. FLOAT 30 and
    20 have the canonical xsd:double lexical forms `3.0E1`, `2.0E1` (as in `mappeda.nq`). -/
def db12 : ToyDB2 :=
  ⟨[("\"IOUs\"", ⟨["\"fname\"", "\"lname\"", "\"amount\""],
      [[some (.str "Bob"), some (.str "Smith"), some (.dbl "3.0E1")],
       [some (.str "Sue"), some (.str "Jones"), some (.dbl "2.0E1")],
       [some (.str "Bob"), some (.str "Smith"), some (.dbl "3.0E1")]]⟩),
    ("\"Lives\"", ⟨["\"fname\"", "\"lname\"", "\"city\""],
      [[some (.str "Bob"), some (.str "Smith"), some (.str "London")],
       [some (.str "Sue"), some (.str "Jones"), some (.str "Madrid")],
       [some (.str "Bob"), some (.str "Smith"), some (.str "London")]]⟩)]⟩

/-- R2RMLTC0012a (`r2rmla.ttl`): "Duplicate tuples generate same blank node". -/
def tc0012a : Graph :=
  [ tr tm1 rdfType (I (RrClass.TriplesMap.iri)),
    tr tm1 (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "\"IOUs\""),
    tr tm1 (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "{\"fname\"}_{\"lname\"}_{\"amount\"}"),
    tr (B "sm") (rr "termType") (I (rr "BlankNode")),
    tr tm1 (rr "predicateObjectMap") (B "p1"), tr (B "p1") (rr "predicate") (I (foaf "name")),
    tr (B "p1") (rr "objectMap") (B "o1"), tr (B "o1") (rr "template") (L "{\"fname\"} {\"lname\"}"),
    tr (B "o1") (rr "termType") (I (rr "Literal")),
    tr tm1 (rr "predicateObjectMap") (B "p2"), tr (B "p2") (rr "predicate") (I (exT "amount")),
    tr (B "p2") (rr "objectMap") (B "o2"), tr (B "o2") (rr "column") (L "\"amount\"") ]

/-- `mappeda.nq` of R2RMLTC0012a. -/
def tc0012aExpected : Dataset :=
  ⟨[⟨B "BobSmith30", I (exT "amount"), .typed "3.0E1" (xsd "double")⟩,
    ⟨B "BobSmith30", I (foaf "name"), L "Bob Smith"⟩,
    ⟨B "SueJones20", I (exT "amount"), .typed "2.0E1" (xsd "double")⟩,
    ⟨B "SueJones20", I (foaf "name"), L "Sue Jones"⟩], []⟩

def rename12a (l : String) : String :=
  if l = "Bob_Smith_3.0E1" then "BobSmith30" else if l = "Sue_Jones_2.0E1" then "SueJones20" else l

/-- R2RMLTC0012a: the output equals `mappeda.nq` up to blank-node renaming (§11); the two
    duplicate rows give one blank node. -/
theorem tc0012a_out :
    (match runGraph2 db12 tc0012a with
     | .ok d => IsBlankRenaming rename12a d tc0012aExpected
     | .error _ => false) = true := by decide

/-- R2RMLTC0012b (`r2rmlb.ttl`): two triples maps over two tables, both with subject
    `{"fname"}_{"lname"}` as blank node; the blank nodes are shared across the two tables,
    as the review of Observation O8 found the working group intended. -/
def tc0012b : Graph :=
  [ tr tm1 rdfType (I (RrClass.TriplesMap.iri)),
    tr tm1 (rr "logicalTable") (B "lt1"), tr (B "lt1") (rr "tableName") (L "\"IOUs\""),
    tr tm1 (rr "subjectMap") (B "sm1"), tr (B "sm1") (rr "template") (L "{\"fname\"}_{\"lname\"}"),
    tr (B "sm1") (rr "termType") (I (rr "BlankNode")),
    tr tm1 (rr "predicateObjectMap") (B "p1"), tr (B "p1") (rr "predicate") (I (foaf "name")),
    tr (B "p1") (rr "objectMap") (B "o1"), tr (B "o1") (rr "template") (L "{\"fname\"} {\"lname\"}"),
    tr (B "o1") (rr "termType") (I (rr "Literal")),
    tr tm2 rdfType (I (RrClass.TriplesMap.iri)),
    tr tm2 (rr "logicalTable") (B "lt2"), tr (B "lt2") (rr "tableName") (L "\"Lives\""),
    tr tm2 (rr "subjectMap") (B "sm2"), tr (B "sm2") (rr "template") (L "{\"fname\"}_{\"lname\"}"),
    tr (B "sm2") (rr "termType") (I (rr "BlankNode")),
    tr tm2 (rr "predicateObjectMap") (B "p2"), tr (B "p2") (rr "predicate") (I (exT "city")),
    tr (B "p2") (rr "objectMap") (B "o2"), tr (B "o2") (rr "column") (L "\"city\"") ]

def tc0012bExpected : Dataset :=
  ⟨[⟨B "BobSmith", I (exT "city"), L "London"⟩, ⟨B "BobSmith", I (foaf "name"), L "Bob Smith"⟩,
    ⟨B "SueJones", I (exT "city"), L "Madrid"⟩, ⟨B "SueJones", I (foaf "name"), L "Sue Jones"⟩], []⟩

def rename12b (l : String) : String :=
  if l = "Bob_Smith" then "BobSmith" else if l = "Sue_Jones" then "SueJones" else l

theorem tc0012b_out :
    (match runGraph2 db12 tc0012b with
     | .ok d => IsBlankRenaming rename12b d tc0012bExpected
     | .error _ => false) = true := by decide

/-- D013 `Person("ID" integer, "Name", "DateOfBirth")`, one NULL. -/
def db13 : ToyDB2 :=
  ⟨[("\"Person\"", ⟨["\"ID\"", "\"Name\"", "\"DateOfBirth\""],
      [[some (.int 1), some (.str "Alice"), none],
       [some (.int 2), some (.str "Bob"), some (.str "September, 2010")]]⟩)]⟩

/-- R2RMLTC0013a: a NULL in a template column generates no subject, so Alice's row yields no
    triple; Bob's IRI is percent-encoded. -/
def tc0013a : Graph :=
  [ tr tm1 rdfType (I (RrClass.TriplesMap.iri)),
    tr tm1 (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "\"Person\""),
    tr tm1 (rr "subjectMap") (B "sm"),
    tr (B "sm") (rr "template") (L "http://example.com/Person/{\"ID\"}/{\"Name\"}/{\"DateOfBirth\"}"),
    tr tm1 (rr "predicateObjectMap") (B "pom"), tr (B "pom") (rr "predicate") (I (exT "BirthDay")),
    tr (B "pom") (rr "objectMap") (B "om"), tr (B "om") (rr "column") (L "\"DateOfBirth\"") ]

theorem tc0013a_out :
    outputIs (runGraph2 db13 tc0013a)
      ⟨[⟨I "http://example.com/Person/2/Bob/September%2C%202010", I (exT "BirthDay"),
          L "September, 2010"⟩], []⟩ = true := by decide

/-! ## §10.4 Non-string columns in string contexts -/

section StringContexts
variable {V : Type} (E : TermEnv V)

def isNonString (v : V) : Bool := !(E.vals.typeOf v).isCharacterString

/-- §10.4 "mapping authors SHOULD NOT use non-character-string columns in contexts where
    strings are produced: with rr:column when IRIs or blank nodes are produced, with
    rr:column when rr:language or an rr:datatype other than the natural RDF datatype is
    used, and with rr:template."  One term map at position `pos`, against one row.
    Modelling note: the SQL connection parameter returns no column types, so a column's
    SQL datatype is read from its non-NULL values (as `implicitSqlDatatype` does). -/
def stringContextIssues (pos : Position) (tm : TermMap) (row : Row V) : List String :=
  match tm.value with
  | .constant _ => []
  | .column c =>
    match row.get E.idents c with
    | some (some v) =>
      if isNonString E v then
        (if tm.hasTermType pos .IRI || tm.hasTermType pos .BlankNode
         then ["§10.4 rr:column " ++ c ++ " (non-string) produces IRIs or blank nodes"] else []) ++
        (if tm.language.isSome then ["§10.4 rr:column " ++ c ++ " (non-string) with rr:language"] else []) ++
        (match tm.datatype with
         | some dt => if some dt ≠ E.vals.naturalRdfDatatypeE (E.vals.typeOf v)
             then ["§10.4 rr:column " ++ c ++ " (non-string) with a non-natural rr:datatype"] else []
         | none => [])
      else []
    | _ => []
  | .template _ =>
    tm.referencedColumns.filterMap fun c =>
      match row.get E.idents c with
      | some (some v) => if isNonString E v then some ("§10.4 rr:template uses non-string column " ++ c) else none
      | _ => none

/-- The §10.4 SHOULD NOT over a whole mapping, checked on the data of the logical tables. -/
def stringContextWarnings (conn : SqlConnection V) (m : Mapping) : List String :=
  (m.triplesMaps.flatMap fun tmap =>
    match conn.exec tmap.logicalTable.effectiveSqlQuery with
    | .error _ => []
    | .ok rs =>
      let sm := tmap.subjectMap
      let tms : List (Position × TermMap) :=
        (.subject, sm.tm) :: sm.graphMaps.map (fun g => (.graph, g)) ++
        tmap.predicateObjectMaps.flatMap (fun pom =>
          pom.predicateMaps.map (fun p => (.predicate, p)) ++ pom.graphMaps.map (fun g => (.graph, g)) ++
          pom.objectMaps.filterMap (fun | .objectMap o => some (.object, o) | _ => none))
      rs.toRows.flatMap fun row => tms.flatMap fun (pos, tm) => stringContextIssues E pos tm row).eraseDups
end StringContexts

/-! ## §4.2 RDF-based Turtle syntax; media type -/

/-- §4.2 "The media type for R2RML mapping documents is ... text/turtle ... the charset parameter
on the media type SHOULD always be used: text/turtle;charset=utf-8. The file extension .ttl
SHOULD be used." -/
def mappingMediaType : String := "text/turtle"
def recommendedContentType : String := "text/turtle;charset=utf-8"
def mappingFileExtension : String := ".ttl"

/-- §4.2 "An R2RML mapping document is any document written in the Turtle [TURTLE] RDF syntax
that encodes an R2RML mapping graph."  Turtle parsing (the other standard) is the argument
`parseTurtle`: a UTF-8 document to its RDF graph, `none` if it is not a Turtle document. -/
def readMappingDocument (parseTurtle : String → Option Graph) (doc : String) : R Mapping :=
  match parseTurtle doc with
  | some g => readMapping g
  | none => throw "§4.2 not a Turtle document"

/-- §4.2 "A conforming R2RML processor SHOULD accept R2RML mapping documents in Turtle syntax":
a processor (document to mapping) accepts Turtle if on every Turtle document it reads the graph
the document encodes.  ("It MAY accept R2RML mapping graphs encoded in other RDF syntaxes"
restricts nothing.) -/
def AcceptsTurtle (parseTurtle : String → Option Graph) (processor : String → R Mapping) : Prop :=
  ∀ doc g, parseTurtle doc = some g → processor doc = readMapping g

theorem readMappingDocument_accepts (parseTurtle : String → Option Graph) :
    AcceptsTurtle parseTurtle (readMappingDocument parseTurtle) := by
  intro doc g h
  simp [readMappingDocument, h]

/-- A document the parser rejects is not read. -/
theorem readMappingDocument_error (parseTurtle : String → Option Graph) (doc : String)
    (h : parseTurtle doc = none) : (readMappingDocument parseTurtle doc) = throw "§4.2 not a Turtle document" := by
  simp [readMappingDocument, h]

section StringContextsTyped
variable {V : Type} (E : TermEnv V)

/-- §10.4 with the SQL datatype of each column as an argument `colType` (the schema of the
logical table, from the SQL standard; `none` = not known): the three contexts of the SHOULD NOT,
for one term map at position `pos`, independent of any row. -/
def stringContextIssuesT (colType : String → Option SqlType) (pos : Position) (tm : TermMap) :
    List String :=
  let nonString (c : String) : Bool :=
    match colType c with
    | some t => !t.isCharacterString
    | none => false
  match tm.value with
  | .constant _ => []
  | .column c =>
    if nonString c then
      (if tm.hasTermType pos .IRI || tm.hasTermType pos .BlankNode
       then ["§10.4 rr:column " ++ c ++ " (non-string) produces IRIs or blank nodes"] else []) ++
      (if tm.language.isSome then ["§10.4 rr:column " ++ c ++ " (non-string) with rr:language"] else []) ++
      (match tm.datatype, colType c with
       | some dt, some t => if some dt ≠ E.vals.naturalRdfDatatypeE t
           then ["§10.4 rr:column " ++ c ++ " (non-string) with a non-natural rr:datatype"] else []
       | _, _ => [])
    else []
  | .template _ =>
    tm.referencedColumns.filterMap fun c =>
      if nonString c then some ("§10.4 rr:template uses non-string column " ++ c) else none

/-- The §10.4 SHOULD NOT over a whole mapping, from the column types alone. -/
def stringContextWarningsT (colType : String → Option SqlType) (m : Mapping) : List String :=
  (m.triplesMaps.flatMap fun tmap =>
      let sm := tmap.subjectMap
      let tms : List (Position × TermMap) :=
        (.subject, sm.tm) :: sm.graphMaps.map (fun g => (.graph, g)) ++
        tmap.predicateObjectMaps.flatMap (fun pom =>
          pom.predicateMaps.map (fun p => (.predicate, p)) ++ pom.graphMaps.map (fun g => (.graph, g)) ++
          pom.objectMaps.filterMap (fun | .objectMap o => some (.object, o) | _ => none))
      tms.flatMap fun (pos, tm) => stringContextIssuesT E colType pos tm).eraseDups
end StringContextsTyped

/-- §10.4 on the examples: the §2 mapping uses the INTEGER columns EMPNO and DEPTNO in
    templates (so it is not maximally portable); the R2RMLTC0001a mapping uses only a
    character column; an INTEGER column with rr:termType rr:IRI is reported. -/
theorem example_10_4 :
    (match readMapping mapping25 with
     | .ok m => stringContextWarnings env0 (conn db21) m ==
         ["§10.4 rr:template uses non-string column EMPNO",
          "§10.4 rr:template uses non-string column DEPTNO"]
     | .error _ => false) = true ∧
    (match readMapping tc0001a with
     | .ok m => stringContextWarnings env2 (conn2 ⟨[("\"Student\"", studentRS [[some (.str "Venus")]])]⟩) m == []
     | .error _ => false) = true ∧
    stringContextIssues env0 .subject { value := .column "DEPTNO" } deptRow =
      ["§10.4 rr:column DEPTNO (non-string) produces IRIs or blank nodes"] := by decide

/-- §10.4 from the column types alone (EMPNO and DEPTNO are INTEGER): the same two warnings as
`example_10_4`, and none when the columns are character strings or unknown. -/
theorem example_10_4_typed :
    (match readMapping mapping25 with
     | .ok m => stringContextWarningsT env0
         (fun c => if c = "EMPNO" || c = "DEPTNO" then some .integer else some .characterVarying) m ==
         ["§10.4 rr:template uses non-string column EMPNO",
          "§10.4 rr:template uses non-string column DEPTNO"]
     | .error _ => false) = true ∧
    (match readMapping mapping25 with
     | .ok m => stringContextWarningsT env0 (fun _ => none) m == []
     | .error _ => false) = true ∧
    stringContextIssuesT env0 (fun _ => some .integer) .subject { value := .column "DEPTNO" } =
      ["§10.4 rr:column DEPTNO (non-string) produces IRIs or blank nodes"] := by decide

/-! ## §10.2 / §10.5 lexical transformations (informative column of the §10.2 table) -/

/-- §10.2 BINARY row "xsd:hexBinary lexical mapping"; §10.5 canonical form upper case:
    each octet as two upper-case hexadecimal digits. -/
def hexBinaryLex (bytes : List UInt8) : String :=
  String.ofList (bytes.flatMap fun b => [hexUpper (b.toNat / 16), hexUpper (b.toNat % 16)])

/-- §10.2 BOOLEAN row "ensure lowercase (true, false)". -/
def booleanLex (b : Bool) : String := if b then "true" else "false"

/-- §10.2 TIMESTAMP row "replace space character with “T”". -/
def timestampLex (s : String) : String := String.ofList (s.toList.map fun c => if c = ' ' then 'T' else c)

/-- §10.5 table: the octets of `R2RML` give the canonical `5232524D4C` (non-canonical
    `5232524d4c`); a SQL TIMESTAMP `2011-08-23 22:17:00` gives `2011-08-23T22:17:00`. -/
theorem example_10_5 :
    hexBinaryLex ("R2RML".toList.map fun c => c.toNat.toUInt8) = "5232524D4C" ∧
    booleanLex true = "true" ∧ booleanLex false = "false" ∧
    timestampLex "2011-08-23 22:17:00" = "2011-08-23T22:17:00" := by decide

/-! ## §4.1 explicit typing; disallowed uses -/

/-- R2RML class typings of the §2 mapping's resources. -/
def typings25 : Graph :=
  [ tr (mp "TriplesMap1") rdfType (I RrClass.TriplesMap.iri),
    tr (mp "TriplesMap2") rdfType (I RrClass.TriplesMap.iri),
    tr (B "lt1") rdfType (I RrClass.BaseTableOrView.iri),
    tr (mp "DeptTableView") rdfType (I RrClass.R2RMLView.iri),
    tr (B "sm1") rdfType (I RrClass.SubjectMap.iri),
    tr (B "pom1") rdfType (I RrClass.PredicateObjectMap.iri),
    tr (B "om1b") rdfType (I RrClass.RefObjectMap.iri),
    tr (B "j1") rdfType (I RrClass.Join.iri) ]

/-- §4.1 "Explicit typing of the resources in a mapping graph with R2RML classes is OPTIONAL
    and has no effect on the behaviour of an R2RML processor": the §2 mapping with all
    typings reads to the same mapping, the typings are correct, and stripping them gives back
    the untyped graph. -/
theorem typing_has_no_effect_2 :
    (match readMapping mapping25, readMapping (mapping25 ++ typings25) with
     | .ok a, .ok b => a == b
     | _, _ => false) = true ∧
    badTypings (mapping25 ++ typings25) = [] ∧
    stripRrTyping (mapping25 ++ typings25) = mapping25 := by decide

/-- §4.1 disallowed uses (refined): rr:defaultGraph as the constant of a graph map is allowed,
    as the constant of an object map it is not; an rr: IRI as a class value is not. -/
theorem example_4_1_disallowed :
    disallowedRrUses [tr (B "s") (rr "graphMap") (B "g"), tr (B "g") (rr "constant") (I (rr "defaultGraph"))] = [] ∧
    (disallowedRrUses [tr (B "p") (rr "objectMap") (B "o"), tr (B "o") (rr "constant") (I (rr "defaultGraph"))]).length = 1 ∧
    (disallowedRrUses [tr (B "s") (rr "class") (I (rr "TriplesMap"))]).length = 1 := by decide

/-! ## Further worked examples -/

/-- §6 example triples map over DEPT (`rr:template ".../department/{DEPTNO}"`, predicate-object
    maps ex:name ← DNAME, ex:location ← LOC). -/
theorem example_6 :
    outputIs (runGraph .intended "" db21
      [ tr (B "t") (rr "logicalTable") (B "lt"), tr (B "lt") (rr "tableName") (L "DEPT"),
        tr (B "t") (rr "subjectMap") (B "sm"),
        tr (B "sm") (rr "template") (L "http://data.example.com/department/{DEPTNO}"),
        tr (B "t") (rr "predicateObjectMap") (B "p1"), tr (B "p1") (rr "predicate") (I (ex "name")),
        tr (B "p1") (rr "objectMap") (B "o1"), tr (B "o1") (rr "column") (L "DNAME"),
        tr (B "t") (rr "predicateObjectMap") (B "p2"), tr (B "p2") (rr "predicate") (I (ex "location")),
        tr (B "p2") (rr "objectMap") (B "o2"), tr (B "o2") (rr "column") (L "LOC") ])
      ⟨[⟨dept10, I (ex "name"), L "APPSERVER"⟩, ⟨dept10, I (ex "location"), L "NEW YORK"⟩], []⟩
      = true := by decide

/-- §7.7 quoted and escaped data values: a NULL value of a referenced column is written as the
    `<null specification>` `NULL`. -/
theorem example_7_7_null :
    instantiation env0 { value := .column "DEPTID" } "{DEPTID} = 1"
      ⟨["DEPTID"], [none]⟩ = some "NULL = 1" := by decide

/-- §11 blank-node renaming of the §9.1 output: renaming `7369` to `e7369` in both graphs is a
    valid renaming, merging two labels of one graph is not. -/
theorem example_11_renaming :
    IsBlankRenaming (fun l => "e" ++ l)
      ⟨[], [("g1", [⟨B "7369", I (ex "name"), L "SMITH"⟩])]⟩
      ⟨[], [("g1", [⟨B "e7369", I (ex "name"), L "SMITH"⟩])]⟩ = true ∧
    IsBlankRenaming (fun _ => "x")
      ⟨[⟨B "a", I (ex "p"), B "b"⟩], []⟩ ⟨[⟨B "x", I (ex "p"), B "x"⟩], []⟩ = false := by decide

end Owl2Verify.SemWeb.Full.R2rml.Completion
