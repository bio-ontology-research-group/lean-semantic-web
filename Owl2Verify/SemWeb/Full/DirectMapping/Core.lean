/-!
  Owl2Verify.SemWeb.Full.DirectMapping.Core

  (Part 1 of the module `Owl2Verify.SemWeb.Full.DirectMapping`; the completion pass of
  December 2026 is in `DirectMapping/Completion.lean`.)

  Complete Lean translation of
  **A Direct Mapping of Relational Data to RDF**, W3C Recommendation 27 September 2012
  (https://www.w3.org/TR/rdb-direct-mapping/), the whole document:
  * Section 2 (informative): the running examples 2.1 to 2.5, checked at the end of this file;
  * Section 3 (normative): "Direct Graph Definition";
  * Appendix A (informative): the relational data model A.2, the RDF data model A.3 and the
    denotational semantics A.4 (both published syntaxes of [35]-[47]);
  * Appendix B (informative): the Datalog rules B.1-B.3, as an inductive derivability
    relation and as an executable evaluator.

  Parameters (explicit, never axioms): percent-encoding of identifiers (R2RML 7.3), the
  SQL-datatype-to-RDF "natural mapping" (R2RML 10.2), SQL `=` on values, and the
  resolution of relative IRIs against a base.  See `Params`.

  Core Lean 4 only.  See audit/semweb/coverage/direct-mapping.md for the coverage table.
-/

namespace Owl2Verify.SemWeb.Full.DirectMapping

/-! ## Small list helpers -/

/-- Pair each element with its position (0-based). -/
def idx {α : Type} (l : List α) : List (Nat × α) := (List.range l.length).zip l

/-- Remove duplicates, keeping first occurrences. -/
def dedupList {α : Type} [BEq α] (l : List α) : List α :=
  l.foldl (fun acc a => if acc.contains a then acc else acc ++ [a]) []

/-! ## A.2 Relational Data Model -/

/-- A.2.1 [10] "TableName ::= String". -/
abbrev TableName := String
/-- A.2.1 [11] "ColumnName ::= String". -/
abbrev ColumnName := String
/-- A.2.1 [5] "A cell value is either a lexical value or NULL": the lexical value, an SQL
    string representing the value (A.3 [34] lexicalForm). -/
abbrev Value := String

/-- A.2.1 [9] "Datatype ::= { INT | FLOAT | DATE | TIME | TIMESTAMP | CHAR | VARCHAR | STRING }"
    (second syntax; the first syntax says "Int | Float | Date | …"). -/
inductive Datatype where
  | INT | FLOAT | DATE | TIME | TIMESTAMP | CHAR | VARCHAR | STRING
  deriving DecidableEq, Repr

/-- A.2.1 [5] "CellValue ::= Value | NULL". -/
inductive CellValue where
  | null
  | val (v : Value)
  deriving DecidableEq, Repr

/-- A.2.1 [4] "Row ::= { ColumnName → CellValue }": an associative array. -/
abbrev Row := List (ColumnName × CellValue)

/-- A.2.1 [3] "Body ::= [ Row ]": a multiset of rows, represented as a list read up to
    permutation (the position of a row only serves as its identity as an occurrence). -/
abbrev Body := List Row

/-- A.2.1 [8] "CandidateKey ::= [ ColumnName ]". -/
abbrev CandidateKey := List ColumnName

/-- A.2.1 [7] "PrimaryKey ::= CandidateKey". -/
abbrev PrimaryKey := CandidateKey

/-- A.2.1 [6] "ForeignKey ::= { [ColumnName] → ( Table, [ColumnName] ) }".  MODELLING NOTE:
    the referenced table is given by its name, not embedded: embedding `Table` in
    `ForeignKey` makes the type recursive and cyclic databases such as the example of
    Section 2.2 (People refers to Department, Department refers to People) cannot be built. -/
structure ForeignKey where
  cols : List ColumnName
  refTable : TableName
  refCols : CandidateKey
  deriving DecidableEq, Repr, Inhabited

/-- A.2.1 [2] "Table ::= ( TableName, { ColumnName → Datatype }, { CandidateKey },
    PrimaryKey?, { ForeignKey }, Body )".  `columns` is the header as an ordered list (the
    order is the column order of the schema, used by the Datalog atoms `r(X1, ..., Xm)` of
    Appendix B). -/
structure Table where
  name : TableName
  columns : List (ColumnName × Datatype)
  candKeys : List CandidateKey
  pk : Option PrimaryKey
  fks : List ForeignKey
  rows : Body
  deriving DecidableEq, Repr

/-- A.2.1 [1] "Database ::= { Table }": a set of tables (a list read as a set). -/
abbrev Database := List Table

/-! ### A.2.2 RDB accessor functions -/

/-- [12] `tablename : Table → TableName`. -/
def tablename (t : Table) : TableName := t.name
/-- [13] `header : Table → Set((ColumnName, Datatype))`. -/
def header (t : Table) : List (ColumnName × Datatype) := t.columns
/-- [14] `candidateKeys : Table → List(CandidateKey)`. -/
def candidateKeys (t : Table) : List CandidateKey := t.candKeys
/-- [15] `primaryKey : Table → { s:Set(CandidateKey) | size(s) ≤ 1 }`: "a set containing the
    primary key if it exists, otherwise it returns an empty set". -/
def primaryKey (t : Table) : List CandidateKey :=
  match t.pk with
  | some k => [k]
  | none => []
/-- [16] `foreignKeys : Table → Set(ForeignKey)`. -/
def foreignKeys (t : Table) : List ForeignKey := t.fks
/-- [17] `unary : ForeignKey → Boolean`: "exactly one column". -/
def unary (fk : ForeignKey) : Bool := fk.cols.length == 1
/-- [18] `lexicals : Table → Set({ c:ColumnName | ! unary(c) })`: "the set of columns that do
    not constitute a unary foreign key".  READING: as printed `unary` is applied to a column
    name although it is typed on foreign keys; we read "c does not constitute a unary foreign
    key" as: no unary foreign key of the table has exactly the column `c`. -/
def lexicals (t : Table) : List ColumnName :=
  (t.columns.map Prod.fst).filter (fun c => !(t.fks.any (fun fk => unary fk && fk.cols == [c])))
/-- [19] `body : Table → Body`. -/
def body (t : Table) : Body := t.rows
/-- [20] `datatype`: "the datatype associated with this column" in a header. -/
def datatype (h : List (ColumnName × Datatype)) (c : ColumnName) : Option Datatype := h.lookup c
/-- [22] `value : { r:Row } → { a:ColumnName | a ∈ r } → CellValue`.  A column absent from the
    row (outside the domain of `value`) is read as NULL. -/
def value (r : Row) (c : ColumnName) : CellValue := (r.lookup c).getD .null
/-- [21] `table : { r:Row } → { t:Table | r ∈ t }`.  MODELLING NOTE: this is not a function
    when two tables contain equal rows; this is the first table of the database containing
    the row, and the mapping definitions below never use it (they carry the table along). -/
def tableOf (db : Database) (r : Row) : Option Table := db.find? (fun t => t.rows.contains r)

/-- The table named `n` in the database (table names are unique in a well-formed database). -/
def findTable (db : Database) (n : TableName) : Option Table := db.find? (fun t => t.name == n)

/-! ## A.3 RDF Data Model -/

/-- A.3 [33] "IRI ::= RDF URI-reference as subsequently restricted by SPARQL".  The direct
    mapping produces relative IRIs (`rel`, Section 2: "The algorithms in this document
    compose a graph of relative IRIs which must be resolved against a base IRI") and uses the
    absolute IRIs `rdf:type` and the datatype IRIs (`abs`). -/
inductive Iri where
  | rel (s : String)
  | abs (s : String)
  deriving DecidableEq, Repr

/-- A.3 [29] "BlankNode ::= RDF blank node".  A blank node has no internal structure in RDF;
    this type records which row, or occurrence of a row, it was generated for, so that
    "a fresh blank node that is unique to this row" is expressible:
    * `pos t k`: the blank node of the k-th row of the body of table `t` (the row occurrence
      read by Section 3);
    * `occ t l n`: Appendix B `generateRowBlankNode(t, l, n, i)`: the n-th occurrence of the
      value list `l` in table `t`;
    * `val r`: Appendix A [37] "a BlankNode unique to r" read with `r` as a row VALUE. -/
inductive BNode where
  | pos (t : TableName) (k : Nat)
  | occ (t : TableName) (l : List CellValue) (n : Nat)
  | val (r : Row)
  deriving DecidableEq, Repr

/-- A.3 [30]-[32] "Literal ::= PlainLiteral | TypedLiteral"; [31] "PlainLiteral ::=
    (lexicalForm) | (lexicalForm, langageTag)"; [32] "TypedLiteral ::= (lexicalForm, IRI)";
    [34] "lexicalForm ::= a Unicode String". -/
inductive Literal where
  | plain (lex : String) (lang : Option String)
  | typed (lex : String) (dt : Iri)
  deriving DecidableEq, Repr

/-- The lexical form of a literal. -/
def Literal.lexicalForm : Literal → String
  | .plain l _ => l
  | .typed l _ => l

/-- A.3 [26] "Subject ::= IRI | BlankNode". -/
inductive Subject where
  | iri (i : Iri)
  | bnode (b : BNode)
  deriving DecidableEq, Repr

/-- A.3 [28] "Object ::= IRI | BlankNode | Literal". -/
inductive Object where
  | iri (i : Iri)
  | bnode (b : BNode)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- A.3 [27] "Predicate ::= IRI" and [25] "Triple ::= ( Subject, Predicate, Object )". -/
structure Triple where
  s : Subject
  p : Iri
  o : Object
  deriving DecidableEq, Repr

/-- A.3 [24] "Graph ::= { Triple }": a set of triples (a list read as a set). -/
abbrev Graph := List Triple

/-- A row node (a subject) used as the object of a reference triple. -/
def Subject.toObject : Subject → Object
  | .iri i => .iri i
  | .bnode b => .bnode b

/-- Equality of graphs as sets of triples. -/
def GraphEq (g h : Graph) : Prop := ∀ t, t ∈ g ↔ t ∈ h

/-- Decidable check of `GraphEq`. -/
def sameGraph (g h : Graph) : Bool := g.all (fun t => h.contains t) && h.all (fun t => g.contains t)

theorem sameGraph_iff (g h : Graph) : sameGraph g h = true ↔ GraphEq g h := by
  unfold sameGraph GraphEq
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ t
    exact ⟨h1 t, h2 t⟩
  · intro h
    exact ⟨fun t ht => (h t).1 ht, fun t ht => (h t).2 ht⟩

/-- The IRI `rdf:type`. -/
def rdfType : Iri := .abs "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
/-- Prefix of the XML Schema datatype IRIs. -/
def xsd (s : String) : Iri := .abs ("http://www.w3.org/2001/XMLSchema#" ++ s)

/-! ## Parameters delegated to other specifications -/

/-- The things the Direct Mapping delegates to other documents.  They are fields, not
    axioms; the properties the specification assumes of them are in `ParamsAssumptions`.
    * `ue`: A [35] `ue : String → String`, "Replace the string with the IRI-safe form per
      section 7.3 of [R2RML]" (percent-encoding);
    * `natural`: "natural RDF literal" of R2RML 10.2 "Natural Mapping of SQL Values", from the
      SQL datatype of the column and the lexical value (used by the literal triples);
    * `canonical`: the "canonical RDF lexical form" of R2RML 10.2, "the lexical form of its
      corresponding natural RDF literal, with the additional constraint that the canonical
      lexical representation [XMLSCHEMA2] MUST be chosen" (used by the row node, Section 3,
      and by A [36]).  R2RML says of the natural literal only that the canonical
      representation "SHOULD be chosen", so the two may differ in lexical form; they are two
      parameters (completion pass, December 2026; see Observation 17);
    * `sqlEq`: "the SQL = operator" on two values of a given SQL datatype;
    * `resolve`: resolution of a relative IRI against a base IRI (RFC 3987), used only by
      `resolveGraph`. -/
structure Params where
  ue : String → String
  natural : Datatype → Value → Literal
  canonical : Datatype → Value → String
  sqlEq : Datatype → Value → Value → Bool
  resolve : String → String → String

/-- A character that RFC 3987 `iunreserved` / percent-encoding output may contain here. -/
def IriSafeChar (c : Char) : Prop :=
  c.isAlphanum = true ∨ c = '-' ∨ c = '.' ∨ c = '_' ∨ c = '~' ∨ c = '%' ∨ 128 ≤ c.toNat

/-- What the specification assumes of the parameters: `ue` yields only IRI-safe characters
    ("the IRI-safe form"), and SQL `=` on values of one datatype is reflexive and symmetric
    (an equivalence on non-NULL values is needed for "candidate keys are unique"). -/
structure ParamsAssumptions (P : Params) : Prop where
  ue_safe : ∀ s c, c ∈ (P.ue s).toList → IriSafeChar c
  eq_refl : ∀ d v, P.sqlEq d v v = true
  eq_symm : ∀ d u v, P.sqlEq d u v = true → P.sqlEq d v u = true

/-! ## Section 3: the building blocks of the direct graph -/

/-- The canonical RDF lexical form of a cell (R2RML 10.2, parameter `canonical`), as used in
    A [36] and in the row
    node.  A NULL cell has no canonical literal; it is rendered as the empty string (a
    well-formed primary key has no NULL cell, so this case does not arise there). -/
def canonCell (P : Params) (t : Table) (c : ColumnName) (v : CellValue) : String :=
  match v, datatype t.columns c with
  | .val x, some d => P.canonical d x
  | _, _ => ""

/-- A.4 [36] `⟦r, c⟧canon = let v = value(r, c) in let d = header(table(r)) in
    canonical RDF literal(v, d)` (its lexical form). -/
def canon (P : Params) (t : Table) (r : Row) (c : ColumnName) : String :=
  canonCell P t c (value r c)

/-- The natural RDF literal of a cell (R2RML 10.2): none for NULL. -/
def naturalLiteral (P : Params) (t : Table) (r : Row) (c : ColumnName) : Option Literal :=
  match value r c, datatype t.columns c with
  | .val x, some d => some (P.natural d x)
  | _, _ => none

/-- Section 3 "Definition row node": "If the table has a primary key, the row node is a
    relative IRI obtained by concatenating: the percent-encoded form of the table name, the
    SOLIDUS character '/', for each column in the primary key, in order: the percent-encoded
    form of the column name, a EQUALS SIGN character '=', the percent-encoded lexical form of
    the canonical RDF literal representation of the column value ..., if it is not the last
    column in the primary key, a SEMICOLON character ';'.  If the table has no primary key,
    the row node is a fresh blank node that is unique to this row."  `k` is the position of
    the row in the body, which identifies the row occurrence. -/
def rowNode (P : Params) (t : Table) (k : Nat) (r : Row) : Subject :=
  match t.pk with
  | some pk =>
      .iri (.rel (P.ue t.name ++ "/" ++
        ";".intercalate (pk.map fun c => P.ue c ++ "=" ++ P.ue (canon P t r c))))
  | none => .bnode (.pos t.name k)

/-- Section 3 "Definition table IRI": "the relative IRI consisting of the percent-encoded
    form of the table name". -/
def tableIRI (P : Params) (t : Table) : Iri := .rel (P.ue t.name)

/-- Section 3 "Definition literal property IRI": "the percent-encoded form of the table name,
    the hash character '#', the percent-encoded form of the column name". -/
def literalPropertyIRI (P : Params) (t : Table) (c : ColumnName) : Iri :=
  .rel (P.ue t.name ++ "#" ++ P.ue c)

/-- Section 3 "Definition reference property IRI": "the percent-encoded form of the table
    name, the string '#ref-', for each column in the foreign key, in order: the
    percent-encoded form of the column name, if it is not the last column in the foreign key,
    a SEMICOLON character ';'". -/
def referencePropertyIRI (P : Params) (t : Table) (fk : ForeignKey) : Iri :=
  .rel (P.ue t.name ++ "#ref-" ++ ";".intercalate (fk.cols.map P.ue))

/-- A.4 [43] `noNULLs(r, fk)`: "∀ c ∈ columnNames, value(r, c) ≠ NULL". -/
def noNULLs (r : Row) (cols : List ColumnName) : Bool :=
  cols.all (fun c => value r c != .null)

/-- A.2.2 [23] `dereference`: the match test.  "the row for which the values of the foreign
    key's <unique column list> are all equivalent (by the SQL = operator) to the values for
    the foreign key's <column name list> in the referring table": position by position, the
    two cells are both non-NULL and `sqlEq` on the datatype of the referring column, as in the
    formula's `vkr = vltarget` (two NULLs are never "equivalent by the SQL = operator"; the
    formula's plain `=` would identify them, but the mapping only dereferences keys with
    `noNULLs`). -/
def derefMatch (P : Params) (t : Table) (fk : ForeignKey) (row target : Row) : Bool :=
  (fk.cols.zip fk.refCols).all fun (a, b) =>
    match value row a, value target b, datatype t.columns a with
    | .val x, .val y, some d => P.sqlEq d x y
    | _, _, _ => false

/-- A.2.2 [23] `dereference(r, fk)`: the rows (with their position in the body of the
    referenced table) referenced by `fk` from row `row` of `t`.  The specification types it
    as returning "the row"; for a foreign key referencing a candidate key of a database that
    satisfies it there is exactly one; we return all of them (none when the foreign key is
    violated), which is also what the Datalog rules of Appendix B do. -/
def dereference (P : Params) (db : Database) (t : Table) (fk : ForeignKey) (row : Row) :
    List (Table × Nat × Row) :=
  match findTable db fk.refTable with
  | none => []
  | some t2 => ((idx t2.rows).filter (fun (_, r2) => derefMatch P t fk row r2)).map
      fun (k2, r2) => (t2, k2, r2)

/-- A.2.2 [23] as stated, a relation: `targetRow` is a row of the referenced table whose
    values at the referenced columns are equivalent to those of `row` at the foreign key's
    columns. -/
def IsDereference (P : Params) (db : Database) (t : Table) (fk : ForeignKey) (row target : Row) :
    Prop :=
  ∃ t2 ∈ db, t2.name = fk.refTable ∧ target ∈ t2.rows ∧ derefMatch P t fk row target = true

/-! ### Section 3: row graph, table graph, direct graph -/

/-- Section 3 "Definition row type triple": subject the row node, predicate `rdf:type`,
    object the table IRI. -/
def rowTypeTriple (P : Params) (t : Table) (k : Nat) (r : Row) : Triple :=
  ⟨rowNode P t k r, rdfType, .iri (tableIRI P t)⟩

/-- Section 3 "Definition literal triple": subject the row node, predicate the literal
    property IRI of the column, object the natural RDF literal of the value; none for a NULL
    value ("a literal triple for each column in a table where the column value is
    non-NULL"). -/
def literalTriple (P : Params) (t : Table) (k : Nat) (r : Row) (c : ColumnName) : Option Triple :=
  (naturalLiteral P t r c).map fun l => ⟨rowNode P t k r, literalPropertyIRI P t c, .lit l⟩

/-- Section 3 "Definition reference triple": subject the row node, predicate the reference
    property IRI, object the row node of the referenced row. -/
def referenceTriples (P : Params) (db : Database) (t : Table) (k : Nat) (r : Row)
    (fk : ForeignKey) : List Triple :=
  (dereference P db t fk r).map fun (t2, k2, r2) =>
    ⟨rowNode P t k r, referencePropertyIRI P t fk, (rowNode P t2 k2 r2).toObject⟩

/-- Section 3 "Definition row graph": "the row type triple. a reference triple for each
    <column name list> in a table's foreign keys where none of the column values is NULL. a
    literal triple for each column in a table where the column value is non-NULL." -/
def rowGraph (P : Params) (db : Database) (t : Table) (k : Nat) (r : Row) : Graph :=
  [rowTypeTriple P t k r] ++
  (t.fks.flatMap fun fk => if noNULLs r fk.cols then referenceTriples P db t k r fk else []) ++
  (t.columns.filterMap fun (c, _) => literalTriple P t k r c)

/-- Section 2.1: "The direct mapping does not generate triples for NULL values." -/
theorem literalTriple_null (P : Params) (t : Table) (k : Nat) (r : Row) (c : ColumnName)
    (h : value r c = .null) : literalTriple P t k r c = none := by
  unfold literalTriple naturalLiteral
  simp [h]

/-- Section 3: every row graph contains the row type triple. -/
theorem rowTypeTriple_mem_rowGraph (P : Params) (db : Database) (t : Table) (k : Nat) (r : Row) :
    rowTypeTriple P t k r ∈ rowGraph P db t k r := by
  unfold rowGraph
  simp

/-- Section 3 "Definition table graph": "the union of the row graphs for each row in a table". -/
def tableGraph (P : Params) (db : Database) (t : Table) : Graph :=
  (idx t.rows).flatMap fun (k, r) => rowGraph P db t k r

/-- Section 3 "Definition direct graph": "the union of the table graphs for each table in a
    database schema".  The result is a graph of RELATIVE IRIs. -/
def directGraph (P : Params) (db : Database) : Graph :=
  db.flatMap (tableGraph P db)

/-- Section 2: "The algorithms in this document compose a graph of relative IRIs which must
    be resolved against a base IRI [RFC3987] to form an RDF graph."  Absolute IRIs are left
    alone; relative ones are resolved by the parameter `P.resolve`. -/
def resolveIri (P : Params) (base : String) : Iri → Iri
  | .rel s => .abs (P.resolve base s)
  | .abs s => .abs s

def resolveSubject (P : Params) (base : String) : Subject → Subject
  | .iri i => .iri (resolveIri P base i)
  | .bnode b => .bnode b

def resolveObject (P : Params) (base : String) : Object → Object
  | .iri i => .iri (resolveIri P base i)
  | .bnode b => .bnode b
  | .lit (.typed l d) => .lit (.typed l (resolveIri P base d))
  | .lit l => .lit l

/-- The direct graph with relative IRIs resolved against `base`. -/
def resolveGraph (P : Params) (base : String) (g : Graph) : Graph :=
  g.map fun t => ⟨resolveSubject P base t.s, resolveIri P base t.p, resolveObject P base t.o⟩

/-! ## A.2 side conditions stated in prose: well-formedness of databases

  Appendix A.2 gives the data model with dependent-type restrictions and prose conditions
  ("a name uniquely defining this table in the database", "a primary key is a candidate key
  with the additional constraint that none of the columns can have a NULL value", "no two
  rows in the table have values for the <unique column list> which are all equivalent", "a
  foreign key constrains the values ... to be equivalent ... to the values of a <unique
  column list> in some row of the referenced table").  They are checked by Boolean
  functions; the mapping functions do not require them (they are total), but the
  specification assumes them. -/

/-- No duplicate elements. -/
def Nodup' {α : Type} [BEq α] (l : List α) : Bool := (dedupList l).length == l.length

/-- A row of table `t` has a cell for exactly the columns of the header ([4] "a associative
    array mapping each column in a row to a value"), each non-NULL value being a value of the
    datatype column (not checked: the lexical space of a datatype belongs to SQL). -/
def rowWf (t : Table) (r : Row) : Bool :=
  r.map Prod.fst == t.columns.map Prod.fst

/-- [7] "A primary key is a candidate key with the additional constraint that none of the
    columns can have a NULL value". -/
def primaryKeyWf (t : Table) : Bool :=
  match t.pk with
  | none => true
  | some k => !k.isEmpty && t.candKeys.contains k && t.rows.all (fun r => noNULLs r k)

/-- [8] "no two rows in the table have values for the <unique column list> which are all
    equivalent (by the SQL = operator)": two rows are in conflict when all key cells are
    non-NULL and equivalent (SQL: NULLs are never equal, so rows with a NULL in the key do not
    conflict). -/
def keyUnique (P : Params) (t : Table) (k : CandidateKey) : Bool :=
  (idx t.rows).all fun (i, r) => (idx t.rows).all fun (j, r') =>
    i == j || !(k.all fun c =>
      match value r c, value r' c, datatype t.columns c with
      | .val x, .val y, some d => P.sqlEq d x y
      | _, _, _ => false)

/-- [6] "A foreign key constrains the values of a <column name list> to be equivalent (by
    the SQL = operator) to the values of a <unique column list> in some row of the referenced
    table": the referenced table exists, the referenced columns form a candidate key (or the
    primary key) of it, both lists have the same length, and every row of `t` with no NULL in
    the foreign key has a referenced row. -/
def foreignKeyWf (P : Params) (db : Database) (t : Table) (fk : ForeignKey) : Bool :=
  match findTable db fk.refTable with
  | none => false
  | some t2 =>
      !fk.cols.isEmpty && fk.cols.length == fk.refCols.length &&
      fk.cols.all (fun c => (datatype t.columns c).isSome) &&
      fk.refCols.all (fun c => (datatype t2.columns c).isSome) &&
      (t2.candKeys.contains fk.refCols || t2.pk == some fk.refCols) &&
      t.rows.all (fun r => !noNULLs r fk.cols || !(dereference P db t fk r).isEmpty)

/-- Well-formedness of one table of a database (A.2.1 [2], [4], [7], [8]). -/
def tableWf (P : Params) (db : Database) (t : Table) : Bool :=
  Nodup' (t.columns.map Prod.fst) &&
  t.rows.all (rowWf t) &&
  t.candKeys.all (fun k => k.all (fun c => (datatype t.columns c).isSome)) &&
  primaryKeyWf t &&
  t.candKeys.all (keyUnique P t) &&
  (match t.pk with | some k => keyUnique P t k | none => true) &&
  t.fks.all (foreignKeyWf P db t)

/-- Well-formedness of a database: "a name uniquely defining this table in the database"
    and every table well-formed. -/
def databaseWf (P : Params) (db : Database) : Bool :=
  Nodup' (db.map Table.name) && db.all (tableWf P db)

/-! ## A.4 Denotational semantics

  Appendix A.4 is published in two syntaxes that differ.  `ASyntax` collects the
  differences:
  * `lexicalsOnly`: [44] first syntax ranges over `c ∈ lexicals(r)` (second syntax:
    "A ≠ Null ∧ [A] ∉ R.ForeignKeys(T)"), so literal triples for columns that are unary
    foreign keys are dropped; both syntaxes do this;
  * `pkGuard`: [44] second syntax adds "As ≠ R.PrimaryKey" to the reference triples;
  * `refFirst`: [40] first syntax builds the reference property IRI as table `/ref-`
    from-columns `;` referenced table `;` to-columns; the second syntax (and Section 3)
    builds it as table `#ref-` from-columns. -/
structure ASyntax where
  lexicalsOnly : Bool
  pkGuard : Bool
  refFirst : Bool

/-- A.4 as in the first syntax ([37]-[47], blocks with `⟦r⟧φrow`). -/
def ASyntax.first : ASyntax := ⟨true, false, true⟩
/-- A.4 as in the second syntax (`row_graph(T, R)`, `reference_property_IRI(R, As)`). -/
def ASyntax.second : ASyntax := ⟨true, true, false⟩
/-- A.4 with every difference to Section 3 removed (used for the agreement theorem). -/
def ASyntax.plain : ASyntax := ⟨false, false, false⟩

/-- How "a BlankNode unique to r" of A [37] is read: unique to the row OCCURRENCE in the
    multiset body (`occurrence`: the same blank nodes as Section 3), or unique to the row
    VALUE `r : Row` (`value`: equal rows get the same blank node, also across tables). -/
inductive BNodeReading where
  | occurrence
  | value
  deriving DecidableEq, Repr

/-- A.4 [37] `φ : ∀ db:Database, ∀ r:Row, r ∈ db → IRI | BlankNode` "if primaryKey(table(r))
    ≠ ∅ then ue(tablename(table(r))) + '/' + ue(c0) + '=' + ue(canon(r, c0)) + ';' + ⋯ + ';'
    + ue(cn-1) + '=' + ue(canon(r, cn-1)) else a BlankNode unique to r".  The table and the
    position of the row are passed in because `table(r)` is not a function (A.2.2 [21]). -/
def phi (P : Params) (rd : BNodeReading) (t : Table) (k : Nat) (r : Row) : Subject :=
  match t.pk, rd with
  | none, .value => .bnode (.val r)
  | _, _ => rowNode P t k r

/-- A.4 [38] `⟦t⟧tableIRI = ue(tablename(t))`. -/
def tableIRIA (P : Params) (t : Table) : Iri := .rel (P.ue (tablename t))

/-- A.4 [39] `⟦r, c⟧litcol = ue(tablename(table(r))) + '#' + ue(c)`. -/
def litcol (P : Params) (t : Table) (c : ColumnName) : Iri := .rel (P.ue (tablename t) ++ "#" ++ P.ue c)

/-- A.4 [40] `⟦r, fk⟧refcol`.  First syntax: "let(from*, reftable, to*) = fk in
    ue(tablename(table(r))) + '/ref-' + ue(from0) + ';' + ⋯ + ';' + ue(fromn-1);' +
    ue(reftable) + ';' + ue(to0) + ';' + ⋯ + ';' + ue(ton-1)" (the stray `;'` after the last
    from-column is read as the separator before the referenced table).  Second syntax:
    `reference_property_IRI(R, As) = IRI(UE(R.name) + "#ref-" + join(';', UE(A.name)))`. -/
def refcol (P : Params) (refFirst : Bool) (t : Table) (fk : ForeignKey) : Iri :=
  if refFirst then
    .rel (P.ue (tablename t) ++ "/ref-" ++
      ";".intercalate (fk.cols.map P.ue ++ [P.ue fk.refTable] ++ fk.refCols.map P.ue))
  else
    .rel (P.ue (tablename t) ++ "#ref-" ++ ";".intercalate (fk.cols.map P.ue))

/-- A.4 [45] `⟦r⟧type = let s = φ(r) in let t = table(r) in let o = ⟦t⟧tableIRI in
    { (s, rdf:type, o) }`. -/
def typeA (P : Params) (rd : BNodeReading) (t : Table) (k : Nat) (r : Row) : List Triple :=
  [⟨phi P rd t k r, rdfType, .iri (tableIRIA P t)⟩]

/-- A.4 [46] `⟦r, c⟧lex`: "if v is NULL then ∅ else let o = natural RDF literal(v, d) in
    { (s, p, o) }". -/
def lexA (P : Params) (rd : BNodeReading) (t : Table) (k : Nat) (r : Row) (c : ColumnName) :
    List Triple :=
  match naturalLiteral P t r c with
  | none => []
  | some o => [⟨phi P rd t k r, litcol P t c, .lit o⟩]

/-- A.4 [47] `⟦r, fk⟧ref = let s = φ(r) in let targetSpec = dereference(r, fk) in
    let p = ⟦table(r), fk⟧refcol in let o = φ(row(targetSpec)) in (s, p, o)`. -/
def refA (P : Params) (sx : ASyntax) (rd : BNodeReading) (db : Database) (t : Table) (k : Nat)
    (r : Row) (fk : ForeignKey) : List Triple :=
  (dereference P db t fk r).map fun (t2, k2, r2) =>
    ⟨phi P rd t k r, refcol P sx.refFirst t fk, (phi P rd t2 k2 r2).toObject⟩

/-- A.4 [44] `⟦r⟧row = let s = φ(r) in { ⟦r⟧type } ∪ ⋃ { ⟦r, c⟧lex | value(r, c) ≠ NULL |
    c ∈ lexicals(r) } ∪ ⋃ { ⟦r, fk⟧ref | noNULLs(r, fk) | fk ∈ foreignKeys(table(r)) }`, and
    in the second syntax `row_graph(T, R)` with the extra guard `As ≠ R.PrimaryKey`. -/
def rowA (P : Params) (sx : ASyntax) (rd : BNodeReading) (db : Database) (t : Table) (k : Nat)
    (r : Row) : Graph :=
  typeA P rd t k r ++
  ((if sx.lexicalsOnly then lexicals t else t.columns.map Prod.fst).flatMap
      fun c => lexA P rd t k r c) ++
  (t.fks.flatMap fun fk =>
    if noNULLs r fk.cols && !(sx.pkGuard && t.pk == some fk.cols) then refA P sx rd db t k r fk
    else [])

/-- A.4 [42] `⟦t⟧table = { triple | triple ∈ ⟦r⟧row | r ∈ body(t) }`. -/
def tableA (P : Params) (sx : ASyntax) (rd : BNodeReading) (db : Database) (t : Table) : Graph :=
  (idx (body t)).flatMap fun (k, r) => rowA P sx rd db t k r

/-- A.4 [41] `⟦db⟧database = { triple | triple ∈ ⟦t⟧table | t ∈ db }`. -/
def databaseA (P : Params) (sx : ASyntax) (rd : BNodeReading) (db : Database) : Graph :=
  db.flatMap (tableA P sx rd db)

theorem rowA_plain_lex (P : Params) (t : Table) (k : Nat) (r : Row)
    (l : List (ColumnName × Datatype)) :
    (l.map Prod.fst).flatMap (fun c => lexA P .occurrence t k r c) =
    l.filterMap (fun (c, _) => literalTriple P t k r c) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨c, d⟩ := x
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, ih]
    unfold lexA literalTriple phi literalPropertyIRI litcol tablename
    cases hp : naturalLiteral P t r c <;> cases hq : t.pk <;> simp [Option.map, rowNode, hq]

theorem rowA_plain_ref (P : Params) (db : Database) (t : Table) (k : Nat) (r : Row)
    (fk : ForeignKey) :
    refA P ⟨false, false, false⟩ .occurrence db t k r fk = referenceTriples P db t k r fk := by
  unfold refA referenceTriples phi refcol referencePropertyIRI tablename
  congr 1
  funext x
  cases hq : t.pk <;> cases hq2 : x.1.pk <;> simp [rowNode, hq, hq2]

/-- Row-level agreement of A.4 `plain` with the Section 3 row graph (as sets of triples). -/
theorem rowA_plain (P : Params) (db : Database) (t : Table) (k : Nat) (r : Row) :
    GraphEq (rowA P ASyntax.plain .occurrence db t k r) (rowGraph P db t k r) := by
  intro x
  have h1 : rowA P ASyntax.plain .occurrence db t k r =
      typeA P .occurrence t k r ++
      t.columns.filterMap (fun (c, _) => literalTriple P t k r c) ++
      (t.fks.flatMap fun fk =>
        if noNULLs r fk.cols then referenceTriples P db t k r fk else []) := by
    unfold rowA ASyntax.plain
    simp only [Bool.false_and, Bool.not_false, Bool.and_true, ite_false, Bool.false_eq_true,
      rowA_plain_lex, rowA_plain_ref]
  have h2 : typeA P .occurrence t k r = [rowTypeTriple P t k r] := by
    unfold typeA rowTypeTriple phi tableIRIA tableIRI tablename
    cases hq : t.pk <;> simp [rowNode, hq]
  rw [h1, h2]
  unfold rowGraph
  simp only [List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)
  · rintro ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

/-- **Agreement of Appendix A with Section 3** when Appendix A is read with row-occurrence
    blank nodes and without the `lexicals` restriction and the primary-key guard: the
    denotational semantics (A.4 `plain`) yields exactly the triples of the Section 3 direct
    graph.  (With the restrictions as published the two differ: see `lexicals_drops_literal`.) -/
theorem databaseA_plain_eq_directGraph (P : Params) (db : Database) :
    GraphEq (databaseA P ASyntax.plain .occurrence db) (directGraph P db) := by
  intro x
  unfold databaseA directGraph tableA tableGraph body
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨t, ht, p, hp, hx⟩
    exact ⟨t, ht, p, hp, (rowA_plain P db t p.1 p.2 x).1 hx⟩
  · rintro ⟨t, ht, p, hp, hx⟩
    exact ⟨t, ht, p, hp, (rowA_plain P db t p.1 p.2 x).2 hx⟩

/-! ## Appendix B. Direct Mapping as Rules (Datalog)

  "The left hand side of each rule is the RDF Triple output. The right hand side of each rule
  consists of a sequence of predicates from the relational database and built-in predicates."
  The database predicates `r(X1, ..., Xm)` hold for the rows of table `r`, the variables
  taking the cells in the column order of the schema (`rowValues`).  The built-in predicates
  are functions here (each "generates" one output). -/

/-- The values `[X1, ..., Xm]` of a row, in the column order of the table: the arguments of
    the Datalog atom `r(X1, ..., Xm)`. -/
def rowValues (t : Table) (r : Row) : List CellValue := t.columns.map fun (c, _) => value r c

/-- Built-in `card(r, l, k)`: "Given a table name r without a primary key and the list l of
    values [v1, ..., vn] for a row of table r, it returns in k the multiplicity of l in r
    (that is, k is the number of times row l appears in r)". -/
def card (t : Table) (l : List CellValue) : Nat := (t.rows.filter fun r => rowValues t r == l).length

/- Built-in `n ≤ m` is the usual order on positive integers: `Nat.le` (used inline below). -/

/-- Built-in `nonNull(v)`: "Given a value v, it holds if v is not null". -/
def nonNull (v : CellValue) : Prop := v ≠ .null

instance (v : CellValue) : Decidable (nonNull v) := inferInstanceAs (Decidable (v ≠ .null))

/-- Built-in `generateTableIRI(r, i)`: "Given a table name r, it generates the table IRI i of
    r". -/
def generateTableIRI (P : Params) (r : TableName) : Iri := .rel (P.ue r)

/-- Built-in `generateLiteralPropertyIRI(r, a, i)`: "Given a table name r and an attribute
    name a, it generates the literal property IRI i for a". -/
def generateLiteralPropertyIRI (P : Params) (r : TableName) (a : ColumnName) : Iri :=
  .rel (P.ue r ++ "#" ++ P.ue a)

/-- Built-in `generateReferencePropertyIRI(r, l, i)`: "Given a table name r and a non-empty
    list of columns l, it generates the reference property IRI i for l". -/
def generateReferencePropertyIRI (P : Params) (r : TableName) (l : List ColumnName) : Iri :=
  .rel (P.ue r ++ "#ref-" ++ ";".intercalate (l.map P.ue))

/-- Built-in `generateRowIRI(r, l1, l2, i)`: "Given a table name r, a non-empty list l1 of
    columns and a non-empty list l2 of values (for the columns in l1), it generates the row
    node (or Row IRI) i for the given row".  The canonical lexical form of a value depends on
    the datatype of its column, which is found in the schema of table `r` (the built-in is not
    given the datatype; it has to see the schema): hence `db` and the `Option` result. -/
def generateRowIRI (P : Params) (db : Database) (r : TableName) (l1 : List ColumnName)
    (l2 : List CellValue) : Option Iri :=
  match findTable db r with
  | none => none
  | some t =>
      some (.rel (P.ue r ++ "/" ++
        ";".intercalate ((l1.zip l2).map fun (a, v) => P.ue a ++ "=" ++ P.ue (canonCell P t a v))))

/-- Built-in `generateRowBlankNode(r, l, n, i)`: "Given a table name r without a primary key,
    a list l of values for a row of table r and a positive integer n, it generates the row
    node i for the n-th occurrence of row l in r (which is a Blank Node in this case)". -/
def generateRowBlankNode (r : TableName) (l : List CellValue) (n : Nat) : BNode := .occ r l n

/-- Built-in `generateTypedLiteral(u, a, r, v)`: "Given a value u, an attribute name a and a
    table name r, it generates an R2RML natural RDF literal v representation of the column
    value u, given the type of a in r". -/
def generateTypedLiteral (P : Params) (db : Database) (u : CellValue) (a : ColumnName)
    (r : TableName) : Option Literal :=
  match findTable db r, u with
  | some t, .val x => (datatype t.columns a).map fun d => P.natural d x
  | _, _ => none

/-- The preconditions that Appendix B states for its rules: B.1.1 "[ap1, ..., apn] is the
    primary key of r, where 1 ≤ n ≤ m and 1 ≤ p1 < ... < pn ≤ m" (the primary key lists
    columns of the table in strictly increasing column position, and is non-empty), and B.3
    "the foreign key indicates that the columns as1, ..., asn of r1 reference the columns
    ct1, ..., ctn of r2, where ... (3) n ≥ 1". -/
def BAssumptions (db : Database) : Prop :=
  ∀ t ∈ db,
    (∀ pk, t.pk = some pk →
      pk ≠ [] ∧ ∃ ps : List Nat,
        (∀ i j, i < j → j < ps.length → ps[i]! < ps[j]!) ∧
        ps.map (fun p => (t.columns[p]?).map Prod.fst) = pk.map some) ∧
    (∀ fk ∈ t.fks, fk.cols ≠ [] ∧ fk.cols.length = fk.refCols.length)

/-- Appendix B as an inductive derivability relation: `BDerives P db tr` iff the triple `tr`
    is derived by one of the rules B.1.1, B.1.2, B.2.1, B.2.2, B.3.1-B.3.4.  The Datalog atom
    `r(X1, ..., Xm)` is "`r` is a row of table `t` of `db`"; `Xj` is `value r (j-th column)`.
    MODELLING NOTE on B.2.2 (see the coverage file, Observations): as printed the rule uses
    the variable `V` both for the occurrence number (`V ≤ U`, `generateRowBlankNode(.., V, S)`)
    and for the generated literal (`generateTypedLiteral(Xj, "aj", "r", V)`); we use two
    variables (`V` and `W`), the only reading under which the rule can produce a triple. -/
inductive BDerives (P : Params) (db : Database) : Triple → Prop where
  /-- B.1.1 "Triple(S, "rdf:type", O) ← r(X1, ..., Xm), generateRowIRI("r", ["ap1", ...,
      "apn"], [Xp1, ..., Xpn], S), generateTableIRI("r", O)". -/
  | rowTypePK (t : Table) (ht : t ∈ db) (r : Row) (hr : r ∈ t.rows) (pk : PrimaryKey)
      (hpk : t.pk = some pk) (S : Iri)
      (hS : generateRowIRI P db t.name pk (pk.map (value r)) = some S) :
      BDerives P db ⟨.iri S, rdfType, .iri (generateTableIRI P t.name)⟩
  /-- B.1.2 "Triple(S, "rdf:type", O) ← r(X1, ..., Xm), card("r", [X1, ..., Xm], U), V ≤ U,
      generateRowBlankNode("r", [X1, ..., Xm], V, S), generateTableIRI("r", O)". -/
  | rowTypeNoPK (t : Table) (ht : t ∈ db) (hpk : t.pk = none) (r : Row) (hr : r ∈ t.rows)
      (U V : Nat) (hU : card t (rowValues t r) = U) (hV1 : 1 ≤ V) (hV : V ≤ U) :
      BDerives P db ⟨.bnode (generateRowBlankNode t.name (rowValues t r) V), rdfType,
        .iri (generateTableIRI P t.name)⟩
  /-- B.2.1 "Triple(S, P, V) ← r(X1, ..., Xm), nonNull(Xj), generateRowIRI("r", ["ap1", ...,
      "apn"], [Xp1, ..., Xpn], S), generateLiteralPropertyIRI("r", "aj", P),
      generateTypedLiteral(Xj, "aj", "r", V)". -/
  | literalPK (t : Table) (ht : t ∈ db) (r : Row) (hr : r ∈ t.rows) (pk : PrimaryKey)
      (hpk : t.pk = some pk) (a : ColumnName) (ha : a ∈ t.columns.map Prod.fst)
      (hn : nonNull (value r a)) (S : Iri)
      (hS : generateRowIRI P db t.name pk (pk.map (value r)) = some S) (V : Literal)
      (hV : generateTypedLiteral P db (value r a) a t.name = some V) :
      BDerives P db ⟨.iri S, generateLiteralPropertyIRI P t.name a, .lit V⟩
  /-- B.2.2 "Triple(S, P, V) ← r(X1, ..., Xm), nonNull(Xj), card("r", [X1, ..., Xm], U),
      V ≤ U, generateRowBlankNode("r", [X1, ..., Xm], V, S), generateLiteralPropertyIRI("r",
      "aj", P), generateTypedLiteral(Xj, "aj", "r", V)" (the occurrence variable is `N`). -/
  | literalNoPK (t : Table) (ht : t ∈ db) (hpk : t.pk = none) (r : Row) (hr : r ∈ t.rows)
      (a : ColumnName) (ha : a ∈ t.columns.map Prod.fst) (hn : nonNull (value r a))
      (U N : Nat) (hU : card t (rowValues t r) = U) (hN1 : 1 ≤ N) (hN : N ≤ U)
      (V : Literal) (hV : generateTypedLiteral P db (value r a) a t.name = some V) :
      BDerives P db ⟨.bnode (generateRowBlankNode t.name (rowValues t r) N),
        generateLiteralPropertyIRI P t.name a, .lit V⟩
  /-- B.3.1 (r1 has a primary key, r2 has a primary key): "Triple(S, P, O) ← r1(X1, ..., Xi),
      generateRowIRI("r1", ["ap1", ..., "apj"], [Xp1, ..., Xpj], S), r2(Y1, ..., Yk),
      generateRowIRI("r2", ["cq1", ..., "cqm"], [Yq1, ..., Yqm], O), nonNull(Xs1), ...,
      nonNull(Xsn), Xs1 = Yt1, ..., Xsn = Ytn, generateReferencePropertyIRI("r1", ["as1", ...,
      "asn"], P)". -/
  | refPKPK (t1 : Table) (ht1 : t1 ∈ db) (fk : ForeignKey) (hfk : fk ∈ t1.fks)
      (t2 : Table) (ht2 : t2 ∈ db) (hn2 : t2.name = fk.refTable)
      (r1 : Row) (hr1 : r1 ∈ t1.rows) (r2 : Row) (hr2 : r2 ∈ t2.rows)
      (pk1 : PrimaryKey) (hpk1 : t1.pk = some pk1) (pk2 : PrimaryKey) (hpk2 : t2.pk = some pk2)
      (S O : Iri) (hS : generateRowIRI P db t1.name pk1 (pk1.map (value r1)) = some S)
      (hO : generateRowIRI P db t2.name pk2 (pk2.map (value r2)) = some O)
      (hnn : ∀ c ∈ fk.cols, nonNull (value r1 c)) (heq : derefMatch P t1 fk r1 r2 = true) :
      BDerives P db ⟨.iri S, generateReferencePropertyIRI P t1.name fk.cols, .iri O⟩
  /-- B.3.2 (r1 has a primary key, r2 does not): the object is
      `generateRowBlankNode("r2", [Y1, ..., Yk], V, O)` with `card("r2", [Y1, ..., Yk], U)`,
      `V ≤ U`. -/
  | refPKNoPK (t1 : Table) (ht1 : t1 ∈ db) (fk : ForeignKey) (hfk : fk ∈ t1.fks)
      (t2 : Table) (ht2 : t2 ∈ db) (hn2 : t2.name = fk.refTable)
      (r1 : Row) (hr1 : r1 ∈ t1.rows) (r2 : Row) (hr2 : r2 ∈ t2.rows)
      (pk1 : PrimaryKey) (hpk1 : t1.pk = some pk1) (hpk2 : t2.pk = none)
      (S : Iri) (hS : generateRowIRI P db t1.name pk1 (pk1.map (value r1)) = some S)
      (U V : Nat) (hU : card t2 (rowValues t2 r2) = U) (hV1 : 1 ≤ V) (hV : V ≤ U)
      (hnn : ∀ c ∈ fk.cols, nonNull (value r1 c)) (heq : derefMatch P t1 fk r1 r2 = true) :
      BDerives P db ⟨.iri S, generateReferencePropertyIRI P t1.name fk.cols,
        .bnode (generateRowBlankNode t2.name (rowValues t2 r2) V)⟩
  /-- B.3.3 (r1 has no primary key, r2 has one). -/
  | refNoPKPK (t1 : Table) (ht1 : t1 ∈ db) (fk : ForeignKey) (hfk : fk ∈ t1.fks)
      (t2 : Table) (ht2 : t2 ∈ db) (hn2 : t2.name = fk.refTable)
      (r1 : Row) (hr1 : r1 ∈ t1.rows) (r2 : Row) (hr2 : r2 ∈ t2.rows)
      (hpk1 : t1.pk = none) (U V : Nat) (hU : card t1 (rowValues t1 r1) = U)
      (hV1 : 1 ≤ V) (hV : V ≤ U) (pk2 : PrimaryKey) (hpk2 : t2.pk = some pk2)
      (O : Iri) (hO : generateRowIRI P db t2.name pk2 (pk2.map (value r2)) = some O)
      (hnn : ∀ c ∈ fk.cols, nonNull (value r1 c)) (heq : derefMatch P t1 fk r1 r2 = true) :
      BDerives P db ⟨.bnode (generateRowBlankNode t1.name (rowValues t1 r1) V),
        generateReferencePropertyIRI P t1.name fk.cols, .iri O⟩
  /-- B.3.4 (neither has a primary key). -/
  | refNoPKNoPK (t1 : Table) (ht1 : t1 ∈ db) (fk : ForeignKey) (hfk : fk ∈ t1.fks)
      (t2 : Table) (ht2 : t2 ∈ db) (hn2 : t2.name = fk.refTable)
      (r1 : Row) (hr1 : r1 ∈ t1.rows) (r2 : Row) (hr2 : r2 ∈ t2.rows)
      (hpk1 : t1.pk = none) (U1 V1 : Nat) (hU1 : card t1 (rowValues t1 r1) = U1)
      (hV11 : 1 ≤ V1) (hV1 : V1 ≤ U1) (hpk2 : t2.pk = none)
      (U2 V2 : Nat) (hU2 : card t2 (rowValues t2 r2) = U2) (hV21 : 1 ≤ V2) (hV2 : V2 ≤ U2)
      (hnn : ∀ c ∈ fk.cols, nonNull (value r1 c)) (heq : derefMatch P t1 fk r1 r2 = true) :
      BDerives P db ⟨.bnode (generateRowBlankNode t1.name (rowValues t1 r1) V1),
        generateReferencePropertyIRI P t1.name fk.cols,
        .bnode (generateRowBlankNode t2.name (rowValues t2 r2) V2)⟩

/-! ### An evaluator for the rules

  Datalog atoms are sets: equal rows of a table give one atom `r(X1, ..., Xm)`, and the
  multiplicity is recovered by `card` and the index `V`.  `distinctRows` keeps one row per
  value list; `occurrences` pairs it with `V = 1..card` for a table without primary key. -/

/-- One row for each distinct value list. -/
def distinctRows (t : Table) : List Row :=
  (idx t.rows).filterMap fun (i, r) =>
    if (t.rows.take i).any (fun r' => rowValues t r' == rowValues t r) then none else some r

/-- The rows of a table as Datalog sees them, with the occurrence number `V` (1-based for a
    table without primary key; 0, unused, for a table with one). -/
def occurrences (t : Table) : List (Row × Nat) :=
  match t.pk with
  | some _ => (distinctRows t).map fun r => (r, 0)
  | none => (distinctRows t).flatMap fun r =>
      (List.range (card t (rowValues t r))).map fun v => (r, v + 1)

/-- The row node generated by `generateRowIRI` or `generateRowBlankNode` for an occurrence. -/
def nodeB (P : Params) (db : Database) (t : Table) (r : Row) (v : Nat) : Option Subject :=
  match t.pk with
  | some pk => (generateRowIRI P db t.name pk (pk.map (value r))).map .iri
  | none => some (.bnode (generateRowBlankNode t.name (rowValues t r) v))

/-- All triples derived by the rules of Appendix B (B.1, B.2, B.3 in this order) for the
    database `db`. -/
def directGraphB (P : Params) (db : Database) : Graph :=
  let typeTs := db.flatMap fun t => (occurrences t).filterMap fun (r, v) =>
    (nodeB P db t r v).map fun S => ⟨S, rdfType, .iri (generateTableIRI P t.name)⟩
  let litTs := db.flatMap fun t => (occurrences t).flatMap fun (r, v) =>
    match nodeB P db t r v with
    | none => []
    | some S => (t.columns.map Prod.fst).filterMap fun a =>
        if value r a != .null then
          (generateTypedLiteral P db (value r a) a t.name).map fun l =>
            ⟨S, generateLiteralPropertyIRI P t.name a, .lit l⟩
        else none
  let refTs := db.flatMap fun t1 => t1.fks.flatMap fun fk =>
    match findTable db fk.refTable with
    | none => []
    | some t2 => (occurrences t1).flatMap fun (r1, v1) =>
        if noNULLs r1 fk.cols then
          (occurrences t2).filterMap fun (r2, v2) =>
            if derefMatch P t1 fk r1 r2 then
              match nodeB P db t1 r1 v1, nodeB P db t2 r2 v2 with
              | some S, some O =>
                  some ⟨S, generateReferencePropertyIRI P t1.name fk.cols, O.toObject⟩
              | _, _ => none
            else none
        else []
  typeTs ++ litTs ++ refTs

/-- Appendix B names a blank node by (table, value list, occurrence number); Section 3 and
    Appendix A by (table, position of the row in the body).  This is the renaming from the
    first to the second: the n-th (1-based) row of the body with the given value list. -/
def bnodeToPos (db : Database) : BNode → BNode
  | .occ r l n =>
      match findTable db r with
      | none => .occ r l n
      | some t =>
          match ((idx t.rows).filter (fun (_, row) => rowValues t row == l))[n - 1]? with
          | some (k, _) => .pos r k
          | none => .occ r l n
  | b => b

def renameSubject (f : BNode → BNode) : Subject → Subject
  | .bnode b => .bnode (f b)
  | s => s

def renameObject (f : BNode → BNode) : Object → Object
  | .bnode b => .bnode (f b)
  | o => o

/-- Rename the blank nodes of a graph. -/
def renameGraph (f : BNode → BNode) (g : Graph) : Graph :=
  g.map fun t => ⟨renameSubject f t.s, t.p, renameObject f t.o⟩

/-! ## A sample instance of the parameters

  A concrete `Params` so that the examples of the document can be executed.  It is one
  possible instance, written for ASCII identifiers:
  * `ueR2RML`: R2RML 7.3 "IRI-safe version": every ASCII character that is not in
    `iunreserved` (ALPHA, DIGIT, '-', '.', '_', '~') is replaced by '%' and the two
    hexadecimal digits of its code; non-ASCII characters are left unchanged (they are
    `ucschar` in `iunreserved`, apart from a few ranges that are not modelled);
  * `naturalDefault`: R2RML 10.2 "Natural Mapping of SQL Values", with the lexical form of
    the SQL value used unchanged as its canonical lexical form (the values of the examples
    are already canonical): INT gives `xsd:integer`, FLOAT `xsd:double`, DATE `xsd:date`,
    TIME `xsd:time`, TIMESTAMP `xsd:dateTime`, character types a plain literal;
  * `sqlEq`: equality of lexical forms;
  * `resolve`: concatenation, which is RFC 3986 resolution for the base `http://foo.example/DB/`
    and the relative references the mapping generates (no dot segments, no leading '/'). -/

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)

/-- Characters kept by R2RML 7.3 (RFC 3987 `iunreserved`, ASCII part, plus non-ASCII). -/
def keepChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '.' || c == '_' || c == '~' || decide (128 ≤ c.toNat)

def encChar (c : Char) : List Char :=
  if keepChar c then [c] else ['%', hexDigit (c.toNat / 16), hexDigit (c.toNat % 16)]

def ueR2RML (s : String) : String := String.ofList (s.toList.flatMap encChar)

def naturalDefault : Datatype → Value → Literal
  | .INT, v => .typed v (xsd "integer")
  | .FLOAT, v => .typed v (xsd "double")
  | .DATE, v => .typed v (xsd "date")
  | .TIME, v => .typed v (xsd "time")
  | .TIMESTAMP, v => .typed v (xsd "dateTime")
  | _, v => .plain v none

/-- The sample parameters. -/
def p0 : Params where
  ue := ueR2RML
  natural := naturalDefault
  canonical := fun d x => (naturalDefault d x).lexicalForm
  sqlEq := fun _ a b => a == b
  resolve := fun base s => base ++ s

theorem hexDigit_safe : ∀ n, n < 16 → (hexDigit n).isAlphanum = true := by decide

theorem encChar_safe (c : Char) : ∀ d ∈ encChar c, IriSafeChar d := by
  intro d hd
  unfold encChar at hd
  by_cases hk : keepChar c = true
  · simp only [hk, ite_true, List.mem_singleton] at hd
    subst hd
    unfold keepChar at hk
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
    unfold IriSafeChar
    rcases hk with ((((hk | hk) | hk) | hk) | hk) | hk
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk)))))
  · have hk' : keepChar c = false := by simpa using hk
    simp only [hk', Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hd
    have h128 : c.toNat < 128 := by
      unfold keepChar at hk'
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk'
      omega
    rcases hd with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (hexDigit_safe _ (by omega))
    · exact Or.inl (hexDigit_safe _ (by omega))

/-- The sample parameters satisfy what the specification assumes of them. -/
theorem p0_assumptions : ParamsAssumptions p0 where
  ue_safe := by
    intro s c hc
    simp only [p0, ueR2RML, String.toList_ofList, List.mem_flatMap] at hc
    obtain ⟨d, _, hd⟩ := hc
    exact encChar_safe d c hd
  eq_refl := by intro d v; simp [p0]
  eq_symm := by intro d u v h; simp only [p0, beq_iff_eq] at *; exact h.symm

/-! ## Section 2: the running examples of the document

  The relational databases of Sections 2.1 to 2.5, and the direct graphs printed there.
  Blank nodes `_:a`, `_:b`, `_:c`, `_:d` of the document are the blank nodes of the rows
  `Tweets` 0 and 1 and `Projects` 0 and 1 (`BNode.pos`).  Where the printed graph disagrees
  with the Section 3 definition, the printed text is also given (`...Printed`) and the
  difference is proved; see the coverage file, Observations. -/

def v (s : String) : CellValue := .val s

def iriS (s : String) : Subject := .iri (.rel s)
def iriO (s : String) : Object := .iri (.rel s)
def intO (s : String) : Object := .lit (.typed s (xsd "integer"))
def strO (s : String) : Object := .lit (.plain s none)
def ty (s : Subject) (cls : String) : Triple := ⟨s, rdfType, iriO cls⟩
def tp (s : Subject) (p : String) (o : Object) : Triple := ⟨s, .rel p, o⟩

/-! ### 2.1 Direct Mapping Example -/

def addresses : Table :=
  { name := "Addresses", columns := [("ID", .INT), ("city", .CHAR), ("state", .CHAR)],
    candKeys := [["ID"]], pk := some ["ID"], fks := [],
    rows := [[("ID", v "18"), ("city", v "Cambridge"), ("state", v "MA")]] }

def people21 : Table :=
  { name := "People", columns := [("ID", .INT), ("fname", .CHAR), ("addr", .INT)],
    candKeys := [["ID"]], pk := some ["ID"],
    fks := [⟨["addr"], "Addresses", ["ID"]⟩],
    rows := [[("ID", v "7"), ("fname", v "Bob"), ("addr", v "18")],
             [("ID", v "8"), ("fname", v "Sue"), ("addr", .null)]] }

def db21 : Database := [addresses, people21]

def exp21 : Graph :=
  let p7 := iriS "People/ID=7"; let p8 := iriS "People/ID=8"; let a18 := iriS "Addresses/ID=18"
  [ ty p7 "People", tp p7 "People#ID" (intO "7"), tp p7 "People#fname" (strO "Bob"),
    tp p7 "People#addr" (intO "18"), tp p7 "People#ref-addr" (iriO "Addresses/ID=18"),
    ty p8 "People", tp p8 "People#ID" (intO "8"), tp p8 "People#fname" (strO "Sue"),
    ty a18 "Addresses", tp a18 "Addresses#ID" (intO "18"), tp a18 "Addresses#city" (strO "Cambridge"),
    tp a18 "Addresses#state" (strO "MA") ]

/-- Section 2.1: the direct graph printed in the document (11 triples). -/
theorem ex21_direct_graph : sameGraph (directGraph p0 db21) exp21 = true := by decide

/-! ### 2.2 Foreign keys referencing candidate keys -/

def department22 : Table :=
  { name := "Department",
    columns := [("ID", .INT), ("name", .CHAR), ("city", .CHAR), ("manager", .INT)],
    candKeys := [["ID"], ["name", "city"]], pk := some ["ID"],
    fks := [⟨["manager"], "People", ["ID"]⟩],
    rows := [[("ID", v "23"), ("name", v "accounting"), ("city", v "Cambridge"),
              ("manager", v "8")]] }

def people22 : Table :=
  { name := "People",
    columns := [("ID", .INT), ("fname", .CHAR), ("addr", .INT), ("deptName", .CHAR),
                ("deptCity", .CHAR)],
    candKeys := [["ID"]], pk := some ["ID"],
    fks := [⟨["addr"], "Addresses", ["ID"]⟩,
            ⟨["deptName", "deptCity"], "Department", ["name", "city"]⟩],
    rows := [[("ID", v "7"), ("fname", v "Bob"), ("addr", v "18"),
              ("deptName", v "accounting"), ("deptCity", v "Cambridge")],
             [("ID", v "8"), ("fname", v "Sue"), ("addr", .null), ("deptName", .null),
              ("deptCity", .null)]] }

def db22 : Database := [addresses, department22, people22]

/-- The graph printed in Section 2.2, with the object of the last triple read as
    `<People/ID=8>` (the document prints `<People#ID=8>`, see `ex22_printed_typo`). -/
def exp22 : Graph :=
  let p7 := iriS "People/ID=7"; let p8 := iriS "People/ID=8"; let a18 := iriS "Addresses/ID=18"
  let d23 := iriS "Department/ID=23"
  [ ty p7 "People", tp p7 "People#ID" (intO "7"), tp p7 "People#fname" (strO "Bob"),
    tp p7 "People#addr" (intO "18"), tp p7 "People#ref-addr" (iriO "Addresses/ID=18"),
    tp p7 "People#deptName" (strO "accounting"), tp p7 "People#deptCity" (strO "Cambridge"),
    tp p7 "People#ref-deptName;deptCity" (iriO "Department/ID=23"),
    ty p8 "People", tp p8 "People#ID" (intO "8"), tp p8 "People#fname" (strO "Sue"),
    ty a18 "Addresses", tp a18 "Addresses#ID" (intO "18"), tp a18 "Addresses#city" (strO "Cambridge"),
    tp a18 "Addresses#state" (strO "MA"),
    ty d23 "Department", tp d23 "Department#ID" (intO "23"),
    tp d23 "Department#name" (strO "accounting"), tp d23 "Department#city" (strO "Cambridge"),
    tp d23 "Department#manager" (intO "8"), tp d23 "Department#ref-manager" (iriO "People/ID=8") ]

/-- Section 2.2: the direct graph (19 triples). -/
theorem ex22_direct_graph : sameGraph (directGraph p0 db22) exp22 = true := by decide

/-- The document prints the last triple as `<Department/ID=23> <Department#ref-manager>
    <People#ID=8>`; that triple is not in the direct graph (the row node of the row of People
    with ID 8 is `<People/ID=8>`). -/
theorem ex22_printed_typo :
    tp (iriS "Department/ID=23") "Department#ref-manager" (iriO "People#ID=8") ∉ directGraph p0 db22 := by
  decide

/-! ### 2.3 Multi-column primary keys -/

def department23 : Table := { department22 with candKeys := [["name", "city"]], pk := some ["name", "city"] }

def db23 : Database := [addresses, department23, people22]

/-- Section 2.3: "the identifier for the only row in this table would be
    <Department/name=accounting;city=Cambridge>": the five printed triples, and the other
    triples of `exp22` with the identifier of the Department row replaced. -/
def exp23 : Graph :=
  let d := iriS "Department/name=accounting;city=Cambridge"
  let p7 := iriS "People/ID=7"; let p8 := iriS "People/ID=8"; let a18 := iriS "Addresses/ID=18"
  [ ty p7 "People", tp p7 "People#ID" (intO "7"), tp p7 "People#fname" (strO "Bob"),
    tp p7 "People#addr" (intO "18"), tp p7 "People#ref-addr" (iriO "Addresses/ID=18"),
    tp p7 "People#deptName" (strO "accounting"), tp p7 "People#deptCity" (strO "Cambridge"),
    tp p7 "People#ref-deptName;deptCity" (iriO "Department/name=accounting;city=Cambridge"),
    ty p8 "People", tp p8 "People#ID" (intO "8"), tp p8 "People#fname" (strO "Sue"),
    ty a18 "Addresses", tp a18 "Addresses#ID" (intO "18"), tp a18 "Addresses#city" (strO "Cambridge"),
    tp a18 "Addresses#state" (strO "MA"),
    ty d "Department", tp d "Department#ID" (intO "23"),
    tp d "Department#name" (strO "accounting"), tp d "Department#city" (strO "Cambridge"),
    tp d "Department#manager" (intO "8"), tp d "Department#ref-manager" (iriO "People/ID=8") ]

theorem ex23_direct_graph : sameGraph (directGraph p0 db23) exp23 = true := by decide

/-! ### 2.4 Empty (non-existent) primary keys -/

def tweets : Table :=
  { name := "Tweets", columns := [("tweeter", .INT), ("when", .TIMESTAMP), ("text", .CHAR)],
    candKeys := [], pk := none, fks := [⟨["tweeter"], "People", ["ID"]⟩],
    rows := [[("tweeter", v "7"), ("when", v "2010-08-30T01:33"), ("text", v "I really like lolcats.")],
             [("tweeter", v "7"), ("when", v "2010-08-30T09:01"), ("text", v "I take it back.")]] }

def db24 : Database := [addresses, department22, people22, tweets]

def bnA : Subject := .bnode (.pos "Tweets" 0)
def bnB : Subject := .bnode (.pos "Tweets" 1)

/-- The triples printed in Section 2.4, with the value of `tweeter` as `"7"^^xsd:integer`
    (the document prints the plain literal `"7"`, see `ex24_printed_plain`). -/
def expTweets : Graph :=
  [ ty bnA "Tweets", tp bnA "Tweets#tweeter" (intO "7"), tp bnA "Tweets#ref-tweeter" (iriO "People/ID=7"),
    tp bnA "Tweets#when" (.lit (.typed "2010-08-30T01:33" (xsd "dateTime"))),
    tp bnA "Tweets#text" (strO "I really like lolcats."),
    ty bnB "Tweets", tp bnB "Tweets#tweeter" (intO "7"), tp bnB "Tweets#ref-tweeter" (iriO "People/ID=7"),
    tp bnB "Tweets#when" (.lit (.typed "2010-08-30T09:01" (xsd "dateTime"))),
    tp bnB "Tweets#text" (strO "I take it back.") ]

/-- The Tweets triples exactly as printed (`_:a <Tweets#tweeter> "7"`, plain literal). -/
def expTweetsPrinted : Graph :=
  expTweets.map fun t => if t.p = .rel "Tweets#tweeter" then { t with o := strO "7" } else t

theorem ex24_tweets_graph : sameGraph (tableGraph p0 db24 tweets) expTweets = true := by decide

theorem ex24_direct_graph : sameGraph (directGraph p0 db24) (exp22 ++ expTweets) = true := by decide

/-- The printed Tweets graph is not the graph Section 3 defines: the column is INT, whose
    natural mapping is `xsd:integer` (as for `People#ID` in Section 2.1). -/
theorem ex24_printed_plain : sameGraph (tableGraph p0 db24 tweets) expTweetsPrinted = false := by decide

/-! ### 2.5 Referencing tables with empty primary keys -/

def projects : Table :=
  { name := "Projects",
    columns := [("lead", .INT), ("name", .VARCHAR), ("deptName", .VARCHAR), ("deptCity", .VARCHAR)],
    candKeys := [["lead", "name"], ["name", "deptName", "deptCity"]], pk := none,
    fks := [⟨["lead"], "People", ["ID"]⟩, ⟨["deptName", "deptCity"], "Department", ["name", "city"]⟩],
    rows := [[("lead", v "8"), ("name", v "pencil survey"), ("deptName", v "accounting"),
              ("deptCity", v "Cambridge")],
             [("lead", v "8"), ("name", v "eraser survey"), ("deptName", v "accounting"),
              ("deptCity", v "Cambridge")]] }

/-- The foreign key `("worker") → People(ID)` is declared twice in the DDL of the document;
    a database holds a set of foreign keys, so it appears once. -/
def taskAssignments : Table :=
  { name := "TaskAssignments",
    columns := [("worker", .INT), ("project", .VARCHAR), ("deptName", .VARCHAR), ("deptCity", .VARCHAR)],
    candKeys := [["worker", "project"]], pk := some ["worker", "project"],
    fks := [⟨["worker"], "People", ["ID"]⟩,
            ⟨["project", "deptName", "deptCity"], "Projects", ["name", "deptName", "deptCity"]⟩,
            ⟨["deptName", "deptCity"], "Department", ["name", "city"]⟩],
    rows := [[("worker", v "7"), ("project", v "pencil survey"), ("deptName", v "accounting"),
              ("deptCity", v "Cambridge")]] }

def db25 : Database := [addresses, department22, people22, projects, taskAssignments]

def bnC : Subject := .bnode (.pos "Projects" 0)
def bnD : Subject := .bnode (.pos "Projects" 1)

/-- The triples of Projects (`_:c`, `_:d`) as Section 3 defines them: `lead` is a foreign key
    column, so it has both a literal triple and a reference triple (the document prints only
    `_:c <Projects#lead> <People/ID=8>`; see `ex25_printed_lead`). -/
def expProjects : Graph :=
  [ ty bnC "Projects", tp bnC "Projects#lead" (intO "8"), tp bnC "Projects#ref-lead" (iriO "People/ID=8"),
    tp bnC "Projects#name" (strO "pencil survey"), tp bnC "Projects#deptName" (strO "accounting"),
    tp bnC "Projects#deptCity" (strO "Cambridge"),
    tp bnC "Projects#ref-deptName;deptCity" (iriO "Department/ID=23"),
    ty bnD "Projects", tp bnD "Projects#lead" (intO "8"), tp bnD "Projects#ref-lead" (iriO "People/ID=8"),
    tp bnD "Projects#name" (strO "eraser survey"), tp bnD "Projects#deptName" (strO "accounting"),
    tp bnD "Projects#deptCity" (strO "Cambridge"),
    tp bnD "Projects#ref-deptName;deptCity" (iriO "Department/ID=23") ]

/-- The triples of TaskAssignments, with the row IRI as Section 3 defines it (primary key
    columns separated by ';'; the document prints '.', see `ex25_printed_separator`). -/
def expTasks : Graph :=
  let s := iriS "TaskAssignments/worker=7;project=pencil%20survey"
  [ ty s "TaskAssignments", tp s "TaskAssignments#worker" (intO "7"),
    tp s "TaskAssignments#ref-worker" (iriO "People/ID=7"),
    tp s "TaskAssignments#project" (strO "pencil survey"),
    tp s "TaskAssignments#deptName" (strO "accounting"), tp s "TaskAssignments#deptCity" (strO "Cambridge"),
    tp s "TaskAssignments#ref-deptName;deptCity" (iriO "Department/ID=23"),
    tp s "TaskAssignments#ref-project;deptName;deptCity" (.bnode (.pos "Projects" 0)) ]

theorem ex25_projects_graph : sameGraph (tableGraph p0 db25 projects) expProjects = true := by decide

theorem ex25_tasks_graph : sameGraph (tableGraph p0 db25 taskAssignments) expTasks = true := by decide

/-- The printed triple `_:c <Projects#lead> <People/ID=8>` is not in the direct graph: the
    object of `Projects#lead` is the literal 8 (the reference is `Projects#ref-lead`). -/
theorem ex25_printed_lead :
    tp bnC "Projects#lead" (iriO "People/ID=8") ∉ directGraph p0 db25 := by decide

/-- The document prints the row IRI of the TaskAssignments row with '.' between the primary key
    columns; Section 3 prescribes ';'. -/
theorem ex25_printed_separator :
    ty (iriS "TaskAssignments/worker=7.project=pencil%20survey") "TaskAssignments" ∉ directGraph p0 db25 ∧
    ty (iriS "TaskAssignments/worker=7;project=pencil%20survey") "TaskAssignments" ∈ directGraph p0 db25 := by
  decide

/-! ## Checks of the data model (A.2) and of the accessor functions -/

theorem wf_db21 : databaseWf p0 db21 = true := by decide
theorem wf_db22 : databaseWf p0 db22 = true := by decide
theorem wf_db23 : databaseWf p0 db23 = true := by decide
theorem wf_db24 : databaseWf p0 db24 = true := by decide
theorem wf_db25 : databaseWf p0 db25 = true := by decide

/-- A database that violates a foreign key: Bob refers to the address 99, which does not exist. -/
def dbBadFk : Database :=
  [addresses, { people21 with rows := [[("ID", v "7"), ("fname", v "Bob"), ("addr", v "99")]] }]

theorem wf_dbBadFk : databaseWf p0 dbBadFk = false := by decide

/-- [15] `primaryKey`, [17] `unary`, [18] `lexicals` on the table People of Section 2.1. -/
theorem accessors_people21 :
    primaryKey people21 = [["ID"]] ∧ primaryKey tweets = [] ∧
    (foreignKeys people21).map unary = [true] ∧
    (foreignKeys people22).map unary = [true, false] ∧
    lexicals people21 = ["ID", "fname"] ∧ lexicals people22 = ["ID", "fname", "deptName", "deptCity"] ∧
    datatype (header people21) "fname" = some .CHAR ∧ datatype (header people21) "nope" = none ∧
    value (body people21)[0]! "addr" = v "18" ∧ value (body people21)[1]! "addr" = .null := by
  decide

/-- [23] `dereference`: the row of People with ID 7 refers by `addr` to the only row of
    Addresses, and by `(deptName, deptCity)` to the row of Department with ID 23. -/
theorem dereference_example :
    (dereference p0 db22 people22 (people22.fks[0]!) (people22.rows[0]!)).map (fun x => x.2.1) = [0] ∧
    (dereference p0 db22 people22 (people22.fks[1]!) (people22.rows[0]!)).map (fun x => x.1.name) =
      ["Department"] ∧
    (dereference p0 db22 people22 (people22.fks[1]!) (people22.rows[1]!)) = [] := by
  decide

theorem isDereference_example :
    IsDereference p0 db22 people22 (people22.fks[0]!) (people22.rows[0]!) (addresses.rows[0]!) := by
  refine ⟨addresses, by decide, rfl, by decide, by decide⟩

/-! ## Section 3 building blocks on the examples -/

/-- "Definition row node", "table IRI", "literal property IRI", "reference property IRI". -/
theorem section3_definitions :
    rowNode p0 people21 0 (people21.rows[0]!) = iriS "People/ID=7" ∧
    rowNode p0 tweets 1 (tweets.rows[1]!) = bnB ∧
    rowNode p0 taskAssignments 0 (taskAssignments.rows[0]!) =
      iriS "TaskAssignments/worker=7;project=pencil%20survey" ∧
    rowNode p0 department23 0 (department23.rows[0]!) =
      iriS "Department/name=accounting;city=Cambridge" ∧
    tableIRI p0 people21 = .rel "People" ∧
    literalPropertyIRI p0 people21 "fname" = .rel "People#fname" ∧
    referencePropertyIRI p0 people22 (people22.fks[1]!) = .rel "People#ref-deptName;deptCity" := by
  decide

/-- Percent-encoding of identifiers (R2RML 7.3, sample instance): "pencil survey" becomes
    "pencil%20survey", and the punctuation used by the mapping inside a name is escaped. -/
theorem percent_encoding_examples :
    ueR2RML "pencil survey" = "pencil%20survey" ∧ ueR2RML "a/b;c=d#e" = "a%2Fb%3Bc%3Dd%23e" ∧
    ueR2RML "A_17.1-2~x" = "A_17.1-2~x" := by decide

/-- Section 2: relative IRIs are resolved against a base IRI.  With base
    `http://foo.example/DB/` the graph of Section 2.1 has the IRIs of the document, and every
    IRI is absolute. -/
theorem ex21_resolved :
    (resolveGraph p0 "http://foo.example/DB/" (directGraph p0 db21)).all
      (fun t => match t.s, t.p, t.o with
        | .iri (.abs _), .abs _, .iri (.abs _) => true
        | .iri (.abs _), .abs _, .lit _ => true
        | _, _, _ => false) = true ∧
    (⟨.iri (.abs "http://foo.example/DB/People/ID=7"), .abs "http://foo.example/DB/People#ref-addr",
      .iri (.abs "http://foo.example/DB/Addresses/ID=18")⟩ : Triple) ∈
      resolveGraph p0 "http://foo.example/DB/" (directGraph p0 db21) := by
  decide

/-! ## Appendix A against Section 3 -/

/-- Appendix A.4 with the `plain` reading agrees with Section 3 on all five examples (an
    instance of `databaseA_plain_eq_directGraph`). -/
theorem exA_plain_agree (db : Database) :
    GraphEq (databaseA p0 ASyntax.plain .occurrence db) (directGraph p0 db) :=
  databaseA_plain_eq_directGraph p0 db

/-- [40] first syntax: the reference property IRI of the foreign key `addr` of People is
    `People/ref-addr;Addresses;ID`, not the `People#ref-addr` of Section 3. -/
theorem refcol_first_syntax :
    refcol p0 true people21 (people21.fks[0]!) = .rel "People/ref-addr;Addresses;ID" ∧
    refcol p0 false people21 (people21.fks[0]!) = referencePropertyIRI p0 people21 (people21.fks[0]!) ∧
    refcol p0 true people21 (people21.fks[0]!) ≠ referencePropertyIRI p0 people21 (people21.fks[0]!) := by
  decide

/-- Appendix A as published ([18] `lexicals`, both syntaxes of [44]) omits the literal triple
    of a column that is a unary foreign key: `<People/ID=7> <People#addr> 18` is in the
    Section 3 direct graph of Section 2.1, and in the document's own Section 2.1 graph, but
    not in `⟦db⟧database`.  This restates RDFMODEL-2 of the earlier audit against this
    translation. -/
theorem lexicals_drops_literal :
    tp (iriS "People/ID=7") "People#addr" (intO "18") ∈ directGraph p0 db21 ∧
    tp (iriS "People/ID=7") "People#addr" (intO "18") ∈ exp21 ∧
    tp (iriS "People/ID=7") "People#addr" (intO "18") ∉ databaseA p0 ASyntax.first .occurrence db21 ∧
    tp (iriS "People/ID=7") "People#addr" (intO "18") ∉ databaseA p0 ASyntax.second .occurrence db21 := by
  decide

/-- A table whose primary key is also a foreign key. -/
def ext : Table :=
  { name := "Ext", columns := [("id", .INT)], candKeys := [["id"]], pk := some ["id"],
    fks := [⟨["id"], "Addresses", ["ID"]⟩], rows := [[("id", v "18")]] }

def dbExt : Database := [addresses, ext]

/-- The second syntax of [44] adds "As ≠ R.PrimaryKey" to the reference triples: the reference
    triple of a primary key that is a foreign key is dropped by the second syntax, kept by
    the first, and present in Section 3. -/
theorem pkguard_drops_reference :
    ⟨iriS "Ext/id=18", .rel "Ext#ref-id", iriO "Addresses/ID=18"⟩ ∈ directGraph p0 dbExt ∧
    (⟨iriS "Ext/id=18", .rel "Ext/ref-id;Addresses;ID", iriO "Addresses/ID=18"⟩ : Triple) ∈
      databaseA p0 ASyntax.first .occurrence dbExt ∧
    ⟨iriS "Ext/id=18", .rel "Ext#ref-id", iriO "Addresses/ID=18"⟩ ∉
      databaseA p0 ASyntax.second .occurrence dbExt := by
  decide

/-! ### Blank nodes: "a BlankNode unique to r" (RDFMODEL-1 of the earlier audit) -/

/-- The blank nodes of a graph. -/
def blankNodes (g : Graph) : List BNode :=
  dedupList (g.flatMap fun t =>
    (match t.s with | .bnode b => [b] | _ => []) ++ (match t.o with | .bnode b => [b] | _ => []))

def tabNoPk (n : String) (rows : List Row) : Table :=
  { name := n, columns := [("a", .INT)], candKeys := [], pk := none, fks := [], rows := rows }

/-- Two tables without primary key that contain the equal row (a = 1). -/
def dbTwoTables : Database := [tabNoPk "T" [[("a", v "1")]], tabNoPk "U" [[("a", v "1")]]]
/-- One table without primary key containing the row (a = 1) twice. -/
def dbDup : Database := [tabNoPk "T" [[("a", v "1")], [("a", v "1")]]]

/-- Section 3 gives a blank node to each row ("unique to this row"): two blank nodes for two
    rows.  Appendix A [37], when "a BlankNode unique to r" is read as unique to the row VALUE,
    gives one blank node to both rows, in different tables as well as in one table.  Under
    the occurrence reading it agrees with Section 3. -/
theorem blank_node_readings :
    (blankNodes (directGraph p0 dbTwoTables)).length = 2 ∧
    (blankNodes (databaseA p0 ASyntax.second .value dbTwoTables)).length = 1 ∧
    (blankNodes (databaseA p0 ASyntax.second .occurrence dbTwoTables)).length = 2 ∧
    (blankNodes (directGraph p0 dbDup)).length = 2 ∧
    (blankNodes (databaseA p0 ASyntax.second .value dbDup)).length = 1 ∧
    (directGraph p0 dbDup).length = 4 ∧ sameGraph (databaseA p0 ASyntax.second .occurrence dbDup) (directGraph p0 dbDup) = true := by
  decide

/-! ### Literal and reference property IRIs can coincide (RDFMODEL-3 of the earlier audit) -/

def tClash : Table :=
  { name := "T", columns := [("ID", .INT), ("addr", .INT), ("ref-addr", .INT)],
    candKeys := [["ID"]], pk := some ["ID"], fks := [⟨["addr"], "U", ["ID"]⟩],
    rows := [[("ID", v "1"), ("addr", v "5"), ("ref-addr", v "9")]] }
def uClash : Table :=
  { name := "U", columns := [("ID", .INT)], candKeys := [["ID"]], pk := some ["ID"], fks := [],
    rows := [[("ID", v "5")]] }
def dbClash : Database := [uClash, tClash]

theorem property_iri_clash :
    literalPropertyIRI p0 tClash "ref-addr" = referencePropertyIRI p0 tClash (tClash.fks[0]!) ∧
    tp (iriS "T/ID=1") "T#ref-addr" (intO "9") ∈ directGraph p0 dbClash ∧
    tp (iriS "T/ID=1") "T#ref-addr" (iriO "U/ID=5") ∈ directGraph p0 dbClash := by
  decide

/-! ## Appendix B: the rules, on the examples of the document -/

/-- Databases for the cases of B.3.2 and B.3.4 of the document: "assume that table Addresses
    ... has column ID as a candidate key (instead of a primary key)", and "assume that table
    People ... has column ID as a candidate key (instead of a primary key)". -/
def db32 : Database := [{ addresses with pk := none }, people21]
def db34 : Database := [addresses, { people22 with pk := none }, department22, tweets]

/-- The evaluator of the rules, with its blank nodes renamed to the row positions of
    Section 3, yields the Section 3 direct graph on every example, including the databases
    of the cases B.3.2-B.3.4 and the two databases with duplicate rows. -/
theorem rules_agree_db21 : sameGraph (renameGraph (bnodeToPos db21) (directGraphB p0 db21)) (directGraph p0 db21) = true := by decide
theorem rules_agree_db22 : sameGraph (renameGraph (bnodeToPos db22) (directGraphB p0 db22)) (directGraph p0 db22) = true := by decide
theorem rules_agree_db23 : sameGraph (renameGraph (bnodeToPos db23) (directGraphB p0 db23)) (directGraph p0 db23) = true := by decide
theorem rules_agree_db24 : sameGraph (renameGraph (bnodeToPos db24) (directGraphB p0 db24)) (directGraph p0 db24) = true := by decide
theorem rules_agree_db25 : sameGraph (renameGraph (bnodeToPos db25) (directGraphB p0 db25)) (directGraph p0 db25) = true := by decide
theorem rules_agree_db32 : sameGraph (renameGraph (bnodeToPos db32) (directGraphB p0 db32)) (directGraph p0 db32) = true := by decide
theorem rules_agree_db34 : sameGraph (renameGraph (bnodeToPos db34) (directGraphB p0 db34)) (directGraph p0 db34) = true := by decide
theorem rules_agree_dup : sameGraph (renameGraph (bnodeToPos dbDup) (directGraphB p0 dbDup)) (directGraph p0 dbDup) = true := by decide
theorem rules_agree_two : sameGraph (renameGraph (bnodeToPos dbTwoTables) (directGraphB p0 dbTwoTables)) (directGraph p0 dbTwoTables) = true := by decide

/-- B.1.1, the first example rule: the row type triple of Addresses. -/
example : BDerives p0 db21 ⟨iriS "Addresses/ID=18", rdfType, iriO "Addresses"⟩ :=
  BDerives.rowTypePK addresses (by decide) (addresses.rows[0]!) (by decide) ["ID"] rfl
    (.rel "Addresses/ID=18") (by decide)

/-- B.1.2, the example rule for Tweets: the row type triple of the second occurrence of a row
    (here the two rows differ, so the occurrence number is 1 for each). -/
example : BDerives p0 db24 ⟨.bnode (.occ "Tweets" (rowValues tweets (tweets.rows[0]!)) 1), rdfType,
    iriO "Tweets"⟩ :=
  BDerives.rowTypeNoPK tweets (by decide) rfl (tweets.rows[0]!) (by decide) 1 1 (by decide)
    (by decide) (by decide)

/-- B.2.1, the example rule for Addresses: the literal triple of the column `city`. -/
example : BDerives p0 db21 ⟨iriS "Addresses/ID=18", .rel "Addresses#city", strO "Cambridge"⟩ :=
  BDerives.literalPK addresses (by decide) (addresses.rows[0]!) (by decide) ["ID"] rfl "city"
    (by decide) (by decide) (.rel "Addresses/ID=18") (by decide) (.plain "Cambridge" none)
    (by decide)

/-- B.3.1, the example rule: the reference triple from People to Addresses. -/
example : BDerives p0 db21 ⟨iriS "People/ID=7", .rel "People#ref-addr", iriO "Addresses/ID=18"⟩ :=
  BDerives.refPKPK people21 (by decide) (people21.fks[0]!) (by decide) addresses (by decide)
    rfl (people21.rows[0]!) (by decide) (addresses.rows[0]!) (by decide) ["ID"] rfl ["ID"] rfl
    (.rel "People/ID=7") (.rel "Addresses/ID=18") (by decide) (by decide) (by decide) (by decide)

/-- B.3.3, the example rule: the reference triple from Tweets (no primary key) to People. -/
example : BDerives p0 db24 ⟨.bnode (.occ "Tweets" (rowValues tweets (tweets.rows[1]!)) 1),
    .rel "Tweets#ref-tweeter", iriO "People/ID=7"⟩ :=
  BDerives.refNoPKPK tweets (by decide) (tweets.fks[0]!) (by decide) people22 (by decide) rfl
    (tweets.rows[1]!) (by decide) (people22.rows[0]!) (by decide) rfl 1 1 (by decide) (by decide)
    (by decide) ["ID"] rfl (.rel "People/ID=7") (by decide) (by decide) (by decide)

/-- B.3.2, the example rule: People refers to Addresses, which has no primary key here. -/
example : BDerives p0 db32 ⟨iriS "People/ID=7", .rel "People#ref-addr",
    .bnode (.occ "Addresses" (rowValues { addresses with pk := none } (addresses.rows[0]!)) 1)⟩ :=
  BDerives.refPKNoPK people21 (by decide) (people21.fks[0]!) (by decide)
    { addresses with pk := none } (by decide) rfl (people21.rows[0]!) (by decide)
    (addresses.rows[0]!) (by decide) ["ID"] rfl rfl (.rel "People/ID=7") (by decide) 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- B.3.4, the example rule: Tweets (no primary key) refers to People (no primary key). -/
example : BDerives p0 db34 ⟨.bnode (.occ "Tweets" (rowValues tweets (tweets.rows[0]!)) 1),
    .rel "Tweets#ref-tweeter",
    .bnode (.occ "People" (rowValues { people22 with pk := none } (people22.rows[0]!)) 1)⟩ :=
  BDerives.refNoPKNoPK tweets (by decide) (tweets.fks[0]!) (by decide)
    { people22 with pk := none } (by decide) rfl (tweets.rows[0]!) (by decide)
    (people22.rows[0]!) (by decide) rfl 1 1 (by decide) (by decide) (by decide) rfl 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The tables of the examples satisfy the preconditions Appendix B states for its rules
    (primary key columns in increasing column position, non-empty foreign keys). -/
example : BAssumptions db21 := by
  intro t ht
  simp only [db21, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · refine ⟨?_, ?_⟩
    · intro pk hpk
      simp only [addresses, Option.some.injEq] at hpk
      subst hpk
      exact ⟨by decide, [0], fun i j hij hj => by simp at hj; omega, by decide⟩
    · intro fk hfk; simp [addresses] at hfk
  · refine ⟨?_, ?_⟩
    · intro pk hpk
      simp only [people21, Option.some.injEq] at hpk
      subst hpk
      exact ⟨by decide, [0], fun i j hij hj => by simp at hj; omega, by decide⟩
    · intro fk hfk
      simp only [people21, List.mem_singleton] at hfk
      subst hfk
      exact ⟨by decide, by decide⟩

end Owl2Verify.SemWeb.Full.DirectMapping
