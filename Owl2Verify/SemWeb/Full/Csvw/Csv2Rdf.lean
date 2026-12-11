import Owl2Verify.SemWeb.Full.Csvw.Annotate

/-!
  Owl2Verify.SemWeb.Full.Csvw.Csv2Rdf

  Generating RDF from Tabular Data on the Web (W3C Recommendation 17 December 2015):
  §4.2 the algorithm, in both modes, step by step; §4.3 interpreting datatypes; §6 JSON-LD to
  RDF for notes and non-core annotations.

  MODELLING NOTE: "a new blank node" is `Term.bnode n` with `n` taken from a counter threaded
  through the algorithm, so the output is deterministic; graphs produced by the document's
  examples are compared after the renaming of their blank node labels to these numbers.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-- §1 "Conversion applications MUST provide at least two modes of operation: standard and
    minimal." -/
inductive Mode where
  | standard | minimal
  deriving DecidableEq, Repr

def csvwT (n : String) : Term := .iri (nsCsvw ++ n)

/-- Expansion of a term, a built-in datatype name, or a prefixed name (§6 step 1 and step 3
    "expanding @type as necessary using the procedure outlined for property"). -/
def expandTermDt (s : String) : String :=
  match Builtin.ofName s with
  | some b => b.iri
  | none => expandTerm s

/-- The lexical form of a JSON number ("the canonical representation for value"). -/
def numLex (d : Dec) : String := if d.isInt then d.canonDecimal else d.canonDouble

/-- §6 "JSON-LD to RDF": given a subject, property and value in normalized form, the triples,
    with the blank-node counter. -/
def jsonldToRdf : Nat → Term → String → Json → Nat → List Triple × Nat
  | 0, _, _, _, n => ([], n)
  | f + 1, subj, prop, v, n =>
    -- step 1
    let p : Term := .iri (expandTerm prop)
    match v with
    -- step 2
    | .arr xs =>
      xs.foldl (fun (acc : List Triple × Nat) x =>
        let (ts, n') := jsonldToRdf f subj prop x acc.2
        (acc.1 ++ ts, n')) ([], n)
    | .obj kvs =>
      if v.has "@value" then
        -- step 3
        let lex := match v.get? "@value" with
          | some (.str s) => s | some (.num d) => numLex d
          | some (.bool b) => if b then "true" else "false" | _ => ""
        let lit : Term := match v.get? "@language" with
          | some (.str l) => .lit lex rdfLangString (some l)
          | _ => match v.get? "@type" with
            | some (.str t) => .lit lex (expandTermDt t) none
            | _ => .lit lex xsdString none
        ([⟨subj, p, lit⟩], n)
      else
        -- step 4
        let (s, n) : Term × Nat := match v.get? "@id" with
          | some (.str i) => (.iri i, n)
          | _ => (.bnode n, n + 1)
        let types : List String := match v.get? "@type" with
          | some (.str t) => [t]
          | some (.arr ts) => ts.filterMap Json.str?
          | _ => []
        let tTriples := types.map fun t => (⟨s, rdfType, .iri (expandTermDt t)⟩ : Triple)
        let (rest, n) := kvs.foldl (fun (acc : List Triple × Nat) (k, x) =>
          if startsWithS k "@" then acc else
          let (ts, n') := jsonldToRdf f s k x acc.2
          (acc.1 ++ ts, n')) ([], n)
        ([⟨subj, p, s⟩] ++ tTriples ++ rest, n)
    -- step 5
    | .bool b => ([⟨subj, p, .lit (if b then "true" else "false") (nsXsd ++ "boolean") none⟩], n)
    | .num d =>
      if d.isInt then ([⟨subj, p, .lit d.canonDecimal (nsXsd ++ "integer") none⟩], n)
      else ([⟨subj, p, .lit d.canonDouble (nsXsd ++ "double") none⟩], n)
    | .str s => ([⟨subj, p, .lit s xsdString none⟩], n)
    | .null => ([], n)

/-- Notes and non-core annotations of a group or table as (property, value) pairs. -/
def annotationPairs (notes : List Json) (others : List (String × Json)) : List (String × Json) :=
  (if notes.isEmpty then [] else [("notes", Json.arr notes)]) ++ others

def emitAnnotations (subj : Term) (pairs : List (String × Json)) (n : Nat) : List Triple × Nat :=
  pairs.foldl (fun (acc : List Triple × Nat) (k, v) =>
    let (ts, n') := jsonldToRdf mdFuel subj k v acc.2
    (acc.1 ++ ts, n')) ([], n)

/-- §4.3 Interpreting datatypes: "if the datatype's id annotation is not null, then its value
    MUST be used as the RDF datatype IRI; else, the datatype's base annotation value MUST be
    mapped to the RDF datatype IRI as shown below" (string ↦ xsd:string or rdf:langString
    "depends on whether or not the value has an associated language"). -/
def atomLiteral : Atom → Option Term
  | .null => none
  | .val lex dt dtId lang =>
    match dtId with
    | some i => some (.lit lex i none)
    | none =>
      match lang with
      | some l => if dt = .string then some (.lit lex rdfLangString (some l)) else some (.lit lex dt.iri none)
      | none => some (.lit lex (csv2rdfIri dt) none)

/-- An `rdf:List` of the given terms ("an instance of rdf:List V[list] as defined in
    [rdf-schema]"): the head and the triples. -/
def rdfList (items : List Term) (n : Nat) : Term × List Triple × Nat :=
  match items with
  | [] => (rdfNil, [], n)
  | x :: xs =>
    let node : Term := .bnode n
    let (rest, ts, n') := rdfList xs (n + 1)
    (node, [⟨node, rdfFirst, x⟩, ⟨node, rdfRest, rest⟩] ++ ts, n')

/-- The predicate of a cell (§4.2 step 4.6.8.3): "If the value of property URL for the cell is
    not null, then predicate P takes the value of property URL. Else, predicate P is
    constructed by appending the value of the name annotation for the column associated with
    the cell to the tabular data file URL as a fragment identifier." -/
def cellPredicate (t : Table) (col : Column) (c : Cell) : Term :=
  match c.propertyUrl with
  | some u => .iri u
  | none => .iri (stripFragment (t.url.getD "") ++ "#" ++ col.name.getD "")

/-- §4.2 step 4.6.8 for one cell: the triples relating the subject to the value. -/
def cellTriples (mode : Mode) (R Sdef : Term) (t : Table) (col : Column) (c : Cell) (n : Nat) : List Triple × Nat :=
  -- 1. the subject
  let S : Term := match c.aboutUrl with | some u => .iri u | none => Sdef
  -- 2. standard mode: R csvw:describes S
  let d : List Triple := if mode = .standard then [⟨R, csvwT "describes", S⟩] else []
  -- 3. the predicate
  let P := cellPredicate t col c
  match c.valueUrl with
  -- 4. value URL
  | some v => (d ++ [⟨S, P, .iri v⟩], n)
  | none =>
    match c.value with
    | .list as =>
      let lits := as.filterMap atomLiteral
      if c.ordered then
        -- 5. ordered list
        let (head, ts, n') := rdfList lits n
        (d ++ ts ++ [⟨S, P, head⟩], n')
      else
        -- 6. unordered: one triple per value
        (d ++ lits.map (fun l => ⟨S, P, l⟩), n)
    | .one a =>
      -- 7. a single non-null value
      match atomLiteral a with
      | some l => (d ++ [⟨S, P, l⟩], n)
      | none => (d, n)

/-- Remove duplicate triples (an RDF graph is a set). -/
def dedupTriples : List Triple → List Triple
  | [] => []
  | t :: ts => let r := dedupTriples ts; if r.contains t then r else t :: r

/-- §4.2 "Generating RDF": the whole algorithm.  The group's node G, the tables (step 4),
    their rows (step 4.6) and cells (step 4.6.8).  Returns the triples (duplicates removed,
    the last occurrence of each triple kept). -/
def csv2rdf (mode : Mode) (g : TableGroup) : Graph :=
  let std := mode = .standard
  -- steps 1-3
  let (G, n) : Term × Nat := match g.id with | some i => (.iri i, 0) | none => (.bnode 0, 1)
  let head : List Triple := if std then [⟨G, rdfType, csvwT "TableGroup"⟩] else []
  let (ann, n) := if std then emitAnnotations G (annotationPairs g.notes g.others) n else ([], n)
  -- step 4
  let (body, _) := (g.tables.filter (!·.suppressOutput)).foldl (fun (acc : List Triple × Nat) t =>
    let n := acc.2
    -- 4.1
    let (T, n) : Term × Nat := match t.id with | some i => (.iri i, n) | none => (.bnode n, n + 1)
    -- 4.2-4.5
    let tHead : List Triple := if std then
      [⟨G, csvwT "table", T⟩, ⟨T, rdfType, csvwT "Table"⟩, ⟨T, csvwT "url", .iri (t.url.getD "")⟩] else []
    let (tAnn, n) := if std then emitAnnotations T (annotationPairs t.notes t.others) n else ([], n)
    -- 4.6
    let (rowsT, n) := t.rows.foldl (fun (acc2 : List Triple × Nat) r =>
      let n := acc2.2
      let R : Term := .bnode n
      let n := n + 1
      let rHead : List Triple := if std then
        [⟨T, csvwT "row", R⟩, ⟨R, rdfType, csvwT "Row"⟩,
         ⟨R, csvwT "rownum", .lit (natToStr r.number) (nsXsd ++ "integer") none⟩] ++
        (match r.sourceNumber with
         | some k => [⟨R, csvwT "url", .iri (stripFragment (t.url.getD "") ++ "#row=" ++ natToStr k)⟩]
         | none => []) ++
        r.titles.map (fun (v, l) => (⟨R, csvwT "title",
          if l = "und" then .lit v xsdString none else .lit v rdfLangString (some l)⟩ : Triple)) else []
      let (rAnn, n) := if std then emitAnnotations R r.others n else ([], n)
      -- 4.6.8
      let Sdef : Term := .bnode n
      let n := n + 1
      let (cellsT, n) := r.cells.foldl (fun (acc3 : List Triple × Nat) c =>
        match t.column? c.column with
        | some col =>
          if col.suppressOutput then acc3 else
          let (ts, n') := cellTriples mode R Sdef t col c acc3.2
          (acc3.1 ++ ts, n')
        | none => acc3) ([], n)
      (acc2.1 ++ rHead ++ rAnn ++ cellsT, n)) ([], n)
    (acc.1 ++ tHead ++ tAnn ++ rowsT, n)) ([], n)
  dedupTriples (head ++ ann ++ body)

end Owl2Verify.SemWeb.Full.Csvw
