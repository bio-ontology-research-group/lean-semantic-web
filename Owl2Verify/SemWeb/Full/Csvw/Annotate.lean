import Owl2Verify.SemWeb.Full.Csvw.Metadata

/-!
  Owl2Verify.SemWeb.Full.Csvw.Annotate

  From metadata and parsed tables to the annotated tabular data model, and what surrounds it:
  * Metadata §4 / §5 "The value of this property becomes the ... annotation": the annotations
    of table groups, tables, columns, rows and cells taken from normalized metadata, with the
    inheritance of §5.7, column names of §5.6, URI template properties of §5.1.3, primary
    keys, row titles, foreign keys and referenced rows of §5.5 (`annotateGroup`).
    Metadata §4 says "All compliant applications MUST create annotated tables based on the
    algorithm defined here", but gives no algorithm: the property-by-property "becomes the
    annotation" sentences are what is transcribed (Observation M1).
  * Model §5 "Locating Metadata" (`locate`), with HTTP as a parameter (`Web`).
  * Model §6.1 "Creating Annotated Tables" (`processFromMetadata`, `processFromCsv`).
  * Model §6.6 "Validating Tables" (`validationErrors`).
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-! ## §5.7 Inherited properties -/

/-- "If an inherited property is not defined on a column description, it defaults to the
    first value, if any, found by looking through all of its containing objects: an inherited
    property defined in its containing schema description takes precedence over one defined
    in its containing table description, which in turn takes precedence of one defined in its
    containing table group description." -/
def inheritedValue (n : String) (col schema tbl grp : Json) : Option Json :=
  match col.get? n with
  | some v => some v
  | none => match schema.get? n with
    | some v => some v
    | none => match tbl.get? n with
      | some v => some v
      | none => grp.get? n

/-- A numeric or string facet value as a lexical form. -/
def facetLex (v : Json) : Option String :=
  match v with
  | .str s => some s
  | .num d => some (if d.isInt then d.canonDecimal else d.canonDecimal)
  | _ => none

/-- Model §4.6 the datatype annotation from a normalized datatype description (§5.11.2):
    minimum is minInclusive, maximum is maxInclusive ("In all ways ... the minimum property is
    equivalent to the minInclusive property"). -/
def toDatatype (j : Json) : Datatype :=
  let fac (n : String) : Option String := (j.get? n).bind facetLex
  let natF (n : String) : Option Nat := jNat j n
  { id := jStr j "@id",
    base := ((jStr j "base").bind Builtin.ofName).getD .string,
    format := j.get? "format",
    length := natF "length", minLength := natF "minLength", maxLength := natF "maxLength",
    minimum := (fac "minInclusive").orElse (fun _ => fac "minimum"),
    maximum := (fac "maxInclusive").orElse (fun _ => fac "maximum"),
    minExclusive := fac "minExclusive", maxExclusive := fac "maxExclusive",
    others := j.members.filter (fun (k, _) => isCommonPropName k) }

/-- Common properties (non-core annotations) of a description. -/
def commonProps (j : Json) : List (String × Json) := j.members.filter (fun (k, _) => isCommonPropName k)

/-- §5.6 the name annotation: "the value of this property becomes the name annotation";
    else "the first titles value having the same language tag as default language, or und or
    if no default language is specified, becomes the name annotation ... This annotation MUST
    be percent-encoded"; else "_col.[N]". -/
def columnName (P : Params) (lang : Option String) (col : Json) (n : Nat) : String :=
  match jStr col "name" with
  | some nm => nm
  | none =>
    let l := lang.getD "und"
    match (titlePairs col).find? (fun (_, tl) => tl = l) with
    | some (t, _) => P.percentEncode t
    | none => "_col." ++ natToStr n

def nullList (v : Option Json) : List String :=
  match v with
  | some (.str s) => [s]
  | some (.arr xs) => xs.filterMap Json.str?
  | _ => [""]

/-- The column annotations (Model §4.3) of the column with number `i`, from its description
    `d` (or `{}`), the schema, table and group descriptions, and its source number. -/
def mkColumn (P : Params) (lang : Option String) (tableDir : Direction) (d schema tbl grp : Json)
    (i : Nat) (src : Option Nat) : Column :=
  let inh (n : String) := inheritedValue n d schema tbl grp
  let bool (n : String) : Bool := match inh n with | some (.bool b) => b | _ => false
  let str? (n : String) : Option String := (inh n).bind Json.str?
  let dir := match (str? "textDirection").bind Direction.ofString? with
    | some .inherit | none => tableDir
    | some x => x
  let virtual := jBool d "virtual" = some true
  { aboutUrl := str? "aboutUrl",
    datatype := match inh "datatype" with | some j => toDatatype j | none => Datatype.ofBuiltin .string,
    default := (str? "default").getD "",
    lang := (str? "lang").getD "und",
    name := some (columnName P lang d i),
    null := nullList (inh "null"),
    number := i,
    ordered := bool "ordered",
    propertyUrl := str? "propertyUrl",
    required := bool "required",
    separator := str? "separator",
    sourceNumber := if virtual then none else src,
    suppressOutput := jBool d "suppressOutput" = some true,
    textDirection := dir,
    titles := titlePairs d,
    valueUrl := str? "valueUrl",
    virtual := virtual,
    others := commonProps d }

/-- §5.1.3 "a variable is set for each column within the schema; the name of the variable is
    the column name ... and the value is ... null, the canonical representation of the value
    of the cell ... or a list of canonical representations of the values of the cell". -/
def tvalOf (v : CellValue) : TVal :=
  match v with
  | .one .null => .null
  | .one (.val lex _ _ _) => .one lex
  | .list as => .many (as.filterMap fun a => match a with | .val lex _ _ _ => some lex | .null => none)

/-- §5.1.3 "The annotation value is the result of: 1. applying the template against the cell
    in that column in the row that is currently being processed. 2. expanding any prefixes as
    if the value were the name of a common property ... 3. resolving the resulting URL against
    the base URL of the table url if not null." -/
def expandUrl (P : Params) (tableUrl : Option String) (tmpl : String) (vars : List (String × TVal)) : String :=
  let e := expandPrefixed (P.expandTemplate tmpl vars)
  match tableUrl with
  | some u => P.resolve u e
  | none => e

/-- The cells of one row: parse every cell (Model §6.4) and then compute the URL annotations
    (Model §6.4 last paragraphs, Metadata §5.1.3). -/
def mkRow (P : Params) (tableUrl : Option String) (cols : List Column) (r : Row) : Row × List String :=
  let raw (c : Column) : String :=
    if c.virtual then "" else ((r.cells.find? (·.column = c.number)).map (·.stringValue)).getD ""
  let parsed := cols.map fun c => (c, raw c, parseCell P c.spec (raw c))
  let vars0 : List (String × TVal) := parsed.filterMap fun (c, _, res) => c.name.map (·, tvalOf res.value)
  let cells := parsed.map fun (c, s, res) =>
    let vars : List (String × TVal) := vars0 ++
      [("_column", .one (natToStr c.number)),
       ("_sourceColumn", .one (match c.sourceNumber with | some n => natToStr n | none => natToStr c.number)),
       ("_row", .one (natToStr r.number)),
       ("_sourceRow", .one (match r.sourceNumber with | some n => natToStr n | none => natToStr r.number)),
       ("_name", .one (P.percentDecode (c.name.getD "")))]
    let url (t : Option String) : Option String := t.map (expandUrl P tableUrl · vars)
    ({ column := c.number, row := r.number, stringValue := s, value := res.value, errors := res.errors,
       ordered := c.ordered, textDirection := c.textDirection,
       aboutUrl := url c.aboutUrl, propertyUrl := url c.propertyUrl,
       valueUrl := if res.value.isNull && !c.virtual then none else url c.valueUrl } : Cell)
  ({ r with cells := cells }, parsed.flatMap (fun (_, _, res) => res.warnings))

/-- Column numbers of a list of column names. -/
def colNumbers (cols : List Column) (names : List String) : List Nat :=
  names.filterMap fun n => (cols.find? (·.name = some n)).map (·.number)

/-- Annotate one table (Model §6.1 step 3.6): `tm` is the normalized table description, `grp`
    the (coerced) group, `pr` the result of parsing.  Columns are matched by position (§5.5
    `columns`); virtual columns follow the real ones. -/
def annotateTable (P : Params) (lang : Option String) (grp tm : Json) (pr : ParseResult) : Table × List String :=
  let schema := tableSchemaOf grp tm
  let descs := schemaColumns schema
  let real := descs.filter (!isVirtualCol ·)
  let virt := descs.filter isVirtualCol
  let nReal := max real.length pr.table.columns.length
  let dir : Direction := ((jStr tm "tableDirection").orElse (fun _ => jStr grp "tableDirection")).bind Direction.ofString? |>.getD .auto
  let realCols := (List.range nReal).map fun k =>
    let d := real.getD k (.obj [])
    let src := ((pr.table.columns.find? (·.number = k + 1)).bind (·.sourceNumber)).getD (k + 1)
    mkColumn P lang dir d schema tm grp (k + 1) (some src)
  let virtCols := (enum1 virt).map fun (k, d) => mkColumn P lang dir d schema tm grp (nReal + k) none
  let cols := realCols ++ virtCols
  let url := jStr tm "url"
  let rowsW := pr.table.rows.map (mkRow P url cols)
  let pkNames := ((schema.get? "primaryKey").bind colRefNames).getD []
  let rtNames := ((schema.get? "rowTitles").bind colRefNames).getD []
  let rows := rowsW.map fun (r, _) =>
    { r with primaryKey := colNumbers cols pkNames,
             titles := (colNumbers cols rtNames).filterMap fun n =>
               (r.cell? n).bind fun c => match c.value with
                 | .one (.val lex _ _ l) => some (lex, l.getD "und")
                 | _ => none }
  let arr (n : String) : List Json := match tm.get? n with
    | some (.arr xs) => xs
    | _ => match grp.get? n with | some (.arr xs) => if n = "transformations" then xs else [] | _ => []
  ({ columns := cols, tableDirection := dir, id := jStr tm "@id", notes := arr "notes", rows := rows,
     schema := jStr schema "@id", suppressOutput := jBool tm "suppressOutput" = some true,
     transformations := arr "transformations", url := url, others := commonProps tm },
   rowsW.flatMap Prod.snd)

/-- The comparison key of the cells of a row in the given columns ("the cells listed for the
    primary key for the row have the same values"): canonical lexical forms, null as `none`. -/
def rowKey (r : Row) (ns : List Nat) : List (Option String) :=
  ns.map fun n => (r.cell? n).bind fun c => match c.value with
    | .one (.val lex _ _ _) => some lex
    | .one .null => none
    | .list as => some (String.join (as.map fun a => match a with | .val l _ _ _ => l ++ "," | .null => ","))

/-- §5.5 `foreignKeys` / `reference`: resolve the foreign keys of table `ti` of the group:
    referencing columns, referenced table (`resource`: "The table group MUST contain a table
    whose url annotation is identical to the expanded value"; `schemaReference`: "MUST
    contain a table with a tableSchema having a @id that is identical ... and there MUST NOT
    be more than one such table"), referenced columns. -/
def resolveForeignKeys (grp : Json) (tables : List Table) (tm : Json) (t : Table) : List ForeignKey × List String :=
  let schema := tableSchemaOf grp tm
  let fks := match schema.get? "foreignKeys" with | some (.arr fs) => fs | _ => []
  let tms := groupTables grp
  let rs := fks.map fun fk =>
    let src := ((fk.get? "columnReference").bind colRefNames).getD []
    let ref := (fk.get? "reference").getD (.obj [])
    let refCols := ((ref.get? "columnReference").bind colRefNames).getD []
    let target : Option Nat :=
      match jStr ref "resource" with
      | some u => ((enum1 tables).find? (fun (_, x) => x.url = some u)).map Prod.fst
      | none => match jStr ref "schemaReference" with
        | some sid =>
          let hits := (enum1 tms).filter (fun (_, x) => jStr (tableSchemaOf grp x) "@id" = some sid)
          if hits.length = 1 then hits.head?.map Prod.fst else none
        | none => none
    match target with
    | none => (none, ["foreign key: referenced table not found"])
    | some ti =>
      let rt := tables.getD (ti - 1) default
      let cs := colNumbers t.columns src
      let rcs := colNumbers rt.columns refCols
      if cs.length ≠ src.length || src.isEmpty then (none, ["foreign key: referencing column not found"])
      else if rcs.length ≠ refCols.length || rcs.length ≠ cs.length then (none, ["foreign key: referenced column not found"])
      else (some { columns := cs, refTable := ti, refColumns := rcs }, [])
  (rs.filterMap Prod.fst, rs.flatMap Prod.snd)

/-- Model §4.4 "referenced rows — a possibly empty list of pairs of a foreign key and a row in
    a table within the same group of tables": the rows of the referenced table whose cells in
    the referenced columns have the values of this row's referencing cells. -/
def referencedRows (tables : List Table) (fks : List ForeignKey) (r : Row) : List (Nat × (Nat × Nat)) :=
  (enum1 fks).flatMap fun (k, fk) =>
    let rt := tables.getD (fk.refTable - 1) default
    let key := rowKey r fk.columns
    (rt.rows.filter (fun r' => rowKey r' fk.refColumns = key)).map fun r' => (k, (fk.refTable, r'.number))

/-- The annotated group of tables from a normalized (coerced) group description and the
    parse results of its tables (in order). -/
def annotateGroup (P : Params) (lang : Option String) (grp : Json) (prs : List ParseResult) : TableGroup × Diag :=
  let tms := groupTables grp
  let tw := (tms.zip prs).map fun (tm, pr) => annotateTable P lang grp tm pr
  let tables := tw.map Prod.fst
  let fkw := (tms.zip tables).map fun (tm, t) => resolveForeignKeys grp tables tm t
  let tables := (tables.zip fkw).map fun (t, (fks, _)) =>
    { t with foreignKeys := fks, rows := t.rows.map fun r => { r with referencedRows := referencedRows tables fks r } }
  ({ id := jStr grp "@id", notes := (match grp.get? "notes" with | some (.arr xs) => xs | _ => []),
     tables := tables, others := commonProps grp },
   { warnings := tw.flatMap Prod.snd, errors := fkw.flatMap Prod.snd })

/-! ## Model §6.6 Validating Tables -/

/-- Model §6.6: "validators MUST raise errors ... if there is more than one row with the same
    primary key ...; for each row that does not have a unique referenced row for each of the
    foreign keys on the table in which the row appears, or for each error on each cell."
    (The compatibility error is raised in `processFromMetadata`.) -/
def validationErrors (g : TableGroup) : List String :=
  g.tables.flatMap fun t =>
    let pkDup := (enum1 t.rows).flatMap fun (i, r) =>
      if r.primaryKey.isEmpty then [] else
      if (t.rows.drop i).any (fun r' => rowKey r' r'.primaryKey = rowKey r r.primaryKey) then
        ["duplicate primary key in row " ++ natToStr r.number] else []
    let fkErr := t.rows.flatMap fun r =>
      (enum1 t.foreignKeys).filterMap fun (k, _) =>
        if (r.referencedRows.filter (·.1 = k)).length = 1 then none
        else some ("row " ++ natToStr r.number ++ " has no unique referenced row")
    let cellErr := t.rows.flatMap fun r => r.cells.flatMap (·.errors)
    pkDup ++ fkErr ++ cellErr

/-! ## Model §5 Locating metadata and §6.1 Creating annotated tables -/

/-- HTTP, delegated (parameters): the body of a resource, the Link headers of the response
    (target URL, rel, type), the media type and parameters of Content-Type, and
    Content-Language. -/
structure Web where
  fetchText : String → Option String
  linkHeaders : String → List (String × String × String) := fun _ => []
  contentType : String → Option String := fun _ => none
  contentTypeParams : String → List (String × String) := fun _ => []
  contentLanguage : String → Option String := fun _ => none

/-- A metadata document "describes the retrieved tabular data file (ie, contains a table
    description whose url matches the request URL)", URLs normalized (Model §6.3). -/
def describesFile (P : Params) (docUrl : String) (doc : Json) (csvUrl : String) : Bool :=
  let (norm, _) := processMetadata P docUrl doc
  (groupTables (asTableGroup norm)).any fun t =>
    (jStr t "url").map P.normalizeUrl = some (P.normalizeUrl csvUrl)

def lower (s : String) : String := String.ofList ((chars s).map Char.toLower)

/-- Model §5.3 "If no such file is located ... proceed as if this file were found with the
    following content which defines default locations: {+url}-metadata.json csv-metadata.json". -/
def defaultCsvm : List String := ["{+url}-metadata.json", "csv-metadata.json"]

/-- Model §5: "Processors MUST use the first metadata found for processing a tabular data file
    by using overriding metadata, if provided. Otherwise processors MUST attempt to locate the
    first metadata document from the Link header or the metadata located through site-wide
    configuration."  Returns the URL and content of the metadata document found, or `none`
    (then embedded metadata is used). -/
def locate (P : Params) (W : Web) (user : Option (String × Json)) (csvUrl : String) : Option (String × Json) :=
  match user with
  | some m => some m
  | none =>
    -- §5.2 Link header: rel="describedby", type in the three JSON types; the last valid one
    let links := (W.linkHeaders csvUrl).filter fun (_, rel, ty) =>
      lower rel = "describedby" && ["application/csvm+json", "application/ld+json", "application/json"].contains ty
    let valid := links.filterMap fun (u, _, _) =>
      let mu := P.resolve csvUrl u
      (P.fetchJson mu).bind fun doc => if describesFile P mu doc csvUrl then some (mu, doc) else none
    match valid.getLast? with
    | some m => some m
    | none =>
      -- §5.3 site-wide configuration
      let templates := match W.fetchText (P.resolve csvUrl "/.well-known/csvm") with
        | some txt => (splitOnS txt "\n").filter (fun (x : String) => !x.isEmpty)
        | none => defaultCsvm
      templates.findSome? fun t =>
        let mu := P.resolve csvUrl (P.expandTemplate t [("url", .one (stripFragment csvUrl))])
        (P.fetchJson mu).bind fun doc => if describesFile P mu doc csvUrl then some (mu, doc) else none

/-- Model §6.1 step 3.1-3.2: the dialect for table `tm` of group `g`, with the HTTP header
    overrides when the default dialect is used. -/
def dialectFor (W : Web) (g tm : Json) (url : String) : Flags :=
  match tm.get? "dialect" with
  | some d => dialectFlags d
  | none => match g.get? "dialect" with
    | some d => dialectFlags d
    | none =>
      let fl := dialectFlags defaultDialect
      let fl := if W.contentType url = some "text/tab-separated-values" then { fl with delimiter := "\t" } else fl
      let ps := W.contentTypeParams url
      let fl := if lookupS "header" ps = some "absent" then { fl with headerRowCount := 0 } else fl
      match lookupS "charset" ps with
      | some cs => { fl with encoding := cs }
      | none => fl

/-- The result of processing: the annotated group and the diagnostics. -/
structure Processed where
  group : TableGroup
  diag : Diag
  deriving Inhabited

/-- Model §6.1 "If the process starts with a metadata file": steps 1-3.6.  `validating`
    selects the validator behaviour of step 3.5 (error instead of warning). -/
def processFromMetadata (P : Params) (W : Web) (validating : Bool) (umUrl : String) (um : Json) : Processed :=
  let (norm, d0) := processMetadata P umUrl um
  if !d0.ok then { group := { tables := [] }, diag := d0 } else
  let g := asTableGroup norm
  -- §5.1.4 column references, per schema
  let g := match g.get? "tableSchema" with
    | some s => g.set "tableSchema" (checkColumnRefs s).1
    | none => g
  let tms0 := groupTables g
  let crDiag := tms0.foldl (fun acc tm => acc ++ (checkColumnRefs (tableSchemaOf g tm)).2) ({} : Diag)
  let tms := tms0.map fun tm => match tm.get? "tableSchema" with
    | some s => tm.set "tableSchema" (checkColumnRefs s).1
    | none => tm
  if !crDiag.ok then { group := { tables := [] }, diag := d0 ++ crDiag } else
  -- the default language of the metadata document (§5.2 @language), used for column names
  let lang := (processContext P umUrl (um.get? "@context")).2.1
  let steps := tms.map fun tm =>
    let url := (jStr tm "url").getD ""
    let fl := dialectFor W g tm url
    match W.fetchText url with
    | none => (tm, ({ table := { columns := [], rows := [] }, embedded := .obj [], errors := [] } : ParseResult),
               Diag.err ("could not retrieve " ++ url))
    | some text =>
      let pr := parseTabular fl false (some url) text
      let (em, dEm) := processMetadata P url (pr.embedded.set "url" (.str url))
      -- step 3.4 Content-Language
      let tm := match W.contentLanguage url with
        | some l => if tm.has "lang" then tm else tm.set "lang" (.str l)
        | none => tm
      -- step 3.5 compatibility
      let compat := tablesCompatible P validating g tm (asTableGroup em) em
      let dC : Diag := if compat then {} else
        if validating then Diag.err "table description not compatible with embedded metadata"
        else Diag.warn "table description not compatible with embedded metadata"
      (tm, pr, ({ warnings := dEm.warnings } : Diag) ++ dC ++ ({ warnings := pr.errors } : Diag))
  let g := g.set "tables" (.arr (steps.map (·.1)))
  let (grp, dA) := annotateGroup P lang g (steps.map (·.2.1))
  { group := grp, diag := d0 ++ crDiag ++ steps.foldl (fun acc s => acc ++ s.2.2) {} ++ dA }

/-- Model §6.1 "If processing starts with a tabular data file": retrieve it, locate the first
    metadata file FM (§5), or else use the embedded metadata "with a single tables entry where
    the url property is set from that of the tabular data file", and proceed as if the
    process starts with FM. -/
def processFromCsv (P : Params) (W : Web) (validating : Bool) (user : Option (String × Json)) (csvUrl : String) : Processed :=
  match locate P W user csvUrl with
  | some (mu, m) => processFromMetadata P W validating mu m
  | none =>
    match W.fetchText csvUrl with
    | none => { group := { tables := [] }, diag := Diag.err ("could not retrieve " ++ csvUrl) }
    | some text =>
      let pr := parseTabular (dialectFor W (.obj []) (.obj []) csvUrl) false (some csvUrl) text
      processFromMetadata P W validating csvUrl (pr.embedded.set "url" (.str csvUrl))

end Owl2Verify.SemWeb.Full.Csvw
