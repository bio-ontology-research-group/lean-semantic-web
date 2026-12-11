import Owl2Verify.SemWeb.Full.Csvw.Cells
import Owl2Verify.SemWeb.Full.Csvw.Parsing

/-!
  Owl2Verify.SemWeb.Full.Csvw.Metadata

  Metadata Vocabulary for Tabular Data (W3C Recommendation 17 December 2015):
  * §5.1 the seven property types and their error rules ("issue a warning and proceed as
    if ..."), §5.2 the top-level `@context`;
  * §5.3-§5.11 every property of table group, table, schema, column, foreign key, reference,
    dialect, transformation and datatype descriptions, with its type, default, required-ness
    and value restrictions (the catalogue `propsOf`), and the inherited properties of §5.7;
  * §5.8.2 and Appendix A the restrictions on common-property values (JSON-LD dialect);
  * §6 normalization, combined with the checks into one pass `processObject`;
  * §5.9 dialect descriptions to parsing flags; §5.11.2 datatype descriptions and their
    errors; §5.3.3/§5.4.3/§5.5.1 compatibility; Appendix A.1 URL compaction.

  Metadata documents are processed as `Json`; the result of processing is normalized `Json`
  together with warnings and errors.  Recursion over nested objects uses fuel
  (`Params`-independent constant `mdFuel`, the maximal nesting depth processed).
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-- Warnings and errors (Metadata §4: "generate errors and stop processing", "generate a
    warning"). -/
structure Diag where
  warnings : List String := []
  errors : List String := []
  deriving Inhabited, Repr

instance : Append Diag := ⟨fun a b => ⟨a.warnings ++ b.warnings, a.errors ++ b.errors⟩⟩

def Diag.warn (w : String) : Diag := { warnings := [w] }
def Diag.err (e : String) : Diag := { errors := [e] }
def Diag.ok (d : Diag) : Bool := d.errors.isEmpty

/-- Maximal nesting depth of metadata processed (fuel for the recursion over objects). -/
def mdFuel : Nat := 32

/-! ## §5.1 property types and the description objects -/

/-- The kinds of description objects and other objects of the metadata format. -/
inductive Kind where
  | tableGroup | table | schema | column | foreignKey | reference | dialect | transformation | datatype
  deriving DecidableEq, Repr, Inhabited

/-- §5.1 "There are different types of properties": array, link, URI template, column
    reference, object, natural language, atomic.  Array and object properties record the
    kind of their items / value. -/
inductive PType where
  | array (item : Kind)
  | link
  | uriTemplate
  | columnRef
  | object (k : Kind)
  | natLang
  | atomic
  deriving DecidableEq, Repr, Inhabited

/-- A property of the vocabulary: name, type, whether it is required, and its default. -/
structure PropDef where
  name : String
  ptype : PType
  required : Bool := false
  default : Option Json := none
  deriving Inhabited

/-- §5.7 Inherited properties, with their types and defaults. -/
def inheritedProps : List PropDef :=
  [{ name := "aboutUrl", ptype := .uriTemplate },
   { name := "datatype", ptype := .atomic },
   { name := "default", ptype := .atomic, default := some (.str "") },
   { name := "lang", ptype := .atomic, default := some (.str "und") },
   { name := "null", ptype := .atomic, default := some (.str "") },
   { name := "ordered", ptype := .atomic, default := some (.bool false) },
   { name := "propertyUrl", ptype := .uriTemplate },
   { name := "required", ptype := .atomic, default := some (.bool false) },
   { name := "separator", ptype := .atomic, default := some .null },
   { name := "textDirection", ptype := .atomic, default := some (.str "inherit") },
   { name := "valueUrl", ptype := .uriTemplate }]

def idProp : PropDef := { name := "@id", ptype := .link }
def typeProp : PropDef := { name := "@type", ptype := .atomic }

/-- The properties of each kind of object (§5.3-§5.11), excluding the inherited ones. -/
def ownProps : Kind → List PropDef
  | .tableGroup =>
    [{ name := "tables", ptype := .array .table, required := true },
     { name := "dialect", ptype := .object .dialect },
     { name := "notes", ptype := .array .table },   -- items are interpreted as common properties
     { name := "tableDirection", ptype := .atomic, default := some (.str "auto") },
     { name := "tableSchema", ptype := .object .schema },
     { name := "transformations", ptype := .array .transformation }, idProp, typeProp]
  | .table =>
    [{ name := "url", ptype := .link, required := true },
     { name := "dialect", ptype := .object .dialect },
     { name := "notes", ptype := .array .table },
     { name := "suppressOutput", ptype := .atomic, default := some (.bool false) },
     { name := "tableDirection", ptype := .atomic, default := some (.str "auto") },
     { name := "tableSchema", ptype := .object .schema },
     { name := "transformations", ptype := .array .transformation }, idProp, typeProp]
  | .schema =>
    [{ name := "columns", ptype := .array .column },
     { name := "foreignKeys", ptype := .array .foreignKey },
     { name := "primaryKey", ptype := .columnRef },
     { name := "rowTitles", ptype := .columnRef }, idProp, typeProp]
  | .column =>
    [{ name := "name", ptype := .atomic },
     { name := "suppressOutput", ptype := .atomic, default := some (.bool false) },
     { name := "titles", ptype := .natLang },
     { name := "virtual", ptype := .atomic, default := some (.bool false) }, idProp, typeProp]
  | .foreignKey =>
    [{ name := "columnReference", ptype := .columnRef, required := true },
     { name := "reference", ptype := .object .reference, required := true }]
  | .reference =>
    [{ name := "resource", ptype := .link },
     { name := "schemaReference", ptype := .link },
     { name := "columnReference", ptype := .columnRef, required := true }]
  | .dialect =>
    [{ name := "commentPrefix", ptype := .atomic, default := some (.str "#") },
     { name := "delimiter", ptype := .atomic, default := some (.str ",") },
     { name := "doubleQuote", ptype := .atomic, default := some (.bool true) },
     { name := "encoding", ptype := .atomic, default := some (.str "utf-8") },
     { name := "header", ptype := .atomic, default := some (.bool true) },
     { name := "headerRowCount", ptype := .atomic, default := some (Json.int 1) },
     { name := "lineTerminators", ptype := .atomic, default := some (.arr [.str "\r\n", .str "\n"]) },
     { name := "quoteChar", ptype := .atomic, default := some (.str "\"") },
     { name := "skipBlankRows", ptype := .atomic, default := some (.bool false) },
     { name := "skipColumns", ptype := .atomic, default := some (Json.int 0) },
     { name := "skipInitialSpace", ptype := .atomic, default := some (.bool false) },
     { name := "skipRows", ptype := .atomic, default := some (Json.int 0) },
     { name := "trim", ptype := .atomic, default := some (.bool true) }, idProp, typeProp]
  | .transformation =>
    [{ name := "url", ptype := .link, required := true },
     { name := "scriptFormat", ptype := .link, required := true },
     { name := "targetFormat", ptype := .link, required := true },
     { name := "source", ptype := .atomic },
     { name := "titles", ptype := .natLang }, idProp, typeProp]
  | .datatype =>
    [{ name := "base", ptype := .atomic, default := some (.str "string") },
     { name := "format", ptype := .atomic },
     { name := "length", ptype := .atomic }, { name := "minLength", ptype := .atomic },
     { name := "maxLength", ptype := .atomic },
     { name := "minimum", ptype := .atomic }, { name := "maximum", ptype := .atomic },
     { name := "minInclusive", ptype := .atomic }, { name := "maxInclusive", ptype := .atomic },
     { name := "minExclusive", ptype := .atomic }, { name := "maxExclusive", ptype := .atomic },
     idProp, typeProp]

/-- Kinds on which the inherited properties may appear (§5.3.2, §5.4.2, §5.5, §5.6: "The
    description MAY contain inherited properties"). -/
def Kind.hasInherited : Kind → Bool
  | .tableGroup | .table | .schema | .column => true
  | _ => false

/-- Kinds that may contain common properties (§5.8: "Descriptions of groups of tables, tables,
    schemas and columns"; also transformation definitions §5.10.2 and datatype descriptions
    §5.11.2). -/
def Kind.hasCommon : Kind → Bool
  | .tableGroup | .table | .schema | .column | .transformation | .datatype => true
  | _ => false

def propsOf (k : Kind) : List PropDef := ownProps k ++ (if k.hasInherited then inheritedProps else [])

def findProp (k : Kind) (n : String) : Option PropDef := (propsOf k).find? (·.name = n)

/-- The value `@type` MUST have (§5.3.2 "TableGroup", §5.4.2 "Table", §5.5 "Schema", §5.6
    "Column", §5.9 "Dialect", §5.10.2 "Template", §5.11.2 "Datatype"). -/
def Kind.typeName : Kind → Option String
  | .tableGroup => some "TableGroup" | .table => some "Table" | .schema => some "Schema"
  | .column => some "Column" | .dialect => some "Dialect" | .transformation => some "Template"
  | .datatype => some "Datatype" | _ => none

/-- Number of properties in the catalogue (all kinds, with the inherited ones counted once). -/
theorem catalogue_size :
    (ownProps .tableGroup).length + (ownProps .table).length + (ownProps .schema).length +
    (ownProps .column).length + (ownProps .foreignKey).length + (ownProps .reference).length +
    (ownProps .dialect).length + (ownProps .transformation).length + (ownProps .datatype).length +
    inheritedProps.length = 80 := by decide +kernel

/-! ## §5.8 common properties and Appendix A restrictions -/

/-- §5.8 "common properties whose names are either absolute URLs or prefixed names". -/
def isCommonPropName (k : String) : Bool :=
  !startsWithS k "@" && (splitColon k).isSome

/-- §5.8.2 / A: an allowed value of `@type` on a value object: "a built-in datatype ... a
    prefixed name using any of the pre-defined prefixes ... a string, which MUST be
    interpreted as an absolute URL". -/
def valueTypeOk (s : String) : Bool :=
  (Builtin.ofName s).isSome ||
  (match splitColon s with
   | some (p, _) => (lookupS p csvwPrefixes).isSome || isAbsoluteUrl s
   | none => false)

/-- The legitimate `@type` values of description objects. -/
def descriptionTypes : List String :=
  ["TableGroup", "Table", "Schema", "Column", "Dialect", "Template", "Datatype"]

/-- §5.8.2: "If a @type property is used on an object without a @value property, its value
    MUST be one of: legitimate values for @type ... a prefixed name ... an absolute URL". -/
def nodeTypeOk (s : String) : Bool :=
  descriptionTypes.contains s || (lookupS s csvwTerms).isSome ||
  (match splitColon s with
   | some (p, _) => (lookupS p csvwPrefixes).isSome || isAbsoluteUrl s
   | none => false)

/-- §5.8.2 and Appendix A: the restrictions on (normalized or not) common property values.
    Returns the list of violations (each is an error: §4 "MUST generate errors and stop
    processing if a metadata document ... uses any JSON outside of the restrictions defined
    in section A"). -/
def commonValueErrors (P : Params) : Nat → Json → List String
  | 0, _ => []
  | f + 1, .arr xs => xs.flatMap (commonValueErrors P f)
  | f + 1, j@(.obj kvs) =>
    let keys := kvs.map Prod.fst
    let hasV := keys.contains "@value"
    let e1 : List String :=
      if hasV then
        (if keys.any (fun k => k ≠ "@value" && k ≠ "@type" && k ≠ "@language") then ["@value with other properties"] else []) ++
        (if keys.contains "@type" && keys.contains "@language" then ["@value with both @type and @language"] else []) ++
        (match j.get? "@value" with
         | some (.str _) | some (.num _) | some (.bool _) => []
         | _ => ["@value not a string, number or boolean"]) ++
        (match j.get? "@type" with
         | some (.str t) => if valueTypeOk t then [] else ["@type of a value object out of range"]
         | some _ => ["@type of a value object not a string"]
         | none => []) ++
        (match j.get? "@language" with
         | some (.str l) => if P.isLangTag l then [] else ["invalid @language"]
         | some .null | none => []
         | some _ => ["@language not a string"])
      else
        (match j.get? "@type" with
         | some (.str t) => if nodeTypeOk t then [] else ["@type out of range"]
         | some (.arr ts) => if ts.all (fun t => match t with | .str s => nodeTypeOk s | _ => false) then [] else ["@type out of range"]
         | some _ => ["@type not a string"]
         | none => []) ++
        (if keys.contains "@language" then ["@language without @value"] else [])
    let e2 : List String := match j.get? "@id" with
      | some (.str s) => if startsWithS s "_:" then ["@id is a blank node"] else []
      | some _ => ["@id not a string"]
      | none => []
    let e3 : List String :=
      if keys.any (fun k => startsWithS k "@" && k ≠ "@value" && k ≠ "@type" && k ≠ "@language" && k ≠ "@id")
      then ["keyword other than @value, @type, @language, @id (e.g. @context, @list, @set, @graph)"] else []
    e1 ++ e2 ++ e3 ++ kvs.flatMap (fun (k, v) => if startsWithS k "@" then [] else commonValueErrors P f v)
  | _ + 1, _ => []

/-! ## §6 Normalization of common properties and notes (step 1) -/

/-- The processing context: parameters, base URL, default language. -/
structure Ctx where
  P : Params
  base : String
  lang : Option String

/-- §6 step 1: "If the property is a common property or notes the value MUST be normalized
    as follows: 1. If the value is an array, each value within the array is normalized in
    place ... 2. If the value is a string, replace it with an object with a @value property
    whose value is that string. If a default language is specified, add a @language property
    ... 3. If the value is an object with a @value property, it remains as is. 4. If the value
    is any other object, normalize each property of that object as follows: 1. If the
    property is @id, expand any prefixed names and resolve its value against the base URL.
    2. If the property is @type, then its value remains as is. 3. Otherwise, normalize the
    value of the property as if it were a common property ... 5. Otherwise, the value remains
    as is." -/
def normCommon (c : Ctx) : Nat → Json → Json
  | 0, v => v
  | f + 1, .arr xs => .arr (xs.map (normCommon c f))
  | _ + 1, .str s => .obj ([("@value", .str s)] ++ (match c.lang with | some l => [("@language", .str l)] | none => []))
  | f + 1, j@(.obj kvs) =>
    if j.has "@value" then j else
    .obj (kvs.map fun (k, v) =>
      if k = "@id" then (k, match v with | .str s => .str (c.P.resolve c.base (expandPrefixed s)) | _ => v)
      else if k = "@type" then (k, v)
      else (k, normCommon c f v))
  | _ + 1, v => v

/-! ## §5.2 Top-level @context -/

/-- §5.2: "The @context MUST have one of the following values: A string value of
    http://www.w3.org/ns/csvw, or An array composed of a string followed by an object, where
    the string is http://www.w3.org/ns/csvw and the object represents a local context
    definition, which is restricted to contain either or both of ... @base ... @language".
    Returns (base, language, diagnostics): `@base` is resolved against the document location;
    an invalid `@language` gives a warning. -/
def processContext (P : Params) (docUrl : String) (ctx : Option Json) : String × Option String × Diag :=
  match ctx with
  | some (.str s) => if s = "http://www.w3.org/ns/csvw" then (docUrl, none, {}) else (docUrl, none, Diag.err "invalid @context")
  | some (.arr [.str s, .obj kvs]) =>
    if s ≠ "http://www.w3.org/ns/csvw" then (docUrl, none, Diag.err "invalid @context") else
    if kvs.any (fun (k, _) => k ≠ "@base" && k ≠ "@language") then
      (docUrl, none, Diag.err "@context object with properties other than @base and @language") else
    let (base, d1) : String × Diag := match lookupS "@base" kvs with
      | some (.str b) => (P.resolve docUrl b, {})
      | some _ => (docUrl, Diag.err "@base not a string")
      | none => (docUrl, {})
    let (lang, d2) : Option String × Diag := match lookupS "@language" kvs with
      | some (.str l) => if P.isLangTag l then (some l, {}) else (none, Diag.warn "invalid @language")
      | some _ => (none, Diag.warn "@language not a string")
      | none => (none, {})
    (base, lang, d1 ++ d2)
  | some _ => (docUrl, none, Diag.err "invalid @context")
  | none => (docUrl, none, Diag.err "missing @context")

/-! ## §5.1.3, §5.6 name syntax -/

/-- RFC 6570 `varname` with the restriction of §5.6: "column names are restricted as defined in
    Variables in [URI-TEMPLATE] with the additional provision that names beginning with "_"
    are reserved by this specification and MUST NOT be used within metadata documents".
    `varchar = ALPHA / DIGIT / "_" / pct-encoded`, `varname = varchar *( ["."] varchar )`. -/
def varnameOk (s : String) : Bool :=
  let l := chars s
  let segs := splitOnL ['.'] l
  !l.isEmpty && l.headD '_' ≠ '_' &&
  segs.all (fun seg => !seg.isEmpty && segOk seg)
where segOk : List Char → Bool
  | [] => true
  | '%' :: a :: b :: r => (hexVal a).isSome && (hexVal b).isSome && segOk r
  | c :: r => (c.isAlphanum && c.toNat < 128 || c = '_') && segOk r

/-! ## Atomic property values: §5.3-§5.11 value restrictions -/

def isNonNegInt : Json → Bool
  | .num d => match d.toInt? with | some i => i ≥ 0 | none => false
  | _ => false

def isStr : Json → Bool
  | .str _ => true
  | _ => false

/-- Encoding labels of the WHATWG Encoding Standard (sample: the labels of UTF-8, UTF-16 and
    the common single-byte encodings; the full list is delegated). -/
def encodingLabels : List String :=
  ["utf-8", "utf8", "unicode-1-1-utf-8", "utf-16", "utf-16le", "utf-16be", "iso-8859-1",
   "latin1", "us-ascii", "ascii", "windows-1252", "iso-8859-2", "iso-8859-15", "shift_jis",
   "euc-jp", "gb18030", "gbk", "big5", "euc-kr", "koi8-r", "windows-1251"]

/-- Whether an atomic value is permitted for the property (the "MUST be ..." clauses).
    `datatype` and `null` are handled separately (they are normalized, not only checked). -/
def atomicOk (P : Params) (k : Kind) (n : String) (v : Json) : Bool :=
  if n = "tableDirection" then (match v with | .str s => ["rtl", "ltr", "auto"].contains s | _ => false)
  else if n = "textDirection" then (match v with | .str s => ["rtl", "ltr", "auto", "inherit"].contains s | _ => false)
  else if ["suppressOutput", "virtual", "ordered", "required", "doubleQuote", "header",
           "skipBlankRows", "skipInitialSpace"].contains n then (match v with | .bool _ => true | _ => false)
  else if n = "name" then (match v with | .str s => varnameOk s | _ => false)
  else if n = "default" then isStr v
  else if n = "lang" then (match v with | .str s => P.isLangTag s | _ => false)
  else if n = "separator" then (match v with | .str _ | .null => true | _ => false)
  else if n = "commentPrefix" || n = "delimiter" then isStr v
  else if n = "encoding" then (match v with | .str s => encodingLabels.contains s | _ => false)
  else if n = "headerRowCount" || n = "skipColumns" || n = "skipRows" then isNonNegInt v
  else if n = "lineTerminators" then (match v with | .str _ => true | .arr xs => xs.all isStr | _ => false)
  else if n = "quoteChar" then (match v with | .str _ | .null => true | _ => false)
  else if n = "trim" then (match v with | .bool _ => true | .str s => ["true", "false", "start", "end"].contains s | _ => false)
  else if n = "source" then (match v with | .str s => s = "json" || s = "rdf" | .null => true | _ => false)
  else if n = "base" then (match v with | .str s => (Builtin.ofName s).isSome | _ => false)
  else if n = "format" then (match v with | .str _ | .obj _ => true | _ => false)
  else if n = "length" || n = "minLength" || n = "maxLength" then isNonNegInt v
  else if ["minimum", "maximum", "minInclusive", "maxInclusive", "minExclusive", "maxExclusive"].contains n then
    (match v with | .num _ | .str _ => true | _ => false)
  else if n = "@type" then (match v, k.typeName with | .str s, some t => s = t | _, _ => false)
  else true

/-! ## The processing pass: checks (§4, §5) and normalization (§6) -/

/-- §5.1.6 / §6 step 6: normalize a natural language property value to a map from language
    codes to arrays of strings, with the warnings of §5.1.6. -/
def normNatLang (c : Ctx) (v : Json) : Json × Diag :=
  let dl := c.lang.getD "und"
  match v with
  | .str s => (.obj [(dl, .arr [.str s])], {})
  | .arr xs =>
    let ok := xs.filter isStr
    (.obj [(dl, .arr ok)], if ok.length = xs.length then {} else Diag.warn "non-string titles ignored")
  | .obj kvs =>
    let good := kvs.filterMap fun (k, x) =>
      if !c.P.isLangTag k then none else
      match x with
      | .str s => some (k, Json.arr [.str s])
      | .arr xs => some (k, Json.arr (xs.filter isStr))
      | _ => none
    (.obj good, if good.length = kvs.length then {} else Diag.warn "invalid natural language entries ignored")
  | _ => (.obj [(dl, .arr [])], Diag.warn "natural language property not a string, array or object")

/-- §5.11.2 the errors on a datatype description (after normalization). -/
def datatypeErrors (_P : Params) (dt : Json) : List String :=
  let base := ((dt.get? "base").bind Json.str?).bind Builtin.ofName |>.getD .string
  let natOf (n : String) : Option Int := (dt.get? n).bind fun v => match v with | .num d => d.toInt? | _ => none
  let len := natOf "length"
  let minL := natOf "minLength"
  let maxL := natOf "maxLength"
  let e1 : List String :=
    (match len, minL with | some a, some b => if a < b then ["length < minLength"] else [] | _, _ => []) ++
    (match len, maxL with | some a, some b => if a > b then ["length > maxLength"] else [] | _, _ => []) ++
    (match minL, maxL with | some a, some b => if a > b then ["minLength > maxLength"] else [] | _, _ => []) ++
    (if (len.isSome || minL.isSome || maxL.isSome) && !(base.isStringType || base.isBinary)
     then ["length facet on a datatype that is not a string or binary type"] else [])
  let lex (n : String) : Option String := (dt.get? n).bind fun v => match v with
    | .str s => some s | .num d => some (if d.isInt then d.canonDecimal else d.canonDecimal) | _ => none
  let key (n : String) : Option OrdKey := (lex n).bind (fun s => (lexCanon base s).bind (ordKey base))
  let cmp (a b : String) : Option Ordering := match key a, key b with
    | some x, some y => x.cmp y | _, _ => none
  let hasV (n : String) := (dt.get? n).isSome
  let e2 : List String :=
    (if hasV "minimum" && hasV "minInclusive" && lex "minimum" ≠ lex "minInclusive" then ["minimum differs from minInclusive"] else []) ++
    (if hasV "maximum" && hasV "maxInclusive" && lex "maximum" ≠ lex "maxInclusive" then ["maximum differs from maxInclusive"] else [])
  let minI := if hasV "minInclusive" then "minInclusive" else "minimum"
  let maxI := if hasV "maxInclusive" then "maxInclusive" else "maximum"
  let e3 : List String :=
    (if hasV minI && hasV "minExclusive" then ["both minInclusive and minExclusive"] else []) ++
    (if hasV maxI && hasV "maxExclusive" then ["both maxInclusive and maxExclusive"] else []) ++
    (if cmp maxI minI = some .lt then ["maxInclusive < minInclusive"] else []) ++
    (if cmp "maxExclusive" minI = some .lt || cmp "maxExclusive" minI = some .eq then ["maxExclusive <= minInclusive"] else []) ++
    (if cmp "maxExclusive" "minExclusive" = some .lt then ["maxExclusive < minExclusive"] else []) ++
    (if cmp maxI "minExclusive" = some .lt || cmp maxI "minExclusive" = some .eq then ["maxInclusive <= minExclusive"] else [])
  let anyBound := ["minimum", "maximum", "minInclusive", "maxInclusive", "minExclusive", "maxExclusive"].any hasV
  let e4 : List String := if anyBound && !(base.isNumeric || base.isDateTime || base.isDuration)
    then ["value facet on a datatype that is not numeric, date/time or duration"] else []
  let e5 : List String := match dt.get? "@id" with
    | some (.str i) => if (Builtin.ofIri i).isSome then ["datatype @id is a built-in datatype"] else []
    | _ => []
  e1 ++ e2 ++ e3 ++ e4 ++ e5

/-- Column reference names of a value (§5.1.4): a string or a non-empty array of strings;
    `none` when the value is not of that shape. -/
def colRefNames : Json → Option (List String)
  | .str s => some [s]
  | .arr xs => if xs.isEmpty || !xs.all isStr then none else some (xs.filterMap Json.str?)
  | _ => none

/-- The main pass over a description object of kind `k`: for each member, the checks of
    §4/§5 and the normalization of §6.  `top` marks the top-level object of a document (where
    `@context` is allowed).  Returns the normalized object and diagnostics.  Object
    properties given as a URL are fetched (§6 step 4) with `Params.fetchJson`. -/
def processObject (c : Ctx) : Nat → Kind → Bool → Json → Json × Diag
  | 0, _, _, j => (j, Diag.warn "nesting too deep")
  | f + 1, k, top, j =>
    match j with
    | .obj kvs =>
      let step : (String × Json) → Option (String × Json) × Diag := fun (n, v) =>
        if n = "@context" then (if top then (none, {}) else (none, Diag.err "@context not at top level"))
        else match findProp k n with
        | some pd => processProp c f k pd v
        | none =>
          if k.hasCommon && isCommonPropName n then
            let errs := commonValueErrors c.P mdFuel v
            (some (n, normCommon c mdFuel v), { errors := errs })
          else if n = "notes" then (none, Diag.warn ("property not allowed here: " ++ n))
          else if startsWithS n "@" && n ≠ "@id" && n ≠ "@type" then (none, Diag.err ("invalid keyword " ++ n))
          else if k = .foreignKey || k = .reference then (none, Diag.err ("property not allowed in a foreign key: " ++ n))
          else (none, Diag.warn ("unknown property ignored: " ++ n))
      let results := kvs.map step
      let members := results.filterMap Prod.fst
      let d := results.foldl (fun acc r => acc ++ r.2) {}
      -- required properties
      let missing := (ownProps k).filter (fun pd => pd.required && !(members.any (·.1 = pd.name)))
      let d := d ++ { errors := missing.map (fun pd => "missing required property " ++ pd.name) }
      let obj := Json.obj members
      (obj, d ++ kindChecks c k obj)
    | _ => (j, Diag.warn "not an object")
where
  /-- One property: type-directed checks and normalization. -/
  processProp (c : Ctx) (f : Nat) (k : Kind) (pd : PropDef) (v : Json) : Option (String × Json) × Diag :=
    let n := pd.name
    match pd.ptype with
    | .array item =>
      if n = "notes" then
        match v with
        | .arr xs => (some (n, normCommon c mdFuel (.arr xs)), { errors := commonValueErrors c.P mdFuel (.arr xs) })
        | _ => (some (n, .arr []), Diag.warn "notes not an array")
      else
      match v with
      | .arr xs =>
        let rs := xs.map (fun x => match x with
          | .obj _ => let (o, d) := processObject c f item false x
                      if itemValid item o then (some o, d) else (none, d ++ Diag.warn ("invalid item ignored in " ++ n))
          | _ => (none, Diag.warn ("non-object item ignored in " ++ n)))
        (some (n, .arr (rs.filterMap Prod.fst)), rs.foldl (fun acc r => acc ++ r.2) {})
      | _ => (some (n, .arr []), Diag.warn (n ++ " is not an array"))
    | .link =>
      match v with
      | .str s =>
        if n = "@id" && startsWithS s "_:" then (none, Diag.err "@id starts with _:")
        else (some (n, .str (c.P.normalizeUrl (c.P.resolve c.base (if n = "@id" then expandPrefixed s else s)))), {})
      | _ => (some (n, .str (c.P.resolve c.base "")), Diag.warn (n ++ " is not a string"))
    | .uriTemplate =>
      match v with
      | .str _ => (some (n, v), {})
      | _ => (some (n, .str ""), Diag.warn (n ++ " is not a string"))
    | .columnRef =>
      match colRefNames v with
      | some _ => (some (n, v), {})
      | none => if pd.required then (none, Diag.err ("invalid " ++ n)) else (none, Diag.warn ("invalid " ++ n))
    | .object ok =>
      match v with
      | .obj _ => let (o, d) := processObject c f ok false v; (some (n, o), d)
      | .str url =>
        let u := c.P.resolve c.base url
        match c.P.fetchJson u with
        | some doc =>
          let (b, l, d0) := processContext c.P u (doc.get? "@context")
          let (o, d) := processObject { c with base := b, lang := l } f ok true doc
          let o := if o.has "@id" then o else o.set "@id" (.str u)
          (some (n, o), d0 ++ d)
        | none => (some (n, .obj [("@id", .str u)]), Diag.warn ("could not retrieve " ++ u))
      | _ => (some (n, .obj []), Diag.warn (n ++ " is not a string or object"))
    | .natLang =>
      let (o, d) := normNatLang c v
      (some (n, o), d)
    | .atomic =>
      if n = "@type" then
        (if atomicOk c.P k n v then (some (n, v), {}) else (none, Diag.err ("invalid @type " ++ (match v with | .str s => s | _ => ""))))
      else if n = "datatype" then
        match v with
        | .str s => match Builtin.ofName s with
          | some _ => (some (n, .obj [("base", .str s)]), {})
          | none => (none, Diag.warn "datatype is not a built-in datatype")
        | .obj _ =>
          let (o, d) := processObject c f .datatype false v
          let o := if o.has "base" then o else o.set "base" (.str "string")
          (some (n, o), d ++ { errors := datatypeErrors c.P o })
        | _ => (none, Diag.warn "datatype is not a string or object")
      else if n = "null" then
        match v with
        | .str _ => (some (n, v), {})
        | .arr xs => (some (n, .arr (xs.filter isStr)), if xs.all isStr then {} else Diag.warn "non-string null values ignored")
        | _ => (none, Diag.warn "null is not a string or array")
      else if n = "base" then
        match v with
        | .str s => if (Builtin.ofName s).isSome then (some (n, v), {}) else
            (some (n, .str "string"), Diag.warn "base is not a built-in datatype")
        | _ => (some (n, .str "string"), Diag.warn "base is not a string")
      else if atomicOk c.P k n v then (some (n, v), {})
      else
        -- §4 "if a default value is provided ... generate a warning and use that default
        -- value. If no default value is provided ... behave as if the property had not been
        -- specified"; §5.1.7 boolean atomic properties are false when unset.
        (none, Diag.warn ("invalid value for " ++ n))
  /-- Items of array properties that are "not valid objects of the type expected are
      ignored": transformation definitions must have url, scriptFormat and targetFormat;
      foreign keys must have columnReference and reference. -/
  itemValid (k : Kind) (o : Json) : Bool :=
    match k with
    | .transformation => o.has "url" && o.has "scriptFormat" && o.has "targetFormat"
    | .foreignKey => o.has "columnReference" && o.has "reference"
    | _ => true
  /-- Per-kind checks of §5. -/
  kindChecks (_c : Ctx) (k : Kind) (o : Json) : Diag :=
    match k with
    | .tableGroup =>
      match o.get? "tables" with
      | some (.arr []) => Diag.err "tables is empty"
      | _ => {}
    | .schema =>
      let cols := match o.get? "columns" with | some (.arr cs) => cs | _ => []
      let names := cols.filterMap (fun col => (col.get? "name").bind Json.str?)
      let dup := names.length ≠ (dedupS names).length
      let virt := (cols.map (fun col => match col.get? "virtual" with | some (.bool b) => b | _ => false))
      let virtOk := virtualLastB virt
      { errors := (if dup then ["duplicate column names"] else []) ++ (if virtOk then [] else ["virtual column before a non-virtual column"]) }
    | .reference =>
      if o.has "resource" && o.has "schemaReference" then Diag.err "reference has both resource and schemaReference"
      else if !o.has "resource" && !o.has "schemaReference" then Diag.err "reference has neither resource nor schemaReference"
      else {}
    | _ => {}
  virtualLastB : List Bool → Bool
    | [] => true
    | b :: bs => (if b then bs.all id else true) && virtualLastB bs

/-- Process a metadata document fetched from `docUrl`: §5.2 context, the top-level object
    (a table group or a single table), and the check that column references name columns
    (§5.1.4, done per schema in `checkColumnRefs`). -/
def topKind (j : Json) : Kind :=
  if j.has "tables" then .tableGroup
  else match j.get? "@type" with
    | some (.str "TableGroup") => .tableGroup
    | _ => .table

def processMetadata (P : Params) (docUrl : String) (j : Json) : Json × Diag :=
  match j with
  | .obj _ =>
    let (base, lang, d0) := processContext P docUrl (j.get? "@context")
    let (o, d) := processObject { P := P, base := base, lang := lang } mdFuel (topKind j) true j
    (o, d0 ++ d)
  | _ => (j, Diag.err "metadata document is not a JSON object")

/-! ## §6 coercion into a table group, and §5.1.4 column references -/

/-- Model §6.1 step 2 "coercing UM into a table group description, if necessary": a table
    description becomes the only table of a group. -/
def asTableGroup (j : Json) : Json :=
  if j.has "tables" then j
  else
    let common := j.members.filter (fun (k, _) => k = "@id" && false)
    .obj (common ++ [("tables", .arr [j])])

/-- The tables of a (coerced) group. -/
def groupTables (g : Json) : List Json :=
  match g.get? "tables" with | some (.arr ts) => ts | _ => []

/-- The schema of a table: its own `tableSchema`, else the group's (§5.4.2). -/
def tableSchemaOf (g t : Json) : Json :=
  match t.get? "tableSchema" with
  | some s => s
  | none => (g.get? "tableSchema").getD (.obj [])

def schemaColumns (s : Json) : List Json :=
  match s.get? "columns" with | some (.arr cs) => cs | _ => []

def schemaColumnNames (s : Json) : List String :=
  (schemaColumns s).filterMap fun col => (col.get? "name").bind Json.str?

/-- §5.1.4 "Compliant applications MUST issue a warning and proceed as if the column
    reference property had not been specified if ... any of the supplied strings do not
    reference one or more columns" (primaryKey, rowTitles); for foreign keys the
    columnReference is required, hence an error. -/
def checkColumnRefs (s : Json) : Json × Diag :=
  let names := schemaColumnNames s
  let ok (v : Json) : Bool := match colRefNames v with
    | some ns => ns.all names.contains
    | none => false
  let (s, d1) := match s.get? "primaryKey" with
    | some v => if ok v then (s, ({} : Diag)) else (s.erase "primaryKey", Diag.warn "primaryKey references unknown columns")
    | none => (s, {})
  let (s, d2) := match s.get? "rowTitles" with
    | some v => if ok v then (s, ({} : Diag)) else (s.erase "rowTitles", Diag.warn "rowTitles references unknown columns")
    | none => (s, {})
  let fks := match s.get? "foreignKeys" with | some (.arr fs) => fs | _ => []
  let bad : List String := fks.filterMap (fun fk =>
    match fk.get? "columnReference" with
    | some v => if ok v then none else some "foreign key columnReference references unknown columns"
    | none => none)
  let d3 : Diag := { errors := bad }
  (s, d1 ++ d2 ++ d3)

/-! ## §5.9 Dialect descriptions → parsing flags -/

def jBool (j : Json) (n : String) : Option Bool := (j.get? n).bind fun v => match v with | .bool b => some b | _ => none
def jNat (j : Json) (n : String) : Option Nat := (j.get? n).bind fun v => match v with
  | .num d => d.toInt?.map Int.toNat | _ => none
def jStr (j : Json) (n : String) : Option String := (j.get? n).bind Json.str?

/-- §5.9: the flags set by a (normalized) dialect description.  Defaults are those of the
    property definitions of §5.9 (commentPrefix "#", trim true; see Observations M2, M3). -/
def dialectFlags (d : Json) : Flags :=
  let quote : Option String := match d.get? "quoteChar" with
    | some .null => none
    | some (.str s) => some s
    | _ => some "\""
  let esc : Option String :=
    if quote.isNone then none
    else if jBool d "doubleQuote" = some false then some "\\" else some "\""
  let hrc : Nat := match jNat d "headerRowCount" with
    | some n => n
    | none => if jBool d "header" = some false then 0 else 1
  let trim : TrimFlag := match d.get? "trim" with
    | some (.bool true) | some (.str "true") => .yes
    | some (.bool false) | some (.str "false") => .no
    | some (.str "start") => .start
    | some (.str "end") => .stop
    | _ => match jBool d "skipInitialSpace" with
      | some true => .start
      | some false => .no
      | none => .yes
  let lts : List String := match d.get? "lineTerminators" with
    | some (.str s) => [s]
    | some (.arr xs) => xs.filterMap Json.str?
    | _ => ["\r\n", "\n"]
  { commentPrefix := some ((jStr d "commentPrefix").getD "#"),
    delimiter := (jStr d "delimiter").getD ",",
    encoding := (jStr d "encoding").getD "utf-8",
    escapeChar := esc,
    headerRowCount := hrc,
    lineTerminators := lts,
    quoteChar := quote,
    skipBlankRows := (jBool d "skipBlankRows").getD false,
    skipColumns := (jNat d "skipColumns").getD 0,
    skipRows := (jNat d "skipRows").getD 0,
    trim := trim }

/-- §5.9 "The default dialect description for CSV files". -/
def defaultDialect : Json :=
  .obj [("encoding", .str "utf-8"), ("lineTerminators", .arr [.str "\r\n", .str "\n"]),
        ("quoteChar", .str "\""), ("doubleQuote", .bool true), ("skipRows", Json.int 0),
        ("commentPrefix", .str "#"), ("header", .bool true), ("headerRowCount", Json.int 1),
        ("delimiter", .str ","), ("skipColumns", Json.int 0), ("skipBlankRows", .bool false),
        ("skipInitialSpace", .bool false), ("trim", .bool false)]

/-- Observation M3: the default dialect description of §5.9 sets trim to false, while the
    trim property's own default (and the Model §8 flag default) is true. -/
theorem default_dialect_trim : (dialectFlags defaultDialect).trim = .no ∧ (dialectFlags (.obj [])).trim = .yes := by
  decide +kernel

/-- Observation M2 (erratum #801): the Model §8 comment prefix default is null, the Metadata
    §5.9 default is "#". -/
theorem comment_prefix_defaults :
    (({} : Flags).commentPrefix = none) ∧ (dialectFlags (.obj [])).commentPrefix = some "#" := by decide +kernel

/-- Example 22 of the Model: delimiter tab, skipRows 4, skipColumns 1, commentPrefix #. -/
example : let fl := dialectFlags (.obj [("delimiter", .str "\t"), ("skipRows", Json.int 4),
      ("skipColumns", Json.int 1), ("commentPrefix", .str "#")])
    fl.delimiter = "\t" ∧ fl.skipRows = 4 ∧ fl.skipColumns = 1 ∧ fl.headerRowCount = 1 := by decide +kernel

/-! ## §5.5.1, §5.4.3, §5.3.3 Compatibility -/

/-- Titles of a normalized column description as (value, language) pairs. -/
def titlePairs (col : Json) : List (String × String) :=
  match col.get? "titles" with
  | some (.obj kvs) => kvs.flatMap fun (l, v) => match v with
    | .arr xs => xs.filterMap (fun x => x.str?.map (·, l))
    | .str s => [(s, l)]
    | _ => []
  | _ => []

/-- §5.5.1 "languages match if they are equal when truncated, as defined in [BCP47], to the
    length of the shortest language tag"; "und matches any language".  Truncation is by
    subtags. -/
def langMatch (a b : String) : Bool :=
  if a = "und" || b = "und" then true else
  let sa := splitOnS a "-"
  let sb := splitOnS b "-"
  let n := min sa.length sb.length
  (sa.take n).map (fun s => String.ofList ((chars s).map Char.toLower)) =
    (sb.take n).map (fun s => String.ofList ((chars s).map Char.toLower))

/-- §5.5.1 column description compatibility. -/
def columnsCompatible (validating : Bool) (a b : Json) : Bool :=
  let na := jStr a "name"
  let nb := jStr b "name"
  let ta := titlePairs a
  let tb := titlePairs b
  (na.isNone && ta.isEmpty) || (nb.isNone && tb.isEmpty) ||
  (na.isSome && na = nb) ||
  ta.any (fun (v, l) => tb.any (fun (v', l') => v = v' && langMatch l l')) ||
  (!validating && ((na.isSome && ta.isEmpty && nb.isNone && !tb.isEmpty) ||
                   (nb.isSome && tb.isEmpty && na.isNone && !ta.isEmpty)))

def isVirtualCol (c : Json) : Bool := jBool c "virtual" = some true

/-- §5.5.1 "Two schemas are compatible if they have the same number of non-virtual column
    descriptions, and the non-virtual column descriptions at the same index within each are
    compatible with each other." -/
def schemasCompatible (validating : Bool) (s1 s2 : Json) : Bool :=
  let c1 := (schemaColumns s1).filter (!isVirtualCol ·)
  let c2 := (schemaColumns s2).filter (!isVirtualCol ·)
  c1.length = c2.length && (c1.zip c2).all (fun (a, b) => columnsCompatible validating a b)

/-- §5.4.3 "Two table descriptions are compatible if they have equivalent normalized url
    properties, and have compatible schemas". -/
def tablesCompatible (P : Params) (validating : Bool) (g1 t1 g2 t2 : Json) : Bool :=
  (jStr t1 "url").map P.normalizeUrl = (jStr t2 "url").map P.normalizeUrl &&
  schemasCompatible validating (tableSchemaOf g1 t1) (tableSchemaOf g2 t2)

/-- §5.3.3 "Two table group descriptions are compatible if any table descriptions they
    contain with matching normalized url properties are themselves compatible". -/
def groupsCompatible (P : Params) (validating : Bool) (g1 g2 : Json) : Bool :=
  (groupTables g1).all fun t1 => (groupTables g2).all fun t2 =>
    (jStr t1 "url").map P.normalizeUrl ≠ (jStr t2 "url").map P.normalizeUrl ||
    tablesCompatible P validating g1 t1 g2 t2

/-! ## Appendix A.1 URL compaction -/

/-- "1. If the URL exactly matches the absolute IRI associated with a term in
    [csvw-context], replace the URL with that term. 2. Otherwise, if the URL starts with the
    absolute IRI associated with a term in [csvw-context], replace the matched part of that
    URL with the term separated with a : (U+0040) to create a prefixed name. If the resulting
    prefixed name is rdf:type, replace with @type."  (The text says "a : (U+0040)"; U+0040 is
    `@`, `:` is U+003A: Observation M5.) -/
def compactUrl (u : String) : String :=
  match csvwTerms.find? (fun (_, i) => i = u) with
  | some (t, _) => t
  | none =>
    match csvwPrefixes.find? (fun (_, ns) => startsWithS u ns && slen u > slen ns) with
    | some (p, ns) =>
      let r := p ++ ":" ++ String.ofList ((chars u).drop (slen ns))
      if r = "rdf:type" then "@type" else r
    | none => u

example : compactUrl "http://schema.org/name" = "schema:name" := by decide +kernel
example : compactUrl "http://www.w3.org/1999/02/22-rdf-syntax-ns#type" = "@type" := by decide +kernel
example : compactUrl "http://www.w3.org/ns/csvw#JSON" = "json" := by decide +kernel
example : compactUrl "http://example.org/x" = "http://example.org/x" := by decide +kernel

end Owl2Verify.SemWeb.Full.Csvw
