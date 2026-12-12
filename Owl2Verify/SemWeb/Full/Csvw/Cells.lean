import Owl2Verify.SemWeb.Full.Csvw.Model

/-!
  Owl2Verify.SemWeb.Full.Csvw.Cells

  Model §6.4 "Parsing Cells": the nine steps that turn the string value of a cell into its
  value annotation, with the formats of §6.4.2 (numbers), §6.4.3 (booleans), §6.4.4 (dates and
  times, the closed list of patterns transcribed), §6.4.5 (durations), §6.4.6 (other types),
  and the length and value constraints of §4.6.1 and §4.6.2.

  Delegated: UAX 35 number patterns (`Params.numberPattern`) and ECMAScript regular
  expressions (`Params.regexMatch`).  Metadata warnings (an invalid `format`) are returned
  separately from cell errors.
-/

namespace Owl2Verify.SemWeb.Full.Csvw

/-! ## §6.4.2 Formats for numeric types -/

/-- Result of parsing a numeric string. -/
inductive NumParse where
  /-- a finite value, whether a decimalChar / an exponent occurred -/
  | ok (d : Dec) (hadDecimal hadExp : Bool)
  | special (v : FVal)
  | bad (why : String)
  deriving DecidableEq, Repr

/-- Digits and groupChar strings of step 3: returns (digits reversed, consecutive-groupChar
    flag, rest). -/
def numIntPart (gc : List Char) : Nat → List Char → Bool → Bool → List Char → List Char × Bool × List Char
  | 0, acc, _, cons, l => (acc, cons, l)
  | _ + 1, acc, _, cons, [] => (acc, cons, [])
  | f + 1, acc, lastG, cons, l@(c :: cs) =>
    if isDigit c then numIntPart gc f (c :: acc) false cons cs
    else match (if gc.isEmpty then none else dropPrefixL gc l) with
      | some r => numIntPart gc f acc true (cons || lastG) r
      | none => (acc, cons, l)

/-- §6.4.2 "If the groupChar is specified, but no pattern is supplied ... MUST recognise and
    parse numbers that consist of: 1. an optional + or - sign, 2. followed by a decimal digit
    (0-9), 3. followed by any number of decimal digits (0-9) and the string specified as the
    groupChar, 4. followed by an optional decimalChar followed by one or more decimal digits
    (0-9), 5. followed by an optional exponent, consisting of an E followed by an optional + or
    - sign followed by one or more decimal digits (0-9), or 6. followed by an optional percent
    (%) or per-mille (‰) sign. or that are one of the special values: 1. NaN, 2. INF, or 3.
    -INF."  The list says what implementations MUST at least recognise; it forbids nothing (review
    NDW-43 refuted Observation C2 as a defect).  This transcription accepts exactly the listed
    forms (an exponent or a percent/per-mille sign, not both), which the text permits.  "Implementations MUST use the sign, exponent, percent, and per-mille
    signs ... "-25%" must be interpreted as -0.25 and the string value "1E6" as 1000000." -/
def parseNumberNoPattern (dc gc : List Char) (l : List Char) : NumParse :=
  if l = (chars "NaN") then .special .nan
  else if l = (chars "INF") then .special .posInf
  else if l = (chars "-INF") then .special .negInf
  else
  let (neg, r) := takeSign l
  match r with
  | c :: _ =>
    if !isDigit c then .bad "does not start with a digit" else
    match numIntPart gc (r.length + 1) [] false false r with
    | (ipRev, cons, r) =>
    if cons then .bad "two consecutive groupChar strings" else
    let (fp, hadDec, r) := match (if dc.isEmpty then none else dropPrefixL dc r) with
      | some r' => let (f, r'') := spanDigits r'; (f, true, r'')
      | none => ([], false, r)
    if hadDec && fp.isEmpty then .bad "decimalChar not followed by digits" else
    let (ex, hadExp, ok, r) := match r with
      | 'E' :: r' =>
        let (eneg, r'') := takeSign r'
        let (ed, r3) := spanDigits r''
        (if eneg then -(digitsToNat ed : Int) else (digitsToNat ed : Int), true, !ed.isEmpty, r3)
      | _ => (0, false, true, r)
    if !ok then .bad "exponent without digits" else
    let (scale, r) : Int × List Char := match r with
      | ['%'] => (-2, [])
      | ['‰'] => (-3, [])
      | _ => (0, r)
    if !r.isEmpty || (hadExp && scale ≠ 0) then .bad "does not match the numeric format" else
    let m : Int := digitsToNat (ipRev.reverse ++ fp)
    .ok ⟨if neg then -m else m, ex - (fp.length : Int) + scale⟩ hadDec hadExp
  | [] => .bad "empty"

/-- The parts of a numeric `format` annotation: (decimalChar, groupChar, pattern, warnings).
    "If the datatype format annotation is a single string, this is interpreted in the same way
    as if it were an object with a pattern property whose value is that string."  Non-string
    values: "implementations MUST issue a warning and proceed as if the property had not been
    specified". -/
def numFormatParts (fmt : Json) : String × Option String × Option String × List String :=
  match fmt with
  | .str p => (".", none, some p, [])
  | .obj _ =>
    let w1 : List String := match fmt.get? "decimalChar" with
      | some (.str _) | none => [] | _ => ["decimalChar is not a string"]
    let w2 : List String := match fmt.get? "groupChar" with
      | some (.str _) | none => [] | _ => ["groupChar is not a string"]
    let w3 : List String := match fmt.get? "pattern" with
      | some (.str _) | none => [] | _ => ["pattern is not a string"]
    (((fmt.get? "decimalChar").bind Json.str?).getD ".", (fmt.get? "groupChar").bind Json.str?,
     (fmt.get? "pattern").bind Json.str?, w1 ++ w2 ++ w3)
  | _ => (".", none, none, ["numeric format is not a string or an object"])

/-- Result of parsing one string against the datatype: the canonical lexical form or an
    error, plus metadata warnings. -/
structure Parsed where
  canon : Option String
  errors : List String := []
  warnings : List String := []
  deriving Inhabited

/-- §6.4.2 for a numeric base `b`: format (or XSD lexical form when there is no format),
    the "MUST add a validation error" rules, and the canonical form. -/
def parseNumeric (P : Params) (b : Builtin) (fmt : Option Json) (s : String) : Parsed :=
  match fmt with
  | none =>
    match lexCanon b s with
    | some c => { canon := some c }
    | none => { canon := none, errors := ["not a valid " ++ b.name] }
  | some f =>
    let (dc, gc, pat, warns) := numFormatParts f
    let viaPattern : Option (Option Dec) × List String := match pat with
      | some p => match P.numberPattern p dc (gc.getD ",") with
        | some parser => (some (parser s), [])
        | none => (none, ["invalid or unsupported number pattern"])
      | none => (none, [])
    let warns := warns ++ viaPattern.2
    let np : NumParse := match viaPattern.1 with
      | some (some d) =>
        .ok d (containsS s dc) (containsS s "E")
      | some none => .bad "not in the format specified in the pattern"
      | none => parseNumberNoPattern (chars dc) ((gc.map chars).getD []) (chars s)
    let finish (c : Option String) (e : List String) : Parsed :=
      { canon := c, errors := e, warnings := warns }
    match np with
    | .bad why => finish none [why]
    | .special v =>
      if b.isA .decimal then finish none ["special value with a decimal type"]
      else finish (some v.canon) []
    | .ok d hadDec hadExp =>
      if b.isA .integer && hadDec then finish none ["contains the decimalChar with an integer type"]
      else if b.isA .decimal && hadExp then finish none ["contains an exponent with a decimal type"]
      else if b.isA .integer then
        match d.toInt? with
        | some i => if intRange b i then finish (some (intCanon i)) [] else finish none ["out of range for " ++ b.name]
        | none => finish none ["not an integer"]
      else if b.isA .decimal then finish (some d.canonDecimal) []
      else finish (some d.canonDouble) []

/-! ## §6.4.3 Formats for booleans -/

/-- "the datatype format annotation provides the true value followed by the false value,
    separated by |. ... If the format does not follow this syntax, implementations MUST issue
    a warning and proceed as if no format had been provided." -/
def parseBoolean (fmt : Option Json) (s : String) : Parsed :=
  let noFmt (w : List String) : Parsed :=
    match lexCanon .boolean s with
    | some c => { canon := some c, warnings := w }
    | none => { canon := none, errors := ["not a valid boolean"], warnings := w }
  match fmt with
  | some (.str f) =>
    match splitOnS f "|" with
    | [t, fl] =>
      if s = t then { canon := some "true" } else if s = fl then { canon := some "false" }
      else { canon := none, errors := ["boolean value not matching the format"] }
    | _ => noFmt ["boolean format not of the form true|false"]
  | some _ => noFmt ["boolean format not a string"]
  | none => noFmt []

/-! ## §6.4.4 Formats for dates and times -/

/-- A token of a date/time format pattern (UAX 35 date field symbols, as far as used by the
    patterns the document lists). -/
inductive DTok where
  | field (c : Char) (n : Nat)
  | lit (c : Char)
  deriving DecidableEq, Repr

def isPatternLetter (c : Char) : Bool := (chars "yMdHmsSXx").contains c

/-- Tokenise a pattern into runs of the same field letter and literal characters. -/
def tokenizeAux : Nat → List Char → List DTok
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, c :: cs =>
    if isPatternLetter c then
      let run := cs.takeWhile (· = c)
      DTok.field c (run.length + 1) :: tokenizeAux f (cs.drop run.length)
    else DTok.lit c :: tokenizeAux f cs

def tokenize (p : String) : List DTok := tokenizeAux (slen p + 1) (chars p)

/-- "The following date format patterns MUST be recognized by implementations". -/
def datePatterns : List String :=
  ["yyyy-MM-dd", "yyyyMMdd", "dd-MM-yyyy", "d-M-yyyy", "MM-dd-yyyy", "M-d-yyyy", "dd/MM/yyyy",
   "d/M/yyyy", "MM/dd/yyyy", "M/d/yyyy", "dd.MM.yyyy", "d.M.yyyy", "MM.dd.yyyy", "M.d.yyyy"]

/-- "The following time format patterns MUST be recognized": `HH:mm:ss.S` with one or more
    trailing S characters, `HH:mm:ss`, `HHmmss`, `HH:mm`, `HHmm`. -/
def timePatternOk (p : String) : Bool :=
  p = "HH:mm:ss" || p = "HHmmss" || p = "HH:mm" || p = "HHmm" ||
  (startsWithS p "HH:mm:ss." && slen p > 9 && allL (· = 'S') ((chars p).drop 9))

/-- "The following date/time format patterns MUST be recognized": `yyyy-MM-ddTHH:mm:ss.S+`,
    `yyyy-MM-ddTHH:mm:ss`, `yyyy-MM-ddTHH:mm`, and "any of the date formats above, followed
    by a single space, followed by any of the time formats above". -/
def dateTimePatternOk (p : String) : Bool :=
  (match dropPrefixL (chars "yyyy-MM-ddT") (chars p) with
   | some t => let t := String.ofList t
               t = "HH:mm:ss" || t = "HH:mm" || (startsWithS t "HH:mm:ss." && slen t > 9 && allL (· = 'S') ((chars t).drop 9))
   | none => false) ||
  datePatterns.any (fun d => match dropPrefixL (chars (d ++ " ")) (chars p) with
    | some t => timePatternOk (String.ofList t)
    | none => false)

/-- "Implementations MUST also recognise date, time, and date/time format patterns that end
    with timezone markers consisting of between one and three x or X characters, possibly
    after a single space": splits the pattern into (core, separator space?, marker). -/
def splitTzMarker (p : String) : String × Bool × Option (Char × Nat) :=
  let l := (chars p).reverse
  let run := l.takeWhile (fun c => c = 'x' || c = 'X')
  let n := run.length
  if n = 0 || n > 3 || !(run.all (· = run.headD 'x')) then (p, false, none) else
  let rest := l.drop n
  match rest with
  | ' ' :: r => (String.ofList r.reverse, true, some (run.headD 'x', n))
  | r => (String.ofList r.reverse, false, some (run.headD 'x', n))

/-- Whether a pattern is recognised for the base. -/
def dtPatternRecognised (b : Builtin) (p : String) : Bool :=
  let (core, _, _) := splitTzMarker p
  if b = .date then datePatterns.contains core
  else if b = .time then timePatternOk core
  else if b = .dateTime || b = .dateTimeStamp then dateTimePatternOk core
  else false

/-- Match a timezone marker: X: `-08`, `+0530`, `Z`; XX: `-0800`, `+0530`, `Z`; XXX:
    `-08:00`, `+05:30`, `Z`; x/xx/xxx: the same without `Z`.  Returns the XSD text. -/
def matchTz (c : Char) (n : Nat) (l : List Char) : Option (List Char) :=
  match l with
  | ['Z'] => if c = 'X' then some ['Z'] else none
  | s :: r =>
    if s ≠ '+' && s ≠ '-' then none else
    let hh := r.take 2
    let rest := r.drop 2
    if hh.length ≠ 2 || !allL isDigit hh then none else
    let mm : Option (List Char) :=
      if n = 1 then (if rest.isEmpty then some ['0', '0'] else if rest.length = 2 && allL isDigit rest then some rest else none)
      else if n = 2 then (if rest.length = 2 && allL isDigit rest then some rest else none)
      else (match rest with | [':', a, b] => if isDigit a && isDigit b then some [a, b] else none | _ => none)
    mm.map (fun m => s :: hh ++ [':'] ++ m)
  | [] => none

/-- Match the value against the pattern tokens, collecting fields. -/
def matchDTAux : Nat → List DTok → List Char → List (Char × List Char) → Option (List (Char × List Char))
  | 0, _, _, _ => none
  | _ + 1, [], [], acc => some acc
  | _ + 1, [], _ :: _, _ => none
  | f + 1, .lit c :: ts, l, acc => match l with
    | d :: r => if c = d then matchDTAux f ts r acc else none
    | [] => none
  | f + 1, .field c n :: ts, l, acc =>
    -- fixed width for runs of two or more (and yyyy); one or two digits for single M, d;
    -- one up to n digits for S
    let (ds, _) := spanDigits l
    if c = 'S' then
      let k := min n ds.length
      if k = 0 then none else matchDTAux f ts (l.drop k) (acc ++ [(c, l.take k)])
    else if n = 1 then
      if ds.length ≥ 2 then
        match matchDTAux f ts (l.drop 2) (acc ++ [(c, l.take 2)]) with
        | some r => some r
        | none => matchDTAux f ts (l.drop 1) (acc ++ [(c, l.take 1)])
      else if ds.length = 1 then matchDTAux f ts (l.drop 1) (acc ++ [(c, l.take 1)])
      else none
    else if ds.length ≥ n then matchDTAux f ts (l.drop n) (acc ++ [(c, l.take n)])
    else none

def fieldVal (fs : List (Char × List Char)) (c : Char) : Option (List Char) := (fs.find? (·.1 = c)).map (·.2)

/-- §6.4.4: parse a date/time value with a recognised pattern; the result is the XSD
    lexical form, validated by `lexCanon`. -/
def parseDateTimeFmt (b : Builtin) (p : String) (s : String) : Option String :=
  let (core, sp, tz) := splitTzMarker p
  -- split the value: the timezone text is at the end
  let toks := tokenize core
  let tryTz (valCore tzText : List Char) : Option String :=
    match matchDTAux (valCore.length + toks.length + 2) toks valCore [] with
    | none => none
    | some fs =>
      let tzX : Option (List Char) := match tz with
        | some (c, n) => matchTz c n tzText
        | none => if tzText.isEmpty then some [] else none
      match tzX with
      | none => none
      | some tzx =>
        let two (c : Char) : List Char := padZero 2 ((fieldVal fs c).getD ['0', '0'])
        let dateL : List Char := ((fieldVal fs 'y').getD []) ++ ['-'] ++ two 'M' ++ ['-'] ++ two 'd'
        let frac : List Char := match fieldVal fs 'S' with | some f => '.' :: f | none => []
        let timeL : List Char := two 'H' ++ [':'] ++ two 'm' ++ [':'] ++ two 's' ++ frac
        let txt := if b = .date then dateL else if b = .time then timeL else dateL ++ ['T'] ++ timeL
        lexCanon b (String.ofList (txt ++ tzx))
  match tz with
  | none => tryTz (chars s) []
  | some _ =>
    -- try every split point for the timezone text (at most 6 characters)
    let l := (chars s)
    let cands := (List.range 7).filterMap fun k =>
      if k > l.length then none else
      let core := l.take (l.length - k)
      let tzt := l.drop (l.length - k)
      let core := if sp then (match core.reverse with | ' ' :: r => some r.reverse | _ => none) else some core
      core.bind (fun c => tryTz c tzt)
    cands.head?

def parseDateTime (b : Builtin) (fmt : Option Json) (s : String) : Parsed :=
  let noFmt (w : List String) : Parsed :=
    match lexCanon b s with
    | some c => { canon := some c, warnings := w }
    | none => { canon := none, errors := ["not a valid " ++ b.name], warnings := w }
  match fmt with
  | some (.str p) =>
    if dtPatternRecognised b p then
      match parseDateTimeFmt b p s with
      | some c => { canon := some c }
      | none => { canon := none, errors := ["value not matching the date/time format"] }
    else noFmt ["date/time format pattern invalid or not recognised"]
  | some _ => noFmt ["date/time format not a string"]
  | none => noFmt []

/-! ## §6.4.5 durations and §6.4.6 other types: regular expressions -/

/-- "the datatype format annotation provides a regular expression for the string values,
    with syntax and processing defined by [ECMASCRIPT]. If the supplied value is not a valid
    regular expression, implementations MUST issue a warning and proceed as if no format had
    been provided."  The value must also be in the lexical space of the base. -/
def parseWithRegex (P : Params) (b : Builtin) (fmt : Option Json) (s : String) : Parsed :=
  let lex (w : List String) : Parsed :=
    match lexCanon b s with
    | some c => { canon := some c, warnings := w }
    | none => { canon := none, errors := ["not a valid " ++ b.name], warnings := w }
  match fmt with
  | some (.str re) =>
    match P.regexMatch re s with
    | none => lex ["invalid regular expression"]
    | some true => lex []
    | some false => { canon := none, errors := ["value not matching the format"] }
  | some _ => lex ["format not a string"]
  | none => lex []

/-- §6.4 step 8 "parse the string using the datatype format if one is specified": dispatch on
    the base. -/
def parseAtom (P : Params) (dt : Datatype) (s : String) : Parsed :=
  let b := dt.base
  if b.isNumeric then parseNumeric P b dt.format s
  else if b = .boolean then parseBoolean dt.format s
  else if b = .date || b = .time || b = .dateTime || b = .dateTimeStamp then parseDateTime b dt.format s
  else parseWithRegex P b dt.format s

/-! ## §6.4 the steps -/

def replaceWsL : List Char → List Char
  | [] => []
  | c :: cs => (if c = '\r' || c = '\n' || c = '\t' then ' ' else c) :: replaceWsL cs

def collapseWsL : List Char → List Char
  | [] => []
  | c :: cs =>
    let r := collapseWsL cs
    if isWs c then (match r with | d :: _ => if isWs d then r else ' ' :: r | [] => [' ']) else c :: r

/-- §4.6.1 and §4.6.2 for one parsed value. -/
def checkConstraints (dt : Datatype) (canon : String) : List String :=
  let b := dt.base
  let len := valueLength b canon
  let e1 := match dt.length with | some n => if len ≠ n then ["length"] else [] | none => []
  let e2 := match dt.minLength with | some n => if len < n then ["minLength"] else [] | none => []
  let e3 := match dt.maxLength with | some n => if len > n then ["maxLength"] else [] | none => []
  let key := ordKey b canon
  let bound (o : Option String) (bad : Ordering → Bool) (name : String) : List String :=
    match o, key with
    | some lim, some k =>
      match (lexCanon b lim).bind (ordKey b) with
      | some kl => match k.cmp kl with
        | some c => if bad c then [name] else []
        | none => [name ++ " (incomparable)"]
      | none => [name ++ " (bound not in the lexical space)"]
    | _, _ => []
  e1 ++ e2 ++ e3 ++
  bound dt.minimum (· == .lt) "minimum" ++ bound dt.maximum (· == .gt) "maximum" ++
  bound dt.minExclusive (· != .gt) "minExclusive" ++ bound dt.maxExclusive (· != .lt) "maxExclusive"

/-- The column annotations used by §6.4. -/
structure CellSpec where
  datatype : Datatype := Datatype.ofBuiltin .string
  default : String := ""
  lang : String := "und"
  null : List String := [""]
  required : Bool := false
  separator : Option String := none
  deriving Inhabited

def Column.spec (c : Column) : CellSpec :=
  { datatype := c.datatype, default := c.default, lang := c.lang, null := c.null,
    required := c.required, separator := c.separator }

/-- The result of parsing a cell. -/
structure CellResult where
  value : CellValue
  errors : List String := []
  warnings : List String := []
  /-- §6.4 step 5 "set the list annotation on the cell to true" -/
  isList : Bool := false
  deriving Inhabited

def langOf (spec : CellSpec) : Option String := if spec.lang = "und" then none else some spec.lang

/-- Steps 6 to 9 for one string (of a list or of the whole cell). -/
def parseItem (P : Params) (spec : CellSpec) (s : String) : Atom × List String × List String :=
  -- step 6
  let s := if s.isEmpty then spec.default else s
  -- step 7
  if spec.null.contains s then
    (.null, if spec.separator.isNone && spec.required then ["required value is null"] else [], [])
  else
  -- step 8
  let dt := spec.datatype
  let withLang : Bool := dt.base = .string
  let p := parseAtom P dt s
  match p.canon with
  | none => (.val s .string none (if withLang then langOf spec else none), p.errors, p.warnings)
  | some c =>
    -- step 9
    let errs := p.errors ++ checkConstraints dt c
    (.val c dt.base dt.id (if withLang then langOf spec else none), errs, p.warnings)

def parseItems (P : Params) (spec : CellSpec) : List String → List Atom × List String × List String
  | [] => ([], [], [])
  | s :: ss =>
    let (a, e, w) := parseItem P spec s
    let (as, es, ws) := parseItems P spec ss
    (a :: as, e ++ es, w ++ ws)

/-- Model §6.4 "The process of parsing the string value into a single value or a list of
    values", steps 1-9.  MODELLING NOTES: in step 3 the default replaces the string and the
    remaining steps (4-9) apply to it; "whitespace" is `isWs`; a column `lang` of `und` gives
    no language tag. -/
def parseCell (P : Params) (spec : CellSpec) (raw : String) : CellResult :=
  let b := spec.datatype.base
  let keepWs1 := [Builtin.string, .json, .xml, .html, .anyAtomicType].contains b
  let keepWs2 := keepWs1 || b = .normalizedString
  -- step 1
  let l := if keepWs1 then (chars raw) else replaceWsL (chars raw)
  -- step 2
  let l := if keepWs2 then l else collapseWsL (trimL l)
  let norm := String.ofList l
  -- step 3
  let norm := if norm.isEmpty then spec.default else norm
  match spec.separator with
  | some sep =>
    -- step 4
    if norm.isEmpty then
      { value := .list [], errors := if spec.required then ["required value is empty"] else [], isList := true }
    -- step 5.1
    else if spec.null.contains norm then { value := .one .null, isList := true }
    else
      -- step 5.2-5.4
      let parts := splitOnS norm sep
      let parts := if b = .string || b = .anyAtomicType then parts else parts.map trimS
      let (as, es, ws) := parseItems P spec parts
      { value := .list as, errors := es, warnings := ws, isList := true }
  | none =>
    let (a, e, w) := parseItem P spec norm
    { value := .one a, errors := e, warnings := w }

/-! ## Model §6.4.1 Parsing examples -/

def intSpec : CellSpec := { datatype := { base := .integer, minimum := some "1", maximum := some "10" } }

/-- "a cell with the string value "99" ... "datatype": "integer" ... the integer 99". -/
example : (parseCell sampleParams { datatype := { base := .integer } } "99").value = .one (.val "99" .integer none none) := by decide +kernel
/-- "A cell whose string value was not a valid integer (such as "one" or "1.0") would be
    assigned that string value as its (semantic) value annotation, but also have a validation
    error". -/
example : let r := parseCell sampleParams { datatype := { base := .integer } } "1.0"
    r.value = .one (.val "1.0" .string none none) ∧ r.errors ≠ [] := by decide +kernel
/-- Example 10: null "99": "5" is the integer 5, "99" is null. -/
example : (parseCell sampleParams { intSpec with null := ["99"] } "5").value = .one (.val "5" .integer none none) ∧
    (parseCell sampleParams { intSpec with null := ["99"] } "99").value = .one .null := by decide +kernel
/-- Example 11: default "5": "" and a single tab both give the integer 5. -/
example : (parseCell sampleParams { intSpec with default := "5" } "").value = .one (.val "5" .integer none none) ∧
    (parseCell sampleParams { intSpec with default := "5" } "\t").value = .one (.val "5" .integer none none) := by decide +kernel
/-- Example 12: separator " ": "1 5 7.0" gives [1, 5, "7.0"] with an error. -/
example : let r := parseCell sampleParams { intSpec with default := "5", separator := some " " } "1 5 7.0"
    r.value = .list [.val "1" .integer none none, .val "5" .integer none none, .val "7.0" .string none none] ∧
    r.errors ≠ [] := by decide +kernel
/-- Observation C3: Example 12 says "with this configuration, if the string value of the cell
    were "" (i.e. it was an empty cell) the value of the cell would be an empty list", but step
    3 first replaces the empty string by the default "5", so step 4 never applies: the steps
    give the list [5]. -/
theorem ex12_empty_cell_steps :
    (parseCell sampleParams { intSpec with default := "5", separator := some " " } "").value
      = .list [.val "5" .integer none none] := by decide +kernel
/-- Without a default, the empty cell is the empty list (step 4). -/
example : (parseCell sampleParams { intSpec with separator := some " " } "").value = .list [] := by decide +kernel
/-- Example 10 value constraint: 11 is outside [1, 10]. -/
example : (parseCell sampleParams intSpec "11").errors = ["maximum"] := by decide +kernel

/-- §6.4.2 "the string value "-25%" must be interpreted as -0.25 and the string value "1E6" as
    1000000". -/
example : parseNumberNoPattern ['.'] [] (chars "-25%") = .ok ⟨-25, -2⟩ false false := by decide +kernel
example : (parseNumeric sampleParams .double (some (.obj [("groupChar", .str ",")])) "1E6").canon = some "1.0E6" := by decide +kernel
example : (parseNumeric sampleParams .decimal (some (.obj [("groupChar", .str ",")])) "1,234.5").canon = some "1234.5" := by decide +kernel
example : (parseNumeric sampleParams .decimal (some (.obj [("groupChar", .str ",")])) "1,,234").errors = ["two consecutive groupChar strings"] := by decide +kernel
example : (parseNumeric sampleParams .integer (some (.obj [("groupChar", .str ",")])) "1,234.5").canon = none := by decide +kernel
example : (parseNumeric sampleParams .decimal (some (.obj [("groupChar", .str ",")])) "1E3").canon = none := by decide +kernel
example : (parseNumeric sampleParams .decimal (some (.obj [("groupChar", .str ",")])) "NaN").canon = none := by decide +kernel
example : (parseNumeric sampleParams .double (some (.obj [("decimalChar", .str ","), ("groupChar", .str ".")])) "1.234,5").canon = some "1.2345E3" := by decide +kernel

/-- §6.4.3 "if format is Y|N then cells must hold either Y or N with Y meaning true". -/
example : (parseBoolean (some (.str "Y|N")) "Y").canon = some "true" ∧ (parseBoolean (some (.str "Y|N")) "N").canon = some "false" ∧
    (parseBoolean (some (.str "Y|N")) "true").canon = none := by decide +kernel

/-- §6.4.4 the examples of the pattern list. -/
example : parseDateTimeFmt .date "M/d/yyyy" "10/18/2010" = some "2010-10-18" := by decide +kernel
example : parseDateTimeFmt .date "M/d/yyyy" "6/2/2010" = some "2010-06-02" := by decide +kernel
example : parseDateTimeFmt .date "yyyyMMdd" "20150322" = some "2015-03-22" := by decide +kernel
example : parseDateTimeFmt .date "d.M.yyyy" "22.3.2015" = some "2015-03-22" := by decide +kernel
example : parseDateTimeFmt .time "HH:mm:ss.SSS" "15:02:37.143" = some "15:02:37.143" := by decide +kernel
example : parseDateTimeFmt .time "HHmm" "1502" = some "15:02:00" := by decide +kernel
example : parseDateTimeFmt .dateTime "yyyy-MM-ddTHH:mm" "2015-03-15T15:02" = some "2015-03-15T15:02:00" := by decide +kernel
example : parseDateTimeFmt .dateTime "M/d/yyyy HH:mm" "3/22/2015 15:02" = some "2015-03-22T15:02:00" := by decide +kernel
example : parseDateTimeFmt .dateTime "dd.MM.yyyy HH:mm:ss" "22.03.2015 15:02:37" = some "2015-03-22T15:02:37" := by decide +kernel
/-- "yyyy-MM-ddTHH:mm:ssXXX for 2015-03-15T15:02:37Z or 2015-03-15T15:02:37-05:00". -/
example : parseDateTimeFmt .dateTime "yyyy-MM-ddTHH:mm:ssXXX" "2015-03-15T15:02:37Z" = some "2015-03-15T15:02:37Z" := by decide +kernel
example : parseDateTimeFmt .dateTime "yyyy-MM-ddTHH:mm:ssXXX" "2015-03-15T15:02:37-05:00" = some "2015-03-15T15:02:37-05:00" := by decide +kernel
/-- "HH:mm x for 15:02 -05". -/
example : parseDateTimeFmt .time "HH:mm x" "15:02 -05" = some "15:02:00-05:00" := by decide +kernel
/-- x does not permit Z. -/
example : parseDateTimeFmt .time "HH:mm x" "15:02 Z" = none := by decide +kernel
/-- §6.4.4 "Implementations MUST issue a warning if the date format pattern is invalid or not
    recognised and proceed as if no date format pattern had been provided": M/D/YYYY (the
    pattern of Model §5.4 Example 7 / §8.2.1.1) is not one of the listed patterns. -/
example : (parseDateTime .date (some (.str "M/D/YYYY")) "10/18/2010").warnings ≠ [] := by decide +kernel

/-- Model §4.6.2 with the XSD order (completion pass): a dateTime minimum with a timezone; a
    cell without timezone 13 hours after it is incomparable (an error), one 2 days after it
    is valid; a duration maximum P1M is incomparable with P30D and exceeded by P32D. -/
example : (parseCell sampleParams { datatype := { base := .dateTime, minimum := some "2015-01-01T00:00:00Z" } }
      "2015-01-01T13:00:00").errors = ["minimum (incomparable)"] ∧
    (parseCell sampleParams { datatype := { base := .dateTime, minimum := some "2015-01-01T00:00:00Z" } }
      "2015-01-03T00:00:00").errors = [] ∧
    (parseCell sampleParams { datatype := { base := .duration, maximum := some "P1M" } } "P30D").errors =
      ["maximum (incomparable)"] ∧
    (parseCell sampleParams { datatype := { base := .duration, maximum := some "P1M" } } "P32D").errors =
      ["maximum"] := by decide +kernel

end Owl2Verify.SemWeb.Full.Csvw
