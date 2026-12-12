import Owl2Verify.SemWeb.Full.WebRfcs.Common
/-!
  Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate

  RFC 6570 "URI Template" (IETF Standards Track, March 2012), with the one verified erratum
  (ID 6937, `literals` admits `'`), translated in full:

  * Section 2: the complete Level 4 ABNF as one parser per production (`parseVarchar`,
    `parseVarname`, `parseMaxLength`, `parseModifier`, `parseVarspec`, `parseVariableList`,
    `parseExpression`, `parseTemplate`); `isURITemplate` is the language of `URI-Template`.
  * Section 2.3: variables, values (string, list, associative array), "undefined".
  * Sections 1.2 and 3.2: template levels.
  * Section 3.1: literal expansion; 3.2.1: variable expansion; 3.2.2 - 3.2.9: one definition
    per operator, written from that section's own prose (`expandExpr`), and `expand` for a whole
    template.
  * Section 3 error handling and Appendix A: the non-normative table-driven algorithm
    (`appendixA`), with its error positions and its "unknown or unimplemented operator" test as a
    parameter (`impl`), so a processor limited to a lower level can be modelled.

  Characters are Unicode scalar values (`Char`); 1.6 "SHOULD be normalized as NFC" is a
  parameter of `expandNFC` (Unicode normalisation tables are not in core Lean).
-/

namespace Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate

open Owl2Verify.SemWeb.Full.WebRfcs

/-! ## 2.1 Literals -/

/-- 2.1 `literals` as printed in RFC 6570 (before erratum 6937):
`%x21 / %x23-24 / %x26 / %x28-3B / %x3D / %x3F-5B / %x5D / %x5F / %x61-7A / %x7E / ucschar /
iprivate` (single characters; the `pct-encoded` alternative is handled by `startsPct`). -/
def isLiteralCharOrig (c : Char) : Bool :=
  let n := c.toNat
  n = 0x21 || (0x23 ≤ n && n ≤ 0x24) || n = 0x26 || (0x28 ≤ n && n ≤ 0x3B) || n = 0x3D ||
  (0x3F ≤ n && n ≤ 0x5B) || n = 0x5D || n = 0x5F || (0x61 ≤ n && n ≤ 0x7A) || n = 0x7E ||
  isUcschar c || isIprivate c

/-- 2.1 `literals` as corrected by verified erratum 6937 (2022): `%x26-3B` replaces
`%x26 / %x28-3B`, so the apostrophe `'` (U+0027) is a literal.  This is the version used. -/
def isLiteralChar (c : Char) : Bool :=
  let n := c.toNat
  n = 0x21 || (0x23 ≤ n && n ≤ 0x24) || (0x26 ≤ n && n ≤ 0x3B) || n = 0x3D ||
  (0x3F ≤ n && n ≤ 0x5B) || n = 0x5D || n = 0x5F || (0x61 ≤ n && n ≤ 0x7A) || n = 0x7E ||
  isUcschar c || isIprivate c

/-- The erratum changes exactly the apostrophe (checked on the whole ASCII range). -/
theorem literal_erratum_ascii :
    (List.range 128).all (fun n =>
      isLiteralChar (Char.ofNat n) == (isLiteralCharOrig (Char.ofNat n) || n == 0x27)) = true := by
  decide +kernel

example : isLiteralCharOrig '\'' = false ∧ isLiteralChar '\'' = true := by decide

/-! ## 2.2 Expressions: operators -/

/-- 2.2 `operator = op-level2 / op-level3 / op-reserve`; `op-reserve` characters
(`=` `,` `!` `@` `|`) are "reserved for future extensions" and keep the character. -/
inductive Operator where
  | plus | hash
  | dot | slash | semi | query | amp
  | reserved (c : Char)
  deriving DecidableEq, Repr

/-- 2.2 `op-level2 = "+" / "#"`, `op-level3 = "." / "/" / ";" / "?" / "&"`,
`op-reserve = "=" / "," / "!" / "@" / "|"`. -/
def opOfChar : Char → Option Operator
  | '+' => some .plus | '#' => some .hash
  | '.' => some .dot | '/' => some .slash | ';' => some .semi | '?' => some .query
  | '&' => some .amp
  | '=' => some (.reserved '=') | ',' => some (.reserved ',') | '!' => some (.reserved '!')
  | '@' => some (.reserved '@') | '|' => some (.reserved '|')
  | _ => none

/-- The character of an operator (inverse of `opOfChar`). -/
def Operator.char : Operator → Char
  | .plus => '+' | .hash => '#' | .dot => '.' | .slash => '/' | .semi => ';' | .query => '?'
  | .amp => '&' | .reserved c => c

/-- `op-level2`. -/
def Operator.isLevel2 : Operator → Bool | .plus | .hash => true | _ => false
/-- `op-level3`. -/
def Operator.isLevel3 : Operator → Bool | .dot | .slash | .semi | .query | .amp => true | _ => false
/-- `op-reserve`. -/
def Operator.isReserve : Operator → Bool | .reserved _ => true | _ => false

theorem opOfChar_char (c : Char) (o : Operator) (h : opOfChar c = some o) : o.char = c := by
  unfold opOfChar at h
  split at h <;> (try simp at h) <;> (try subst h) <;> rfl

/-! ## 2.3, 2.4 Variables and value modifiers -/

/-- 2.4 `modifier-level4 = prefix / explode`, or no modifier. -/
inductive Modifier where
  | none
  | prefix (maxLength : Nat)
  | explode
  deriving DecidableEq, Repr

/-- 2.3 `varspec = varname [ modifier-level4 ]`. -/
structure VarSpec where
  name : List Char
  modifier : Modifier
  deriving DecidableEq, Repr

/-- 2.2 `expression = "{" [ operator ] variable-list "}"`. -/
structure Expression where
  op : Option Operator
  vars : List VarSpec
  deriving DecidableEq, Repr

/-- 2 `URI-Template = *( literals / expression )`: a literal part is one character or one
`pct-encoded` triplet. -/
inductive Part where
  | lit (s : List Char)
  | expr (e : Expression)
  deriving DecidableEq, Repr

/-! ### The parsers, one per production -/

/-- 2.3 `varchar = ALPHA / DIGIT / "_" / pct-encoded`. -/
def parseVarchar : List Char → Option (List Char × List Char)
  | '%' :: a :: b :: r => if isHEXDIG a && isHEXDIG b then some (['%', a, b], r) else none
  | c :: r => if isALPHA c || isDIGIT c || c == '_' then some ([c], r) else none
  | [] => none

/-- The repetition `*( ["."] varchar )` of `varname` (fuel = input length; each step consumes
at least one character). -/
def varnameTail : Nat → List Char → List Char → List Char × List Char
  | 0, acc, l => (acc, l)
  | f + 1, acc, l =>
    match l with
    | '.' :: r =>
      match parseVarchar r with
      | some (v, r') => varnameTail f (acc ++ '.' :: v) r'
      | none => (acc, l)
    | _ =>
      match parseVarchar l with
      | some (v, r') => varnameTail f (acc ++ v) r'
      | none => (acc, l)

/-- 2.3 `varname = varchar *( ["."] varchar )`. -/
def parseVarname (l : List Char) : Option (List Char × List Char) :=
  match parseVarchar l with
  | some (v, r) => some (varnameTail r.length v r)
  | none => none

/-- Up to `k` further `DIGIT`s. -/
def takeDigits : Nat → List Char → List Char × List Char
  | 0, l => ([], l)
  | k + 1, c :: r => if isDIGIT c then let p := takeDigits k r; (c :: p.1, p.2) else ([], c :: r)
  | _ + 1, [] => ([], [])

/-- Decimal value of a digit list. -/
def decimalValue (l : List Char) : Nat := l.foldl (fun a c => a * 10 + (c.toNat - 0x30)) 0

/-- 2.4.1 `max-length = %x31-39 0*3DIGIT ; positive integer < 10000`. -/
def parseMaxLength : List Char → Option (Nat × List Char)
  | c :: r =>
    if 0x31 ≤ c.toNat && c.toNat ≤ 0x39 then
      let p := takeDigits 3 r; some (decimalValue (c :: p.1), p.2)
    else none
  | [] => none

/-- 2.4 `modifier-level4 = prefix / explode`, `prefix = ":" max-length`, `explode = "*"`;
the outer `none` means the optional modifier is absent. -/
def parseModifier : List Char → Option (Modifier × List Char)
  | ':' :: r => (parseMaxLength r).map fun (n, r') => (.prefix n, r')
  | '*' :: r => some (.explode, r)
  | l => some (.none, l)

/-- 2.3 `varspec = varname [ modifier-level4 ]`. -/
def parseVarspec (l : List Char) : Option (VarSpec × List Char) :=
  match parseVarname l with
  | some (n, r) =>
    match parseModifier r with
    | some (m, r') => some ({ name := n, modifier := m }, r')
    | none => none
  | none => none

/-- The repetition `*( "," varspec )`. -/
def varlistTail : Nat → List VarSpec → List Char → Option (List VarSpec × List Char)
  | 0, acc, l => some (acc, l)
  | f + 1, acc, l =>
    match l with
    | ',' :: r =>
      match parseVarspec r with
      | some (v, r') => varlistTail f (acc ++ [v]) r'
      | none => none
    | _ => some (acc, l)

/-- 2.3 `variable-list = varspec *( "," varspec )`. -/
def parseVariableList (l : List Char) : Option (List VarSpec × List Char) :=
  match parseVarspec l with
  | some (v, r) => varlistTail r.length [v] r
  | none => none

/-- 2.2 `expression = "{" [ operator ] variable-list "}"`. -/
def parseExpression : List Char → Option (Expression × List Char)
  | '{' :: r =>
    let (op, body) := match r with
      | c :: r' => match opOfChar c with
        | some o => (some o, r')
        | none => (none, r)
      | [] => (none, r)
    match parseVariableList body with
    | some (vs, '}' :: rest) => some ({ op := op, vars := vs }, rest)
    | _ => none
  | _ => none

/-- 2 `URI-Template = *( literals / expression )` (fuel = input length). -/
def parseTemplateF : Nat → List Char → Option (List Part)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | f + 1, '{' :: r =>
    match parseExpression ('{' :: r) with
    | some (e, rest) => (parseTemplateF f rest).map (.expr e :: ·)
    | none => none
  | f + 1, '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then (parseTemplateF f r).map (.lit ['%', a, b] :: ·) else none
  | f + 1, c :: r => if isLiteralChar c then (parseTemplateF f r).map (.lit [c] :: ·) else none

/-- Parse a template (`none` when it does not match `URI-Template`). -/
def parseTemplate (l : List Char) : Option (List Part) := parseTemplateF l.length l

/-- The language of `URI-Template`. -/
def isURITemplate (l : List Char) : Bool := (parseTemplate l).isSome

/-! ### Levels (1.2, 3.2) -/

/-- 1.2 / 3.2: the least level whose templates admit the expression.  Level 1: no operator and
one variable without modifier; Level 2: adds `+` and `#` ("limited to a single varspec");
Level 3: several variables and the `op-level3` operators; Level 4: value modifiers.  An
`op-reserve` operator belongs to no level (5 here). -/
def Expression.level (e : Expression) : Nat :=
  if e.op.any Operator.isReserve then 5
  else if e.vars.any (fun v => v.modifier != .none) then 4
  else if e.vars.length > 1 || e.op.any Operator.isLevel3 then 3
  else if e.op.isSome then 2 else 1

/-- The level of a template: the largest level of its expressions. -/
def templateLevel (ps : List Part) : Nat :=
  ps.foldl (fun m p => match p with | .lit _ => m | .expr e => max m e.level) 1

/-! ## 2.3 Values -/

/-- 2.3: a value is a string, a list of values, or an associative array of (name, value)
pairs.  List members and array values may themselves be undefined (`none`): 3.2.1 speaks of
"the defined member string values" and "each (name, value) pair that has a defined value". -/
inductive Value where
  | str (s : List Char)
  | list (l : List (Option (List Char)))
  | assoc (l : List (List Char × Option (List Char)))
  deriving DecidableEq, Repr

/-- The variables known to a processor.  A name that is absent is "unknown to the template
processor", which 2.3 treats like the special "undefined" value.  Names are compared exactly:
"A varname containing pct-encoded characters is not the same variable as a varname with those
same characters decoded." -/
abbrev Vars := List (List Char × Value)

/-- Lookup of a variable (the first binding counts). -/
def lookup : Vars → List Char → Option Value
  | [], _ => none
  | (k, v) :: r, n => if k == n then some v else lookup r n

/-- 2.3: "A variable value that is a string of length zero is not considered undefined";
"A variable defined as a list value is considered undefined if the list contains zero
members.  A variable defined as an associative array ... is considered undefined if the array
contains zero members or if all member names in the array are associated with undefined
values." -/
def Value.defined : Value → Bool
  | .str _ => true
  | .list l => !l.isEmpty
  | .assoc l => l.any (fun p => p.2.isSome)

/-- Lookup returning only defined values (3.2.1: "A variable that is undefined ... has no value
and is ignored by the expansion process"). -/
def lookupDefined (vs : Vars) (n : List Char) : Option Value :=
  match lookup vs n with
  | some v => if v.defined then some v else none
  | none => none

/-! ## 3.1 Literal expansion and the allowed sets of 3.2.1 -/

/-- 3.1 "If the literal character is allowed anywhere in the URI syntax (unreserved / reserved /
pct-encoded), then it is copied directly ... Otherwise, the pct-encoded equivalent ... by first
encoding the character as its sequence of octets in UTF-8 and then encoding each such octet as
a pct-encoded triplet."  A `pct-encoded` part is copied as is. -/
def expandLiteral (s : List Char) : List Char :=
  match s with
  | ['%', a, b] => if isHEXDIG a && isHEXDIG b then s else s.flatMap pctEncodeChar
  | _ => s.flatMap fun c => if isUnreserved c || isReserved c then [c] else pctEncodeChar c

/-- Encoding "as if it were a literal string" (3.2.7 - 3.2.9, names), character by character
with `pct-encoded` triplets kept. -/
def encodeLiteral : List Char → List Char
  | '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then '%' :: a :: b :: encodeLiteral r
    else pctEncodeChar '%' ++ encodeLiteral (a :: b :: r)
  | c :: r => (if isUnreserved c || isReserved c then [c] else pctEncodeChar c) ++ encodeLiteral r
  | [] => []

/-- 3.2.1 allowed set U ("all other expression types allow only unreserved characters"): every
other character, `%` included ("a value character of "%" MUST be pct-encoded as "%25""), is
UTF-8 pct-encoded (1.6 MUST). -/
def encodeU : List Char → List Char
  | [] => []
  | c :: r => (if isUnreserved c then [c] else pctEncodeChar c) ++ encodeU r

/-- 3.2.1 allowed set U+R ("reserved ("+") and fragment ("#") expansions allow the set of
characters in the union of ( unreserved / reserved / pct-encoded ) to be passed through"):
a `%` is kept only as part of a pct-encoded triplet. -/
def encodeUR : List Char → List Char
  | '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then '%' :: a :: b :: encodeUR r
    else pctEncodeChar '%' ++ encodeUR (a :: b :: r)
  | c :: r => (if isUnreserved c || isReserved c then [c] else pctEncodeChar c) ++ encodeUR r
  | [] => []

/-- Join with a separator. -/
def joinSep (sep : List Char) : List (List Char) → List Char
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinSep sep xs

/-! ## 3.2.1 Variable expansion -/

/-- The expression type of 3.2: the operator, `none` for simple string expansion. -/
abbrev ExprType := Option Operator

/-- 3.2.1 "reserved ("+") and fragment ("#") expansions allow ... (unreserved / reserved /
pct-encoded) ...; all other expression types allow only unreserved characters". -/
def allowsReserved : ExprType → Bool
  | some .plus | some .hash => true
  | _ => false

/-- Encoding with the allowed set of the expression type. -/
def encodeFor (t : ExprType) (s : List Char) : List Char :=
  if allowsReserved t then encodeUR s else encodeU s

/-- 3.2.1 separator table ("Type / Separator"): `,` default, `+` `,`, `#` `,`, `.` `.`, `/` `/`,
`;` `;`, `?` `&`, `&` `&`. -/
def separator : ExprType → List Char
  | some .dot => ['.'] | some .slash => ['/'] | some .semi => [';']
  | some .query => ['&'] | some .amp => ['&']
  | _ => [',']

/-- 3.2.1 "form-style parameters (i.e., ... a "?" or "&" type)". -/
def isFormStyle : ExprType → Bool
  | some .query | some .amp => true
  | _ => false

/-- 3.2.1 "the expression type expands named parameters (";", "?", or "&")". -/
def expandsNamed : ExprType → Bool
  | some .semi | some .query | some .amp => true
  | _ => false

/-- 3.2.1, exploded pair: "appending each pair that has a defined value as either "name=value"
or, if the value is the empty string and the expression type does not indicate form-style
parameters ..., simply "name".  Both name and value strings are encoded in the same way as
simple string values." -/
def explodedPair (t : ExprType) (name value : List Char) : List Char :=
  if value.isEmpty && !isFormStyle t then encodeFor t name
  else encodeFor t name ++ '=' :: encodeFor t value

/-- 3.2.1 Variable expansion of one defined value for the expression type `t`.
* string: "appending the encoded value"; "An explode modifier has no effect.  A prefix
  modifier limits the expansion to the first max-length characters of the decoded value ...
  count each Unicode code point as one character";
* associative array: without explode "a comma-separated concatenation of each (name, value)
  pair that has a defined value"; with explode the pairs of `explodedPair`, separated by the
  type's separator;
* list: without explode "a comma-separated concatenation of the defined member string values";
  with explode and a named type "as if it were an associative array in which each member value
  is paired with the list's varname"; otherwise "as if it were a list of separate variable
  values, each value separated by the expression type's associated separator".
A prefix modifier on a composite value is ignored (2.4.1: "not applicable"; Observation 3). -/
def expandValue (t : ExprType) (name : List Char) (m : Modifier) : Value → List Char
  | .str s =>
    let s' := match m with
      | .prefix n => s.take n
      | _ => s
    encodeFor t s'
  | .list l =>
    let ms := l.filterMap id
    match m with
    | .explode =>
      if expandsNamed t then joinSep (separator t) (ms.map (explodedPair t name))
      else joinSep (separator t) (ms.map (encodeFor t))
    | _ => joinSep [','] (ms.map (encodeFor t))
  | .assoc l =>
    let ps := l.filterMap (fun p => p.2.map (p.1, ·))
    match m with
    | .explode => joinSep (separator t) (ps.map fun p => explodedPair t p.1 p.2)
    | _ => joinSep [','] (ps.map fun p => encodeFor t p.1 ++ ',' :: encodeFor t p.2)

/-- "a simple string value" (3.2.7 - 3.2.9). -/
def Value.isStr : Value → Bool | .str _ => true | _ => false

/-- "the variable's value is not empty" (3.2.7): only the empty string is empty; a defined
composite value has at least one member. -/
def Value.isEmptyStr : Value → Bool | .str s => s.isEmpty | _ => false

/-- The defined variables of an expression, with their values, in order. -/
def definedVars (vs : Vars) (e : Expression) : List (VarSpec × Value) :=
  e.vars.filterMap fun v => (lookupDefined vs v.name).map (v, ·)

/-! ## 3.2.2 - 3.2.9 One expansion process per operator -/

/-- 3.2.2 "For each defined variable in the variable-list, perform variable expansion ... with
the allowed characters being those in the unreserved set.  If more than one variable has a
defined value, append a comma (",") ... as a separator". -/
def expandSimple (d : List (VarSpec × Value)) : List Char :=
  joinSep [','] (d.map fun p => expandValue none p.1.name p.1.modifier p.2)

/-- 3.2.3 Reserved expansion: as 3.2.2 with the allowed set (unreserved / reserved /
pct-encoded). -/
def expandReserved (d : List (VarSpec × Value)) : List Char :=
  joinSep [','] (d.map fun p => expandValue (some .plus) p.1.name p.1.modifier p.2)

/-- 3.2.4 Fragment expansion: "identical to reserved expansion except that a crosshatch
character (fragment delimiter) is appended first to the result string if any of the variables
are defined". -/
def expandFragment (d : List (VarSpec × Value)) : List Char :=
  if d.isEmpty then [] else
  '#' :: joinSep [','] (d.map fun p => expandValue (some .hash) p.1.name p.1.modifier p.2)

/-- 3.2.5 Label expansion: "For each defined variable ..., append "." to the result string and
then perform variable expansion ... unreserved set". -/
def expandLabel (d : List (VarSpec × Value)) : List Char :=
  d.flatMap fun p => '.' :: expandValue (some .dot) p.1.name p.1.modifier p.2

/-- 3.2.6 Path segment expansion: as 3.2.5 with "/". -/
def expandPath (d : List (VarSpec × Value)) : List Char :=
  d.flatMap fun p => '/' :: expandValue (some .slash) p.1.name p.1.modifier p.2

/-- 3.2.7 Path-style parameters: for each defined variable "append ";" ...; if the variable has
a simple string value or no explode modifier is given, then append the variable name (encoded
as if it were a literal string) ...; if the variable's value is not empty, append "="; perform
variable expansion ... unreserved set". -/
def expandPathParams (d : List (VarSpec × Value)) : List Char :=
  d.flatMap fun p =>
    ';' :: ((if p.2.isStr || p.1.modifier != .explode then
              encodeLiteral p.1.name ++ (if p.2.isEmptyStr then [] else ['='])
            else []) ++
           expandValue (some .semi) p.1.name p.1.modifier p.2)

/-- The common body of 3.2.8 / 3.2.9 for one variable: "if the variable has a simple string
value or no explode modifier is given, append the variable name (encoded as if it were a
literal string) and an equals character ("=") ...; and perform variable expansion". -/
def formPair (t : ExprType) (p : VarSpec × Value) : List Char :=
  (if p.2.isStr || p.1.modifier != .explode then encodeLiteral p.1.name ++ ['='] else []) ++
  expandValue t p.1.name p.1.modifier p.2

/-- 3.2.8 Form-style query: "append "?" to the result string if this is the first defined
value or append "&" thereafter". -/
def expandQuery : Bool → List (VarSpec × Value) → List Char
  | _, [] => []
  | first, p :: r => (if first then '?' else '&') :: formPair (some .query) p ++ expandQuery false r

/-- 3.2.9 Form-style query continuation: "append "&" to the result string". -/
def expandQueryCont (d : List (VarSpec × Value)) : List Char :=
  d.flatMap fun p => '&' :: formPair (some .amp) p

/-- 3.2 Expression expansion, dispatched on the expression type ("The expression type is
determined by looking at the first character after the opening brace").  `none` for an
`op-reserve` operator, for which the document defines no expansion. -/
def expandExpr (vs : Vars) (e : Expression) : Option (List Char) :=
  let d := definedVars vs e
  match e.op with
  | none => some (expandSimple d)
  | some .plus => some (expandReserved d)
  | some .hash => some (expandFragment d)
  | some .dot => some (expandLabel d)
  | some .slash => some (expandPath d)
  | some .semi => some (expandPathParams d)
  | some .query => some (expandQuery true d)
  | some .amp => some (expandQueryCont d)
  | some (.reserved _) => none

/-- 3: "scan the template string from beginning to end, copying literal characters and
replacing each expression with the result of applying the expression's operator to the value
of each variable named in the expression".  `none` if the template does not match the grammar
or uses a reserved operator (error behaviour: `appendixA`).  The variables are one argument
for the whole run, so "the value of that variable MUST remain static throughout the expansion
process" holds by construction. -/
def expandParts (vs : Vars) : List Part → Option (List Char)
  | [] => some []
  | .lit s :: r => (expandParts vs r).map (expandLiteral s ++ ·)
  | .expr e :: r =>
    match expandExpr vs e, expandParts vs r with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-- Expansion of a template text (Section 3). -/
def expand (vs : Vars) (t : List Char) : Option (List Char) :=
  match parseTemplate t with
  | some ps => expandParts vs ps
  | none => none

/-- 1.6: "If a value is provided by a user ... the string SHOULD be normalized as
Normalization Form C (NFC) ... prior to being used in expansions".  NFC is a parameter. -/
def normalizeVars (nfc : List Char → List Char) : Vars → Vars
  | [] => []
  | (k, v) :: r =>
    let v' := match v with
      | .str s => Value.str (nfc s)
      | .list l => .list (l.map (·.map nfc))
      | .assoc l => .assoc (l.map fun p => (nfc p.1, p.2.map nfc))
    (k, v') :: normalizeVars nfc r

/-- Expansion of user-provided values after NFC normalisation (1.6 SHOULD). -/
def expandNFC (nfc : List Char → List Char) (vs : Vars) (t : List Char) : Option (List Char) :=
  expand (normalizeVars nfc vs) t

/-! ## Appendix A: the non-normative algorithm, with Section 3 error handling -/

/-- Appendix A value table: `first`, `sep`, `named`, `ifemp`, `allow` (true = U+R). -/
structure OpRow where
  first : List Char
  sep : List Char
  named : Bool
  ifemp : List Char
  allowR : Bool
  deriving DecidableEq, Repr

/-- Appendix A table, columns NUL + . / ; ? & #. -/
def opRow : ExprType → OpRow
  | none => ⟨[], [','], false, [], false⟩
  | some .plus => ⟨[], [','], false, [], true⟩
  | some .dot => ⟨['.'], ['.'], false, [], false⟩
  | some .slash => ⟨['/'], ['/'], false, [], false⟩
  | some .semi => ⟨[';'], [';'], true, [], false⟩
  | some .query => ⟨['?'], ['&'], true, ['='], false⟩
  | some .amp => ⟨['&'], ['&'], true, ['='], false⟩
  | some .hash => ⟨['#'], [','], false, [], true⟩
  | some (.reserved _) => ⟨[], [','], false, [], false⟩

/-- The table agrees with the normative separator table of 3.2.1 and the allowed sets. -/
theorem opRow_sep (t : ExprType) (h : ∀ c, t ≠ some (.reserved c)) :
    (opRow t).sep = separator t ∧ (opRow t).allowR = allowsReserved t := by
  rcases t with _ | ⟨_ | _ | _ | _ | _ | _ | _ | c⟩ <;> simp_all [opRow, separator, allowsReserved]

/-- Error kinds, with the position (index into the template) where they occur (Section 3: "the
location and type of error SHOULD be indicated to the invoking application"). -/
inductive AErr where
  | badLiteral (pos : Nat)
  | unclosed (pos : Nat)
  | emptyExpr (pos : Nat)
  | badOperator (pos : Nat)
  | badVarspec (pos : Nat)
  deriving DecidableEq, Repr

/-- Appendix A "the varname set": characters that may occur in a varname. -/
def inVarnameSet (c : Char) : Bool := isALPHA c || isDIGIT c || c == '_' || c == '%' || c == '.'

/-- Scan the longest prefix of varname-set characters. -/
def spanVarname : List Char → List Char × List Char
  | c :: r => if inVarnameSet c then let p := spanVarname r; (c :: p.1, p.2) else ([], c :: r)
  | [] => ([], [])

/-- Appendix A encoding with the `allow` column. -/
def encAllow (allowR : Bool) (s : List Char) : List Char := if allowR then encodeUR s else encodeU s

/-- Appendix A, one defined variable: the string, unexploded and exploded branches. -/
def appAValue (row : OpRow) (name : List Char) (m : Modifier) : Value → List Char
  | .str s =>
    (if row.named then encodeLiteral name ++ (if s.isEmpty then row.ifemp else ['=']) else []) ++
    (if row.named && s.isEmpty then [] else
      match m with
      | .prefix n => if n < s.length then encAllow row.allowR (s.take n) else encAllow row.allowR s
      | _ => encAllow row.allowR s)
  | .list l =>
    let ms := l.filterMap id
    match m with
    | .explode =>
      if row.named then
        joinSep row.sep (ms.map fun x =>
          encodeLiteral name ++ (if x.isEmpty then row.ifemp else '=' :: encAllow row.allowR x))
      else joinSep row.sep (ms.map (encAllow row.allowR))
    | _ => (if row.named then encodeLiteral name ++ ['='] else []) ++
           joinSep [','] (ms.map (encAllow row.allowR))
  | .assoc l =>
    let ps := l.filterMap (fun p => p.2.map (p.1, ·))
    match m with
    | .explode =>
      if row.named then
        joinSep row.sep (ps.map fun p =>
          encodeLiteral p.1 ++ (if p.2.isEmpty then row.ifemp else '=' :: encAllow row.allowR p.2))
      else joinSep row.sep (ps.map fun p => encAllow row.allowR p.1 ++ '=' :: encAllow row.allowR p.2)
    | _ => (if row.named then encodeLiteral name ++ ['='] else []) ++
           joinSep [','] (ps.map fun p => encAllow row.allowR p.1 ++ ',' :: encAllow row.allowR p.2)

/-- Appendix A, the varspec loop over the body of an expression.  Returns the output, whether
any variable was defined so far (for `first`/`sep`), and an error flag.  On error, "append "{",
the stored operator (if any), the scanned varname and modifier, the remaining expression, and
"}" to the result string". -/
def appAVarspecs (vs : Vars) (row : OpRow) (opChars : List Char) :
    Nat → Bool → List Char → List Char × Bool × Bool
  | 0, done, _ => ([], done, false)
  | f + 1, done, body =>
    let (name, r) := spanVarname body
    let errOut := ('{' :: opChars ++ body ++ ['}'], done, true)
    -- modifier
    let modRes : Option (Modifier × List Char) :=
      match r with
      | '*' :: r1 => some (.explode, r1)
      | ':' :: r1 =>
        let (ds, r2) := takeDigits 4 r1
        match ds with
        | d :: _ => if d == '0' then none else some (.prefix (decimalValue ds), r2)
        | [] => none
      | _ => some (.none, r)
    match modRes with
    | none => errOut
    | some (m, r2) =>
      let continueWith : Option (List Char) :=
        match r2 with
        | [] => some []
        | ',' :: r3 => some r3
        | _ => none
      match continueWith with
      | none => errOut
      | some rest =>
        if name.isEmpty && r2.isEmpty then ([], done, false) else
        let here : List Char × Bool :=
          match lookupDefined vs name with
          | none => ([], done)
          | some v => ((if done then row.sep else row.first) ++ appAValue row name m v, true)
        if r2.isEmpty then (here.1, here.2, false) else
        let (o, d', e) := appAVarspecs vs row opChars f here.2 rest
        (here.1 ++ o, d', e)

/-- Appendix A, one expression (the characters between the braces), at template position
`pos`.  `impl` says which operators are "known and implemented". -/
def appAExpr (impl : Operator → Bool) (vs : Vars) (pos : Nat) (inner : List Char) :
    List Char × List AErr :=
  match inner with
  | [] => (['{', '}'], [.emptyExpr pos])
  | c :: r =>
    let start : Option (ExprType × List Char) :=
      match opOfChar c with
      | some o => if o.isReserve || !impl o then none else some (some o, r)
      | none => if isALPHA c || isDIGIT c || c == '_' || c == '%' then some (none, inner) else none
    match start with
    | none => ('{' :: inner ++ ['}'], [.badOperator pos])
    | some (t, body) =>
      let opChars := match t with | some o => [o.char] | none => []
      let (o, _, err) := appAVarspecs vs (opRow t) opChars (body.length + 1) false body
      (o, if err then [.badVarspec pos] else [])

/-- Split at the first `}`: the characters before it, and the rest after it (if any). -/
def splitClose : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '}' :: r => ([], some r)
  | c :: r => let p := splitClose r; (c :: p.1, p.2)

/-- Appendix A main loop: copy literals (3.1) until "{", a non-literal character (Section 3:
"processing of the template SHOULD cease, the URI reference result SHOULD contain the expanded
part of the template followed by the remainder unexpanded"), or the end. -/
def appALoop (impl : Operator → Bool) (vs : Vars) : Nat → Nat → List Char → List Char × List AErr
  | 0, _, _ => ([], [])
  | _ + 1, _, [] => ([], [])
  | f + 1, pos, '{' :: r =>
    match splitClose r with
    | (inner, none) => ('{' :: inner, [.unclosed pos])
    | (inner, some rest) =>
      let (o, e) := appAExpr impl vs pos inner
      let (o', e') := appALoop impl vs f (pos + inner.length + 2) rest
      (o ++ o', e ++ e')
  | f + 1, pos, '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then
      let (o, e) := appALoop impl vs f (pos + 3) r; ('%' :: a :: b :: o, e)
    else ('%' :: a :: b :: r, [.badLiteral pos])
  | f + 1, pos, c :: r =>
    if isLiteralChar c then
      let (o, e) := appALoop impl vs f (pos + 1) r; (expandLiteral [c] ++ o, e)
    else (c :: r, [.badLiteral pos])

/-- Appendix A: "return the result string and its current error or non-error state" (the error
list is empty iff the state is non-error). -/
def appendixA (impl : Operator → Bool) (vs : Vars) (t : List Char) : List Char × List AErr :=
  appALoop impl vs (t.length + 1) 0 t

/-- A Level 4 processor implements every operator of Section 3. -/
def implAll : Operator → Bool := fun o => !o.isReserve

/-- A Level 2 processor implements only `+` and `#` (2: "A template processor limited to
lower-level templates MAY exclude the ABNF rules applicable only to higher levels"). -/
def implLevel2 : Operator → Bool := Operator.isLevel2

end Owl2Verify.SemWeb.Full.WebRfcs.UriTemplate
