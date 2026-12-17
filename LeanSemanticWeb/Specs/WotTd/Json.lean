/-!
  LeanSemanticWeb.Specs.WotTd.Json

  Web of Things (WoT) Thing Description 1.1 (W3C Recommendation, 5 December 2023): the shared
  basis that the document delegates to other specifications.

  * JSON (RFC 8259) as a nested inductive type `Json`.  Numbers are exact decimals `JNum`
    (`mant / 10 ^ frac`) that remember how many fraction digits were written, so that the
    serialisation rule of 6.1 ("without a fraction or exponent part") can be checked; IEEE
    floating point (the XML Schema `double` type) is NOT modelled: every JSON number is accepted
    as a `double` (simplification, recorded in the coverage file).
  * JSON Pointer (RFC 6901): parsing, evaluation, the `-` token (used by 5.3.3.1 and 9.3.2).
  * JSON Merge Patch (RFC 7396), which 9.3.2 makes normative for `tm:ref`.
  * UTF-8 well-formedness (RFC 3629) and the byte order mark (6).
  * URI Templates (RFC 6570): variable extraction and a simple expansion for the operator-free,
    `?` and `/` forms used by the document (simplified; percent-encoding is a parameter).
  * Small string helpers on `List Char`, all structurally recursive so that `decide +kernel`
    evaluates them (core `String.splitOn` does not reduce in the kernel).

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.WotTd

/-! ## String helpers (structural, kernel-reducible) -/

/-- `l` starts with `p`. -/
def startsWithL : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, y :: ys => x == y && startsWithL xs ys

/-- `s` starts with `p`. -/
def startsWith (s p : String) : Bool := startsWithL s.toList p.toList

/-- `p` occurs in `l` as a contiguous sub-list. -/
def containsSubL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | c :: cs => startsWithL (c :: cs) p || containsSubL p cs

/-- `p` occurs in `s`. -/
def containsSub (s p : String) : Bool := containsSubL p.toList s.toList

/-- Split a character list at every occurrence of `sep` (like `String.splitOn` with a one
character separator, but structurally recursive). -/
def splitCharL (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then [] :: splitCharL sep cs
    else match splitCharL sep cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- Split a string at every occurrence of the character `sep`. -/
def splitChar (sep : Char) (s : String) : List String :=
  (splitCharL sep s.toList).map String.ofList

/-- Drop leading spaces. -/
def dropSpacesL : List Char → List Char
  | ' ' :: cs => dropSpacesL cs
  | cs => cs

/-- Remove leading and trailing spaces. -/
def trimSpaces (s : String) : String :=
  String.ofList (dropSpacesL (dropSpacesL s.toList).reverse).reverse

/-- An ASCII decimal digit. -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- A non-empty sequence of ASCII digits. -/
def allDigitsL (l : List Char) : Bool := !l.isEmpty && l.all isDigitC

/-- Value of a list of ASCII digits (most significant first). -/
def digitsVal : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => digitsVal cs (acc * 10 + (c.toNat - '0'.toNat))

/-- Decimal rendering of a natural number. -/
def natToDigits (n : Nat) : List Char := (toString n).toList

/-! ## JSON numbers -/

/-- A JSON number as an exact decimal `mant / 10 ^ frac`; `frac` is the number of fraction
digits as written (so `-20` and `-20.0` are equal numbers with different lexical forms). -/
structure JNum where
  mant : Int
  frac : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace JNum

/-- An integer written without fraction part. -/
def ofInt (i : Int) : JNum := ⟨i, 0⟩

/-- Cross-multiplied comparison: `a ≤ b` as rational numbers. -/
def le (a b : JNum) : Bool := decide (a.mant * (10 : Int) ^ b.frac ≤ b.mant * (10 : Int) ^ a.frac)

/-- `a < b` as rational numbers. -/
def lt (a b : JNum) : Bool := decide (a.mant * (10 : Int) ^ b.frac < b.mant * (10 : Int) ^ a.frac)

/-- Numeric equality (value, not lexical form). -/
def veq (a b : JNum) : Bool := a.mant * (10 : Int) ^ b.frac == b.mant * (10 : Int) ^ a.frac

/-- The value is an integer (whatever the lexical form). -/
def isIntegral (a : JNum) : Bool := a.mant % (10 : Int) ^ a.frac == 0

/-- 6.1: serialised "without a fraction or exponent part". -/
def lexInteger (a : JNum) : Bool := a.frac == 0

/-- Strictly positive. -/
def pos (a : JNum) : Bool := decide (0 < a.mant)

/-- Non-negative. -/
def nonneg (a : JNum) : Bool := decide (0 ≤ a.mant)

/-- `a` is an integer multiple of `m` (JSON Schema `multipleOf`); false when `m = 0`. -/
def isMultipleOf (a m : JNum) : Bool :=
  let d := m.mant * (10 : Int) ^ a.frac
  d != 0 && (a.mant * (10 : Int) ^ m.frac) % d == 0

/-- Decimal rendering (used when a placeholder inside a string is replaced by a number). -/
def render (a : JNum) : String :=
  let sign := if a.mant < 0 then "-" else ""
  let digits := natToDigits a.mant.natAbs
  if a.frac = 0 then sign ++ String.ofList digits
  else
    let padded := List.replicate (a.frac + 1 - digits.length) '0' ++ digits
    let intPart := padded.take (padded.length - a.frac)
    let fracPart := padded.drop (padded.length - a.frac)
    sign ++ String.ofList intPart ++ "." ++ String.ofList fracPart

end JNum

/-! ## JSON values (RFC 8259) -/

/-- A JSON value.  Objects keep member order (it is irrelevant for equality, see `Json.beq`). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : JNum)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

namespace Json

/-- Shorthand for an integer. -/
def int (i : Int) : Json := .num (JNum.ofInt i)

/-- Member lookup (first occurrence). -/
def get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

/-- The member exists. -/
def has (j : Json) (k : String) : Bool := (j.get? k).isSome

/-- Member names of an object. -/
def keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-- Members of an object. -/
def members : Json → List (String × Json)
  | .obj kvs => kvs
  | _ => []

/-- Elements of an array. -/
def elems : Json → List Json
  | .arr xs => xs
  | _ => []

/-- A JSON string. -/
def getStr? : Json → Option String
  | .str s => some s
  | _ => none

/-- A JSON boolean. -/
def getBool? : Json → Option Bool
  | .bool b => some b
  | _ => none

/-- A JSON number. -/
def getNum? : Json → Option JNum
  | .num n => some n
  | _ => none

/-- Kind tests. -/
def isObj : Json → Bool | .obj _ => true | _ => false
/-- Kind tests. -/
def isArr : Json → Bool | .arr _ => true | _ => false
/-- Kind tests. -/
def isStr : Json → Bool | .str _ => true | _ => false
/-- Kind tests. -/
def isNum : Json → Bool | .num _ => true | _ => false
/-- Kind tests. -/
def isBool : Json → Bool | .bool _ => true | _ => false
/-- Kind tests. -/
def isNull : Json → Bool | .null => true | _ => false

/-- "string or Array of string": the list of strings, or `none` for any other shape. -/
def strOrArr : Json → Option (List String)
  | .str s => some [s]
  | .arr xs => xs.mapM getStr?
  | _ => none

/-- Member `k` read as "string or Array of string" (absent: `[]`). -/
def strsAt (j : Json) (k : String) : List String :=
  match j.get? k with
  | some v => (strOrArr v).getD []
  | none => []

/-- Member `k` as a string. -/
def strAt? (j : Json) (k : String) : Option String := (j.get? k).bind getStr?

/-- Member `k` as an object's members (absent or not an object: `[]`). -/
def mapAt (j : Json) (k : String) : List (String × Json) :=
  match j.get? k with
  | some (.obj kvs) => kvs
  | _ => []

/-- Member `k` as an array's elements (absent or not an array: `[]`). -/
def arrAt (j : Json) (k : String) : List Json :=
  match j.get? k with
  | some (.arr xs) => xs
  | _ => []

/-- Set (replace in place, or append) member `k`. -/
def setL (k : String) (v : Json) : List (String × Json) → List (String × Json)
  | [] => [(k, v)]
  | (k', v') :: rest => if k' == k then (k, v) :: rest else (k', v') :: setL k v rest

/-- Set member `k` of an object (a non-object becomes the one-member object). -/
def set (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs => .obj (setL k v kvs)
  | _ => .obj [(k, v)]

/-- Remove every member named `k`. -/
def erase (j : Json) (k : String) : Json :=
  match j with
  | .obj kvs => .obj (kvs.filter (fun p => p.1 != k))
  | other => other

/-- Set member `k` only if it is absent (used to fill in Default Values, 5.4). -/
def setIfAbsent (j : Json) (k : String) (v : Json) : Json :=
  if j.has k then j else j.set k v

mutual
/-- Structural equality of JSON values: numbers by value, objects as unordered sets of members
(same number of members, each found with an equal value), arrays element-wise. -/
def beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a.veq b
  | .str a, .str b => a == b
  | .arr a, .arr b => beqL a b
  | .obj a, .obj b => a.length == b.length && beqO a b
  | _, _ => false
/-- Element-wise equality. -/
def beqL : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => beq x y && beqL xs ys
  | _, _ => false
/-- Every member of the first list has an equal value under the same name in `b`. -/
def beqO : List (String × Json) → List (String × Json) → Bool
  | [], _ => true
  | (k, v) :: rest, b =>
    (match (b.find? (fun p => p.1 == k)) with
     | some (_, w) => beq v w
     | none => false) && beqO rest b
end

/-- Membership of a value in an array by `beq`. -/
def memJ (v : Json) : List Json → Bool
  | [] => false
  | x :: xs => beq v x || memJ v xs

/-- Number of JSON nodes (used as fuel bound). -/
def size : Json → Nat
  | .arr xs => 1 + sizeL xs
  | .obj kvs => 1 + sizeO kvs
  | _ => 1
where
  sizeL : List Json → Nat
    | [] => 0
    | x :: xs => size x + sizeL xs
  sizeO : List (String × Json) → Nat
    | [] => 0
    | (_, x) :: xs => size x + sizeO xs

end Json

/-! ## JSON Pointer (RFC 6901) -/

/-- Unescape one reference token: `~1` becomes `/` and then `~0` becomes `~` (RFC 6901 §4). -/
def unescapeTokL : List Char → List Char
  | '~' :: '1' :: cs => '/' :: unescapeTokL cs
  | '~' :: '0' :: cs => '~' :: unescapeTokL cs
  | c :: cs => c :: unescapeTokL cs
  | [] => []

/-- A token is well formed: every `~` is followed by `0` or `1`. -/
def tokWellFormedL : List Char → Bool
  | '~' :: '1' :: cs => tokWellFormedL cs
  | '~' :: '0' :: cs => tokWellFormedL cs
  | '~' :: _ => false
  | _ :: cs => tokWellFormedL cs
  | [] => true

/-- Parse a JSON Pointer string: `""` is the whole document; otherwise it must start with `/`
and is split into reference tokens. -/
def parsePointer (s : String) : Option (List String) :=
  match s.toList with
  | [] => some []
  | '/' :: rest =>
    let toks := splitCharL '/' rest
    if toks.all tokWellFormedL then some (toks.map (fun t => String.ofList (unescapeTokL t)))
    else none
  | _ => none

/-- An array index token: `0` or digits without a leading zero (RFC 6901 §4). -/
def arrayIndex? (t : String) : Option Nat :=
  match t.toList with
  | ['0'] => some 0
  | c :: cs => if c != '0' && allDigitsL (c :: cs) then some (digitsVal (c :: cs) 0) else none
  | [] => none

/-- Evaluate a parsed pointer (RFC 6901 §4); the `-` token never resolves. -/
def Json.atPath : Json → List String → Option Json
  | j, [] => some j
  | .obj kvs, t :: ts =>
    match kvs.find? (fun p => p.1 == t) with
    | some (_, v) => Json.atPath v ts
    | none => none
  | .arr xs, t :: ts =>
    match arrayIndex? t with
    | some i => match xs[i]? with
      | some v => Json.atPath v ts
      | none => none
    | none => none
  | _, _ :: _ => none

/-- Evaluate a pointer string. -/
def Json.atPointer (j : Json) (p : String) : Option Json :=
  (parsePointer p).bind j.atPath

/-! ## JSON Merge Patch (RFC 7396) -/

mutual
/-- RFC 7396 §2 `MergePatch(Target, Patch)`: a non-object patch replaces the target; an object
patch is applied member by member, `null` removing the member. -/
def mergePatch (target : Json) : Json → Json
  | .obj ps =>
    let t0 : List (String × Json) := match target with
      | .obj kvs => kvs
      | _ => []
    .obj (mergePatchO t0 ps)
  | p => p
/-- The loop of `MergePatch` over the patch members. -/
def mergePatchO (t : List (String × Json)) : List (String × Json) → List (String × Json)
  | [] => t
  | (k, .null) :: rest => mergePatchO (t.filter (fun q => q.1 != k)) rest
  | (k, v) :: rest =>
    let old : Json := match t.find? (fun q => q.1 == k) with
      | some (_, w) => w
      | none => .null
    mergePatchO (Json.setL k (mergePatch old v) t) rest
end

/-! ## UTF-8 (RFC 3629) and the byte order mark -/

/-- A continuation byte `80..BF`. -/
def isCont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- RFC 3629 §4 `UTF8-octets`: the byte sequence is well-formed UTF-8. -/
def validUtf8 : List Nat → Bool
  | [] => true
  | b :: rest =>
    if b ≤ 0x7F then validUtf8 rest
    else match rest with
      | c1 :: rest1 =>
        if 0xC2 ≤ b && b ≤ 0xDF then isCont c1 && validUtf8 rest1
        else match rest1 with
          | c2 :: rest2 =>
            if b == 0xE0 then (0xA0 ≤ c1 && c1 ≤ 0xBF) && isCont c2 && validUtf8 rest2
            else if (0xE1 ≤ b && b ≤ 0xEC) || b == 0xEE || b == 0xEF then
              isCont c1 && isCont c2 && validUtf8 rest2
            else if b == 0xED then (0x80 ≤ c1 && c1 ≤ 0x9F) && isCont c2 && validUtf8 rest2
            else match rest2 with
              | c3 :: rest3 =>
                if b == 0xF0 then (0x90 ≤ c1 && c1 ≤ 0xBF) && isCont c2 && isCont c3 && validUtf8 rest3
                else if 0xF1 ≤ b && b ≤ 0xF3 then
                  isCont c1 && isCont c2 && isCont c3 && validUtf8 rest3
                else if b == 0xF4 then (0x80 ≤ c1 && c1 ≤ 0x8F) && isCont c2 && isCont c3 && validUtf8 rest3
                else false
              | [] => false
          | [] => false
      | [] => false

/-- The document starts with the UTF-8 encoding of U+FEFF. -/
def hasBom : List Nat → Bool
  | 0xEF :: 0xBB :: 0xBF :: _ => true
  | _ => false

/-- Strip a leading byte order mark (6: processors MAY ignore it). -/
def stripBom (bs : List Nat) : List Nat := if hasBom bs then bs.drop 3 else bs

/-! ## URI Templates (RFC 6570), simplified -/

/-- Scanner for template expressions: `acc` holds the (reversed) characters of the expression
being read, `none` outside an expression; an unterminated expression is dropped. -/
def templateExprsAux : Option (List Char) → List Char → List (List Char)
  | _, [] => []
  | none, '{' :: cs => templateExprsAux (some []) cs
  | none, _ :: cs => templateExprsAux none cs
  | some acc, '}' :: cs => acc.reverse :: templateExprsAux none cs
  | some acc, c :: cs => templateExprsAux (some (c :: acc)) cs

/-- The expressions of a template: the character lists between `{` and `}`. -/
def templateExprsL (l : List Char) : List (List Char) := templateExprsAux none l

/-- RFC 6570 §2.2 operator characters. -/
def isTemplateOp (c : Char) : Bool := "+#./;?&=,!@|".toList.contains c

/-- RFC 6570 §2.3-2.4: the variable names of one expression (operator, prefix and explode
modifiers removed). -/
def exprVars (e : List Char) : List String :=
  let body := match e with
    | c :: cs => if isTemplateOp c then cs else c :: cs
    | [] => []
  (splitCharL ',' body).map (fun v => String.ofList ((v.takeWhile (· != ':')).filter (· != '*')))

/-- All variable names of a URI Template. -/
def templateVars (href : String) : List String :=
  (templateExprsL href.toList).flatMap exprVars

/-- The string is a URI Template with at least one expression. -/
def isTemplate (href : String) : Bool := !(templateExprsL href.toList).isEmpty

/-- Expansion of one expression for the operator-free form `{v}`, the form-style query `{?a,b}`
and the path form `{/a}` (RFC 6570 §3.2.2, §3.2.6, §3.2.8), with string values; undefined
variables are skipped.  `enc` is the percent-encoding (a parameter). -/
def expandExpr (enc : String → String) (env : String → Option String) (e : List Char) :
    List Char :=
  match e with
  | '?' :: body =>
    let vs := (splitCharL ',' body).map String.ofList
    let defined := vs.filterMap (fun v => (env v).map (fun x => v ++ "=" ++ enc x))
    match defined with
    | [] => []
    | d :: ds => '?' :: (ds.foldl (fun acc x => acc ++ "&" ++ x) d).toList
  | '/' :: body =>
    let vs := (splitCharL ',' body).map String.ofList
    (vs.filterMap (fun v => (env v).map (fun x => "/" ++ enc x))).foldl (fun acc x => acc ++ x.toList) []
  | body =>
    let vs := (splitCharL ',' body).map String.ofList
    let defined := vs.filterMap (fun v => (env v).map enc)
    match defined with
    | [] => []
    | d :: ds => (ds.foldl (fun acc x => acc ++ "," ++ x) d).toList

/-- Expansion of a whole template (simplified RFC 6570, see `expandExpr`); an unterminated
expression is copied literally. -/
def expandAux (enc : String → String) (env : String → Option String) :
    Option (List Char) → List Char → List Char
  | none, [] => []
  | some acc, [] => '{' :: acc.reverse
  | none, '{' :: cs => expandAux enc env (some []) cs
  | none, c :: cs => c :: expandAux enc env none cs
  | some acc, '}' :: cs => expandExpr enc env acc.reverse ++ expandAux enc env none cs
  | some acc, c :: cs => expandAux enc env (some (c :: acc)) cs

/-- Expansion of a whole template. -/
def expandL (enc : String → String) (env : String → Option String) (l : List Char) : List Char :=
  expandAux enc env none l

/-- Expand a URI Template. -/
def expandTemplate (enc : String → String) (env : String → Option String) (t : String) : String :=
  String.ofList (expandL enc env t.toList)

end LeanSemanticWeb.Specs.WotTd
