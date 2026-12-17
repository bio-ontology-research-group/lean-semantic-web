/-!
  LeanSemanticWeb.Specs.Sssom.Basic

  SSSOM (Simple Standard for Sharing Ontological Mappings), development edition of the
  specification (site version "dev", schema `sssom_schema.yaml` on the master branch, fetched
  11 December 2026): shared helpers.

  * character-list helpers written by structural recursion, so that `decide +kernel` can
    evaluate them on the specification's examples;
  * lexicographic order on strings (by code point) and an insertion sort;
  * exact decimals `Dec` (the model's `double` values are represented by the decimal literal
    that denotes them; binary floating point is not modelled, see the coverage file), decimal
    parsing and the two rounding rules of the specification (canonical SSSOM/TSV and hashing);
  * calendar dates `Date` with the ISO 8601 `YYYY-MM-DD` form.

  No other `LeanSemanticWeb` module is imported.
-/

namespace LeanSemanticWeb.Specs.Sssom

/-! ## Character lists -/

/-- Split a character list at every occurrence of `sep`. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitOn sep cs with
    | [] => [[c]]
    | w :: ws => if c = sep then [] :: w :: ws else (c :: w) :: ws

/-- `pre` is a prefix of `l`. -/
def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

/-- Drop a prefix if present. -/
def dropPrefixL : List Char → List Char → Option (List Char)
  | [], l => some l
  | _ :: _, [] => none
  | a :: as, b :: bs => if a = b then dropPrefixL as bs else none

/-- Split at the first occurrence of `c`: the part before and the part after. -/
def splitFirst (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs =>
    if x = c then some ([], xs)
    else match splitFirst c xs with
      | none => none
      | some (a, b) => some (x :: a, b)

/-- Drop leading space characters (U+0020). -/
def dropSpaces : List Char → List Char
  | ' ' :: xs => dropSpaces xs
  | xs => xs

/-- Number of leading space characters. -/
def countSpaces : List Char → Nat
  | ' ' :: xs => countSpaces xs + 1
  | _ => 0

/-- Remove trailing spaces. -/
def trimRight (l : List Char) : List Char := (dropSpaces l.reverse).reverse

/-- Trim spaces on both ends. -/
def trim (l : List Char) : List Char := trimRight (dropSpaces l)

/-- Join with a separator character. -/
def joinWith (sep : Char) : List (List Char) → List Char
  | [] => []
  | [w] => w
  | w :: ws => w ++ sep :: joinWith sep ws

/-- Decimal digits of a natural number (most significant first). -/
def natDigits (n : Nat) : List Char :=
  if n < 10 then [Char.ofNat (48 + n)] else natDigits (n / 10) ++ [Char.ofNat (48 + n % 10)]
termination_by n
decreasing_by omega

/-- Text of a natural number. -/
def natStr (n : Nat) : String := String.ofList (natDigits n)

/-- Pad on the left with `0` up to width `w`. -/
def padZero (w : Nat) (l : List Char) : List Char := List.replicate (w - l.length) '0' ++ l

/-- A character is an ASCII digit. -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- ASCII letter. -/
def isAlphaC (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Value of a digit list. -/
def digitsVal : List Char → Nat → Nat
  | [], acc => acc
  | c :: cs, acc => digitsVal cs (acc * 10 + (c.toNat - 48))

/-- Parse a non-empty list of ASCII digits. -/
def parseNat (l : List Char) : Option Nat :=
  if l ≠ [] ∧ l.all isDigitC then some (digitsVal l 0) else none

/-! ## Strings as character lists

`String.toList` decodes UTF-8 by well-founded recursion, which the kernel cannot evaluate on
texts of realistic length; `toL` decodes the bytes of a string by structural recursion. It is
the UTF-8 decoding of RFC 3629 for well-formed input (strings are always well formed). -/

/-- Structural UTF-8 decoder. -/
def dec8 : List UInt8 → List Char
  | [] => []
  | b :: r =>
    let n := b.toNat
    if n < 0x80 then Char.ofNat n :: dec8 r
    else if n < 0xE0 then
      match r with
      | c1 :: r' => Char.ofNat ((n - 0xC0) * 64 + (c1.toNat - 0x80)) :: dec8 r'
      | [] => []
    else if n < 0xF0 then
      match r with
      | c1 :: c2 :: r' =>
        Char.ofNat ((n - 0xE0) * 4096 + (c1.toNat - 0x80) * 64 + (c2.toNat - 0x80)) :: dec8 r'
      | _ => []
    else
      match r with
      | c1 :: c2 :: c3 :: r' =>
        Char.ofNat ((n - 0xF0) * 262144 + (c1.toNat - 0x80) * 4096 + (c2.toNat - 0x80) * 64 +
          (c3.toNat - 0x80)) :: dec8 r'
      | _ => []

/-- The characters of a string. -/
def toL (s : String) : List Char := dec8 s.toByteArray.data.toList

example : toL "aé€😀" = ['a', 'é', '€', '😀'] := by decide +kernel

/-- `chars! "..."`: a string literal written as a list of characters (long test data; the
kernel converts string literals to bytes in quadratic time). -/
syntax (name := charsLit) "chars! " str : term
macro_rules
  | `(chars! $s:str) => do
    let elems ← s.getString.toList.mapM fun c =>
      `(Char.ofNat $(Lean.Syntax.mkNumLit (toString c.toNat)))
    `([$(elems.toArray),*])

example : (chars! "a\tb") = ['a', '\t', 'b'] := by decide

/-! ## Lexicographic order and sorting -/

/-- Strict lexicographic order on character lists, by code point. -/
def ltL : List Char → List Char → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a.toNat < b.toNat then true else if b.toNat < a.toNat then false else ltL as bs

/-- Lexicographic order on strings ("lexicographical order" of the specification), by code
point. -/
def ltS (a b : String) : Bool := ltL (toL a) (toL b)

/-- Insert into a sorted list. -/
def insertBy {α} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt y x then y :: insertBy lt x ys else x :: y :: ys

/-- Insertion sort (stable). -/
def sortBy {α} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

/-- Sorted list of strings. -/
def sortStrings (l : List String) : List String := sortBy ltS l

theorem insertBy_length {α} (lt : α → α → Bool) (x : α) (l : List α) :
    (insertBy lt x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [insertBy]; split <;> simp [ih]

theorem sortBy_length {α} (lt : α → α → Bool) (l : List α) : (sortBy lt l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortBy, insertBy_length, ih]

theorem mem_insertBy {α} (lt : α → α → Bool) (x y : α) (l : List α) :
    y ∈ insertBy lt x l ↔ y = x ∨ y ∈ l := by
  induction l with
  | nil => simp [insertBy]
  | cons z zs ih =>
    simp only [insertBy]; split
    · simp [ih]; constructor <;> intro h <;> rcases h with h | h | h <;> simp [h]
    · simp

/-- Sorting keeps exactly the same elements. -/
theorem mem_sortBy {α} (lt : α → α → Bool) (y : α) (l : List α) : y ∈ sortBy lt l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortBy]
  | cons x xs ih => simp [sortBy, mem_insertBy, ih]

/-! ## Decimals (the model's `double` values) -/

/-- An exact decimal `mant / 10^exp`. -/
structure Dec where
  mant : Int
  exp : Nat
  deriving DecidableEq, Repr

namespace Dec

/-- Compare two decimals: `a ≤ b`. -/
def le (a b : Dec) : Bool := a.mant * (10 : Int) ^ b.exp ≤ b.mant * (10 : Int) ^ a.exp

/-- Equal as numbers. -/
def eqv (a b : Dec) : Bool := a.mant * (10 : Int) ^ b.exp == b.mant * (10 : Int) ^ a.exp

/-- An integer as a decimal. -/
def ofInt (i : Int) : Dec := ⟨i, 0⟩

/-- `lo ≤ d ≤ hi` for integer bounds (the schema's `minimum_value` / `maximum_value`). -/
def inRange (lo hi : Int) (d : Dec) : Bool := le (ofInt lo) d && le d (ofInt hi)

end Dec

/-- Parse a decimal literal `[-]digits[.digits]` (the lexical forms used by the
specification's examples; exponents are not accepted, see the coverage file). -/
def parseDec (l : List Char) : Option Dec :=
  let (neg, body) := match l with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  match splitFirst '.' body with
  | none => (parseNat body).map fun n => ⟨if neg then -(n : Int) else n, 0⟩
  | some (ip, fp) =>
    match parseNat ip, parseNat fp with
    | some i, some f =>
      let m : Int := (i * 10 ^ fp.length + f : Nat)
      some ⟨if neg then -m else m, fp.length⟩
    | _, _ => none

/-- Rounding modes met in the specification for the last kept digit. -/
inductive Rounding
  /-- Hashing, "Formatting floating-point values": "rounding half away from zero" (IEEE 754
  roundTiesToAway). -/
  | halfAway
  /-- Canonical SSSOM/TSV: "rounding the last digit to the nearest neighbour (rounding up if
  both neighbours are equidistant)", read as ties towards plus infinity. -/
  | halfUp
  deriving DecidableEq, Repr

/-- Round a decimal to at most `k` fractional digits. -/
def roundTo (mode : Rounding) (k : Nat) (d : Dec) : Dec :=
  if d.exp ≤ k then d
  else
    let p := 10 ^ (d.exp - k)
    let a := d.mant.natAbs
    let q := a / p
    let r := a % p
    let tie := 2 * r = p
    let above := 2 * r > p
    let up : Bool := match mode with
      | .halfAway => above || tie
      | .halfUp => above || (tie && decide (d.mant ≥ 0))
    -- for a negative number rounding the magnitude down moves towards plus infinity
    let q' := if up then q + 1 else q
    ⟨if d.mant < 0 then -(q' : Int) else q', k⟩

/-- Remove trailing zero fractional digits (keeps the value). -/
def stripZerosAux : Nat → Int → Dec
  | 0, m => ⟨m, 0⟩
  | e + 1, m => if m % 10 = 0 then stripZerosAux e (m / 10) else ⟨m, e + 1⟩

def stripZeros (d : Dec) : Dec := stripZerosAux d.exp d.mant

/-- Text of a decimal with its fractional digits; an integral value (no fractional digit) is
written without a decimal point, e.g. `1` (choice: "up to three digits as needed", "MUST NOT be
right-padded with zeros"; the documents do not treat this case, see Observations). -/
def decText (d : Dec) : String :=
  let a := d.mant.natAbs
  let sign : List Char := if d.mant < 0 then ['-'] else []
  let ip := a / 10 ^ d.exp
  let fp := a % 10 ^ d.exp
  let fd : List Char := if d.exp = 0 then [] else '.' :: padZero d.exp (natDigits fp)
  String.ofList (sign ++ natDigits ip ++ fd)

/-- The specification's floating-point formatting: round to three fractional digits with the
given rule, then drop right padding zeros. -/
def formatFloat (mode : Rounding) (d : Dec) : String := decText (stripZeros (roundTo mode 3 d))

/-! ## Dates -/

/-- A calendar date (`linkml:date`, `xsd:date`). -/
structure Date where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- Days in a month (proleptic Gregorian). -/
def daysIn (y m : Nat) : Nat :=
  match m with
  | 2 => if (y % 4 = 0 ∧ y % 100 ≠ 0) ∨ y % 400 = 0 then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- A valid date. -/
def Date.valid (x : Date) : Bool := 1 ≤ x.m && x.m ≤ 12 && 1 ≤ x.d && x.d ≤ daysIn x.y x.m

/-- ISO 8601 `YYYY-MM-DD`. -/
def Date.iso (x : Date) : String :=
  String.ofList (padZero 4 (natDigits x.y) ++ '-' :: padZero 2 (natDigits x.m) ++ '-' ::
    padZero 2 (natDigits x.d))

/-- Parse ISO 8601 `yyyy-mm-dd` (exactly four, two and two digits). -/
def parseDate (l : List Char) : Option Date :=
  match splitOn '-' l with
  | [a, b, c] =>
    if a.length = 4 ∧ b.length = 2 ∧ c.length = 2 then
      match parseNat a, parseNat b, parseNat c with
      | some y, some m, some d => let x : Date := ⟨y, m, d⟩; if x.valid then some x else none
      | _, _, _ => none
    else none
  | _ => none

/-! ## Checks -/

example : parseDec (toL "0.95") = some ⟨95, 2⟩ := by decide +kernel
example : formatFloat .halfAway ⟨7832, 4⟩ = "0.783" := by decide +kernel
example : formatFloat .halfAway ⟨7835, 4⟩ = "0.784" := by decide +kernel
example : formatFloat .halfAway ⟨-7835, 4⟩ = "-0.784" := by decide +kernel
example : formatFloat .halfAway ⟨7, 1⟩ = "0.7" := by decide +kernel
example : (parseDate (toL "2022-05-02")).map Date.iso = some "2022-05-02" := by decide +kernel
example : parseDate (toL "2022-02-30") = none := by decide +kernel
example : sortStrings ["b", "a", "ab"] = ["a", "ab", "b"] := by decide +kernel

end LeanSemanticWeb.Specs.Sssom
