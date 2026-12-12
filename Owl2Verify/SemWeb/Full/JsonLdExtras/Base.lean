/-!
  Owl2Verify.SemWeb.Full.JsonLdExtras.Base

  Shared definitions for the Lean translation of three documents of the JSON-LD family:
  YAML-LD 1.0 (W3C Working Draft 29 November 2026), Streaming JSON-LD (W3C Working Group
  Note 7 May 2020) and CBOR-LD 1.0 (W3C Working Draft 1 December 2026).

  This file holds:
  * an exact decimal number type (JSON / ECMAScript numbers are IEEE doubles; floating point
    is not modelled, see the coverage file);
  * the JSON value type (the JSON-LD internal representation of JSON-LD 1.1 API §1.4:
    arrays, maps, strings, numbers, booleans, null) with maps as ORDERED entry lists, so that
    Streaming JSON-LD can talk about entry order;
  * character-list helpers that the kernel can evaluate (`decide +kernel`), and decimal
    printing / reading of natural numbers with the round-trip lemma `readNat_showNat`.

  Defined here rather than imported: the JSON-LD modules of `Owl2Verify/SemWeb/Full/JsonLd*`
  are being edited by another agent and are not imported.  The number type follows the same
  idea as `JsonLdExpand.JNum` (exact `mantissa × 10^exponent`), re-defined locally.

  Core Lean 4 only.  No axioms, no partial definitions.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExtras

/-! ## Numbers -/

/-- Remove trailing zeros of the mantissa (raising the exponent).  Fuel: the mantissa's
absolute value bounds the number of divisions by 10. -/
def normAux : Nat → Int → Int → Int × Int
  | 0, m, e => (m, e)
  | f + 1, m, e => if m ≠ 0 ∧ m % 10 = 0 then normAux f (m / 10) (e + 1) else (m, e)

/-- An exact decimal number `m × 10^e`, kept in normal form (no trailing zero in `m`, and
`e = 0` when `m = 0`), so that structural equality is numeric equality. -/
structure Num where
  m : Int
  e : Int
  deriving DecidableEq, Repr, Inhabited

/-- Normal form of `m × 10^e`. -/
def Num.mk' (m e : Int) : Num :=
  if m = 0 then ⟨0, 0⟩ else
  let p := normAux m.natAbs m e
  ⟨p.1, p.2⟩

/-- An integer as a number. -/
def Num.ofInt (i : Int) : Num := Num.mk' i 0

/-- The number is an integer (no fractional part); then its integer value. -/
def Num.toInt? (n : Num) : Option Int :=
  if n.e ≥ 0 then some (n.m * (10 : Int) ^ n.e.toNat) else none

/-- ECMAScript `Number.MAX_SAFE_INTEGER` = 2^53 - 1. -/
def maxSafe : Int := 9007199254740991

/-- CBOR-LD §6.2 "safe integers — that is, that have no fractional part and have a value
between -(2^53-1) and 2^53-1 inclusive". -/
def Num.safeInt? (n : Num) : Option Int :=
  match n.toInt? with
  | some i => if -maxSafe ≤ i ∧ i ≤ maxSafe then some i else none
  | none => none

/-! ## JSON values (the JSON-LD internal representation) -/

/-- JSON values with ordered maps (JSON-LD 1.1 API §1.4 internal representation). -/
inductive Json where
  | null
  | bool (b : Bool)
  | num (n : Num)
  | str (s : String)
  | arr (xs : List Json)
  | obj (kvs : List (String × Json))
  deriving Repr, Inhabited

mutual
/-- Decidable equality on JSON values. -/
def Json.beq : Json → Json → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => decide (a = b)
  | .str a, .str b => decide (a = b)
  | .arr a, .arr b => Json.beqL a b
  | .obj a, .obj b => Json.beqO a b
  | _, _ => false
/-- Pointwise equality of lists. -/
def Json.beqL : List Json → List Json → Bool
  | [], [] => true
  | x :: xs, y :: ys => Json.beq x y && Json.beqL xs ys
  | _, _ => false
/-- Pointwise equality of entry lists. -/
def Json.beqO : List (String × Json) → List (String × Json) → Bool
  | [], [] => true
  | (k, x) :: xs, (l, y) :: ys => decide (k = l) && Json.beq x y && Json.beqO xs ys
  | _, _ => false
end

instance : BEq Json := ⟨Json.beq⟩

/-- An integer JSON number. -/
def Json.int (i : Int) : Json := .num (Num.ofInt i)

/-- The value of key `k` in an object (first entry). -/
def Json.get? : Json → String → Option Json
  | .obj kvs, k => (kvs.find? (fun p => p.1 == k)).map (·.2)
  | _, _ => none

/-- The keys of an object, in order. -/
def Json.keys : Json → List String
  | .obj kvs => kvs.map (·.1)
  | _ => []

/-! ## Character helpers -/

/-- Is `p` a prefix of `s`? (On character lists, so that the kernel can evaluate it.) -/
def hasPrefix (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- Does the character list contain `c`? -/
def hasChar (c : Char) (s : String) : Bool := s.toList.contains c

/-- Drop the first `n` characters. -/
def dropS (n : Nat) (s : String) : String := String.ofList (s.toList.drop n)

/-- ASCII decimal digit. -/
def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Value of a decimal digit. -/
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- The digit character of `d < 10`. -/
def digitChar (d : Nat) : Char := Char.ofNat ('0'.toNat + d)

/-- Decimal digits of a natural number (most significant first). -/
def showNatL (n : Nat) : List Char :=
  if _h : n < 10 then [digitChar n] else showNatL (n / 10) ++ [digitChar (n % 10)]
termination_by n
decreasing_by omega

/-- Read a list of decimal digits (no check that they are digits). -/
def readNatL (cs : List Char) : Nat := cs.foldl (fun acc c => acc * 10 + digitVal c) 0

theorem digitVal_digitChar (d : Nat) (h : d < 10) : digitVal (digitChar d) = d := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

/-- Reading back the printed digits gives the number. -/
theorem readNat_showNat (n : Nat) : readNatL (showNatL n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold showNatL
    by_cases h : n < 10
    · simp [h, readNatL, digitVal_digitChar n h]
    · simp only [h, dite_false]
      have h1 : n / 10 < n := by omega
      have ih' := ih (n / 10) h1
      unfold readNatL at ih' ⊢
      rw [List.foldl_append, ih']
      simp only [List.foldl]
      rw [digitVal_digitChar _ (Nat.mod_lt _ (by omega))]
      omega

theorem isDigit_digitChar (d : Nat) (h : d < 10) : isDigitC (digitChar d) = true := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by
    omega
  rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem showNat_digits (n : Nat) : ∀ c ∈ showNatL n, isDigitC c = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold showNatL
    by_cases h : n < 10
    · simp [h, isDigit_digitChar n h]
    · simp only [h, dite_false]
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ih (n / 10) (by omega) c hc
      · simp at hc; subst hc; exact isDigit_digitChar _ (Nat.mod_lt _ (by omega))

theorem showNat_ne_nil (n : Nat) : showNatL n ≠ [] := by
  unfold showNatL
  split <;> simp

/-- Decimal text of an integer (`-` sign for negatives). -/
def showIntL (i : Int) : List Char :=
  if i < 0 then '-' :: showNatL i.natAbs else showNatL i.natAbs

/-- Decimal text of a number: the mantissa, then `e` and the exponent when it is not 0. -/
def showNumL (n : Num) : List Char :=
  if n.e = 0 then showIntL n.m else showIntL n.m ++ ['e'] ++ showIntL n.e

/-- Lower-case ASCII letter test. -/
def isLowerC (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
/-- Upper-case ASCII letter test. -/
def isUpperC (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

/-- Split a character list at the first occurrence of `c` (the separator is dropped). -/
def splitFirst (c : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | x :: xs =>
    if x = c then ([], some xs) else
    let r := splitFirst c xs
    (x :: r.1, r.2)

/-- Does `p` occur in `s` as a contiguous sub-list? -/
def isInfixL (p : List Char) : List Char → Bool
  | [] => p.isEmpty
  | s@(_ :: t) => p.isPrefixOf s || isInfixL p t

end Owl2Verify.SemWeb.Full.JsonLdExtras
