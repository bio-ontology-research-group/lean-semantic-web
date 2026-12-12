/-!
  Owl2Verify.SemWeb.Full.IriLang.Abnf

  Shared base for the translation of RFC 3986, RFC 3987, RFC 5646 and RFC 4647:

  * strings as lists of Unicode scalar values (`Str := List Char`; Lean's `Char` is exactly a
    Unicode scalar value, so surrogate code points cannot occur);
  * the RFC 5234 core rules used by all four documents (ALPHA, DIGIT, HEXDIG, SP, CR, LF);
  * an exact ABNF recogniser semantics: a production denotes the function that maps an input
    to the list of all remainders left after some derivation of the production consumed a
    prefix.  This is the language-theoretic meaning of ABNF (all derivations, no
    first-match-wins); `accepts p s` holds iff `s` is in the language of `p`;
  * RFC 5234 section 2.3: quoted strings are case-insensitive, `%x` terminals are not;
  * UTF-8 (RFC 3629) encoding of a code point and strict decoding, needed by RFC 3986 section
    2.5 / 3.2.2, RFC 3987 sections 3.1 and 3.2;
  * percent-encoding of an octet with upper-case hexadecimal digits (RFC 3986 section 2.1).
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-- A character string: a sequence of Unicode scalar values (RFC 3986 section 2: "a URI is a
sequence of characters"; RFC 3987 section 2: "an IRI is defined as a sequence of
characters"). -/
abbrev Str := List Char

/-- Write a string literal as a `Str`. -/
@[reducible] def S (s : String) : Str := s.toList

/-! ## RFC 5234 core rules (RFC 3986 section 1.3 "core ABNF syntax rules") -/

/-- `ALPHA = %x41-5A / %x61-7A` -/
def isALPHA (c : Char) : Bool :=
  (0x41 ≤ c.toNat && c.toNat ≤ 0x5A) || (0x61 ≤ c.toNat && c.toNat ≤ 0x7A)

/-- `DIGIT = %x30-39` -/
def isDIGIT (c : Char) : Bool := 0x30 ≤ c.toNat && c.toNat ≤ 0x39

/-- `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"`; quoted strings are case-insensitive
(RFC 5234 section 2.3), so "a"-"f" are HEXDIG too (RFC 3986 section 2.1: "The uppercase
hexadecimal digits 'A' through 'F' are equivalent to the lowercase digits"). -/
def isHEXDIG (c : Char) : Bool :=
  isDIGIT c || (0x41 ≤ c.toNat && c.toNat ≤ 0x46) || (0x61 ≤ c.toNat && c.toNat ≤ 0x66)

/-- `alphanum = ALPHA / DIGIT` (RFC 5646 Figure 1, RFC 4647 section 2.1). -/
def isAlphanum (c : Char) : Bool := isALPHA c || isDIGIT c

/-- US-ASCII lower-casing of one character (locale-neutral, RFC 5646 section 2.1.1 note). -/
def lowerC (c : Char) : Char :=
  if 0x41 ≤ c.toNat && c.toNat ≤ 0x5A then Char.ofNat (c.toNat + 32) else c

/-- US-ASCII upper-casing of one character. -/
def upperC (c : Char) : Char :=
  if 0x61 ≤ c.toNat && c.toNat ≤ 0x7A then Char.ofNat (c.toNat - 32) else c

/-- US-ASCII lower-casing of a string. -/
def lowerS (s : Str) : Str := s.map lowerC

/-- US-ASCII upper-casing of a string. -/
def upperS (s : Str) : Str := s.map upperC

/-- Case-insensitive equality of US-ASCII strings (RFC 5234 section 2.3, RFC 5646 section
2.1.1, RFC 4647 section 2). -/
def eqCI (a b : Str) : Bool := lowerS a == lowerS b

/-- A character is US-ASCII. -/
def isASCII (c : Char) : Bool := c.toNat < 0x80

/-! ## Recogniser semantics of ABNF -/

/-- An ABNF production, read as the function from an input to the list of all remainders
after a derivation of the production consumed a prefix of the input. -/
abbrev Rec := Str → List Str

/-- Remove duplicate remainders.  All remainders of one input are suffixes of it, so two of
them are equal iff they have the same length. -/
def nubLen (xs : List Str) : List Str :=
  xs.foldl (fun acc r => if acc.any (fun q => q.length == r.length) then acc else acc ++ [r]) []

/-- The empty sequence (matches zero characters). -/
def eps : Rec := fun s => [s]

/-- A terminal given by a character predicate (a `%x` value or range, or a core rule). -/
def pC (f : Char → Bool) : Rec := fun s =>
  match s with
  | c :: r => if f c then [r] else []
  | [] => []

/-- A `%xNN` terminal (case-sensitive). -/
def pX (n : Nat) : Rec := pC (fun c => c.toNat == n)

/-- A `%xLO-HI` range terminal. -/
def pR (lo hi : Nat) : Rec := pC (fun c => lo ≤ c.toNat && c.toNat ≤ hi)

/-- A quoted string terminal: case-insensitive for US-ASCII letters (RFC 5234 section 2.3:
"ABNF strings are case insensitive"). -/
def pLit (lit : String) : Rec := fun s =>
  let l := lit.toList
  if eqCI (s.take l.length) l && decide (l.length ≤ s.length) then [s.drop l.length] else []

/-- Concatenation `p q`. -/
def pSeq (p q : Rec) : Rec := fun s => nubLen ((p s).flatMap q)

/-- Concatenation of a list of elements. -/
def pSeqL : List Rec → Rec
  | [] => eps
  | [p] => p
  | p :: ps => pSeq p (pSeqL ps)

/-- Alternation `p1 / p2 / ...`. -/
def pAlt (ps : List Rec) : Rec := fun s => nubLen (ps.flatMap (fun p => p s))

/-- Optional `[ p ]`. -/
def pOpt (p : Rec) : Rec := pAlt [eps, p]

/-- Worker for repetition: `fuel` bounds the number of iterations; an iteration that
consumes nothing is only taken while the minimum is not yet reached, so `fuel = length +
min + 1` always suffices. -/
def repAux (p : Rec) : Nat → Nat → Option Nat → Str → List Str
  | 0, _, _, _ => []
  | fuel + 1, m, mx, s =>
    let here : List Str := if m == 0 then [s] else []
    let more : List Str :=
      match mx with
      | some 0 => []
      | _ => (p s).flatMap (fun r =>
          if decide (r.length < s.length) || decide (0 < m) then
            repAux p fuel (m - 1) (mx.map (· - 1)) r
          else [])
    nubLen (here ++ more)

/-- Variable repetition `m*n p` (RFC 5234 section 3.6); `none` for an unbounded maximum. -/
def pRep (m : Nat) (mx : Option Nat) (p : Rec) : Rec := fun s =>
  repAux p (s.length + m + 1) m mx s

/-- `*p` -/
def pStar (p : Rec) : Rec := pRep 0 none p
/-- `1*p` -/
def pPlus (p : Rec) : Rec := pRep 1 none p
/-- `n p` (specific repetition, RFC 5234 section 3.7) -/
def pN (n : Nat) (p : Rec) : Rec := pRep n (some n) p

/-- The input is in the language of the production. -/
def accepts (p : Rec) (s : Str) : Bool := (p s).any (·.isEmpty)

/-- Core rule recognisers. -/
def ALPHA : Rec := pC isALPHA
def DIGIT : Rec := pC isDIGIT
def HEXDIG : Rec := pC isHEXDIG
def SP : Rec := pX 0x20
def CR : Rec := pX 0x0D
def LF : Rec := pX 0x0A
def CRLF : Rec := pSeq CR LF

/-! ## Small string utilities -/

/-- `s` begins with `p` (case-sensitive). -/
def startsWith (s p : Str) : Bool := s.take p.length == p && decide (p.length ≤ s.length)

/-- Split on a separator character (keeps empty pieces). -/
def splitOn (sep : Char) : Str → List Str
  | [] => [[]]
  | c :: r =>
    if c == sep then [] :: splitOn sep r
    else match splitOn sep r with
      | [] => [[c]]
      | x :: xs => (c :: x) :: xs

/-- Join with a separator character. -/
def joinWith (sep : Char) : List Str → Str
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep :: joinWith sep xs

/-! ## Hexadecimal digits, octets, UTF-8 (RFC 3629) -/

/-- Value of a hexadecimal digit (either case). -/
def hexVal (c : Char) : Nat :=
  if isDIGIT c then c.toNat - 0x30
  else if 0x41 ≤ c.toNat && c.toNat ≤ 0x46 then c.toNat - 0x41 + 10
  else if 0x61 ≤ c.toNat && c.toNat ≤ 0x66 then c.toNat - 0x61 + 10
  else 0

/-- Upper-case hexadecimal digit for a value below 16 (taken modulo 16). -/
def hexDigitU (n : Nat) : Char :=
  let m := n % 16
  if m < 10 then Char.ofNat (0x30 + m) else Char.ofNat (0x41 + m - 10)

/-- RFC 3986 section 2.1: "a character triplet, consisting of the percent character "%"
followed by the two hexadecimal digits representing that octet's numeric value"; upper-case
digits as section 2.1 and RFC 3987 step 2.2 recommend. -/
def pctEncodeOctet (b : Nat) : Str := ['%', hexDigitU (b / 16), hexDigitU (b % 16)]

/-- UTF-8 encoding of a code point (RFC 3629 section 3). -/
def utf8Encode (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 0x40, 0x80 + n % 0x40]
  else if n < 0x10000 then [0xE0 + n / 0x1000, 0x80 + (n / 0x40) % 0x40, 0x80 + n % 0x40]
  else [0xF0 + n / 0x40000, 0x80 + (n / 0x1000) % 0x40, 0x80 + (n / 0x40) % 0x40,
        0x80 + n % 0x40]

/-- Continuation octet `%x80-BF`. -/
def isCont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF

/-- Strict UTF-8 decoding of one character at the front of an octet list (the `UTF8-char`
rule of RFC 3629 section 4: no overlong forms, no surrogates, nothing above U+10FFFF).
Returns the code point and the number of octets used, or `none`. -/
def utf8DecodeOne : List Nat → Option (Nat × Nat)
  | b0 :: rest =>
    if b0 < 0x80 then some (b0, 1)
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
      match rest with
      | b1 :: _ => if isCont b1 then some ((b0 - 0xC0) * 0x40 + (b1 - 0x80), 2) else none
      | _ => none
    else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: _ =>
        let lo1 := if b0 == 0xE0 then 0xA0 else 0x80
        let hi1 := if b0 == 0xED then 0x9F else 0xBF
        if lo1 ≤ b1 && b1 ≤ hi1 && isCont b2 then
          some ((b0 - 0xE0) * 0x1000 + (b1 - 0x80) * 0x40 + (b2 - 0x80), 3)
        else none
      | _ => none
    else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: _ =>
        let lo1 := if b0 == 0xF0 then 0x90 else 0x80
        let hi1 := if b0 == 0xF4 then 0x8F else 0xBF
        if lo1 ≤ b1 && b1 ≤ hi1 && isCont b2 && isCont b3 then
          some ((b0 - 0xF0) * 0x40000 + (b1 - 0x80) * 0x1000 + (b2 - 0x80) * 0x40 + (b3 - 0x80), 4)
        else none
      | _ => none
    else none
  | [] => none

/-- Percent-encode the UTF-8 octets of one character. -/
def pctEncodeChar (c : Char) : Str := (utf8Encode c.toNat).flatMap pctEncodeOctet

/-! ### Checks -/

example : utf8Encode 0xE9 = [0xC3, 0xA9] := by decide
example : utf8Encode 0x10300 = [0xF0, 0x90, 0x8C, 0x80] := by decide
example : utf8DecodeOne [0xC3, 0xBC] = some (0xFC, 2) := by decide
example : utf8DecodeOne [0xFC] = none := by decide
example : utf8DecodeOne [0xE2, 0x80, 0xAE] = some (0x202E, 3) := by decide
example : utf8DecodeOne [0xC0, 0x80] = none := by decide           -- overlong
example : utf8DecodeOne [0xED, 0xA0, 0x80] = none := by decide     -- surrogate
example : pctEncodeOctet 0x0a = S "%0A" := by decide
example : accepts (pLit "abc") (S "AbC") = true := by decide
example : accepts (pX 0x61) (S "A") = false := by decide
example : accepts (pRep 1 (some 4) HEXDIG) (S "12aF") = true := by decide
example : accepts (pRep 1 (some 4) HEXDIG) (S "12aF0") = false := by decide
example : splitOn '-' (S "a-bc--d") = [S "a", S "bc", S "", S "d"] := by decide

/-- Round trip of the UTF-8 encoder and the strict decoder on all code points below U+0800
(checked exhaustively). -/
theorem utf8_roundtrip_two_octets :
    (List.range 0x800).all (fun n =>
      utf8DecodeOne (utf8Encode n) == some (n, (utf8Encode n).length)) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
