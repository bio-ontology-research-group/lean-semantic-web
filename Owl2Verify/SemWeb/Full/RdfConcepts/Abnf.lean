/-!
  Owl2Verify.SemWeb.Full.RdfConcepts.Abnf

  A small, total recogniser for ABNF grammars (RFC 5234) and the EBNF grammars of the XML
  and XML Schema specifications, used to transcribe the grammars that RDF 1.1 Concepts
  delegates: the IRI grammar of RFC 3987 section 2.2 (`Iri.lean`), the language-tag grammar of
  BCP 47 (RFC 5646 section 2.1, `LangTag.lean`) and the lexical grammars of some XSD types
  (`Datatypes.lean`).

  Modelling decisions
  * A grammar expression `Rx` is a finite tree: none of the transcribed grammars is
    recursive, so every production is a Lean `def` built from the productions it uses.
  * `run r cs` is the list of all remainders of `cs` after a match of `r` against a prefix
    of `cs` (full backtracking, every alternative and every repetition count).  A string
    matches `r` when the empty remainder is among them.  ABNF ambiguity ("first-match-wins"
    in RFC 3986) does not matter for recognition, which only asks whether some parse exists.
  * Repetition is computed with fuel `cs.length + 1`: every productive iteration consumes at
    least one character, so the fuel is never the binding limit.  An iteration that
    consumes nothing can be repeated any number of times, so it satisfies any lower bound.
  * RFC 5234 section 2.3: quoted strings are case-insensitive (`lit`); `%x` values and
    ranges are exact (`cls`).
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts.Abnf

/-- A grammar expression. -/
inductive Rx where
  /-- one character whose code point lies in one of the ranges (`%xLO-HI` alternatives) -/
  | cls (ranges : List (Nat × Nat))
  /-- an ABNF quoted string: ASCII case-insensitive (RFC 5234 section 2.3) -/
  | lit (s : List Char)
  /-- the empty string -/
  | eps
  /-- concatenation -/
  | seq (a b : Rx)
  /-- alternation `/` -/
  | alt (a b : Rx)
  /-- repetition `lo*hi` (`hi = none`: unbounded) -/
  | rep (lo : Nat) (hi : Option Nat) (a : Rx)

/-- Remove duplicates (keeps the result lists small). -/
def dedup (l : List (List Char)) : List (List Char) :=
  l.foldr (fun x acc => if x ∈ acc then acc else x :: acc) []

/-- Character in one of the ranges. -/
def inRanges (rs : List (Nat × Nat)) (c : Char) : Bool :=
  rs.any (fun r => decide (r.1 ≤ c.toNat) && decide (c.toNat ≤ r.2))

/-- ASCII case-insensitive prefix match. -/
def matchLit : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | _ :: _, [] => none
  | p :: ps, c :: cs => if c.toLower = p.toLower then matchLit ps cs else none

/-- Repetition with fuel (see the module comment). -/
def repRun (f : List Char → List (List Char)) : Nat → Nat → Option Nat → List Char → List (List Char)
  | fuel, lo, hi, cs =>
    let here : List (List Char) := if lo = 0 then [cs] else []
    match hi, fuel with
    | some 0, _ => here
    | _, 0 => here
    | _, fuel + 1 =>
      dedup (here ++ (f cs).flatMap (fun rest =>
        if rest.length < cs.length then repRun f fuel (lo - 1) (hi.map (· - 1)) rest
        else [cs]))

/-- All remainders after matching `r` against a prefix of the input. -/
def run : Rx → List Char → List (List Char)
  | .cls rs, c :: cs => if inRanges rs c then [cs] else []
  | .cls _, [] => []
  | .lit s, cs => match matchLit s cs with | some r => [r] | none => []
  | .eps, cs => [cs]
  | .seq a b, cs => dedup ((run a cs).flatMap (fun r => run b r))
  | .alt a b, cs => dedup (run a cs ++ run b cs)
  | .rep lo hi a, cs => repRun (fun x => run a x) (cs.length + 1) lo hi cs

/-- The whole string matches. -/
def matchesL (r : Rx) (cs : List Char) : Bool := (run r cs).any (·.isEmpty)

def accepts (r : Rx) (s : String) : Bool := matchesL r s.toList

/-! ## Combinators -/

def chr (c : Char) : Rx := .lit [c]
def str (s : String) : Rx := .lit s.toList
/-- exact character `%xNN` -/
def xch (n : Nat) : Rx := .cls [(n, n)]
/-- one of the listed characters, exactly -/
def oneOf (s : String) : Rx := .cls (s.toList.map (fun c => (c.toNat, c.toNat)))
def alts : List Rx → Rx
  | [] => .cls []
  | [a] => a
  | a :: rest => .alt a (alts rest)
def seqs : List Rx → Rx
  | [] => .eps
  | [a] => a
  | a :: rest => .seq a (seqs rest)
/-- `[ a ]` -/
def opt (a : Rx) : Rx := .rep 0 (some 1) a
/-- `*a` -/
def star (a : Rx) : Rx := .rep 0 none a
/-- `1*a` -/
def plus (a : Rx) : Rx := .rep 1 none a
/-- `n a` -/
def exactly (n : Nat) (a : Rx) : Rx := .rep n (some n) a

/-! ## RFC 5234 Appendix B.1 core rules used here -/

/-- `ALPHA = %x41-5A / %x61-7A` -/
def ALPHA : Rx := .cls [(0x41, 0x5A), (0x61, 0x7A)]
/-- `DIGIT = %x30-39` -/
def DIGIT : Rx := .cls [(0x30, 0x39)]
/-- `HEXDIG = DIGIT / "A" / "B" / "C" / "D" / "E" / "F"` (quoted strings are
    case-insensitive, so a-f are included) -/
def HEXDIG : Rx := .cls [(0x30, 0x39), (0x41, 0x46), (0x61, 0x66)]

/-! ## Sanity checks of the engine -/

example : accepts (seqs [ALPHA, star DIGIT]) "a123" = true := by decide
example : accepts (seqs [ALPHA, star DIGIT]) "1a" = false := by decide
example : accepts (exactly 2 ALPHA) "abc" = false := by decide
example : accepts (.rep 2 (some 3) ALPHA) "abc" = true := by decide
example : accepts (str "x") "X" = true := by decide
example : accepts (seqs [star ALPHA, str "ab"]) "abab" = true := by decide

end Owl2Verify.SemWeb.Full.RdfConcepts.Abnf
