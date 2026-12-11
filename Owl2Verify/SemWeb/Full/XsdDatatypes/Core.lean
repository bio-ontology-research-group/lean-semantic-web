/-!
# XSD 1.1 Part 2: Datatypes — core notions (Sections 2, D intro, D.1)

Lean translation of W3C XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes,
W3C Recommendation 5 April 2012, https://www.w3.org/TR/xmlschema11-2/ .

This file holds:

* the representation of literals (`Str`, a list of characters) and a small library of
  grammar combinators used to transcribe every EBNF production of the document as an
  executable recogniser (`Rec`);
* the "numbers without precision" of Appendix D (`Rat`, Lean's core rationals), the operators
  `·div·` and `·mod·` of D.1, and auxiliary numeric functions;
* the abstract notion of a datatype of Section 2 (value space, lexical space, lexical mapping,
  identity, equality, order, canonical mapping) and the derived notions (incomparable,
  restriction, right inverse);
* whitespace normalisation (`replace`, `collapse` of 4.3.6), needed by several later parts.

Modelling notes.
* A UCS character is a Lean `Char` (a Unicode scalar value). Whether it matches the XML `Char`
  production is a parameter (`XmlChars` in `Strings.lean`).
* Numbers "without precision" (D, first list item) are `Rat`. Decimal numbers are the rationals
  whose denominator divides a power of ten (`isDecimalNumber`).
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-- §2.3 "literal": a sequence of zero or more characters. -/
abbrev Str := List Char

/-! ## Grammar combinators (used to transcribe the EBNF productions) -/

/-- A recogniser: decides whether a whole literal belongs to a set of literals. -/
abbrev Rec := Str → Bool

/-- A production, run as a list-of-successes parser: `run s` lists every remainder `r` such
that some prefix `u` of `s` (with `s = u ++ r`) matches the production. A literal matches the
production iff the empty remainder is among the results (`accepts`). -/
structure Gram where
  run : Str → List Str

/-- Whether a whole literal matches the production. -/
def Gram.accepts (g : Gram) : Rec := fun s => (g.run s).any List.isEmpty

instance : CoeFun Gram (fun _ => Str → Bool) := ⟨Gram.accepts⟩

namespace Gram

/-- Matches exactly the literal `w` ('...' in the EBNF). -/
def lit (w : Str) : Gram := ⟨fun s => if w.isPrefixOf s then [s.drop w.length] else []⟩

/-- Matches the empty literal. -/
def eps : Gram := ⟨fun s => [s]⟩

/-- Matches one character satisfying `f` (a character class such as `[0-9]`). -/
def chr (f : Char → Bool) : Gram := ⟨fun s => match s with
  | c :: cs => if f c then [cs] else []
  | [] => []⟩

/-- Matches exactly the one-character literal `c`. -/
def ch (c : Char) : Gram := chr (· == c)

/-- Concatenation `p q`. -/
def seq (p q : Gram) : Gram := ⟨fun s => (p.run s).flatMap q.run⟩

/-- Alternation `p | q`. -/
def alt (p q : Gram) : Gram := ⟨fun s => p.run s ++ q.run s⟩

/-- Option `p?`. -/
def opt (p : Gram) : Gram := alt eps p

/-- Kleene star with fuel: only iterations that consume at least one character are taken, so
fuel equal to the length of the input is enough (modelling note). -/
def starFuel (p : Gram) : Nat → Str → List Str
  | 0, s => [s]
  | n + 1, s => s :: ((p.run s).filter (fun r => r.length < s.length)).flatMap (starFuel p n)

/-- Kleene star `p*`. -/
def star (p : Gram) : Gram := ⟨fun s => starFuel p s.length s⟩

/-- One or more `p+`. -/
def plus (p : Gram) : Gram := seq p (star p)

/-- Concatenation of a list of productions. -/
def seqs : List Gram → Gram
  | [] => eps
  | [p] => p
  | p :: ps => seq p (seqs ps)

/-- Alternation of a list of productions. -/
def alts : List Gram → Gram
  | [] => ⟨fun _ => []⟩
  | p :: ps => alt p (alts ps)

/-- Exactly `n` repetitions. -/
def rep (p : Gram) : Nat → Gram
  | 0 => eps
  | n + 1 => seq p (rep p n)

end Gram

/-- Intersection of two recognisers (used where the prose adds a constraint to a production). -/
def Rec.inter (p q : Rec) : Rec := fun s => p s && q s

/-! ## Characters -/

/-- [45] `digit ::= [0-9]` as a character test. -/
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-! ## Numbers without precision (Appendix D) -/

/-- `10^n` as a rational number. -/
def pow10 (n : Nat) : Rat := (10 : Rat) ^ n

/-- `10^z` for an integer exponent. -/
def zpow10 (z : Int) : Rat := if 0 ≤ z then (10 : Rat) ^ z.toNat else 1 / (10 : Rat) ^ (-z).toNat

/-- `2^z` for an integer exponent. -/
def zpow2 (z : Int) : Rat := if 0 ≤ z then (2 : Rat) ^ z.toNat else 1 / (2 : Rat) ^ (-z).toNat

/-- D.1 [Definition] "If m and n are numbers, then m div n is the greatest integer less than or
equal to m / n." -/
def div (m n : Rat) : Int := Rat.floor (m / n)

/-- D.1 [Definition] "m mod n is m − n × (m div n)." -/
def mod (m n : Rat) : Rat := m - n * (div m n : Rat)

/-- Absolute value of a rational. -/
def rabs (q : Rat) : Rat := if q < 0 then -q else q

/-- Whether a rational is an integer. -/
def isInt (q : Rat) : Bool := q.den == 1

/-- Remove all factors `k` from `n` (fuel `n`; each step divides by `k ≥ 2`). -/
def stripFactor (k : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if k ≥ 2 && n % k == 0 && n != 0 then stripFactor k fuel (n / k) else n

/-- §3.3.3 "the set of numbers that can be obtained by dividing an integer by a non-negative
power of ten": a rational is a decimal number iff its reduced denominator has no prime factor
other than 2 and 5. -/
def isDecimalNumber (q : Rat) : Bool :=
  stripFactor 5 q.den (stripFactor 2 q.den q.den) == 1

/-- Number of decimal digits needed to show the denominator: the least `n` with `q × 10^n` an
integer (fuel `den`; for a decimal number such `n` is at most the denominator). -/
def decimalScale (q : Rat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, n => n
    | fuel + 1, n => if isInt (q * pow10 n) then n else go fuel (n + 1)
  go (q.den + 1) 0

/-- Number of base-`b` digits of a natural number (0 has 0 digits); fuel `n`. -/
def numDigits (b : Nat) (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, m, acc => if m == 0 then acc else go fuel (m / b) (acc + 1)
  go (n + 1) n 0

/-- `b^z` for a natural base and integer exponent. -/
def zpowB (b : Nat) (z : Int) : Rat :=
  if 0 ≤ z then (b : Rat) ^ z.toNat else 1 / (b : Rat) ^ (-z).toNat

/-- The integer `k` with `b^k ≤ q < b^(k+1)` for a positive rational `q` (the floor of the
base-`b` logarithm). Computed from digit counts and corrected by at most one step either way.
For `q ≤ 0` the result is meaningless (0). -/
def ilog (b : Nat) (q : Rat) : Int :=
  if q ≤ 0 then 0 else
  let k0 : Int := (numDigits b q.num.natAbs : Int) - (numDigits b q.den : Int)
  let ok (k : Int) : Bool := zpowB b k ≤ q && q < zpowB b (k + 1)
  if ok (k0 - 1) then k0 - 1 else if ok k0 then k0 else if ok (k0 + 1) then k0 + 1 else k0

example : ilog 10 (123 : Rat) = 2 := by decide +kernel
example : ilog 10 ((1 : Rat) / 1000) = -3 := by decide +kernel
example : ilog 2 ((3 : Rat) / 8) = -2 := by decide +kernel
example : isDecimalNumber ((3 : Rat) / 40) = true := by decide +kernel
example : isDecimalNumber ((1 : Rat) / 3) = false := by decide +kernel
example : div ((1234567 : Rat) / 10000) 1 = 123 := by decide +kernel

/-! ## Section 2: the datatype system -/

/-- §2.2.3 the outcome of comparing two values under a (possibly partial) order: `some lt`,
`some eq`, `some gt`, or `none` for ·incomparable·. -/
abbrev PartialOrdering := Option Ordering

/-- §2.1 [Definition] "a datatype has three properties: a value space ..., a lexical space ...,
a small collection of functions, relations, and procedures associated with the datatype.
Included are equality and (for some datatypes) order relations on the value space, and a lexical
mapping". The carrier type `V` holds the values; `valueSpace` carves the value space out of it.
§2.2.1 "Two things are identical if and only if they are actually the same thing": identity is
Lean equality on `V`. -/
structure Datatype (V : Type) where
  /-- §2.2 [Definition] value space -/
  valueSpace : V → Prop
  /-- §2.3 [Definition] lexical space -/
  lexicalSpace : Str → Prop
  /-- §2.3 [Definition] lexical mapping: "a prescribed relation which maps from the lexical
  space of the datatype into its value space" -/
  lexicalMapping : Str → V → Prop
  /-- §2.2.2 equality ("need not cover the entire value space") -/
  equal : V → V → Prop
  /-- §2.2.3 the less-than order relation (empty when no order is prescribed) -/
  less : V → V → Prop
  /-- §2.3.1 [Definition] canonical mapping, where one is defined (`none` for QName and
  NOTATION). Partial functions are modelled with `Option`. -/
  canonicalMapping : Option (V → Option Str)

namespace Datatype

variable {V : Type} (d : Datatype V)

/-- §2.2.1 identity: "Two things are identical if and only if they are actually the same
thing". -/
def identical (x y : V) : Prop := x = y

/-- §2.2.3 [Definition] "Two values that are neither equal, less-than, nor greater-than are
incomparable." -/
def incomparable (x y : V) : Prop := ¬ d.equal x y ∧ ¬ d.less x y ∧ ¬ d.less y x

/-- §2.2.3 "Two values that are not ·incomparable· are comparable." -/
def comparable (x y : V) : Prop := ¬ d.incomparable x y

/-- §2.2.3 "the weak order '≤' ... means 'less-than' or 'equal'". -/
def leq (x y : V) : Prop := d.less x y ∨ d.equal x y

/-- §2.3 [Definition] "The members of the lexical space are lexical representations of the
values to which they are mapped." -/
def lexicalRepresentationOf (s : Str) (v : V) : Prop := d.lexicalSpace s ∧ d.lexicalMapping s v

/-- §2.3 note: for primitive and ordinary atomic datatypes the lexical mapping is a (total)
function on the lexical space. -/
def lexicalMappingIsFunction : Prop :=
  ∀ s, d.lexicalSpace s → (∃ v, d.lexicalMapping s v) ∧
    ∀ v w, d.lexicalMapping s v → d.lexicalMapping s w → v = w

/-- §2.3 note: ... "onto (not merely into) the value space". -/
def lexicalMappingOnto : Prop :=
  ∀ v, d.valueSpace v → ∃ s, d.lexicalRepresentationOf s v

/-- §2.3.1 [Definition] "The canonical mapping is a prescribed subset of the inverse of a
lexical mapping which is one-to-one and whose domain (where possible) is the entire range of the
lexical mapping". -/
def isCanonicalMapping (c : V → Option Str) : Prop :=
  (∀ v s, c v = some s → d.lexicalMapping s v) ∧
  (∀ v w s, c v = some s → c w = some s → v = w)

/-- §2.4.3 "A datatype R is a restriction of another datatype B when the value space of R is a
subset of the value space of B, and the lexical space of R is a subset of the lexical space of
B." -/
def isRestrictionOf (r b : Datatype V) : Prop :=
  (∀ v, r.valueSpace v → b.valueSpace v) ∧ (∀ s, r.lexicalSpace s → b.lexicalSpace s)

/-- §4.2.1 "a total value assures that the prescribed order is a total order": every two values
of the value space are comparable. -/
def orderIsTotal : Prop := ∀ x y, d.valueSpace x → d.valueSpace y → d.comparable x y

end Datatype

/-- Build a datatype whose lexical mapping is an executable partial function `lex`
(defined exactly on the lexical space) from executable pieces. -/
def Datatype.ofFunctions {V : Type} (vs : V → Bool) (lexSpace : Rec) (lex : Str → Option V)
    (eq : V → V → Bool) (cmp : V → V → PartialOrdering) (canon : Option (V → Option Str)) :
    Datatype V where
  valueSpace v := vs v = true
  lexicalSpace s := lexSpace s = true
  lexicalMapping s v := lexSpace s = true ∧ lex s = some v
  equal x y := eq x y = true
  less x y := cmp x y = some .lt
  canonicalMapping := canon

/-! ## Whitespace normalisation (§4.3.6), used by lists, unions and pre-lexical processing -/

/-- §4.3.6 the three values of whiteSpace. -/
inductive WhiteSpace where
  | preserve | replace | collapse
  deriving DecidableEq, Repr

/-- §4.3.6 "replace: All occurrences of #x9 (tab), #xA (line feed) and #xD (carriage return)
are replaced with #x20 (space)". -/
def wsReplace (s : Str) : Str :=
  s.map fun c => if c = '\t' || c = '\n' || c = '\r' then ' ' else c

/-- Collapse runs of spaces to one space (helper; `lastSpace` remembers the previous char). -/
def collapseRuns : Bool → Str → Str
  | _, [] => []
  | lastSpace, c :: cs =>
    if c = ' ' then (if lastSpace then collapseRuns true cs else ' ' :: collapseRuns true cs)
    else c :: collapseRuns false cs

/-- Remove leading spaces. -/
def dropLeadingSpaces : Str → Str
  | ' ' :: cs => dropLeadingSpaces cs
  | s => s

/-- §4.3.6 "collapse: After the processing implied by replace, contiguous sequences of #x20's
are collapsed to a single #x20, and any #x20 at the start or end of the string is then
removed." -/
def wsCollapse (s : Str) : Str :=
  (dropLeadingSpaces (collapseRuns false (wsReplace s)).reverse).reverse |> dropLeadingSpaces

/-- §4.3.6 apply a whiteSpace facet value to a literal (the pre-lexical transformation). -/
def applyWhiteSpace : WhiteSpace → Str → Str
  | .preserve, s => s
  | .replace, s => wsReplace s
  | .collapse, s => wsCollapse s

/-- Split a (collapsed) literal at #x20 into its space-separated items (§2.4.1.2, §4.1.4
clause 2.2 "each space-delimited substring"). Empty items are not produced. -/
def splitSpaces (s : Str) : List Str :=
  let rec go : Str → Str → List Str
    | cur, [] => if cur.isEmpty then [] else [cur.reverse]
    | cur, c :: cs =>
      if c = ' ' then (if cur.isEmpty then go [] cs else cur.reverse :: go [] cs)
      else go (c :: cur) cs
  go [] s

example : wsCollapse "  a \t b  ".toList = "a b".toList := by decide
example : wsReplace "a\tb\n".toList = "a b ".toList := by decide
example : splitSpaces "8 10.5 12".toList = ["8".toList, "10.5".toList, "12".toList] := by decide

end Owl2Verify.SemWeb.Full.XsdDatatypes
