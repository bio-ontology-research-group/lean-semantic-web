import Owl2Verify.SemWeb.Full.XpathFunctions.ToString

/-!
# F&O 3.1 §5 (functions on strings, without regular expressions) and §6 (URIs)

§5.2 codepoints, §5.3 collations (the Unicode codepoint collation, the choice of a collation,
fn:compare, fn:codepoint-equal), §5.4 functions on string values (concat, string-join, substring,
string-length, normalize-space, upper-case, lower-case, translate), §5.5 substring matching
(contains, starts-with, ends-with, substring-before, substring-after) with collation units and
the UTS #10 notions of match and minimal match, §6 encode-for-uri, iri-to-uri, escape-html-uri,
resolve-uri.

PARAMETERS: the XML `Char` production (`isXmlChar`), Unicode case mappings (`CaseMap`), the
collations other than the codepoint collation (`Collation`, with collation units and their
keys), and RFC 3986 reference resolution (`resolve` of `UriParams`).
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §5.2 assembling and disassembling strings -/

/-- §5.2.1 fn:codepoints-to-string: "[err:FOCH0001] if any of the codepoints in $arg is not a
permitted XML character"; `isXmlChar` is the XML 1.0 `Char` production (a parameter). -/
def codepointsToString (isXmlChar : Nat → Bool) (cps : List Int) : Res Str :=
  if cps.all (fun n => decide (0 ≤ n) && isXmlChar n.toNat) then
    .ok (cps.map fun n => Char.ofNat n.toNat)
  else .err .FOCH0001

/-- XML 1.0 (Fifth Edition) production [2] Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] |
[#xE000-#xFFFD] | [#x10000-#x10FFFF] (an instance of the parameter). -/
def xml10Char (n : Nat) : Bool :=
  n = 0x9 ∨ n = 0xA ∨ n = 0xD ∨ (0x20 ≤ n ∧ n ≤ 0xD7FF) ∨ (0xE000 ≤ n ∧ n ≤ 0xFFFD) ∨
    (0x10000 ≤ n ∧ n ≤ 0x10FFFF)

/-- §5.2.2 fn:string-to-codepoints. -/
def stringToCodepoints (s : Str) : List Nat := s.map codepoint

/-- §5.2 examples: codepoints-to-string((66, 65, 67, 72)) = "BACH", ((2309, 2358, 2378, 2325)) =
"अशॊक", (()) = "", (0) raises FOCH0001; string-to-codepoints("Thérèse") = (84, 104, 233, 114,
232, 115, 101). -/
theorem codepoint_examples :
    codepointsToString xml10Char [66, 65, 67, 72] = .ok "BACH".toList ∧
    codepointsToString xml10Char [2309, 2358, 2378, 2325] = .ok "अशॊक".toList ∧
    codepointsToString xml10Char [] = .ok [] ∧
    codepointsToString xml10Char [0] = .err .FOCH0001 ∧
    stringToCodepoints "Thérèse".toList = [84, 104, 233, 114, 232, 115, 101] := by
  decide +kernel

/-! ## §5.3 collations -/

/-- A collation (§5.3.1). `compare` orders strings. `units`, when present, decomposes a string
into collation units (§5.5): each unit is the characters it covers and its collation key; a unit
with an empty key is ignorable. A collation without units cannot be used for substring matching
(FOCH0004). -/
structure Collation where
  compare : Str → Str → Ordering
  units : Option (Str → List (Str × List Nat))

/-- §5.3.2 the Unicode codepoint collation: "If both sequences are empty, the strings are equal.
If one sequence is empty and the other is not, then the string corresponding to the empty
sequence is less than the other string. If the first integer in $A is less than the first integer
in $B, then [less] ... Otherwise ... applying the same rules recursively to fn:tail($A) and
fn:tail($B)". -/
def codepointCompare : Str → Str → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if codepoint a < codepoint b then .lt
    else if codepoint a > codepoint b then .gt
    else codepointCompare as bs

/-- §5.3.2 the collation URI "http://www.w3.org/2005/xpath-functions/collation/codepoint". -/
def codepointCollationUri : Str := "http://www.w3.org/2005/xpath-functions/collation/codepoint".toList

/-- The codepoint collation; each character is one collation unit whose key is its codepoint
(§5.5 "When the ·Unicode codepoint collation· is used, this simply involves determining whether
$arg1 contains a contiguous sequence of characters whose ·codepoints· are the same, one for one,
with the codepoints of the characters in $arg2"). -/
def codepointCollation : Collation :=
  ⟨codepointCompare, some fun s => s.map fun c => ([c], [codepoint c])⟩

/-- The static and dynamic context used by string functions: the default collation URI, the
supported collations (implementation-defined; the codepoint collation "must be recognized by
every implementation"), and the static base URI. -/
structure StrCtx where
  defaultCollation : Str
  collations : Str → Option Collation
  staticBaseUri : Option Str

/-- The default context: only the codepoint collation, which is the default (§5.3.1 "If the
default collation is not specified by the user or the system, the default collation is the
·Unicode codepoint collation·"). -/
def codepointCtx : StrCtx :=
  ⟨codepointCollationUri, fun u => if u = codepointCollationUri then some codepointCollation else none,
    none⟩

/-- §5.3.5 "Choosing a collation": "If the function specifies an explicit collation, CollationA
... If CollationA is supported by the implementation, then CollationA is used. Otherwise, a
dynamic error is raised [err:FOCH0002]. If no collation is explicitly specified ... the default
collation in the ... static context is CollationB ... If CollationB is supported ... Otherwise
... [err:FOCH0002]." Relative collation URIs (resolved against the static base URI) are looked up
as given. -/
def chooseCollation (ctx : StrCtx) (explicit : Option Str) : Res Collation :=
  match ctx.collations (explicit.getD ctx.defaultCollation) with
  | some c => .ok c
  | none => .err .FOCH0002

/-- §5.3.6 fn:compare: "Returns -1, 0, or 1, depending on whether the value of the $comparand1 is
respectively less than, equal to, or greater than the value of $comparand2"; "If either
$comparand1 or $comparand2 is the empty sequence, the function returns the empty sequence". -/
def fnCompare (ctx : StrCtx) (a b : Option Str) (collation : Option Str := none) :
    Res (Option Int) := do
  let c ← chooseCollation ctx collation
  match a, b with
  | some a, some b => pure (some (match c.compare a b with | .lt => -1 | .eq => 0 | .gt => 1))
  | _, _ => pure none

/-- §5.3.7 fn:codepoint-equal. -/
def codepointEqual (a b : Option Str) : Option Bool :=
  match a, b with
  | some a, some b => some (codepointCompare a b == .eq)
  | _, _ => none

/-- §5.3.6 / §5.3.7 examples (codepoint collation): compare('abc', 'abc') = 0;
codepoint-equal("abcd", "abcd") = true, ("abcd", "abcd ") = false, ("", "") = true, ("", ()) = (),
((), ()) = (); an unsupported collation raises FOCH0002. -/
theorem compare_examples :
    fnCompare codepointCtx (some "abc".toList) (some "abc".toList) = .ok (some 0) ∧
    fnCompare codepointCtx (some "abc".toList) (some "abd".toList) = .ok (some (-1)) ∧
    fnCompare codepointCtx (some "abc".toList) none = .ok none ∧
    fnCompare codepointCtx (some "a".toList) (some "b".toList) (some "urn:x".toList)
      = .err .FOCH0002 ∧
    codepointEqual (some "abcd".toList) (some "abcd".toList) = some true ∧
    codepointEqual (some "abcd".toList) (some "abcd ".toList) = some false ∧
    codepointEqual (some []) (some []) = some true ∧
    codepointEqual (some []) none = none ∧ codepointEqual none none = none := by
  decide +kernel

/-! ## §5.4 functions on string values -/

/-- §5.4.1 fn:concat: "accepts two or more xs:anyAtomicType arguments and casts each one to
xs:string ... If any argument is the empty sequence, that argument is treated as the zero-length
string." -/
def fnConcat (args : List (Option AV)) : Str :=
  args.flatMap fun a => match a with | some a => castToString a | none => []

/-- §5.4.2 fn:string-join: "casting each item in the sequence $arg1 to an xs:string, and then
concatenating the result strings in order, using the value of $arg2 as a separator". -/
def stringJoin (args : List AV) (sep : Str := []) : Str :=
  sep.intercalate (args.map castToString)

/-- §5.4.1 / §5.4.2 examples. -/
theorem concat_join_examples :
    let s := fun (x : String) => some (AV.ofString x)
    fnConcat [s "un", s "grateful"] = "ungrateful".toList ∧
    fnConcat [s "Thy ", none, s "old ", s "groans", s "", s " ring", s " yet", s " in", s " my",
      s " ancient", s " ears."] = "Thy old groans ring yet in my ancient ears.".toList ∧
    fnConcat [s "Ciao!", none] = "Ciao!".toList ∧
    fnConcat [s "Ingratitude, ", s "thou ", s "marble-hearted", s " fiend!"]
      = "Ingratitude, thou marble-hearted fiend!".toList ∧
    fnConcat [some (AV.ofInt 1), some (AV.ofInt 2), some (AV.ofInt 3), some (AV.ofInt 4),
      some (AV.ofBool true)] = "1234true".toList ∧
    fnConcat [some (AV.ofInt 10), s "/", some (AV.ofInt 6)] = "10/6".toList ∧
    stringJoin ((List.range 9).map fun (i : Nat) => AV.ofInt ((i : Int) + 1)) = "123456789".toList ∧
    stringJoin (["Now", "is", "the", "time", "..."].map AV.ofString) " ".toList
      = "Now is the time ...".toList ∧
    stringJoin (["Blow, ", "blow, ", "thou ", "winter ", "wind!"].map AV.ofString) []
      = "Blow, blow, thou winter wind!".toList ∧
    stringJoin [] "separator".toList = [] ∧
    stringJoin ((List.range 5).map fun (i : Nat) => AV.ofInt ((i : Int) + 1)) ", ".toList = "1, 2, 3, 4, 5".toList := by
  decide +kernel

/-- §5.4.3 fn:substring: "the characters in $sourceString whose position $p satisfies:
fn:round($start) <= $p and $p < fn:round($start) + fn:round($length)" (two-argument form:
"fn:round($start) <= $p"), "the rules for op:numeric-less-than and op:numeric-greater-than
apply" (doubles; NaN compares false). `length = none` is the two-argument form. -/
def fnSubstring (P : NumParams) (src : Option Str) (start : FVal) (length : Option FVal := none) :
    Str :=
  let s := src.getD []
  let rs := fnRound P (.dbl start)
  let hi : Option NumV := length.map fun l =>
    match numericAdd P rs (fnRound P (.dbl l)) with | .ok v => v | .err _ => .dbl .nan
  let positions : List Nat := (List.range s.length).map (· + 1)
  (s.zip positions).filterMap fun (c, p) =>
    let pv : NumV := .dbl (FVal.ofRat ((p : Int) : Rat))
    let geStart := numericLessThan P rs pv || numericEqual P rs pv
    let ltEnd := match hi with | none => true | some h => numericLessThan P pv h
    if geStart && ltEnd then some c else none

/-- §5.4.3 examples: substring("motor car", 6) = " car"; ("metadata", 4, 3) = "ada";
("12345", 1.5, 2.6) = "234"; ("12345", 0, 3) = "12"; ("12345", 5, -3) = ""; ("12345", -3, 5) =
"1"; ("12345", 0 div 0E0, 3) = ""; ("12345", 1, 0 div 0E0) = ""; ((), 1, 3) = "";
("12345", -42, 1 div 0E0) = "12345"; ("12345", -1 div 0E0, 1 div 0E0) = "". -/
theorem substring_examples :
    let f (q : Rat) : FVal := FVal.ofRat q
    fnSubstring testNum (some "motor car".toList) (f 6) = " car".toList ∧
    fnSubstring testNum (some "metadata".toList) (f 4) (some (f 3)) = "ada".toList ∧
    fnSubstring testNum (some "12345".toList) (f (3/2)) (some (f (26/10))) = "234".toList ∧
    fnSubstring testNum (some "12345".toList) (f 0) (some (f 3)) = "12".toList ∧
    fnSubstring testNum (some "12345".toList) (f 5) (some (f (-3))) = [] ∧
    fnSubstring testNum (some "12345".toList) (f (-3)) (some (f 5)) = "1".toList ∧
    fnSubstring testNum (some "12345".toList) .nan (some (f 3)) = [] ∧
    fnSubstring testNum (some "12345".toList) (f 1) (some .nan) = [] ∧
    fnSubstring testNum none (f 1) (some (f 3)) = [] ∧
    fnSubstring testNum (some "12345".toList) (f (-42)) (some .posInf) = "12345".toList ∧
    fnSubstring testNum (some "12345".toList) .negInf (some .posInf) = [] := by
  decide +kernel

/-- §5.4.4 fn:string-length: "the length in ·characters· of the value of $arg"; empty sequence
gives 0. (The zero-argument form uses the context item: XPDY0002 when absent.) -/
def stringLength (s : Option Str) : Nat := (s.getD []).length

/-- §5.4.5 fn:normalize-space: "stripping leading and trailing whitespace from the value of $arg,
and replacing sequences of one or more adjacent whitespace characters with a single space,
#x20. The whitespace characters are defined in the metasymbol S (Production 3) of [XML 1.0]". -/
def normalizeSpace (s : Option Str) : Str := wsCollapse (s.getD [])

/-- §5.4.4 / §5.4.5 examples. -/
theorem length_space_examples :
    stringLength (some "Harp not on that string, madam; that is past.".toList) = 45 ∧
    stringLength none = 0 ∧
    normalizeSpace (some " The    wealthy curled darlings\n                    of    our    nation. ".toList)
      = "The wealthy curled darlings of our nation.".toList ∧
    normalizeSpace none = [] := by
  decide +kernel

/-- PARAMETER: the Unicode default full case mappings (§5.4.7 "translating every ·character· to
its upper-case correspondent as defined in the appropriate case mappings section in the Unicode
standard ... full case mappings in the absence of tailoring"). A character with no correspondent
maps to itself. -/
structure CaseMap where
  upper : Char → Str
  lower : Char → Str

/-- An ASCII-only instance (test stand-in; not the Unicode tables). -/
def asciiCase : CaseMap :=
  ⟨fun c => [if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c],
   fun c => [if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c]⟩

/-- §5.4.7 fn:upper-case ("Case mappings may change the length of a string"). -/
def upperCase (cm : CaseMap) (s : Option Str) : Str := (s.getD []).flatMap cm.upper
/-- §5.4.8 fn:lower-case. -/
def lowerCase (cm : CaseMap) (s : Option Str) : Str := (s.getD []).flatMap cm.lower

/-- §5.4.9 fn:translate: "1. If the character does not appear in the value of $mapString then it
is added to the result string unchanged. 2. If the character first appears in the value of
$mapString at some position M, where the value of $transString is M or more characters in length,
then the character at position M in $transString is added to the result string. 3. If the
character first appears ... at some position M, where the value of $transString is less than M
characters in length, then the character is omitted". -/
def translate (s : Option Str) (mapString transString : Str) : Str :=
  (s.getD []).flatMap fun c =>
    match mapString.idxOf? c with
    | none => [c]
    | some m => match transString[m]? with
      | some t => [t]
      | none => []

/-- §5.4.7–5.4.9 examples. -/
theorem case_translate_examples :
    upperCase asciiCase (some "abCd0".toList) = "ABCD0".toList ∧
    lowerCase asciiCase (some "ABc!D".toList) = "abc!d".toList ∧
    translate (some "bar".toList) "abc".toList "ABC".toList = "BAr".toList ∧
    translate (some "--aaa--".toList) "abc-".toList "ABC".toList = "AAA".toList ∧
    translate (some "abcdabc".toList) "abc".toList "AB".toList = "ABdAB".toList := by
  decide +kernel

/-! ## §5.5 functions based on substring matching -/

/-- The collation units of a string under a collation that supports them. -/
def unitsOf (u : Str → List (Str × List Nat)) (s : Str) : List (Str × List Nat) := u s

/-- The keys of the non-ignorable units. -/
def keysOf (us : List (Str × List Nat)) : List Nat := us.flatMap (·.2)

/-- UTS #10 DS2 "match": the units of Q from unit position i (inclusive) to j (exclusive) match P,
with the boundary condition B satisfied at unit boundaries (we only cut between units). -/
def unitMatch (q : List (Str × List Nat)) (pKeys : List Nat) (i j : Nat) : Bool :=
  keysOf ((q.drop i).take (j - i)) == pKeys

/-- UTS #10 DS4 "minimal match": a match that contains no other match (no proper sub-range of the
unit range also matches). -/
def minimalMatch (q : List (Str × List Nat)) (pKeys : List Nat) (i j : Nat) : Bool :=
  unitMatch q pKeys i j &&
    !((List.range (j + 1)).any fun i' => (List.range (j + 1)).any fun j' =>
        decide (i ≤ i') && decide (j' ≤ j) && decide (i' ≤ j') && (i' != i || j' != j) &&
          unitMatch q pKeys i' j')

/-- All unit ranges (i, j), ordered by start, then end. -/
def unitRanges (n : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).flatMap fun i => ((List.range (n + 1)).filter (i ≤ ·)).map fun j => (i, j)

/-- The characters of the units in a range. -/
def unitChars (q : List (Str × List Nat)) (i j : Nat) : Str :=
  ((q.drop i).take (j - i)).flatMap (·.1)

/-- The common preamble of §5.5: choose the collation, require collation units (FOCH0004),
"If the value of $arg1 or $arg2 is the empty sequence, or contains only ignorable collation units,
it is interpreted as the zero-length string". Returns the units of arg1 and the keys of arg2,
plus whether arg1 / arg2 are (equivalent to) zero-length. -/
def substringSetup (ctx : StrCtx) (a b : Option Str) (collation : Option Str) :
    Res (List (Str × List Nat) × List Nat × Bool × Bool) := do
  let c ← chooseCollation ctx collation
  match c.units with
  | none => .err .FOCH0004
  | some u =>
    let q := unitsOf u (a.getD [])
    let p := keysOf (unitsOf u (b.getD []))
    pure (q, p, keysOf q == [], p == [])

/-- §5.5.1 fn:contains: "If the value of $arg2 is the zero-length string, then the function
returns true. If the value of $arg1 is the zero-length string, the function returns false ...
whether or not the value of $arg1 contains ... at least one sequence of collation units that
provides a minimal match to the collation units in the value of $arg2". -/
def fnContains (ctx : StrCtx) (a b : Option Str) (collation : Option Str := none) : Res Bool := do
  let (q, p, aEmpty, bEmpty) ← substringSetup ctx a b collation
  if bEmpty then pure true else if aEmpty then pure false
  else pure ((unitRanges q.length).any fun (i, j) => minimalMatch q p i j)

/-- §5.5.2 fn:starts-with: "whether or not the value of $arg1 starts with a sequence of collation
units that provides a match to the collation units of $arg2". -/
def fnStartsWith (ctx : StrCtx) (a b : Option Str) (collation : Option Str := none) : Res Bool := do
  let (q, p, aEmpty, bEmpty) ← substringSetup ctx a b collation
  if bEmpty then pure true else if aEmpty then pure false
  else pure ((List.range (q.length + 1)).any fun j => unitMatch q p 0 j)

/-- §5.5.3 fn:ends-with: "whether or not the value of $arg1 ends with a sequence of collation units
that provides a match to the collation units of $arg2". -/
def fnEndsWith (ctx : StrCtx) (a b : Option Str) (collation : Option Str := none) : Res Bool := do
  let (q, p, aEmpty, bEmpty) ← substringSetup ctx a b collation
  if bEmpty then pure true else if aEmpty then pure false
  else pure ((List.range (q.length + 1)).any fun i => unitMatch q p i q.length)

/-- The first occurrence of a minimal match (smallest start, then smallest end). -/
def firstMinimalMatch (q : List (Str × List Nat)) (p : List Nat) : Option (Nat × Nat) :=
  (unitRanges q.length).find? fun (i, j) => minimalMatch q p i j

/-- §5.5.4 fn:substring-before: "If the value of $arg2 is the zero-length string, then the
function returns the zero-length string. If the value of $arg1 does not contain a string that is
equal to the value of $arg2, then the function returns the zero-length string ... the substring
of the value of $arg1 that precedes in the value of $arg1 the first occurrence of a sequence of
collation units that provides a minimal match". -/
def substringBefore (ctx : StrCtx) (a b : Option Str) (collation : Option Str := none) :
    Res Str := do
  let (q, p, _, bEmpty) ← substringSetup ctx a b collation
  if bEmpty then pure [] else
  match firstMinimalMatch q p with
  | some (i, _) => pure (unitChars q 0 i)
  | none => pure []

/-- §5.5.5 fn:substring-after: "If the value of $arg2 is the zero-length string, then the function
returns the value of $arg1 ... the substring of the value of $arg1 that follows in the value of
$arg1 the first occurrence of a sequence of collation units that provides a minimal match". -/
def substringAfter (ctx : StrCtx) (a b : Option Str) (collation : Option Str := none) :
    Res Str := do
  let (q, p, _, bEmpty) ← substringSetup ctx a b collation
  if bEmpty then pure (a.getD []) else
  match firstMinimalMatch q p with
  | some (_, j) => pure (unitChars q j q.length)
  | none => pure []

/-- A shorthand. -/
def ss (x : String) : Option Str := some x.toList

/-- §5.5 examples with the codepoint collation. -/
theorem substring_matching_examples :
    fnContains codepointCtx (ss "tattoo") (ss "t") = .ok true ∧
    fnContains codepointCtx (ss "tattoo") (ss "ttt") = .ok false ∧
    fnContains codepointCtx (ss "") none = .ok true ∧
    fnStartsWith codepointCtx (ss "tattoo") (ss "tat") = .ok true ∧
    fnStartsWith codepointCtx (ss "tattoo") (ss "att") = .ok false ∧
    fnStartsWith codepointCtx none none = .ok true ∧
    fnEndsWith codepointCtx (ss "tattoo") (ss "tattoo") = .ok true ∧
    fnEndsWith codepointCtx (ss "tattoo") (ss "atto") = .ok false ∧
    fnEndsWith codepointCtx none none = .ok true ∧
    substringBefore codepointCtx (ss "tattoo") (ss "attoo") = .ok "t".toList ∧
    substringBefore codepointCtx (ss "tattoo") (ss "tatto") = .ok [] ∧
    substringBefore codepointCtx none none = .ok [] ∧
    substringAfter codepointCtx (ss "tattoo") (ss "tat") = .ok "too".toList ∧
    substringAfter codepointCtx (ss "tattoo") (ss "tattoo") = .ok [] ∧
    substringAfter codepointCtx none none = .ok [] := by
  decide +kernel

/-- A test stand-in for "http://www.w3.org/2013/collation/UCA?lang=en;alternate=blanked;
strength=primary" on ASCII text: every character is one unit; "-" and "*" (variable characters,
blanked) are ignorable; letters are keyed case-insensitively; "ß" has the two keys of "ss". Not
the UCA tables. -/
def blankedPrimary : Collation :=
  let key (c : Char) : List Nat :=
    if c = '-' ∨ c = '*' then []
    else if c = 'ß' then ['s'.toNat, 's'.toNat]
    else if 'A' ≤ c ∧ c ≤ 'Z' then [c.toNat + 32] else [c.toNat]
  let keys (s : Str) : List Nat := s.flatMap key
  let rec lex : List Nat → List Nat → Ordering
    | [], [] => .eq
    | [], _ => .lt
    | _, [] => .gt
    | a :: as, b :: bs => if a < b then .lt else if b < a then .gt else lex as bs
  ⟨fun a b => lex (keys a) (keys b), some fun s => s.map fun c => ([c], key c)⟩

/-- The URI of the test collation. -/
def ucaUri : Str := "http://www.w3.org/2013/collation/UCA?lang=en;alternate=blanked;strength=primary".toList

/-- A context that also supports the test collation. -/
def ucaCtx : StrCtx :=
  ⟨codepointCollationUri,
   fun u => if u = codepointCollationUri then some codepointCollation
     else if u = ucaUri then some blankedPrimary else none, none⟩

/-- §5.3.6 and §5.5 examples that use the UCA collation (with the stand-in). -/
theorem collation_examples :
    let C := some ucaUri
    fnCompare ucaCtx (ss "Strasse") (ss "Straße") C = .ok (some 0) ∧
    fnCompare ucaCtx (ss "Strassen") (ss "Straße") C = .ok (some 1) ∧
    fnContains ucaCtx (ss "abcdefghi") (ss "-d-e-f-") C = .ok true ∧
    fnContains ucaCtx (ss "a*b*c*d*e*f*g*h*i*") (ss "d-ef-") C = .ok true ∧
    fnContains ucaCtx (ss "abcd***e---f*--*ghi") (ss "def") C = .ok true ∧
    fnContains ucaCtx none (ss "--***-*---") C = .ok true ∧
    fnStartsWith ucaCtx (ss "abcdefghi") (ss "-a-b-c-") C = .ok true ∧
    fnStartsWith ucaCtx (ss "a*b*c*d*e*f*g*h*i*") (ss "a-bc-") C = .ok true ∧
    fnStartsWith ucaCtx (ss "abcd***e---f*--*ghi") (ss "abcdef") C = .ok true ∧
    fnStartsWith ucaCtx none (ss "--***-*---") C = .ok true ∧
    fnStartsWith ucaCtx (ss "-abcdefghi") (ss "-abc") C = .ok true ∧
    fnEndsWith ucaCtx (ss "abcdefghi") (ss "-g-h-i-") C = .ok true ∧
    fnEndsWith ucaCtx (ss "abcd***e---f*--*ghi") (ss "defghi") C = .ok true ∧
    fnEndsWith ucaCtx none (ss "--***-*---") C = .ok true ∧
    fnEndsWith ucaCtx (ss "abcdefghi") (ss "ghi-") C = .ok true ∧
    substringBefore ucaCtx (ss "abcdefghi") (ss "--d-e-") C = .ok "abc".toList ∧
    substringBefore ucaCtx (ss "abc--d-e-fghi") (ss "--d-e-") C = .ok "abc--".toList ∧
    substringBefore ucaCtx (ss "a*b*c*d*e*f*g*h*i*") (ss "***cde") C = .ok "a*b*".toList ∧
    substringBefore ucaCtx (ss "Eureka!") (ss "--***-*---") C = .ok [] ∧
    substringAfter ucaCtx (ss "abcdefghi") (ss "--d-e-") C = .ok "fghi".toList ∧
    substringAfter ucaCtx (ss "abc--d-e-fghi") (ss "--d-e-") C = .ok "-fghi".toList ∧
    substringAfter ucaCtx (ss "a*b*c*d*e*f*g*h*i*") (ss "***cde***") C = .ok "*f*g*h*i*".toList ∧
    substringAfter ucaCtx (ss "Eureka!") (ss "--***-*---") C = .ok "Eureka!".toList := by
  decide +kernel

/-! ## §6 functions that manipulate URIs -/

/-- UTF-8 encoding of a character (RFC 3629), used by the percent-encodings of §6. -/
def utf8 (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- "%HH" for every UTF-8 octet, "using the upper-case letters A-F". -/
def percentEncode (c : Char) : Str :=
  (utf8 c).flatMap fun o => ['%', hexDigit (o / 16), hexDigit (o % 16)]

/-- §6.2 Notes: "All characters are escaped except those identified as "unreserved" by [RFC
3986], that is the upper- and lower-case letters A-Z, the digits 0-9, HYPHEN-MINUS ("-"), LOW
LINE ("_"), FULL STOP ".", and TILDE "~"." -/
def isUnreserved (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '-' || c == '_' ||
    c == '.' || c == '~'

/-- §6.2 fn:encode-for-uri. -/
def encodeForUri (s : Option Str) : Str :=
  (s.getD []).flatMap fun c => if isUnreserved c then [c] else percentEncode c

/-- §6.3 fn:iri-to-uri: percent-encode "characters that are allowed in an IRI but not in a URI"
and invalid characters; Notes: "The following printable ASCII characters are invalid in an IRI:
"<", ">", " " " (double quote), space, "{", "}", "|", "\", "^", and "`" ... characters outside
the range x20-x7E will be percent-encoded"; "%" is not escaped. -/
def iriToUri (s : Option Str) : Str :=
  (s.getD []).flatMap fun c =>
    if c.toNat < 0x20 ∨ c.toNat > 0x7E ∨ "<>\" {}|\\^`".toList.contains c then percentEncode c
    else [c]

/-- §6.4 fn:escape-html-uri: "escapes all ·characters· except printable characters of the US-ASCII
coded character set, specifically the ·codepoints· between 32 and 126 (decimal) inclusive". -/
def escapeHtmlUri (s : Option Str) : Str :=
  (s.getD []).flatMap fun c => if 32 ≤ c.toNat ∧ c.toNat ≤ 126 then [c] else percentEncode c

/-- §6.2–6.4 examples. -/
theorem uri_examples :
    encodeForUri (ss "http://www.example.com/00/Weather/CA/Los%20Angeles#ocean")
      = "http%3A%2F%2Fwww.example.com%2F00%2FWeather%2FCA%2FLos%2520Angeles%23ocean".toList ∧
    "http://www.example.com/".toList ++ encodeForUri (ss "~bébé")
      = "http://www.example.com/~b%C3%A9b%C3%A9".toList ∧
    "http://www.example.com/".toList ++ encodeForUri (ss "100% organic")
      = "http://www.example.com/100%25%20organic".toList ∧
    iriToUri (ss "http://www.example.com/00/Weather/CA/Los%20Angeles#ocean")
      = "http://www.example.com/00/Weather/CA/Los%20Angeles#ocean".toList ∧
    iriToUri (ss "http://www.example.com/~bébé") = "http://www.example.com/~b%C3%A9b%C3%A9".toList ∧
    escapeHtmlUri (ss "http://www.example.com/00/Weather/CA/Los Angeles#ocean")
      = "http://www.example.com/00/Weather/CA/Los Angeles#ocean".toList ∧
    escapeHtmlUri (ss "javascript:if (navigator.browserLanguage == 'fr') window.open('http://www.example.com/~bébé');")
      = "javascript:if (navigator.browserLanguage == 'fr') window.open('http://www.example.com/~b%C3%A9b%C3%A9');".toList := by
  decide +kernel

/-- §6.2 Notes "This function is invertible but not idempotent ... 100% becomes 100%25, while
100%25 becomes 100%2525"; §6.3 "The function is idempotent but not invertible. Both the inputs My
Documents and My%20Documents will be converted to the output My%20Documents." -/
theorem uri_notes :
    encodeForUri (ss "100%") = "100%25".toList ∧ encodeForUri (ss "100%25") = "100%2525".toList ∧
    iriToUri (ss "My Documents") = "My%20Documents".toList ∧
    iriToUri (ss "My%20Documents") = "My%20Documents".toList := by
  decide +kernel

/-- PARAMETERS of §6.1 fn:resolve-uri: whether a string is an absolute IRI, whether it is a valid
IRI reference (RFC 3987 plus the implementation's LEIRI subset), whether a base is suitable, and
the RFC 3986 §5.2 resolution "adapted by treating any ·character· that would not be valid in an
RFC3986 URI ... in the same way that RFC3986 treats unreserved characters" (`none` = the
algorithm failed). -/
structure UriParams where
  isAbsolute : Str → Bool
  validRef : Str → Bool
  suitableBase : Str → Bool
  resolve : Str → Str → Option Str

/-- §6.1 fn:resolve-uri: "1. If $relative is the empty sequence, the function returns the empty
sequence. 2. If $relative is an absolute IRI (as defined above), then it is returned unchanged.
3. If the $base argument is not supplied, then: ... If the static base URI in the static context
is not absent, it is used as the effective value of $base. Otherwise, a dynamic error is raised:
[err:FONS0005]. 4. The function resolves the relative IRI reference $relative against the base
IRI $base"; FORG0002 for an invalid $relative or $base, FORG0009 if resolution fails. -/
def resolveUri (U : UriParams) (ctx : StrCtx) (relative : Option Str) (base : Option Str := none) :
    Res (Option Str) :=
  match relative with
  | none => .ok none
  | some r =>
    if ¬ U.validRef r then .err .FORG0002
    else if U.isAbsolute r then .ok (some r)
    else
      match base.orElse (fun _ => ctx.staticBaseUri) with
      | none => .err .FONS0005
      | some b =>
        if ¬ (U.validRef b ∧ U.suitableBase b) then .err .FORG0002
        else match U.resolve b r with
          | some x => .ok (some x)
          | none => .err .FORG0009

end Owl2Verify.SemWeb.Full.XpathFunctions
