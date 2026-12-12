/-!
# POWDER: regular expressions (the matching parameter and a reference instance)

POWDER fixes its regular-expression language by reference: "The regular expression syntax used
is defined by XML schema as modified by XQuery 1.0 and XPath 2.0 Functions and Operators
[XQXP]" (Formal Semantics 1.1, Grouping 1.4, Description Resources 2.2), and "The regular
expressions in this documents should be interpreted as per Section 7.6.1 of the XQuery/XPath
Recommendation".

Following the brief, regular-expression matching is a PARAMETER of the translation:
`RegexEngine` below bundles a well-formedness test ("reg conforms with regular expression
syntax", Formal 4.3) and a matching function (`fn:matches` without flags: unanchored search,
with `^` and `$` as string anchors).  Every POWDER definition in the other files takes an
engine as argument.

So that the document's examples can be checked, this file also gives a small reference
implementation of the fragment of the XSD/XQuery syntax that POWDER uses (characters,
`.`, character classes with ranges and negation, groups, alternation, `?`, `*`, `+`, `{n,m}`,
`^`, `$`, the single-character escapes and `\d \D \s \S`), with two syntax modes:

* `Mode.strict`: escapes are exactly XSD `SingleCharEsc` plus `\$` (XQuery 7.6.1), so `\:` or
  `\/` are syntax errors;
* `Mode.lenient`: a backslash before any non-alphanumeric character stands for that character
  (the convention of Perl-style engines), which is what the POWDER templates assume.

Unicode category escapes (`\p{..}`, `\w`, `\i`, `\c`), character-class subtraction and the
`s`, `m`, `i`, `x` flags are not implemented: such patterns parse to `ParseResult.unsupported`
and are outside the reference instance (they remain covered by the abstract `RegexEngine`).
Matching is a backtracking search bounded by fuel (`fuelFor`); this is a modelling choice of
the reference instance only.
-/

namespace Owl2Verify.SemWeb.Full.Powder

/-! ## The parameter -/

/-- Formal 4.3 / Grouping 1.4: the regular-expression facility POWDER delegates to XQuery 1.0
F&O 7.6.  `wf reg` is "reg conforms with regular expression syntax"; `matchesRe reg s` is
"s matches the regular expression reg" (`fn:matches(s, reg)` with no flags). -/
structure RegexEngine where
  wf : String → Bool
  matchesRe : String → String → Bool

/-! ## Abstract syntax of the reference instance -/

/-- One item of a character class: a single character or a range `a-b`, or a multi-character
escape (`\d`, `\s` and their complements, encoded by a code and a sign). -/
inductive ClassItem where
  | single (c : Char)
  | range (lo hi : Char)
  | digit (neg : Bool)
  | space (neg : Bool)
  deriving Repr, DecidableEq

/-- Regular expressions of the XSD/XQuery fragment used by POWDER. -/
inductive Re where
  | eps
  | chr (c : Char)
  | any
  | cls (neg : Bool) (items : List ClassItem)
  | seq (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  | opt (a : Re)
  | rep (a : Re) (n : Nat) (m : Option Nat)
  | bol
  | eol
  deriving Repr, DecidableEq

/-- Size of a regular expression (used for the fuel bound). -/
def Re.size : Re → Nat
  | .seq a b => a.size + b.size + 1
  | .alt a b => a.size + b.size + 1
  | .star a => a.size + 1
  | .opt a => a.size + 1
  | .rep a n _ => a.size * (n + 2) + 1
  | _ => 1

/-- XSD `\s`: "[#x20\t\n\r]". -/
def isXsdSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- `\d` (simplified to ASCII digits; XSD uses Unicode category Nd). -/
def isDigitChar (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def ClassItem.test (c : Char) : ClassItem → Bool
  | .single d => c == d
  | .range lo hi => lo ≤ c && c ≤ hi
  | .digit neg => if neg then !isDigitChar c else isDigitChar c
  | .space neg => if neg then !isXsdSpace c else isXsdSpace c

/-- Character-class membership. -/
def classTest (neg : Bool) (items : List ClassItem) (c : Char) : Bool :=
  let hit := items.any (ClassItem.test c)
  if neg then !hit else hit

/-! ## Parser -/

/-- Strict XQuery syntax, or lenient Perl-style escapes. -/
inductive Mode where
  | strict
  | lenient
  deriving Repr, DecidableEq

/-- XSD `SingleCharEsc ::= '\' [nrt\|.?*+(){}#x2D#x5B#x5D#x5E]`, plus `\$` (XQuery 7.6.1). -/
def singleCharEsc (c : Char) : Option Char :=
  if c == 'n' then some '\n'
  else if c == 'r' then some '\r'
  else if c == 't' then some '\t'
  else if "\\|.?*+(){}-[]^$".toList.contains c then some c
  else none

/-- Is `c` an ASCII letter or digit? -/
def isAlnum (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9')

/-- Result of a parse: a regular expression, a syntax error, or a construct that is valid XSD
syntax but outside the reference instance. -/
inductive ParseResult where
  | ok (r : Re)
  | invalid
  | unsupported
  deriving Repr, DecidableEq

/-- Internal parse state result. -/
inductive PR (α : Type) where
  | ok (a : α) (rest : List Char)
  | invalid
  | unsupported

/-- Escape after a backslash, outside or inside a class.  Returns a class item (for multi-char
escapes) or a single character. -/
def parseEscape (mode : Mode) : List Char → PR ClassItem
  | [] => .invalid
  | c :: rest =>
    match singleCharEsc c with
    | some d => .ok (.single d) rest
    | none =>
      if c == 'd' then .ok (.digit false) rest
      else if c == 'D' then .ok (.digit true) rest
      else if c == 's' then .ok (.space false) rest
      else if c == 'S' then .ok (.space true) rest
      else if "wWiIcCpP".toList.contains c then .unsupported
      else match mode with
        | .strict => .invalid
        | .lenient => if isAlnum c then .invalid else .ok (.single c) rest

/-- Characters that cannot appear unescaped as a normal character (XSD `NormalChar`). -/
def isMetaChar (c : Char) : Bool := ".\\?*+{}()|[]".toList.contains c

/-- Class contents up to the closing `]` (no subtraction; `-` is literal at the start or end). -/
def parseClassItems (mode : Mode) : Nat → List Char → List ClassItem → PR (List ClassItem)
  | 0, _, _ => .invalid
  | _ + 1, [], _ => .invalid
  | f + 1, c :: rest, acc =>
    if c == ']' then
      (if acc.isEmpty then .invalid else .ok acc.reverse rest)
    else
      let single : PR ClassItem :=
        if c == '\\' then parseEscape mode rest
        else if c == '[' then .invalid
        else .ok (.single c) rest
      match single with
      | .invalid => .invalid
      | .unsupported => .unsupported
      | .ok it rest' =>
        match it, rest' with
        | .single _, '-' :: '[' :: _ => .unsupported
        | .single lo, '-' :: d :: rest'' =>
          if d == ']' then
            -- `-` just before `]`: literal hyphen
            parseClassItems mode f (d :: rest'') (.single '-' :: .single lo :: acc)
          else if d == '\\' then
            match parseEscape mode rest'' with
            | .ok (.single hi) rest3 =>
              if lo ≤ hi then parseClassItems mode f rest3 (.range lo hi :: acc) else .invalid
            | .ok _ _ => .invalid
            | .invalid => .invalid
            | .unsupported => .unsupported
          else if lo ≤ d then parseClassItems mode f rest'' (.range lo d :: acc)
          else .invalid
        | _, _ => parseClassItems mode f rest' (it :: acc)

/-- Read a decimal number. -/
def readNat : List Char → Option (Nat × List Char)
  | [] => none
  | c :: rest =>
    if isDigitChar c then
      let digits := (c :: rest).takeWhile isDigitChar
      let n := digits.foldl (fun acc d => acc * 10 + (d.toNat - '0'.toNat)) 0
      some (n, (c :: rest).dropWhile isDigitChar)
    else none

/-- Quantifier `{n}`, `{n,}`, `{n,m}` after the opening brace. -/
def parseBraces (cs : List Char) : Option (Nat × Option Nat × List Char) :=
  match readNat cs with
  | none => none
  | some (n, '}' :: rest) => some (n, some n, rest)
  | some (n, ',' :: '}' :: rest) => some (n, none, rest)
  | some (n, ',' :: rest) =>
    match readNat rest with
    | some (m, '}' :: rest') => if n ≤ m then some (n, some m, rest') else none
    | _ => none
  | _ => none

/-- Apply quantifiers following an atom. -/
def applyQuant (a : Re) : List Char → Option (Re × List Char)
  | '?' :: rest => some (.opt a, rest)
  | '*' :: rest => some (.star a, rest)
  | '+' :: rest => some (.seq a (.star a), rest)
  | '{' :: rest =>
    match parseBraces rest with
    | some (n, m, rest') => some (.rep a n m, rest')
    | none => none
  | rest => some (a, rest)

mutual
/-- `regExp ::= branch ( '|' branch )*` -/
def parseAlt (mode : Mode) : Nat → List Char → PR Re
  | 0, _ => .invalid
  | f + 1, cs =>
    match parseSeq mode f cs Re.eps with
    | .ok a ('|' :: rest) =>
      match parseAlt mode f rest with
      | .ok b rest' => .ok (.alt a b) rest'
      | .invalid => .invalid
      | .unsupported => .unsupported
    | .ok a rest => .ok a rest
    | .invalid => .invalid
    | .unsupported => .unsupported

/-- `branch ::= piece*` (stops at `|`, `)` or the end). -/
def parseSeq (mode : Mode) : Nat → List Char → Re → PR Re
  | 0, _, _ => .invalid
  | _ + 1, [], acc => .ok acc []
  | f + 1, c :: rest, acc =>
    if c == '|' || c == ')' then .ok acc (c :: rest)
    else
      match parseAtom mode f (c :: rest) with
      | .ok a rest' =>
        match applyQuant a rest' with
        | some (p, rest'') =>
          let acc' := match acc with
            | .eps => p
            | _ => .seq acc p
          parseSeq mode f rest'' acc'
        | none => .invalid
      | .invalid => .invalid
      | .unsupported => .unsupported

/-- `atom ::= Char | charClass | '(' regExp ')'`, with `^`/`$` anchors (XQuery 7.6.2). -/
def parseAtom (mode : Mode) : Nat → List Char → PR Re
  | 0, _ => .invalid
  | _ + 1, [] => .invalid
  | f + 1, c :: rest =>
    if c == '(' then
      match parseAlt mode f rest with
      | .ok a (')' :: rest') => .ok a rest'
      | .ok _ _ => .invalid
      | .invalid => .invalid
      | .unsupported => .unsupported
    else if c == '[' then
      match rest with
      | '^' :: rest' =>
        match parseClassItems mode f rest' [] with
        | .ok items r => .ok (.cls true items) r
        | .invalid => .invalid
        | .unsupported => .unsupported
      | _ =>
        match parseClassItems mode f rest [] with
        | .ok items r => .ok (.cls false items) r
        | .invalid => .invalid
        | .unsupported => .unsupported
    else if c == '\\' then
      match parseEscape mode rest with
      | .ok (.single d) r => .ok (.chr d) r
      | .ok it r => .ok (.cls false [it]) r
      | .invalid => .invalid
      | .unsupported => .unsupported
    else if c == '.' then .ok .any rest
    else if c == '^' then .ok .bol rest
    else if c == '$' then .ok .eol rest
    else if isMetaChar c then .invalid
    else .ok (.chr c) rest
end

/-- Parse a whole pattern. -/
def parseRe (mode : Mode) (s : String) : ParseResult :=
  let cs := s.toList
  match parseAlt mode (4 * cs.length + 4) cs with
  | .ok r [] => .ok r
  | .ok _ _ => .invalid
  | .invalid => .invalid
  | .unsupported => .unsupported

/-! ## Matcher -/

/-- Backtracking matcher in continuation-passing style.  `i` is the current position (for `^`),
`s` the rest of the input.  Bounded by fuel (structural recursion). -/
def mtch : Nat → Re → Nat → List Char → (Nat → List Char → Bool) → Bool
  | 0, _, _, _, _ => false
  | _ + 1, .eps, i, s, k => k i s
  | _ + 1, .chr c, i, s, k =>
    match s with
    | d :: t => c == d && k (i + 1) t
    | [] => false
  | _ + 1, .any, i, s, k =>
    match s with
    | d :: t => d != '\n' && d != '\r' && k (i + 1) t
    | [] => false
  | _ + 1, .cls neg items, i, s, k =>
    match s with
    | d :: t => classTest neg items d && k (i + 1) t
    | [] => false
  | f + 1, .seq a b, i, s, k => mtch f a i s (fun i' s' => mtch f b i' s' k)
  | f + 1, .alt a b, i, s, k => mtch f a i s k || mtch f b i s k
  | f + 1, .star a, i, s, k =>
    mtch f a i s (fun i' s' => decide (i < i') && mtch f (.star a) i' s' k) || k i s
  | f + 1, .opt a, i, s, k => mtch f a i s k || k i s
  | f + 1, .rep a n m, i, s, k =>
    match n, m with
    | 0, none => mtch f (.star a) i s k
    | 0, some 0 => k i s
    | 0, some (m' + 1) => mtch f a i s (fun i' s' => mtch f (.rep a 0 (some m')) i' s' k) || k i s
    | n' + 1, m => mtch f a i s (fun i' s' => mtch f (.rep a n' (m.map (· - 1))) i' s' k)
  | _ + 1, .bol, i, s, k => i == 0 && k i s
  | _ + 1, .eol, i, s, k => s.isEmpty && k i s

/-- Fuel for matching `r` against an input of length `n` (modelling note: recursion depth is
bounded by the number of characters consumed times the size of the expression). -/
def fuelFor (r : Re) (n : Nat) : Nat := (n + 2) * (r.size + 2) * 2

/-- `fn:matches` semantics: the pattern matches some substring (unanchored search). -/
def searchFrom (r : Re) (fuel : Nat) : Nat → List Char → Bool
  | i, [] => mtch fuel r i [] (fun _ _ => true)
  | i, c :: t => mtch fuel r i (c :: t) (fun _ _ => true) || searchFrom r fuel (i + 1) t

def reMatches (r : Re) (s : String) : Bool :=
  searchFrom r (fuelFor r s.length) 0 s.toList

/-- The reference engine for a mode.  A pattern outside the implemented fragment is treated as
not well-formed by this instance (see the module note). -/
def refEngine (mode : Mode) : RegexEngine where
  wf reg := match parseRe mode reg with
    | .ok _ => true
    | _ => false
  matchesRe reg s := match parseRe mode reg with
    | .ok r => reMatches r s
    | _ => false

/-- XQuery-strict reference engine. -/
def strictEngine : RegexEngine := refEngine .strict

/-- Lenient reference engine (Perl-style escapes). -/
def lenientEngine : RegexEngine := refEngine .lenient

/-- Strict well-formedness as a three-way answer (distinguishes "invalid XSD/XQuery syntax"
from "outside the reference fragment"). -/
def strictSyntax (reg : String) : ParseResult := parseRe .strict reg

end Owl2Verify.SemWeb.Full.Powder
