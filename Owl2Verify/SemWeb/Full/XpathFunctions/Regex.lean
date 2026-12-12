import Owl2Verify.SemWeb.Full.XpathFunctions.Strings

/-!
# F&O 3.1 §5.6: string functions that use regular expressions

§5.6.1 the regular expression syntax (XSD regular expressions with ^ and $, reluctant
quantifiers, non-capturing groups and back-references), §5.6.2 the flags s, m, i, x, q,
§5.6.3 fn:matches, §5.6.4 fn:replace (with the replacement-string syntax), §5.6.5 fn:tokenize.

PARAMETER: the regular-expression engine (`RegexEngine`). It decides whether a pattern is valid
(FORX0002) and, for a valid pattern, returns the preferred match starting at a given position
("If two alternatives within the pattern both match at the same position in the $input, then the
match that is chosen is the one matched by the first alternative"; greedy and reluctant
quantifiers, §5.6.1.2) with its captured substrings. The flag rules, the effect of the x and q
flags on the pattern, the replacement-string syntax and every error condition are transcribed
here, independent of the engine. A concrete backtracking engine for checking the examples is in
`RegexEngine.lean`.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-! ## §5.6.2 flags -/

/-- §5.6.2 the five options; "The presence of a letter within the string indicates that the
option is on; its absence indicates that the option is off." -/
structure Flags where
  s : Bool
  m : Bool
  i : Bool
  x : Bool
  q : Bool
  deriving DecidableEq, Repr

/-- §5.6.2 "Letters may appear in any order and may be repeated. If there are characters present
that are not defined here as flags, then a dynamic error is raised [err:FORX0001]." -/
def parseFlags (f : Str) : Res Flags :=
  if f.all (fun c => "smixq".toList.contains c) then
    .ok ⟨f.contains 's', f.contains 'm', f.contains 'i', f.contains 'x', f.contains 'q'⟩
  else .err .FORX0001

/-- §5.6.2 q: "If it is used together with the m, s, or x flag, that flag has no effect." -/
def Flags.effective (f : Flags) : Flags :=
  if f.q then { f with s := false, m := false, x := false } else f

/-- The characters that have a special meaning in a regular expression (§5.6.1.1 [10] Char ::=
[^.\?*+{}()|^$#x5B#x5D], plus '-' which is special in character groups). -/
def regexMetaChars : Str := ".\\?*+{}()|^$[]-".toList

/-- §5.6.2 q: "all characters in the regular expression are treated as representing themselves,
not as metacharacters. In effect, every character that would normally have a special meaning in a
regular expression is implicitly escaped by preceding it with a backslash." -/
def quotePattern (p : Str) : Str :=
  p.flatMap fun c => if regexMetaChars.contains c then ['\\', c] else [c]

/-- Which characters of a pattern lie inside a character class expression (square brackets,
nesting for subtractions); a backslash escapes the next character. -/
def insideClass (p : Str) : List Bool :=
  let rec go : Str → Nat → Bool → List Bool
    | [], _, _ => []
    | c :: r, depth, esc =>
      if esc then (depth > 0) :: go r depth false
      else if c = '\\' then (depth > 0) :: go r depth true
      else if c = '[' then true :: go r (depth + 1) false
      else if c = ']' ∧ depth > 0 then true :: go r (depth - 1) false
      else (depth > 0) :: go r depth false
  go p 0 false

/-- §5.6.2 x: "whitespace characters (#x9, #xA, #xD and #x20) in the regular expression are
removed prior to matching with one exception: whitespace characters within character class
expressions (charClassExpr) are not removed." -/
def stripWhitespace (p : Str) : Str :=
  (p.zip (insideClass p)).filterMap fun (c, inside) =>
    if isXmlSpace c ∧ ¬ inside then none else some c

/-- The pattern handed to the engine after the x and q flags. -/
def preparePattern (f : Flags) (p : Str) : Str :=
  if f.q then quotePattern p else if f.x then stripWhitespace p else p

/-- §5.6.2 x examples (preprocessing part): "hello world" becomes "helloworld", "hello[ ]world" is
kept, "hello\ sworld" becomes "hello\sworld". -/
theorem x_flag_preprocessing :
    stripWhitespace "hello world".toList = "helloworld".toList ∧
    stripWhitespace "hello[ ]world".toList = "hello[ ]world".toList ∧
    stripWhitespace "hello\\ sworld".toList = "hello\\sworld".toList := by
  decide +kernel

/-! ## The engine parameter -/

/-- A match: end position and, for each capturing sub-expression 1..S, the span it captured
(`none` if it did not participate). -/
structure RMatch where
  stop : Nat
  groups : List (Option (Nat × Nat))
  deriving DecidableEq, Repr

/-- PARAMETER: a regular expression engine for the syntax of §5.6.1 under the flags s, m, i
(x and q are applied before, by `preparePattern`). `compile` returns `none` for an invalid
pattern ("invalid according to the rules described in 5.6.1", including a back-reference to a
non-existent or not yet closed group, §5.6.1.4, and an unknown block name, §5.6.1.5).
`groupCount` is the number S of capturing left parentheses (§5.6.1.3). `matchAt c input k` is the
preferred match beginning at position k, if any. -/
structure RegexEngine where
  Compiled : Type
  compile : Str → Flags → Option Compiled
  groupCount : Compiled → Nat
  matchAt : Compiled → Str → Nat → Option RMatch

/-- The first match at or after position `k` ("the one whose first ·character· comes first in
the $input string"), scanning at most `fuel` positions. -/
def firstMatchFrom (E : RegexEngine) (c : E.Compiled) (input : Str) : Nat → Nat → Option (Nat × RMatch)
  | 0, _ => none
  | f + 1, k =>
    if k > input.length then none
    else match E.matchAt c input k with
      | some m => some (k, m)
      | none => firstMatchFrom E c input f (k + 1)

/-- Compile a pattern with its flags (FORX0001 for bad flags, FORX0002 for a bad pattern). -/
def compileWith (E : RegexEngine) (pattern flags : Str) : Res (Flags × E.Compiled) := do
  let f ← parseFlags flags
  let f := f.effective
  match E.compile (preparePattern f pattern) f with
  | some c => pure (f, c)
  | none => .err .FORX0002

/-! ## §5.6.3 fn:matches -/

/-- §5.6.3 fn:matches: "If $input is the empty sequence, it is interpreted as the zero-length
string. The function returns true if $input or some substring of $input matches the regular
expression supplied as $pattern." -/
def fnMatches (E : RegexEngine) (input : Option Str) (pattern : Str) (flags : Str := []) :
    Res Bool := do
  let (_, c) ← compileWith E pattern flags
  let s := input.getD []
  pure (firstMatchFrom E c s (s.length + 1) 0).isSome

/-! ## §5.6.4 fn:replace -/

/-- A piece of a parsed replacement string. -/
inductive RepPiece where
  | lit (c : Char)
  /-- "$N" with the digits as written. -/
  | var (digits : Str)
  deriving DecidableEq, Repr

/-- §5.6.4 the replacement-string syntax without the q flag: "a literal $ character within the
replacement string must be written as \$, and a literal \ character must be written as \\";
"[err:FORX0004] if the value of $replacement contains a dollar sign ($) character that is not
immediately followed by a digit 0-9 and not immediately preceded by a backslash (\)"; "[err:
FORX0004] if the value of $replacement contains a backslash (\) character that is not part of a
\\ pair, unless it is immediately followed by a dollar sign ($) character". "N is the decimal
number formed by taking all the digits that consecutively follow the $ character". -/
def parseReplacement : Str → Res (List RepPiece)
  | [] => .ok []
  | '\\' :: '\\' :: r => (parseReplacement r).bind fun ps => .ok (.lit '\\' :: ps)
  | '\\' :: '$' :: r => (parseReplacement r).bind fun ps => .ok (.lit '$' :: ps)
  | '\\' :: _ => .err .FORX0004
  | '$' :: r =>
    let d := r.takeWhile Char.isDigit
    if d.isEmpty then .err .FORX0004
    else (parseReplacement (r.drop d.length)).bind fun ps => .ok (.var d :: ps)
  | c :: r => (parseReplacement r).bind fun ps => .ok (.lit c :: ps)
termination_by s => s.length
decreasing_by all_goals simp_wf <;> (try simp [List.length_drop]) <;> omega

/-- §5.6.4 the value of "$N": "1. If N=0, then the variable is replaced by the substring matched by
the regular expression as a whole. 2. If 1<=N<=S, then the variable is replaced by the substring
captured by the Nth parenthesized sub-expression. If the Nth parenthesized sub-expression was not
matched, then the variable is replaced by the zero-length string. 3. If S<N<=9, then the variable
is replaced by the zero-length string. 4. Otherwise (if N>S and N>9), the last digit of N is taken
to be a literal character to be included "as is" in the replacement string, and the rules are
reapplied using the number N formed by stripping off this last digit." -/
def expandVarF (input : Str) (whole : Nat × Nat) (groups : List (Option (Nat × Nat))) :
    Nat → Str → Str
  | 0, _ => []
  | f + 1, digits =>
    let span (sp : Nat × Nat) : Str := (input.drop sp.1).take (sp.2 - sp.1)
    let S := groups.length
    let N := digitsValue digits
    if N = 0 then span whole
    else if N ≤ S then (match groups[N - 1]? with | some (some sp) => span sp | _ => [])
    else if N ≤ 9 then []
    else expandVarF input whole groups f digits.dropLast ++ [digits.getLast!]

/-- `expandVarF` with fuel the number of digits (each step strips one digit). -/
def expandVar (input : Str) (whole : Nat × Nat) (groups : List (Option (Nat × Nat)))
    (digits : Str) : Str :=
  expandVarF input whole groups digits.length digits

/-- The replacement text of one match. -/
def replacementText (q : Bool) (rep : List RepPiece) (repRaw : Str) (input : Str) (start : Nat)
    (m : RMatch) : Str :=
  if q then repRaw else
  rep.flatMap fun p => match p with
    | .lit c => [c]
    | .var d => expandVar input (start, m.stop) m.groups d

/-- The scan of §5.6.4: "replacing each non-overlapping substring of $input that matches the given
$pattern with an occurrence of the $replacement string. If two overlapping substrings of $input
both match the $pattern, then only the first one ... is replaced." -/
def replaceLoop (E : RegexEngine) (c : E.Compiled) (input : Str) (text : Nat → RMatch → Str) :
    Nat → Nat → Str
  | 0, _ => []
  | f + 1, k =>
    match firstMatchFrom E c input (input.length + 1) k with
    | none => input.drop k
    | some (st, m) =>
      let before := (input.drop k).take (st - k)
      if m.stop ≤ st then
        -- a zero-length match (excluded by FORX0003 for patterns matching ""): copy a character
        before ++ text st m ++ (input.drop st).take 1 ++ replaceLoop E c input text f (st + 1)
      else before ++ text st m ++ replaceLoop E c input text f m.stop

/-- §5.6.4 fn:replace, with the errors FORX0001, FORX0002, "[err:FORX0003] if the pattern matches
a zero-length string, that is, if the expression fn:matches("", $pattern, $flags) returns true",
FORX0004; "If the q flag is present, the replacement string is used as is." -/
def fnReplace (E : RegexEngine) (input : Option Str) (pattern replacement : Str)
    (flags : Str := []) : Res Str := do
  let (f, c) ← compileWith E pattern flags
  if (firstMatchFrom E c [] 1 0).isSome then .err .FORX0003 else
  let rep ← if f.q then pure [] else parseReplacement replacement
  let s := input.getD []
  pure (replaceLoop E c s (replacementText f.q rep replacement s) (s.length + 1) 0)

/-! ## §5.6.5 fn:tokenize -/

/-- The tokens of §5.6.5: "breaking the $input string into a sequence of strings, treating any
substring that matches $pattern as a separator. The separators themselves are not returned"; a
separator at the start or end, or two adjacent separators, give zero-length strings. -/
def tokenizeLoop (E : RegexEngine) (c : E.Compiled) (input : Str) : Nat → Nat → List Str
  | 0, k => [input.drop k]
  | f + 1, k =>
    match firstMatchFrom E c input (input.length + 1) k with
    | none => [input.drop k]
    | some (st, m) =>
      let tok := (input.drop k).take (st - k)
      if m.stop ≤ st then tok :: tokenizeLoop E c input f (st + 1)
      else tok :: tokenizeLoop E c input f m.stop

/-- §5.6.5 fn:tokenize (two- and three-argument forms): "If $input is the empty sequence, or if
$input is the zero-length string, the function returns the empty sequence"; FORX0001, FORX0002,
FORX0003. -/
def fnTokenize (E : RegexEngine) (input : Option Str) (pattern : Str) (flags : Str := []) :
    Res (List Str) := do
  let (_, c) ← compileWith E pattern flags
  if (firstMatchFrom E c [] 1 0).isSome then .err .FORX0003 else
  let s := input.getD []
  if s.isEmpty then pure [] else
  pure (tokenizeLoop E c s (s.length + 1) 0)

/-- §5.6.5 one-argument form: "calling fn:tokenize($input) is equivalent to calling
fn:tokenize(fn:normalize-space($input), ' '))". -/
def fnTokenize1 (E : RegexEngine) (input : Option Str) : Res (List Str) :=
  fnTokenize E (some (normalizeSpace input)) [' ']

/-! ## Engine-independent facts -/

/-- §5.6.2 flag errors are raised before the pattern is looked at. -/
theorem bad_flag_error (E : RegexEngine) (input : Option Str) (p : Str) :
    fnMatches E input p "k".toList = .err .FORX0001 := by
  simp [fnMatches, compileWith, parseFlags, bind, Res.bind]

/-- §5.6.4 replacement strings: "$23" is "$2" followed by "3" when there are 5 sub-expressions
("if the replacement string is "$23" and there are 5 substrings, the result contains the value of
the substring that matches the second sub-expression, followed by the digit 3"); FORX0004 cases. -/
theorem replacement_examples :
    expandVar "abcdef".toList (0, 6) [some (0, 1), some (1, 2), none, none, some (4, 5)] "23".toList
      = "b3".toList ∧
    expandVar "abcdef".toList (0, 6) [some (0, 1)] "7".toList = [] ∧
    expandVar "abcdef".toList (0, 6) [some (0, 1)] "0".toList = "abcdef".toList ∧
    parseReplacement "a$".toList = .err .FORX0004 ∧
    parseReplacement "a\\b".toList = .err .FORX0004 ∧
    parseReplacement "\\$1\\\\".toList = .ok [.lit '$', .lit '1', .lit '\\'] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
