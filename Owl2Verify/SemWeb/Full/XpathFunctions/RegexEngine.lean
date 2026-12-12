import Owl2Verify.SemWeb.Full.XpathFunctions.Regex

/-!
# A test instance of the regular-expression engine parameter

A small backtracking engine for a subset of the §5.6.1 syntax, used only to check the examples
of §5.6.1–5.6.5. Supported: normal characters, `.`, `^`, `$`, the escapes `\n \r \t` and the
single-character escapes of metacharacters, `\s \S \d \D \w \W` (ASCII approximations), character
class expressions with ranges and negation (no subtraction), capturing groups, non-capturing
groups `(?:…)`, alternation, the quantifiers `* + ? {n} {n,} {n,m}` and their reluctant forms,
and back-references with the numbering rule of §5.6.1.4. Case-insensitive mode uses ASCII case
variants. `\p{…}`, `\i`, `\c` and character class subtraction are rejected (treated as invalid).
This is not a conforming implementation of XSD regular expressions.
-/

namespace Owl2Verify.SemWeb.Full.XpathFunctions

/-- One item of a character class. -/
inductive ClsItem where
  | ch (c : Char)
  | range (a b : Char)
  | space | digit | word
  | nspace | ndigit | nword
  deriving DecidableEq, Repr

/-- The regular-expression tree. -/
inductive RE where
  | eps
  | cls (neg : Bool) (items : List ClsItem)
  | dot
  | bol
  | eol
  | seq (a b : RE)
  | alt (a b : RE)
  | group (i : Nat) (r : RE)
  | rep (r : RE) (lo : Nat) (hi : Option Nat) (greedy : Bool)
  | backref (i : Nat)
  deriving Repr, Inhabited

/-- ASCII approximations of the multi-character escapes. -/
def isSpaceC (c : Char) : Bool := c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r'
/-- `\d`. -/
def isDigitC (c : Char) : Bool := '0' ≤ c ∧ c ≤ '9'
/-- `\w`: not punctuation, separator or other (ASCII letters, digits, symbols such as `$+<=>^`|~`,
and every non-ASCII character). -/
def isWordC (c : Char) : Bool :=
  c.toNat > 127 ∨ c.isAlphanum ∨ "$+<=>^`|~".toList.contains c

/-- The case variants of a character (ASCII). -/
def caseVariants (c : Char) : List Char :=
  let u := (asciiCase.upper c).headD c
  let l := (asciiCase.lower c).headD c
  [c, u, l]

/-- Whether an item matches a character, ignoring case if `i`. -/
def ClsItem.matches (i : Bool) (it : ClsItem) (c : Char) : Bool :=
  let cs := if i then caseVariants c else [c]
  cs.any fun c => match it with
    | .ch d => c == d
    | .range a b => decide (a ≤ c) && decide (c ≤ b)
    | .space => isSpaceC c
    | .digit => isDigitC c
    | .word => isWordC c
    | .nspace => !isSpaceC c
    | .ndigit => !isDigitC c
    | .nword => !isWordC c

/-! ## Parser -/

/-- Parse state: remaining pattern, number of capturing groups opened, groups closed so far. -/
structure PState where
  rest : Str
  opened : Nat
  closed : List Nat

/-- A single-character escape (§5.6.1 / XSD [24] SingleCharEsc), or a multi-character escape. -/
def escItem (c : Char) : Option ClsItem :=
  if c = 'n' then some (.ch '\n') else if c = 'r' then some (.ch '\r')
  else if c = 't' then some (.ch '\t')
  else if "\\|.?*+(){}-[]^$".toList.contains c then some (.ch c)
  else if c = 's' then some .space else if c = 'S' then some .nspace
  else if c = 'd' then some .digit else if c = 'D' then some .ndigit
  else if c = 'w' then some .word else if c = 'W' then some .nword
  else none

/-- Parse the items of a character class up to `]` (fuel bounded). -/
def parseClsItems : Nat → Str → Option (List ClsItem × Str)
  | 0, _ => none
  | _ + 1, [] => none
  | _ + 1, ']' :: r => some ([], r)
  | _ + 1, '[' :: _ => none
  | f + 1, '\\' :: e :: r =>
    if e.isDigit then none else
    (escItem e).bind fun it => (parseClsItems f r).map fun (is, r') => (it :: is, r')
  | f + 1, a :: '-' :: b :: r =>
    if b = ']' then (parseClsItems f ('-' :: b :: r)).map fun (is, r') => (.ch a :: is, r')
    else if a ≤ b ∧ b ≠ '[' ∧ b ≠ '\\' then
      (parseClsItems f r).map fun (is, r') => (.range a b :: is, r')
    else none
  | f + 1, a :: r => (parseClsItems f r).map fun (is, r') => (.ch a :: is, r')

/-- Parse a quantifier bound `n` / `n,` / `n,m` and the closing brace. -/
def parseBraces (s : Str) : Option (Nat × Option Nat × Str) :=
  let d1 := s.takeWhile Char.isDigit
  let r := s.drop d1.length
  if d1.isEmpty then none else
  match r with
  | '}' :: r => some (digitsValue d1, some (digitsValue d1), r)
  | ',' :: '}' :: r => some (digitsValue d1, none, r)
  | ',' :: r =>
    let d2 := r.takeWhile Char.isDigit
    match r.drop d2.length with
    | '}' :: r' => if d2.isEmpty ∨ digitsValue d2 < digitsValue d1 then none
                   else some (digitsValue d1, some (digitsValue d2), r')
    | _ => none
  | _ => none

/-- Parse an optional quantifier after an atom. -/
def parseQuant (a : RE) (s : Str) : Option (RE × Str) :=
  let lazy (r : Str) : Bool × Str := match r with | '?' :: r => (false, r) | r => (true, r)
  match s with
  | '*' :: r => let (g, r) := lazy r; some (.rep a 0 none g, r)
  | '+' :: r => let (g, r) := lazy r; some (.rep a 1 none g, r)
  | '?' :: r => let (g, r) := lazy r; some (.rep a 0 (some 1) g, r)
  | '{' :: r => (parseBraces r).map fun (lo, hi, r) => let (g, r) := lazy r; (.rep a lo hi g, r)
  | r => some (a, r)

/-- §5.6.1.4 the back-reference digits: the first digit always, further digits while the group
number they form has been opened before the back-reference. -/
def backrefNumber (opened : Nat) (d : Nat) : Str → Nat × Str
  | c :: r => if c.isDigit ∧ d * 10 + (c.toNat - 48) ≤ opened then
      backrefNumber opened (d * 10 + (c.toNat - 48)) r else (d, c :: r)
  | [] => (d, [])

mutual
/-- regExp ::= branch ( '|' branch )* -/
def parseAlt : Nat → PState → Option (RE × PState)
  | 0, _ => none
  | f + 1, st =>
    (parseBranch f st).bind fun (b, st) =>
      match st.rest with
      | '|' :: r => (parseAlt f { st with rest := r }).map fun (b2, st) => (.alt b b2, st)
      | _ => some (b, st)
/-- branch ::= piece* -/
def parseBranch : Nat → PState → Option (RE × PState)
  | 0, _ => none
  | f + 1, st =>
    match st.rest with
    | [] => some (.eps, st)
    | '|' :: _ => some (.eps, st)
    | ')' :: _ => some (.eps, st)
    | _ => (parsePiece f st).bind fun (p, st) =>
        (parseBranch f st).map fun (b, st) => (.seq p b, st)
/-- piece ::= atom quantifier? -/
def parsePiece : Nat → PState → Option (RE × PState)
  | 0, _ => none
  | f + 1, st =>
    let q (a : RE) (st : PState) : Option (RE × PState) :=
      (parseQuant a st.rest).map fun (a, r) => (a, { st with rest := r })
    match st.rest with
    | '.' :: r => q .dot { st with rest := r }
    | '^' :: r => q .bol { st with rest := r }
    | '$' :: r => q .eol { st with rest := r }
    | '[' :: '^' :: r =>
      (parseClsItems (r.length + 1) r).bind fun (is, r) => q (.cls true is) { st with rest := r }
    | '[' :: r =>
      (parseClsItems (r.length + 1) r).bind fun (is, r) => q (.cls false is) { st with rest := r }
    | '(' :: '?' :: ':' :: r =>
      (parseAlt f { st with rest := r }).bind fun (a, st) =>
        match st.rest with
        | ')' :: r => q a { st with rest := r }
        | _ => none
    | '(' :: r =>
      let n := st.opened + 1
      (parseAlt f { st with rest := r, opened := n }).bind fun (a, st) =>
        match st.rest with
        | ')' :: r => q (.group n a) { st with rest := r, closed := n :: st.closed }
        | _ => none
    | '\\' :: c :: r =>
      if '1' ≤ c ∧ c ≤ '9' then
        let (n, r) := backrefNumber st.opened (c.toNat - 48) r
        if st.closed.contains n then q (.backref n) { st with rest := r } else none
      else (escItem c).bind fun it => q (.cls false [it]) { st with rest := r }
    | c :: r =>
      if "?*+{}])|".toList.contains c then none else q (.cls false [.ch c]) { st with rest := r }
    | [] => none
end

/-- Parse a whole pattern; `none` if invalid. -/
def parseRegex (p : Str) : Option (RE × Nat) :=
  match parseAlt (4 * p.length + 4) ⟨p, 0, []⟩ with
  | some (r, st) => if st.rest.isEmpty then some (r, st.opened) else none
  | none => none

/-! ## Matcher -/

/-- Captures: the span of each group. -/
abbrev Caps := List (Option (Nat × Nat))

/-- Continuation-passing backtracking matcher with fuel. -/
def mt (fl : Flags) (inp : Str) : Nat → RE → Nat → Caps → (Nat → Caps → Option (Nat × Caps)) →
    Option (Nat × Caps)
  | 0, _, _, _, _ => none
  | f + 1, re, pos, caps, k =>
    match re with
    | .eps => k pos caps
    | .cls neg is =>
      match inp[pos]? with
      | some c => if (is.any fun it => it.matches fl.i c) != neg then k (pos + 1) caps else none
      | none => none
    | .dot =>
      match inp[pos]? with
      | some c => if fl.s || (c != '\n' && c != '\r') then k (pos + 1) caps else none
      | none => none
    | .bol =>
      if pos = 0 ∨ (fl.m ∧ inp[pos - 1]? = some '\n' ∧ pos < inp.length) then k pos caps else none
    | .eol =>
      if (¬ fl.m ∧ pos = inp.length) ∨
          (fl.m ∧ (inp[pos]? = some '\n' ∨ (pos = inp.length ∧ inp.getLast? ≠ some '\n')))
      then k pos caps else none
    | .seq a b => mt fl inp f a pos caps fun p c => mt fl inp f b p c k
    | .alt a b => (mt fl inp f a pos caps k).orElse fun _ => mt fl inp f b pos caps k
    | .group i r => mt fl inp f r pos caps fun p c => k p (c.set (i - 1) (some (pos, p)))
    | .rep r lo hi g =>
      if lo > 0 then
        mt fl inp f r pos caps fun p c => mt fl inp f (.rep r (lo - 1) (hi.map (· - 1)) g) p c k
      else if hi = some 0 then k pos caps
      else
        let more := fun (_ : Unit) => mt fl inp f r pos caps fun p c =>
          if p = pos then none else mt fl inp f (.rep r 0 (hi.map (· - 1)) g) p c k
        if g then (more ()).orElse fun _ => k pos caps
        else (k pos caps).orElse more
    | .backref i =>
      let s : Str := match caps[i - 1]? with
        | some (some (a, b)) => (inp.drop a).take (b - a)
        | _ => []
      let t := (inp.drop pos).take s.length
      if t.length = s.length ∧ (s.zip t).all (fun (x, y) =>
          x == y || (fl.i && (caseVariants x).contains y)) then k (pos + s.length) caps else none

/-- The test engine, with the s, m, i flags carried in the compiled form. -/
def testEngineF : RegexEngine where
  Compiled := RE × Nat × Flags
  compile p f := (parseRegex p).map fun (r, n) => (r, n, f)
  groupCount c := c.2.1
  matchAt c inp k :=
    (mt c.2.2 inp ((inp.length + 2) * 64) c.1 k (List.replicate c.2.1 none)
      fun p cs => some (p, cs)).map fun (p, cs) => ⟨p, cs⟩

/-! ## The examples of §5.6 -/

/-- §5.6.1.3 "in the regular expression A(BC(?:D(EF(GH[()])))), the string matched by the
sub-expression BC(?:D(EF(GH[()]))) is capturing sub-expression 1, the string matched by EF(GH[()])
is capturing sub-expression 2, and the string matched by GH[()] is capturing sub-expression 3";
§5.6.1.4 ('|").*\1 and the validity rule for back-references. -/
theorem group_numbering_examples :
    fnReplace testEngineF (ss "ABCDEFGH(") "A(BC(?:D(EF(GH[()]))))".toList "[$1|$2|$3]".toList
      = .ok "[BCDEFGH(|EFGH(|GH(]".toList ∧
    fnMatches testEngineF (ss "say 'hi' now") "('|\").*\\1".toList = .ok true ∧
    fnMatches testEngineF (ss "say 'hi\" now") "('|\").*\\1".toList = .ok false ∧
    fnMatches testEngineF (ss "aa") "(a\\1)".toList = .err .FORX0002 ∧
    fnMatches testEngineF (ss "aa") "\\1(a)".toList = .err .FORX0002 := by
  decide +kernel

/-- §5.6.2 flag examples: the x flag (four), the q flag (four), and the i-flag back-reference
example ("the strings "Mum", "mom", "Dad", and "DUD" all match the regular expression
"([md])[aeiou]\1" when the "i" flag is used"), and FORX0001. -/
theorem flag_examples :
    fnMatches testEngineF (ss "helloworld") "hello world".toList "x".toList = .ok true ∧
    fnMatches testEngineF (ss "helloworld") "hello[ ]world".toList "x".toList = .ok false ∧
    fnMatches testEngineF (ss "hello world") "hello\\ sworld".toList "x".toList = .ok true ∧
    fnMatches testEngineF (ss "hello world") "hello world".toList "x".toList = .ok false ∧
    fnTokenize testEngineF (ss "12.3.5.6") ".".toList "q".toList
      = .ok ["12".toList, "3".toList, "5".toList, "6".toList] ∧
    fnReplace testEngineF (ss "a\\b\\c") "\\".toList "\\\\".toList "q".toList
      = .ok "a\\\\b\\\\c".toList ∧
    fnReplace testEngineF (ss "a/b/c") "/".toList "$".toList "q".toList = .ok "a$b$c".toList ∧
    fnMatches testEngineF (ss "abcd") ".*".toList "q".toList = .ok false ∧
    fnMatches testEngineF (ss "Mr. B. Obama") "B. OBAMA".toList "iq".toList = .ok true ∧
    (["Mum", "mom", "Dad", "DUD"].all fun w =>
      fnMatches testEngineF (ss w) "([md])[aeiou]\\1".toList "i".toList == .ok true) = true ∧
    fnMatches testEngineF (ss "abc") "b".toList "g".toList = .err .FORX0001 := by
  decide +kernel

/-- The string value of the $poem element of §5.6.3. -/
def poem : Str :=
  "\nKaum hat dies der Hahn gesehen,\nFängt er auch schon an zu krähen:\nKikeriki! Kikikerikih!!\nTak, tak, tak! - da kommen sie.\n".toList

/-- §5.6.3 fn:matches examples. -/
theorem matches_examples :
    fnMatches testEngineF (ss "abracadabra") "bra".toList = .ok true ∧
    fnMatches testEngineF (ss "abracadabra") "^a.*a$".toList = .ok true ∧
    fnMatches testEngineF (ss "abracadabra") "^bra".toList = .ok false ∧
    fnMatches testEngineF (some poem) "Kaum.*krähen".toList = .ok false ∧
    fnMatches testEngineF (some poem) "Kaum.*krähen".toList "s".toList = .ok true ∧
    fnMatches testEngineF (some poem) "^Kaum.*gesehen,$".toList "m".toList = .ok true ∧
    fnMatches testEngineF (some poem) "^Kaum.*gesehen,$".toList = .ok false ∧
    fnMatches testEngineF (some poem) "kiki".toList "i".toList = .ok true := by
  decide +kernel

/-- §5.6.4 fn:replace examples, including "[1=ab][2=]cd" and the FORX0003 example. -/
theorem replace_examples :
    fnReplace testEngineF (ss "abcd") "(ab)|(a)".toList "[1=$1][2=$2]".toList
      = .ok "[1=ab][2=]cd".toList ∧
    fnReplace testEngineF (ss "abracadabra") "bra".toList "*".toList = .ok "a*cada*".toList ∧
    fnReplace testEngineF (ss "abracadabra") "a.*a".toList "*".toList = .ok "*".toList ∧
    fnReplace testEngineF (ss "abracadabra") "a.*?a".toList "*".toList = .ok "*c*bra".toList ∧
    fnReplace testEngineF (ss "abracadabra") "a".toList [] = .ok "brcdbr".toList ∧
    fnReplace testEngineF (ss "abracadabra") "a(.)".toList "a$1$1".toList
      = .ok "abbraccaddabbra".toList ∧
    fnReplace testEngineF (ss "abracadabra") ".*?".toList "$1".toList = .err .FORX0003 ∧
    fnReplace testEngineF (ss "AAAA") "A+".toList "b".toList = .ok "b".toList ∧
    fnReplace testEngineF (ss "AAAA") "A+?".toList "b".toList = .ok "bbbb".toList ∧
    fnReplace testEngineF (ss "darted") "^(.*?)d(.*)$".toList "$1c$2".toList = .ok "carted".toList ∧
    fnReplace testEngineF (ss "abc") "b".toList "$x".toList = .err .FORX0004 := by
  decide +kernel

/-- §5.6.5 fn:tokenize examples, including the Note ("abracadabra", "(ab)|(a)"). -/
theorem tokenize_examples :
    fnTokenize1 testEngineF (ss " red green blue ") = .ok ["red".toList, "green".toList, "blue".toList] ∧
    fnTokenize testEngineF (ss "The cat sat on the mat") "\\s+".toList
      = .ok (["The", "cat", "sat", "on", "the", "mat"].map String.toList) ∧
    fnTokenize testEngineF (ss " red green blue ") "\\s+".toList
      = .ok (["", "red", "green", "blue", ""].map String.toList) ∧
    fnTokenize testEngineF (ss "1, 15, 24, 50") ",\\s*".toList
      = .ok (["1", "15", "24", "50"].map String.toList) ∧
    fnTokenize testEngineF (ss "1,15,,24,50,") ",".toList
      = .ok (["1", "15", "", "24", "50", ""].map String.toList) ∧
    fnTokenize testEngineF (ss "abba") ".?".toList = .err .FORX0003 ∧
    fnTokenize testEngineF (ss "Some unparsed <br> HTML <BR> text") "\\s*<br>\\s*".toList "i".toList
      = .ok (["Some unparsed", "HTML", "text"].map String.toList) ∧
    fnTokenize testEngineF (ss "abracadabra") "(ab)|(a)".toList
      = .ok (["", "r", "c", "d", "r", ""].map String.toList) ∧
    fnTokenize testEngineF none "a".toList = .ok [] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.XpathFunctions
