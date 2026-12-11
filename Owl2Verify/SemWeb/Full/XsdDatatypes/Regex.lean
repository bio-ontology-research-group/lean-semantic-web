import Owl2Verify.SemWeb.Full.XsdDatatypes.Core

/-!
# XSD 1.1 Part 2 — regular expressions (Appendix G)

* G.1–G.4 the grammar [64]–[98] as an abstract syntax (`RegExp`, `Branch`, `Piece`, `Atom`,
  `Quantifier`, `CharClass`, `CharGroup`, `CharGroupPart`, `CharClassEsc`, `CharProp`);
* a parser from literals to the abstract syntax that follows the grammar and the prose rules on
  '^' (G.4.1) and on hyphens (G.4.1 rules 1–5, the unescaped-hyphen range error);
* the set semantics L(R) / C(R) of the tables in G.1–G.4 as inductive definitions (`LRe` …);
* an executable matcher (Brzozowski derivatives on a core expression type) — its agreement with
  `LRe` is not proved; it is checked on the document's examples.

The Unicode character database (general categories, blocks), and the XML `NameStartChar`,
`NameChar` and `Char` productions are parameters (`UnicodeParams`). The user option of G.4.2.4
("treat both \p{IsX} and \P{IsX} as denoting the empty set") is a field of the parameter.
-/

namespace Owl2Verify.SemWeb.Full.XsdDatatypes

/-! ## Abstract syntax -/

/-- [67]–[71] `quantifier ::= [?*+] | ( '{' quantity '}' )`, `quantity ::= quantRange | quantMin
| QuantExact`. -/
inductive Quantifier where
  | opt | star | plus
  | range (n m : Nat)   -- {n,m}
  | atLeast (n : Nat)   -- {n,}
  | exact (n : Nat)     -- {n}
  deriving DecidableEq, Repr

/-- [87]–[96] `charProp ::= IsCategory | IsBlock`: a general category (one letter, optionally a
second letter from the table) or a block name (`'Is' [a-zA-Z0-9#x2D]+`, the part after "Is"). -/
inductive CharProp where
  | category (major : Char) (minor : Option Char)
  | block (name : Str)
  deriving DecidableEq, Repr

/-- [83] `charClassEsc ::= ( MultiCharEsc | catEsc | complEsc )`; [97] `MultiCharEsc ::= '\'
[sSiIcCdDwW]`; [85] `catEsc ::= '\p{' charProp '}'`; [86] `complEsc ::= '\P{' charProp '}'`. -/
inductive CharClassEsc where
  | multi (c : Char)
  | cat (p : CharProp)
  | compl (p : CharProp)
  deriving DecidableEq, Repr

/-- [79] `charGroupPart ::= singleChar | charRange | charClassEsc`, [80] `singleChar ::=
SingleCharEsc | SingleCharNoEsc`, [81] `charRange ::= singleChar '-' singleChar`. A single
character records whether it was escaped (needed for the unescaped-hyphen rule). -/
inductive CharGroupPart where
  | single (c : Char) (escaped : Bool)
  | range (s e : Char)
  | esc (e : CharClassEsc)
  deriving DecidableEq, Repr

/-- [76]–[78] `charGroup ::= ( posCharGroup | negCharGroup ) ( '-' charClassExpr )?`,
`posCharGroup ::= ( charGroupPart )+`, `negCharGroup ::= '^' posCharGroup`; [75]
`charClassExpr ::= '[' charGroup ']'` is the bracketed group itself. -/
inductive CharGroup where
  | pos (parts : List CharGroupPart)
  | neg (parts : List CharGroupPart)
  | subtract (g : CharGroup) (c : CharGroup)
  deriving Repr

/-- [74] `charClass ::= SingleCharEsc | charClassEsc | charClassExpr | WildcardEsc`. -/
inductive CharClass where
  | singleCharEsc (c : Char)
  | esc (e : CharClassEsc)
  | expr (g : CharGroup)
  | wildcard
  deriving Repr

mutual
/-- [64] `regExp ::= branch ( '|' branch )*` -/
inductive RegExp where
  | branch : Branch → RegExp
  | alt : Branch → RegExp → RegExp
/-- [65] `branch ::= piece*` -/
inductive Branch where
  | nil : Branch
  | cons : Piece → Branch → Branch
/-- [66] `piece ::= atom quantifier?` -/
inductive Piece where
  | mk : Atom → Option Quantifier → Piece
/-- [72] `atom ::= NormalChar | charClass | ( '(' regExp ')' )` -/
inductive Atom where
  | normalChar : Char → Atom
  | charClass : CharClass → Atom
  | paren : RegExp → Atom
end

/-! ## Parameters: the Unicode database and XML name characters -/

/-- The things Appendix G delegates: the Unicode general category of each character (two-letter
codes from the table of G.4.2.2; Cs never occurs), Unicode blocks (by ·normalized block name·),
the XML productions `Char`, `NameStartChar`, `NameChar`, and the user option of G.4.2.4. -/
structure UnicodeParams where
  isXmlChar : Char → Bool
  generalCategory : Char → Char × Char
  isKnownBlock : Str → Bool
  inBlock : Str → Char → Bool
  isNameStartChar : Char → Bool
  isNameChar : Char → Bool
  unknownBlockIsEmpty : Bool := false

/-! ## Character-class semantics C(R) (G.4) -/

/-- G.4.2.2 / G.4.2.3 the set of characters with property X; "The value of a single-character
property is the union of the values of all the two-character properties whose first character
is the character in question"; an unrecognised block denotes all characters, or (user option)
none (G.4.2.4). -/
def CharProp.mem (U : UnicodeParams) : CharProp → Char → Bool
  | .category maj none, c => (U.generalCategory c).1 == maj
  | .category maj (some mn), c => U.generalCategory c == (maj, mn)
  | .block name, c => if U.isKnownBlock name then U.inBlock name c else !U.unknownBlockIsEmpty

/-- G.4.2.5 the multi-character escapes and their equivalent classes:
\s = [#x20\t\n\r], \S = [^\s], \i = NameStartChar, \I = [^\i], \c = NameChar, \C = [^\c],
\d = \p{Nd}, \D = [^\d], \w = [#x0000-#x10FFFF]-[\p{P}\p{Z}\p{C}], \W = [^\w]. -/
def multiEscMem (U : UnicodeParams) (e : Char) (c : Char) : Bool :=
  let isS := c == ' ' || c == '\t' || c == '\n' || c == '\r'
  let isD := U.generalCategory c == ('N', 'd')
  let isW := !((U.generalCategory c).1 == 'P' || (U.generalCategory c).1 == 'Z' || (U.generalCategory c).1 == 'C')
  match e with
  | 's' => isS | 'S' => !isS
  | 'i' => U.isNameStartChar c | 'I' => !U.isNameStartChar c
  | 'c' => U.isNameChar c | 'C' => !U.isNameChar c
  | 'd' => isD | 'D' => !isD
  | 'w' => isW | 'W' => !isW
  | _ => false

/-- G.4.2 C(E) for a character class escape; "[\P{X}] = [^\p{X}]", except that for an
unrecognised block name G.4.2.4 says "the expressions "\p{IsX}" and "\P{IsX}" each denote the
set of all characters" (or, at user option, both the empty set). -/
def CharClassEsc.mem (U : UnicodeParams) : CharClassEsc → Char → Bool
  | .multi e, c => multiEscMem U e c
  | .cat p, c => p.mem U c
  | .compl (.block name), c =>
    if U.isKnownBlock name then !U.inBlock name c else !U.unknownBlockIsEmpty
  | .compl p, c => !p.mem U c

/-- G.4.1 C(part): a single character, "the set of characters with UCS code points greater than
or equal to the code point of s, but not greater than the code point of e", or an escape. -/
def CharGroupPart.mem (U : UnicodeParams) : CharGroupPart → Char → Bool
  | .single x _, c => c == x
  | .range s e, c => s ≤ c && c ≤ e
  | .esc e, c => e.mem U c

/-- G.4.1 C(G): positive group = union of its parts; negative group "C(^P) is the set of all
characters that are not in C(P)"; "G - C ... identifying the set of all characters in C(G) that
are not in C(C)". -/
def CharGroup.mem (U : UnicodeParams) : CharGroup → Char → Bool
  | .pos parts, c => parts.any fun p => p.mem U c
  | .neg parts, c => !(parts.any fun p => p.mem U c)
  | .subtract g h, c => g.mem U c && !h.mem U c

/-- G.4 C(R) for a character class; the wildcard '.' is [^\n\r] (G.4.2.5). -/
def CharClass.mem (U : UnicodeParams) : CharClass → Char → Bool
  | .singleCharEsc x, c => c == x
  | .esc e, c => e.mem U c
  | .expr g, c => g.mem U c
  | .wildcard, c => c != '\n' && c != '\r'

/-! ## Set semantics L(R) (G.1–G.3) -/

/-- G.2 the number of repetitions a quantifier allows: S? zero or one; S* any; S+ at least one;
S{n,m} "at least n, and at most m"; S{n} "exactly n"; S{n,} "at least n". -/
def Quantifier.allows : Quantifier → Nat → Bool
  | .opt, k => k ≤ 1
  | .star, _ => true
  | .plus, k => 1 ≤ k
  | .range n m, k => n ≤ k && k ≤ m
  | .atLeast n, k => n ≤ k
  | .exact n, k => k == n

mutual
/-- G.1 L(R) for a regular expression: "S" all strings in L(S); "S|T" all strings in L(S) and
all strings in L(T). -/
inductive LRe (U : UnicodeParams) : RegExp → Str → Prop
  | branch {b s} : LBranch U b s → LRe U (.branch b) s
  | altL {b r s} : LBranch U b s → LRe U (.alt b r) s
  | altR {b r s} : LRe U r s → LRe U (.alt b r) s
/-- G.1 L(R) for a branch: "(empty string)" just the empty string; "ST" all strings st with s in
L(S) and t in L(T). -/
inductive LBranch (U : UnicodeParams) : Branch → Str → Prop
  | nil : LBranch U .nil []
  | cons {p b s t} : LPiece U p s → LBranch U b t → LBranch U (.cons p b) (s ++ t)
/-- G.2 L(R) for a piece: the atom, or the concatenations of k strings of L(atom) for a k the
quantifier allows. -/
inductive LPiece (U : UnicodeParams) : Piece → Str → Prop
  | atom {a s} : LAtom U a s → LPiece U (.mk a none) s
  | quant {a q k s} : q.allows k = true → LAtomPow U a k s → LPiece U (.mk a (some q)) s
/-- G.2 / G.3 L(R) for an atom: "c" the single string consisting only of c; "C" all strings in
L(C) (one-character strings of C(C)); "(S)" L(S). -/
inductive LAtom (U : UnicodeParams) : Atom → Str → Prop
  | normal {c} : LAtom U (.normalChar c) [c]
  | cls {cc c} : cc.mem U c = true → LAtom U (.charClass cc) [c]
  | paren {r s} : LRe U r s → LAtom U (.paren r) s
/-- Concatenations of exactly k strings from L(atom). -/
inductive LAtomPow (U : UnicodeParams) : Atom → Nat → Str → Prop
  | zero {a} : LAtomPow U a 0 []
  | succ {a k s t} : LAtom U a s → LAtomPow U a k t → LAtomPow U a (k + 1) (s ++ t)
end

/-- G.2 well-formedness: "For all ·atoms· S and non-negative integers n, m such that n ≤ m";
G.4.1 "It is an error if either of the two singleChars in a charRange is a SingleCharNoEsc
comprising an unescaped hyphen" is enforced by the parser. -/
def Quantifier.wellFormed : Quantifier → Bool
  | .range n m => n ≤ m
  | _ => true

/-! ## Executable matcher (Brzozowski derivatives) -/

/-- Core expressions for matching: empty set, empty string, a character class, alternation,
concatenation, counted repetition `r{n,m}` (`m = none` for unbounded). -/
inductive Re where
  | empty
  | eps
  | chr (f : Char → Bool)
  | alt (r s : Re)
  | seq (r s : Re)
  | rep (r : Re) (n : Nat) (m : Option Nat)

namespace Re

/-- Whether the empty string is in the language. -/
def nullable : Re → Bool
  | .empty => false
  | .eps => true
  | .chr _ => false
  | .alt r s => r.nullable || s.nullable
  | .seq r s => r.nullable && s.nullable
  | .rep r n _ => n == 0 || r.nullable

/-- Smart alternation. -/
def mkAlt : Re → Re → Re
  | .empty, s => s
  | r, .empty => r
  | r, s => .alt r s

/-- Smart concatenation. -/
def mkSeq : Re → Re → Re
  | .empty, _ => .empty
  | _, .empty => .empty
  | .eps, s => s
  | r, .eps => r
  | r, s => .seq r s

/-- The derivative with respect to a character. For repetition,
d(r{n,m}) = d(r) · r{n−1,m−1} (n−1 floored at 0), and r{n,0} has empty derivative. -/
def deriv (c : Char) : Re → Re
  | .empty => .empty
  | .eps => .empty
  | .chr f => if f c then .eps else .empty
  | .alt r s => mkAlt (deriv c r) (deriv c s)
  | .seq r s =>
    if r.nullable then mkAlt (mkSeq (deriv c r) s) (deriv c s) else mkSeq (deriv c r) s
  | .rep r n m =>
    match m with
    | some 0 => .empty
    | some (m' + 1) => mkSeq (deriv c r) (.rep r (n - 1) (some m'))
    | none => mkSeq (deriv c r) (.rep r (n - 1) none)

/-- Whether the whole string is in the language. -/
def accepts (r : Re) (s : Str) : Bool := (s.foldl (fun r c => deriv c r) r).nullable

end Re

/-- The repetition bounds of a quantifier. -/
def Quantifier.bounds : Quantifier → Nat × Option Nat
  | .opt => (0, some 1)
  | .star => (0, none)
  | .plus => (1, none)
  | .range n m => (n, some m)
  | .atLeast n => (n, none)
  | .exact n => (n, some n)

mutual
/-- Translate a regular expression to a core expression. -/
def RegExp.toRe (U : UnicodeParams) : RegExp → Re
  | .branch b => b.toRe U
  | .alt b r => .alt (b.toRe U) (r.toRe U)
def Branch.toRe (U : UnicodeParams) : Branch → Re
  | .nil => .eps
  | .cons p b => .seq (p.toRe U) (b.toRe U)
def Piece.toRe (U : UnicodeParams) : Piece → Re
  | .mk a none => a.toRe U
  | .mk a (some q) => let (n, m) := q.bounds; .rep (a.toRe U) n m
def Atom.toRe (U : UnicodeParams) : Atom → Re
  | .normalChar c => .chr (· == c)
  | .charClass cc => .chr (cc.mem U)
  | .paren r => r.toRe U
end

/-- G "When used to constrain a ·lexical space·, a regular expression R asserts that only strings
in L(R) are valid ·literals·" (implicitly anchored at head and tail): executable test. -/
def RegExp.accepts (U : UnicodeParams) (r : RegExp) (s : Str) : Bool := (r.toRe U).accepts s

/-! ## Parser (G.1–G.4 grammar with the prose disambiguation rules) -/

/-- G.3 [Definition] metacharacters: '.', '\', '?', '*', '+', '{', '}', '(', ')', '|', '[', ']'. -/
def isMetaChar (c : Char) : Bool := ".\\?*+{}()|[]".toList.contains c

/-- [84] the characters that may follow '\' in a SingleCharEsc, and the character denoted:
\n → #xA, \r → #xD, \t → #x9, the others denote themselves. -/
def singleCharEscChar (c : Char) : Option Char :=
  if c = 'n' then some '\n' else if c = 'r' then some '\r' else if c = 't' then some '\t'
  else if "\\|.?*+(){}-[]^".toList.contains c then some c else none

/-- Read a decimal numeral [71] `QuantExact ::= [0-9]+`. -/
def readNat (s : Str) : Option (Nat × Str) :=
  let (d, r) := spanDigitsR s
  if d.isEmpty then none else some (d.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0, r)
where
  spanDigitsR : Str → Str × Str
    | c :: cs => if '0' ≤ c && c ≤ '9' then let (a, b) := spanDigitsR cs; (c :: a, b) else ([], c :: cs)
    | [] => ([], [])

/-- [67]–[71] parse an optional quantifier; `none` signals a malformed '{...}'. -/
def parseQuantifier (s : Str) : Option (Option Quantifier × Str) :=
  match s with
  | '?' :: r => some (some .opt, r)
  | '*' :: r => some (some .star, r)
  | '+' :: r => some (some .plus, r)
  | '{' :: r =>
    match readNat r with
    | none => none
    | some (n, '}' :: r') => some (some (.exact n), r')
    | some (n, ',' :: '}' :: r') => some (some (.atLeast n), r')
    | some (n, ',' :: r') =>
      match readNat r' with
      | some (m, '}' :: r'') => if n ≤ m then some (some (.range n m), r'') else none
      | _ => none
    | some _ => none
  | _ => some (none, s)

/-- [87]–[96] parse a charProp up to the closing '}'. -/
def parseCharProp (s : Str) : Option (CharProp × Str) :=
  let (name, rest) := (s.span (· != '}'))
  match rest with
  | '}' :: r =>
    match name with
    | 'I' :: 's' :: blk =>
      if !blk.isEmpty && blk.all (fun c => ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
          ('0' ≤ c && c ≤ '9') || c == '-') then some (.block blk, r) else none
    | [maj] => if "LMNPZSC".toList.contains maj then some (.category maj none, r) else none
    | [maj, mn] =>
      let ok := match maj with
        | 'L' => "ultmo".toList.contains mn | 'M' => "nce".toList.contains mn
        | 'N' => "dlo".toList.contains mn | 'P' => "cdseifo".toList.contains mn
        | 'Z' => "slp".toList.contains mn | 'S' => "mcko".toList.contains mn
        | 'C' => "cfon".toList.contains mn | _ => false
      if ok then some (.category maj (some mn), r) else none
    | _ => none
  | _ => none

/-- Parse an escape after '\': a single-character escape, a multi-character escape, or a
category escape. -/
inductive EscResult where
  | single (c : Char)
  | cls (e : CharClassEsc)

def parseEscape (s : Str) : Option (EscResult × Str) :=
  match s with
  | 'p' :: '{' :: r => (parseCharProp r).map fun (p, r') => (.cls (.cat p), r')
  | 'P' :: '{' :: r => (parseCharProp r).map fun (p, r') => (.cls (.compl p), r')
  | c :: r =>
    if "sSiIcCdDwW".toList.contains c then some (.cls (.multi c), r)
    else (singleCharEscChar c).map fun x => (.single x, r)
  | [] => none

/-- Parse a singleChar inside a character group: [80] SingleCharEsc | SingleCharNoEsc
([82] any character except '[' or ']'); returns the character and whether it was escaped, or
the class escape found instead. -/
def parseSingleOrEsc (s : Str) : Option (Sum (Char × Bool) CharClassEsc × Str) :=
  match s with
  | '\\' :: r =>
    match parseEscape r with
    | some (.single c, r') => some (.inl (c, true), r')
    | some (.cls e, r') => some (.inr e, r')
    | none => none
  | c :: r => if c = '[' ∨ c = ']' then none else some (.inl (c, false), r)
  | [] => none

mutual
/-- [77] / G.4.1: parse the parts of a positive character group, stopping at ']' or at a
subtraction '-['. Applies hyphen rules 1–5 after a singleChar. -/
def parseParts : Nat → Str → Option (List CharGroupPart × Str)
  | 0, _ => none
  | f + 1, s =>
    match s with
    | ']' :: _ => some ([], s)
    | '-' :: '[' :: _ => some ([], s)
    | _ =>
      match parseSingleOrEsc s with
      | none => none
      | some (.inr e, r) =>
        (parseParts f r).map fun (ps, r') => (.esc e :: ps, r')
      | some (.inl (c, esc), r) =>
        match r with
        | '-' :: '[' :: _ =>      -- rule 1: subtraction operator follows
          some ([.single c esc], r)
        | '-' :: ']' :: _ =>      -- rule 2: the hyphen is a singleChar
          (parseParts f (r.drop 1)).map fun (ps, r') => (.single c esc :: .single '-' false :: ps, r')
        | '-' :: '-' :: '[' :: _ => -- rule 3: the hyphen is a singleChar, then subtraction
          some ([.single c esc, .single '-' false], r.drop 1)
        | '-' :: r1 =>            -- rule 4: a range; rule 5: anything else is an error
          match parseSingleOrEsc r1 with
          | some (.inl (e, escE), r2) =>
            if (c = '-' ∧ !esc) ∨ (e = '-' ∧ !escE) then none   -- unescaped hyphen in a range
            else (parseParts f r2).map fun (ps, r') => (.range c e :: ps, r')
          | _ => none
        | _ => (parseParts f r).map fun (ps, r') => (.single c esc :: ps, r')
/-- [76] parse a charGroup (after '['), up to but not including the closing ']'. "If the first
character in a charGroup is '^', this is taken as indicating that the charGroup starts with a
negCharGroup." -/
def parseCharGroup : Nat → Str → Option (CharGroup × Str)
  | 0, _ => none
  | f + 1, s =>
    let (neg, s1) := match s with
      | '^' :: r => (true, r)
      | r => (false, r)
    match parseParts f s1 with
    | none => none
    | some (parts, r) =>
      if parts.isEmpty then none   -- posCharGroup needs one part; so '[^]' is rejected
      else
        let g := if neg then CharGroup.neg parts else CharGroup.pos parts
        match r with
        | '-' :: '[' :: r' =>
          match parseCharGroup f r' with
          | some (h, ']' :: r'') => some (.subtract g h, r'')
          | _ => none
        | _ => some (g, r)
end

mutual
/-- [64] parse a regExp. -/
def parseRegExp : Nat → Str → Option (RegExp × Str)
  | 0, _ => none
  | f + 1, s =>
    match parseBranch f s with
    | none => none
    | some (b, '|' :: r) => (parseRegExp f r).map fun (e, r') => (.alt b e, r')
    | some (b, r) => some (.branch b, r)
/-- [65] parse a branch (pieces up to '|' or ')' or the end). -/
def parseBranch : Nat → Str → Option (Branch × Str)
  | 0, _ => none
  | f + 1, s =>
    match s with
    | [] => some (.nil, [])
    | '|' :: _ => some (.nil, s)
    | ')' :: _ => some (.nil, s)
    | _ =>
      match parsePiece f s with
      | none => none
      | some (p, r) => (parseBranch f r).map fun (b, r') => (.cons p b, r')
/-- [66] parse a piece. -/
def parsePiece : Nat → Str → Option (Piece × Str)
  | 0, _ => none
  | f + 1, s =>
    match parseAtom f s with
    | none => none
    | some (a, r) =>
      match parseQuantifier r with
      | some (q, r') => some (.mk a q, r')
      | none => none
/-- [72]–[74] parse an atom. -/
def parseAtom : Nat → Str → Option (Atom × Str)
  | 0, _ => none
  | f + 1, s =>
    match s with
    | '(' :: r =>
      match parseRegExp f r with
      | some (e, ')' :: r') => some (.paren e, r')
      | _ => none
    | '[' :: r =>
      match parseCharGroup f r with
      | some (g, ']' :: r') => some (.charClass (.expr g), r')
      | _ => none
    | '\\' :: r =>
      match parseEscape r with
      | some (.single c, r') => some (.charClass (.singleCharEsc c), r')
      | some (.cls e, r') => some (.charClass (.esc e), r')
      | none => none
    | '.' :: r => some (.charClass .wildcard, r)
    | c :: r => if isMetaChar c then none else some (.normalChar c, r)
    | [] => none
end

/-- Parse a whole literal as a regular expression (fuel: 4 × length + 4). -/
def parseRegex (s : Str) : Option RegExp :=
  match parseRegExp (4 * s.length + 4) s with
  | some (r, []) => some r
  | _ => none

/-- Parse and match; an unparsable pattern matches nothing. -/
def regexMatches (U : UnicodeParams) (pat : String) (s : Str) : Bool :=
  match parseRegex pat.toList with
  | some r => r.accepts U s
  | none => false

/-! ## A test instance of the parameters (ASCII only; NOT the Unicode database) -/

/-- ASCII general categories, enough for the examples: letters Lu/Ll, digits Nd, space Zs,
controls Cc, the ASCII punctuation as Po/Pd/Ps/Pe/Pc, symbols Sm/Sc/Sk, everything else Cn. -/
def asciiCategory (c : Char) : Char × Char :=
  if 'A' ≤ c && c ≤ 'Z' then ('L', 'u') else if 'a' ≤ c && c ≤ 'z' then ('L', 'l')
  else if '0' ≤ c && c ≤ '9' then ('N', 'd') else if c = ' ' then ('Z', 's')
  else if c.toNat < 32 || c.toNat = 127 then ('C', 'c')
  else if c = '-' then ('P', 'd') else if c = '(' || c = '[' || c = '{' then ('P', 's')
  else if c = ')' || c = ']' || c = '}' then ('P', 'e') else if c = '_' then ('P', 'c')
  else if c = '+' || c = '<' || c = '=' || c = '>' || c = '|' || c = '~' then ('S', 'm')
  else if c = '$' then ('S', 'c') else if c = '^' || c = '`' then ('S', 'k')
  else if c.toNat < 128 then ('P', 'o') else ('C', 'n')

/-- Test parameters: ASCII categories, one block "BasicLatin", XML 1.0 name characters
restricted to ASCII. For examples only. -/
def asciiParams : UnicodeParams where
  isXmlChar c := c.toNat ≥ 32 || c = '\t' || c = '\n' || c = '\r'
  generalCategory := asciiCategory
  isKnownBlock b := b == "BasicLatin".toList
  inBlock _ c := c.toNat < 128
  isNameStartChar c := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c = '_' || c = ':'
  isNameChar c := ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || c = '_' || c = ':' ||
    ('0' ≤ c && c ≤ '9') || c = '-' || c = '.'

/-- Shorthand for the examples. -/
def rx (pat s : String) : Bool := regexMatches asciiParams pat s.toList

/-! ## Validation -/

/-- G: "a datatype ·derived· from string such that all values must begin with the character 'A'
(#x41) and end with the character 'Z' (#x5a)" ('A.*Z', implicitly anchored), and "at least 3
consecutive 'A' (#x41) characters somewhere" ('.*AAA.*'). -/
theorem regex_anchoring_examples :
    rx "A.*Z" "AZ" = true ∧ rx "A.*Z" "ABCZ" = true ∧ rx "A.*Z" "xABZ" = false ∧
    rx "A.*Z" "ABZx" = false ∧ rx ".*AAA.*" "xxAAAyy" = true ∧ rx ".*AAA.*" "xAAxAy" = false := by
  decide +kernel

/-- 4.3.4 'better-us-zipcode' '[0-9]{5}(-[0-9]{4})?' and 4.1.2 'SKU' '\d{3}-[A-Z]{2}'. -/
theorem regex_facet_examples :
    rx "[0-9]{5}(-[0-9]{4})?" "12345" = true ∧ rx "[0-9]{5}(-[0-9]{4})?" "12345-6789" = true ∧
    rx "[0-9]{5}(-[0-9]{4})?" "1234" = false ∧ rx "[0-9]{5}(-[0-9]{4})?" "12345-678" = false ∧
    rx "\\d{3}-[A-Z]{2}" "123-AB" = true ∧ rx "\\d{3}-[A-Z]{2}" "123-ab" = false := by
  decide +kernel

/-- G.4.1 the '^' and hyphen rules: "'[^X]' ... the first interpretation be taken" (a negative
group); "'[^]' must not be accepted"; "'[a-k-z]'" (a range then '-' and 'z');
"'[--z]'" is excluded; subtraction '[a-z-[aeiou]]'. -/
theorem regex_char_group_rules :
    rx "[^X]" "Y" = true ∧ rx "[^X]" "X" = false ∧ rx "[^X]" "^" = true ∧
    (parseRegex "[^]".toList).isNone = true ∧
    rx "[a-k-z]" "c" = true ∧ rx "[a-k-z]" "-" = true ∧ rx "[a-k-z]" "z" = true ∧
    rx "[a-k-z]" "m" = false ∧
    (parseRegex "[--z]".toList).isNone = true ∧
    rx "[a-z-[aeiou]]" "b" = true ∧ rx "[a-z-[aeiou]]" "e" = false ∧
    rx "[a-]" "-" = true ∧ rx "[^^]" "^" = false := by
  decide +kernel

/-- G.2 quantifiers: {n}, {n,}, {n,m}, {0,0}; G.2 note "S{,m}" is not in the language. -/
theorem regex_quantifier_examples :
    rx "a{2}" "aa" = true ∧ rx "a{2}" "aaa" = false ∧ rx "a{2,}" "aaaa" = true ∧
    rx "a{2,3}" "aaaa" = false ∧ rx "a{0,0}" "" = true ∧ rx "a{0,0}" "a" = false ∧
    (parseRegex "a{,3}".toList).isNone = true ∧ (parseRegex "a{3,2}".toList).isNone = true := by
  decide +kernel

/-- G.4.2.2 / G.4.2.3 / G.4.2.4: category and block escapes, and an unrecognised block name
denotes all characters by default. -/
theorem regex_escape_examples :
    rx "\\p{Lu}+" "ABC" = true ∧ rx "\\p{L}+" "aB" = true ∧ rx "\\P{L}" "1" = true ∧
    rx "\\p{IsBasicLatin}*" "abc" = true ∧ rx "\\p{IsNoSuchBlock}" "x" = true ∧
    rx "\\P{IsNoSuchBlock}" "x" = true ∧ (parseRegex "\\p{Xx}".toList).isNone = true ∧
    rx "\\w+" "abc" = true ∧ rx "\\w" "-" = false ∧ rx "\\s" " " = true ∧
    rx "\\i\\c*" "_a1" = true ∧ rx "\\i\\c*" "1a" = false := by
  decide +kernel

/-- An example of the set semantics: "ab" is in L(ab*) as a derivation of `LRe`. -/
example : LRe asciiParams
    (.branch (.cons (.mk (.normalChar 'a') none) (.cons (.mk (.normalChar 'b') (some .star)) .nil)))
    ['a', 'b'] := by
  have h : LBranch asciiParams (.cons (.mk (.normalChar 'a') none)
      (.cons (.mk (.normalChar 'b') (some .star)) .nil)) (['a'] ++ (['b'] ++ [])) :=
    .cons (.atom .normal) (.cons (.quant (k := 1) rfl (.succ .normal .zero)) .nil)
  exact .branch h

end Owl2Verify.SemWeb.Full.XsdDatatypes
