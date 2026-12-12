import Owl2Verify.SemWeb.Full.SparqlExpressions.Grammar
/-
  SPARQL 1.1 Query Language, section 19 (part 4): tokenizer and recogniser.

  19.2 codepoint escapes (processed before parsing), 19.3 white space, 19.4 comments, 19.8 notes
  ("Keywords are matched in a case-insensitive manner with the exception of the keyword 'a'",
  "When tokenizing the input and choosing grammar rules, the longest match is chosen", "The tokens
  INSERT DATA, DELETE DATA, DELETE WHERE allow any amount of white space between the words"), and a
  recogniser for the productions [1]-[138] over the token sequence.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions
namespace Gram

/-! ## Tokens -/

/-- A token of the request string: a keyword or punctuation in the spelling of the grammar, or text
matched by a terminal production. -/
inductive Tok where
  | lit (l : Lit)
  | term (k : TokenKind) (text : String)
  deriving DecidableEq, Repr

/-- The terminal productions that are tokens of the grammar. -/
def allKinds : List TokenKind :=
  [ .IRIREF, .PNAME_NS, .PNAME_LN, .BLANK_NODE_LABEL, .VAR1, .VAR2, .LANGTAG, .INTEGER, .DECIMAL, .DOUBLE,
    .INTEGER_POSITIVE, .DECIMAL_POSITIVE, .DOUBLE_POSITIVE, .INTEGER_NEGATIVE, .DECIMAL_NEGATIVE,
    .DOUBLE_NEGATIVE, .STRING_LITERAL1, .STRING_LITERAL2, .STRING_LITERAL_LONG1, .STRING_LITERAL_LONG2,
    .NIL, .ANON ]

/-- Keywords and punctuation of the grammar (every quoted string of [1]-[138]). -/
def allLits : List Lit := Lit.all

/-- A cheap test on the first character: the terminal cannot match text that starts differently.
(It only avoids useless work; `longestTerm` would find the same matches without it.) -/
def canStart : TokenKind → Char → Bool
  | .IRIREF, c => c == '<'
  | .PNAME_NS, c => pnCharsBase c || c == ':'
  | .PNAME_LN, c => pnCharsBase c || c == ':'
  | .BLANK_NODE_LABEL, c => c == '_'
  | .VAR1, c => c == '?'
  | .VAR2, c => c == '$'
  | .LANGTAG, c => c == '@'
  | .INTEGER, c => isDigitC c
  | .DECIMAL, c => isDigitC c || c == '.'
  | .DOUBLE, c => isDigitC c || c == '.'
  | .INTEGER_POSITIVE, c => c == '+'
  | .DECIMAL_POSITIVE, c => c == '+'
  | .DOUBLE_POSITIVE, c => c == '+'
  | .INTEGER_NEGATIVE, c => c == '-'
  | .DECIMAL_NEGATIVE, c => c == '-'
  | .DOUBLE_NEGATIVE, c => c == '-'
  | .STRING_LITERAL1, c => c == '\''
  | .STRING_LITERAL2, c => c == '"'
  | .STRING_LITERAL_LONG1, c => c == '\''
  | .STRING_LITERAL_LONG2, c => c == '"'
  | .NIL, c => c == '('
  | .ANON, c => c == '['

/-- Upper bound for the length of a match of the terminal (strings may contain white space; the
others contain none except NIL and ANON, which are a bracket, white space and a bracket). -/
def maxLen (k : TokenKind) (cs : List Char) : Nat :=
  match k with
  | .STRING_LITERAL1 | .STRING_LITERAL2 | .STRING_LITERAL_LONG1 | .STRING_LITERAL_LONG2 => cs.length
  | .NIL | .ANON => 2 + ((cs.drop 1).takeWhile isWS).length
  | _ => (cs.takeWhile (fun c => !isWS c)).length

/-- Longest prefix of length at most `n` that matches the terminal production. -/
def longestAux (k : TokenKind) (cs : List Char) : Nat → Option Nat
  | 0 => none
  | n + 1 => if k.matches (cs.take (n + 1)) then some (n + 1) else longestAux k cs n

/-- Length of the longest prefix that is a match of the terminal ("the longest match is chosen"). -/
def longestTerm (k : TokenKind) (cs : List Char) : Option Nat :=
  match cs with
  | [] => none
  | c :: _ => if canStart k c then longestAux k cs (maxLen k cs) else none

/-- Code point with ASCII letters folded to upper case (case-insensitive keyword comparison). -/
def upNat (c : Char) : Nat := if inR c 0x61 0x7A then c.toNat - 32 else c.toNat

/-- Is the word (as code points, already folded for case-insensitive keywords) a prefix of the text? -/
def prefixCI (caseSens : Bool) : List Nat → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | k :: ks, c :: r => (if caseSens then k == c.toNat else k == upNat c) && prefixCI caseSens ks r

/-- 19.3 and 19.4: skip white space and comments (`#` up to the end of the line, CR or LF).
Fuel = length of the text. -/
def skipWs : Nat → List Char → List Char
  | _, [] => []
  | 0, s => s
  | n + 1, c :: r =>
      if isWS c then skipWs n r
      else if c == '#' then skipWs n (r.dropWhile (fun x => x.toNat != 0xA && x.toNat != 0xD))
      else c :: r

/-- Does the spelling (a list of words) match the start of the text (case-insensitively except `a`),
with any positive amount of white space between the words of `INSERT DATA`, `DELETE DATA`,
`DELETE WHERE`?  Result: the number of characters matched.  Comments count as white space here
too (19.4 "Comments are treated as white space"; review XQS-6 refuted the earlier reading that
only WS characters may stand between the words).  "Any amount" is read as one or more: the text
also admits the reading "zero or more" (`INSERTDATA`), which some engines follow (review XQS-4,
Observation 20); this model takes the first. -/
def matchWords (caseSens : Bool) : List (List Nat) → List Char → Nat → Option Nat
  | [], _, acc => some acc
  | w :: ws, cs, acc =>
      if prefixCI caseSens w cs then
        match ws with
        | [] => some (acc + w.length)
        | _ =>
            let rest := cs.drop w.length
            let sp := rest.length - (skipWs (rest.length + 1) rest).length
            if sp == 0 then none else matchWords caseSens ws (rest.drop sp) (acc + w.length + sp)
      else none

def matchKw (l : Lit) (cs : List Char) : Option Nat := matchWords l.caseSens l.words cs 0

/-- The next token of the text (white space already skipped): the longest match over all keywords,
punctuation and terminal productions; the first one wins a tie (none occurs in this grammar). -/
def nextToken (cs : List Char) : Option (Nat × Tok) :=
  let c0s : List (Nat × Tok) := allLits.filterMap (fun s => (matchKw s cs).map (fun n => (n, Tok.lit s)))
  let c1s : List (Nat × Tok) :=
    allKinds.filterMap (fun k => (longestTerm k cs).map (fun n => (n, Tok.term k (String.ofList (cs.take n)))))
  (c0s ++ c1s).foldl
    (fun best x => match best with
      | none => some x
      | some b => if x.1 > b.1 then some x else some b) none

/-- The token sequence of a text (after codepoint escapes have been replaced), or `none` if some
position starts no token.  Fuel = length of the text + 1 (every token has at least one character). -/
def tokenizeAux : Nat → List Char → Option (List Tok)
  | 0, _ => none
  | n + 1, cs =>
      match skipWs (cs.length + 1) cs with
      | [] => some []
      | cs' =>
          match nextToken cs' with
          | none => none
          | some (len, t) => (tokenizeAux n (cs'.drop len)).map (t :: ·)

/-- 19.2 then 19.3/19.4/19.8: tokenize a SPARQL request string. -/
def tokenizeRequest (s : String) : Option (List Tok) :=
  let cs := unescapeCodepoints s.length s.toList
  tokenizeAux (cs.length + 1) cs

/-! ## The recogniser -/

/-- The set of end positions of derivations of the right-hand side from position `i` of the token
list.  Fuel decreases at every constructor and at every expansion of a nonterminal, so the fuel
bounds the depth of the derivation; the callers use `recFuel`. -/
def step (ts : List Tok) : Nat → G → Nat → List Nat
  | 0, _, _ => []
  | _ + 1, .eps, i => [i]
  | _ + 1, .lit s, i => match ts[i]? with
      | some (.lit t) => if t == s then [i + 1] else []
      | _ => []
  | _ + 1, .tk k, i => match ts[i]? with
      | some (.term k' _) => if k' == k then [i + 1] else []
      | _ => []
  | f + 1, .nt n, i => step ts f (prod n) i
  | f + 1, .seq a b, i => ((step ts f a i).flatMap (fun j => step ts f b j)).eraseDups
  | f + 1, .alt a b, i => (step ts f a i ++ step ts f b i).eraseDups
  | f + 1, .opt a, i => (i :: step ts f a i).eraseDups
  | f + 1, .star a, i =>
      (i :: ((step ts f a i).filter (fun j => decide (j > i))).flatMap (fun j => step ts f (.star a) j)).eraseDups
  | f + 1, .plus a, i => step ts f (.seq a (.star a)) i

/-- Fuel of the recogniser: tokens times 4 plus a constant covering the depth of the grammar. -/
def recFuel (ts : List Tok) : Nat := 4 * ts.length + 400

/-- The token sequence is derived from the nonterminal. -/
def recognises (n : NT) (ts : List Tok) : Bool :=
  (step ts (recFuel ts) (.nt n) 0).contains ts.length

/-- The request string is accepted by the production (after 19.2, 19.3, 19.4 and tokenizing). -/
def accepts (n : NT) (s : String) : Bool :=
  match tokenizeRequest s with
  | none => false
  | some ts => recognises n ts

/-- A SPARQL query string: the entry point QueryUnit [1]. -/
def isQueryString (s : String) : Bool := accepts .QueryUnit s
/-- A SPARQL update request: the entry point UpdateUnit [3]. -/
def isUpdateString (s : String) : Bool := accepts .UpdateUnit s

end Gram
end Owl2Verify.SemWeb.Full.SparqlExpressions
