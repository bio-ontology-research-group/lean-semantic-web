/-!
  Owl2Verify.SemWeb.Full.SparqlRl.Ebnf

  The EBNF notation of XML 1.0 (section 6, "Notation"), which both SPARQL 1.2 RL (7.6) and
  LD Patch (6) use for their grammars, as data: grammar expressions, productions, a derivation
  relation (`Derives`), and an executable recogniser with fuel (`recognize`).

  Tokens and white space. Both documents name terminals in capitals (SPARQL-RL 7.2: "Rule names
  in capitals below indicate where white space is significant"). Here a production is a
  terminal when its `terminal` flag is set: inside a terminal no white space is skipped; in
  every other production, white space and comments (`Grammar.skip`) may precede each quoted
  string and each terminal. "The longest match is chosen" (tokenisation) is not modelled: the
  relation accepts a string if some split into tokens derives it (Observation 3).
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.Ebnf

/-- EBNF grammar expressions (XML 1.0, 6 Notation). Sequences and alternatives are binary. -/
inductive GE where
  /-- the empty string -/
  | eps
  /-- a quoted string; `ci` = matched case-insensitively (keywords) -/
  | lit (s : String) (ci : Bool)
  /-- a reference to a production -/
  | nt (name : String)
  /-- `[#xN-#xM]` and single characters, as a list of inclusive ranges -/
  | cls (ranges : List (Nat × Nat))
  /-- `[^...]`: any character outside the ranges -/
  | ncls (ranges : List (Nat × Nat))
  | seq (a b : GE)
  | alt (a b : GE)
  | opt (a : GE)
  | star (a : GE)
  | plus (a : GE)
  deriving Repr, Inhabited

def GE.seqL : List GE → GE
  | [] => .eps
  | [a] => a
  | a :: as => .seq a (GE.seqL as)

def GE.altL : List GE → GE
  | [] => .cls []
  | [a] => a
  | a :: as => .alt a (GE.altL as)

/-- A single character class entry. -/
def ch (c : Char) : Nat × Nat := (c.toNat, c.toNat)
def rg (a b : Char) : Nat × Nat := (a.toNat, b.toNat)

/-- A production `[n] name ::= rhs`. -/
structure Production where
  num : String
  name : String
  rhs : GE
  terminal : Bool := false
  deriving Repr

/-- A grammar: productions, entry point, and what may be skipped between tokens. -/
structure Grammar where
  prods : List Production
  start : String
  skip : GE

def Grammar.lookup (g : Grammar) (n : String) : Option Production :=
  g.prods.find? (·.name == n)

def inRanges (rs : List (Nat × Nat)) (c : Char) : Bool := rs.any (fun r => r.1 ≤ c.toNat && c.toNat ≤ r.2)

def lowerC (c : Char) : Char := c.toLower

/-- Derivation: `Derives g tok e w` — the string `w` is derived from `e`; `tok` is true inside a
    terminal (no skipping). -/
inductive Derives (g : Grammar) : Bool → GE → List Char → Prop where
  | eps {tok} : Derives g tok .eps []
  | lit {tok s ci w} (h : (if ci then (w.map lowerC) = (s.toList.map lowerC) else w = s.toList)) :
      Derives g tok (.lit s ci) w
  | litSkip {s ci sk w} : Derives g true g.skip sk → Derives g false (.lit s ci) w →
      Derives g false (.lit s ci) (sk ++ w)
  | cls {tok rs c} (h : inRanges rs c = true) : Derives g tok (.cls rs) [c]
  | ncls {tok rs c} (h : inRanges rs c = false) : Derives g tok (.ncls rs) [c]
  | ntNon {tok n p w} (hp : g.lookup n = some p) (ht : p.terminal = false) :
      Derives g tok p.rhs w → Derives g tok (.nt n) w
  | ntTerm {tok n p w} (hp : g.lookup n = some p) (ht : p.terminal = true) :
      Derives g true p.rhs w → Derives g tok (.nt n) w
  | ntSkip {n p sk w} (hp : g.lookup n = some p) (ht : p.terminal = true) :
      Derives g true g.skip sk → Derives g false (.nt n) w → Derives g false (.nt n) (sk ++ w)
  | seq {tok a b u v} : Derives g tok a u → Derives g tok b v → Derives g tok (.seq a b) (u ++ v)
  | altL {tok a b w} : Derives g tok a w → Derives g tok (.alt a b) w
  | altR {tok a b w} : Derives g tok b w → Derives g tok (.alt a b) w
  | optN {tok a} : Derives g tok (.opt a) []
  | optS {tok a w} : Derives g tok a w → Derives g tok (.opt a) w
  | starN {tok a} : Derives g tok (.star a) []
  | starS {tok a u v} : Derives g tok a u → Derives g tok (.star a) v →
      Derives g tok (.star a) (u ++ v)
  | plus {tok a u v} : Derives g tok a u → Derives g tok (.star a) v →
      Derives g tok (.plus a) (u ++ v)

/-- A document conforms to the grammar: the start symbol derives it, followed by trailing
    white space and comments. -/
def Conforms (g : Grammar) (w : List Char) : Prop :=
  ∃ u v, w = u ++ v ∧ Derives g false (.nt g.start) u ∧ Derives g true g.skip v

/-! ## Executable recogniser (sets of positions, with fuel)

A position is the rest of the input together with its length (positions are compared by the
length). -/

abbrev Pos := Nat × List Char

def addPos (P : List Pos) (q : Pos) : List Pos := if P.any (·.1 == q.1) then P else P ++ [q]
def unionPos (P Q : List Pos) : List Pos := Q.foldl addPos P

/-- Match a quoted string at a position. -/
def matchLit (s : List Char) (ci : Bool) (q : Pos) : Option Pos :=
  match s, q.2 with
  | [], _ => some q
  | c :: cs, d :: rest =>
      if (if ci then lowerC d == lowerC c else d == c) then matchLit cs ci (q.1 - 1, rest) else none
  | _ :: _, [] => none

/-- Match one character of a class (`neg` = complement). -/
def matchCls (rs : List (Nat × Nat)) (neg : Bool) (q : Pos) : Option Pos :=
  match q.2 with
  | c :: rest => if inRanges rs c != neg then some (q.1 - 1, rest) else none
  | [] => none

/-- Positions reachable from each start position. `fuel` bounds the nesting of productions
    and the iterations of `*`; running out yields no positions. An empty set of start
    positions is not explored further. -/
def run (g : Grammar) : Nat → Bool → GE → List Pos → List Pos
  | 0, _, _, _ => []
  | f + 1, tok, e, P =>
    if P.isEmpty then [] else
    let withSkip : List Pos → List Pos := fun P =>
      if tok then P else unionPos P (run g f true (.star g.skip) P)
    match e with
    | .eps => P
    | .lit s ci => (withSkip P).filterMap (matchLit s.toList ci)
    | .cls rs => P.filterMap (matchCls rs false)
    | .ncls rs => P.filterMap (matchCls rs true)
    | .nt n => match g.lookup n with
        | none => []
        | some p => if p.terminal then run g f true p.rhs (withSkip P) else run g f tok p.rhs P
    | .seq a b => run g f tok b (run g f tok a P)
    | .alt a b => unionPos (run g f tok a P) (run g f tok b P)
    | .opt a => unionPos P (run g f tok a P)
    | .star a =>
        let step := run g f tok a P
        let new := step.filter (fun q => !P.any (·.1 == q.1))
        if new.isEmpty then P else unionPos P (run g f tok (.star a) new)
    | .plus a => run g f tok (.star a) (run g f tok a P)

/-- The recogniser: does the start symbol, then optional trailing white space, reach the end
    of the input? -/
def recognize (g : Grammar) (fuel : Nat) (s : String) : Bool :=
  let w := s.toList
  let P := run g fuel false (.nt g.start) [(w.length, w)]
  let P := unionPos P (run g fuel true (.star g.skip) P)
  P.any (·.1 == 0)

/-- Recognise a single production (as a terminal, no skipping), for terminal checks. -/
def recognizeAs (g : Grammar) (fuel : Nat) (n : String) (s : String) : Bool :=
  let w := s.toList
  (run g fuel true (.nt n) [(w.length, w)]).any (·.1 == 0)

end Owl2Verify.SemWeb.Full.SparqlRl.Ebnf
