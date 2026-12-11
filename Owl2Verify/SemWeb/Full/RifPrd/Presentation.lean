import Owl2Verify.SemWeb.Full.RifPrd.Syntax

/-!
# RIF-PRD Part 14 (completion pass): the presentation syntax of §9 (informative)

§9 gives an EBNF for a non-normative presentation syntax. It is transcribed here as a PRINTER from
the abstract syntax, one function per production. The printer produces the sequence of TOKENS
(terminal symbols of the EBNF, constant and variable names), so that the document's own
presentation-syntax texts (Example 9.1) can be compared with the abstract syntax of the rules
token by token (checks in `Checks.lean`); `presText` joins the tokens with spaces. (Tokens rather
than one string: kernel evaluation of long `String` values is too costly.)

Limits (stated also in the coverage file):
* Only printing; no parser or recogniser for the EBNF.
* Constants are printed by a PARAMETER `showC` (the forms '"' UNICODESTRING '"^^' SYMSPACE and
  CONSTSHORT, CURIEs and ANGLEBRACKIRI are defined in [RIF-DTB]); variable names by `showV`
  (printed after the token '?'); IRIs of imports by `showIri` (between '<' and '>'); integers
  (priorities) by `showInt`.
* IRIMETA annotations, `Base` and `Prefix` have no counterpart in the abstract syntax and are not
  printed.
* Negation is printed with the keyword `Not` (the EBNF allows `Not` or `INeg`).
-/

namespace Owl2Verify.SemWeb.Full.RifPrd

/-- PARAMETERS of the printer. -/
structure PresParams (C : Type) where
  showC : C → String
  showV : Var → String
  showIri : C → String
  showInt : Int → String

section Print
variable {C : Type} (Q : PresParams C)

/-- `'?' Name`. -/
def presVar (x : Var) : List String := ["?", Q.showV x]

mutual
/-- `TERM ::= Const | Var | List | 'External' '(' Expr ')'`, `Expr ::= UNITERM`,
`List ::= 'List' '(' GROUNDTERM* ')'`, `Var ::= '?' Name`. -/
def presTerm : Term C → List String
  | .const c => [Q.showC c]
  | .var x => presVar Q x
  | .list ts => ["List", "("] ++ presTermL ts ++ [")"]
  | .pos f args => ["External", "(", Q.showC f, "("] ++ presTermL args ++ [")", ")"]
/-- Terms of a list, in sequence. -/
def presTermL : List (Term C) → List String
  | [] => []
  | t :: ts => presTerm t ++ presTermL ts
end

/-- `UNITERM ::= Const '(' TERM* ')'` (the EBNF has an unbalanced parenthesis, observation O19). -/
def presUniterm (p : C) (args : List (Term C)) : List String :=
  [Q.showC p, "("] ++ presTermL Q args ++ [")"]

/-- `Frame ::= TERM '[' (TERM '->' TERM)* ']'`. -/
def presFrame (o : Term C) (s : List (Term C × Term C)) : List String :=
  presTerm Q o ++ ["["] ++ (s.map fun kv => presTerm Q kv.1 ++ ["->"] ++ presTerm Q kv.2).flatten ++ ["]"]

/-- `ATOMIC`, `Equal ::= TERM '=' TERM`, `Member ::= TERM '#' TERM`, `Subclass ::= TERM '##' TERM`,
`'External' '(' Atom ')'`. -/
def presAtomic : Atomic C → List String
  | .atom p args => presUniterm Q p args
  | .equal a b => presTerm Q a ++ ["="] ++ presTerm Q b
  | .member a b => presTerm Q a ++ ["#"] ++ presTerm Q b
  | .subclass a b => presTerm Q a ++ ["##"] ++ presTerm Q b
  | .frame o s => presFrame Q o s
  | .external p args => ["External", "("] ++ presUniterm Q p args ++ [")"]

mutual
/-- `FORMULA ::= 'And' '(' FORMULA* ')' | 'Or' '(' FORMULA* ')' | 'Exists' Var+ '(' FORMULA ')' |
ATOMIC | NEGATEDFORMULA | ...`, `NEGATEDFORMULA ::= 'Not' '(' FORMULA ')' | 'INeg' '(' FORMULA ')'`. -/
def presFormula : Formula C → List String
  | .atomic a => presAtomic Q a
  | .and fs => ["And", "("] ++ presFormulaL fs ++ [")"]
  | .or fs => ["Or", "("] ++ presFormulaL fs ++ [")"]
  | .not f => ["Not", "("] ++ presFormula f ++ [")"]
  | .ex xs f => ["Exists"] ++ (xs.map (presVar Q)).flatten ++ ["("] ++ presFormula f ++ [")"]
/-- Formulas of a list, in sequence. -/
def presFormulaL : List (Formula C) → List String
  | [] => []
  | f :: fs => presFormula f ++ presFormulaL fs
end

/-- `ACTION ::= Assert | Retract | Modify | Execute`;
`Assert ::= 'Assert' '(' (Atom | Frame | Member) ')'`,
`Retract ::= 'Retract' '(' ( (Atom | Frame) | TERM | TERM TERM ) ')'`,
`Modify ::= 'Modify' '(' Frame ')'`, `Execute ::= 'Execute' '(' Atom ')'`. -/
def presAction : Action C → List String
  | .assert φ => ["Assert", "("] ++ presAtomic Q φ ++ [")"]
  | .retract φ => ["Retract", "("] ++ presAtomic Q φ ++ [")"]
  | .retractSlot o s => ["Retract", "("] ++ presTerm Q o ++ presTerm Q s ++ [")"]
  | .retractObj t => ["Retract", "("] ++ presTerm Q t ++ [")"]
  | .modify φ => ["Modify", "("] ++ presAtomic Q φ ++ [")"]
  | .execute p args => ["Execute", "("] ++ presUniterm Q p args ++ [")"]

/-- `ACTION_BLOCK ::= 'Do (' ('(' Var (Frame | 'New()') ')')* ACTION+ ')' | ...` (always printed
with `Do`). -/
def presActionBlock (b : ActionBlock C) : List String :=
  ["Do", "("] ++
  (b.decls.map fun d => ["("] ++ presVar Q d.1 ++ (match d.2 with
      | .new => ["New", "(", ")"]
      | .frame o s => presFrame Q o s) ++ [")"]).flatten ++
  (b.actions.map (presAction Q)).flatten ++ [")"]

/-- `RULE ::= ('Forall' Var+ (' such that ' FORMULA+)? '(' RULE ')') | CLAUSE`,
`CLAUSE ::= Implies | ACTION_BLOCK`, `Implies ::= 'If' FORMULA 'Then' ACTION_BLOCK`. -/
def presRule : Rule C → List String
  | .uncond a => presActionBlock Q a
  | .cond c a => ["If"] ++ presFormula Q c ++ ["Then"] ++ presActionBlock Q a
  | .forallR vs ps r => ["Forall"] ++ (vs.map (presVar Q)).flatten ++
      (if ps.isEmpty then [] else ["such", "that"] ++ presFormulaL Q ps) ++
      ["("] ++ presRule r ++ [")"]

mutual
/-- `Group ::= 'Group' Strategy? Priority? '(' (RULE | Group)* ')'` (`Strategy ::= Const`,
`Priority ::= Const`; the priority integer is printed by `showInt`). -/
def presSentence : Sentence C → List String
  | .rule r => presRule Q r
  | .group st pr ss => ["Group"] ++ (match st with | some s => [Q.showC s] | none => []) ++
      (match pr with | some i => [Q.showInt i] | none => []) ++
      ["("] ++ presSentenceL ss ++ [")"]
/-- Sentences of a list, in sequence. -/
def presSentenceL : List (Sentence C) → List String
  | [] => []
  | s :: ss => presSentence s ++ presSentenceL ss
end

/-- `Import ::= 'Import' '(' LOCATOR PROFILE? ')'`, `LOCATOR ::= ANGLEBRACKIRI`,
`PROFILE ::= ANGLEBRACKIRI`. -/
def presImport (i : Import C) : List String :=
  ["Import", "(", "<", Q.showIri i.locator, ">"] ++
    (match i.profile with | some p => ["<", Q.showIri p, ">"] | none => []) ++ [")"]

/-- `Document ::= 'Document' '(' Base? Prefix* Import* Group? ')'` (no Base, no Prefix). -/
def presDocument (D : Document C) : List String :=
  ["Document", "("] ++ (D.imports.map (presImport Q)).flatten ++
    (match D.group with | some g => presSentence Q g.toSentence | none => []) ++ [")"]

/-- The text: tokens separated by single spaces. -/
def presText (toks : List String) : String := " ".intercalate toks

end Print

end Owl2Verify.SemWeb.Full.RifPrd
