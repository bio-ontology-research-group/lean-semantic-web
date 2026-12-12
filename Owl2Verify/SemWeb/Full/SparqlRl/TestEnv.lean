import Owl2Verify.SemWeb.Full.SparqlRl.Process
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.TestEnv

  A small instance of the SPARQL parameters, used only to run the document's examples and the
  test-suite cases: numbers are `xsd:integer` / `xsd:decimal` literals read as exact decimals
  (`value = n / 10^e`); the comparison and arithmetic operators, `sameTerm`, the cast
  `xsd:integer(...)`, the effective boolean value and SUM / MIN / MAX are implemented for
  these. Every other function is an error. This instance is not part of the specification.

  In the examples, IRIs are written as the strings of their prefixed names (`":db"` stands for
  `<http://example/db>`, `"rdf:type"` for `rdf:type`): IRIs are opaque strings in the model.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.TestEnv
open Owl2Verify.SemWeb.Full.SparqlRl

/-! ## Exact decimals -/

def digitVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Unsigned decimal numeral: value and number of fraction digits. -/
def parseU : List Char → Nat → Option Nat → Option (Nat × Nat)
  | [], acc, frac => some (acc, frac.getD 0)
  | '.' :: cs, acc, none => parseU cs acc (some 0)
  | c :: cs, acc, frac => match digitVal c with
      | some d => parseU cs (acc * 10 + d) (frac.map (· + 1))
      | none => none

def parseDec : List Char → Option (Int × Nat)
  | '-' :: cs => (parseU cs 0 none).map (fun p => (-(p.1 : Int), p.2))
  | '+' :: cs => (parseU cs 0 none).map (fun p => ((p.1 : Int), p.2))
  | cs => (parseU cs 0 none).map (fun p => ((p.1 : Int), p.2))

/-- Numeric value of a term (integer or decimal literal). -/
def numOf : Term → Option (Int × Nat)
  | .lit l => if l.dt == xsd "integer" || l.dt == xsd "decimal" then parseDec l.lex.toList else none
  | _ => none

def isInt : Term → Bool
  | .lit l => l.dt == xsd "integer"
  | _ => false

def scaleTo (a : Int × Nat) (e : Nat) : Int := a.1 * (10 ^ (e - a.2) : Nat)

def cmp (a b : Int × Nat) : Ordering :=
  let e := max a.2 b.2
  compare (scaleTo a e) (scaleTo b e)

def padLeft (s : String) (n : Nat) : String :=
  String.ofList (List.replicate (n - s.length) '0') ++ s

/-- Lexical form of `n / 10^e`. -/
def fmtDec (n : Int) (e : Nat) : String :=
  if e = 0 then toString n ++ ".0" else
  let a := n.natAbs
  let s := padLeft (toString a) (e + 1)
  let k := s.length - e
  (if n < 0 then "-" else "") ++ String.ofList (s.toList.take k) ++ "." ++
    String.ofList (s.toList.drop k)

def decLit (n : Int) (e : Nat) : Term := .lit { lex := fmtDec n e, dt := xsd "decimal" }

def boolLit (b : Bool) : Term := .lit { lex := if b then "true" else "false", dt := xsd "boolean" }

/-- Arithmetic with SPARQL's type promotion between integer and decimal. -/
def arith (op : Op) (x y : Term) : Option Term := do
  let a ← numOf x
  let b ← numOf y
  let e := max a.2 b.2
  let (av, bv) := (scaleTo a e, scaleTo b e)
  let bothInt := isInt x && isInt y
  match op with
  | .add => pure (if bothInt then intLit (av + bv) else decLit (av + bv) e)
  | .sub => pure (if bothInt then intLit (av - bv) else decLit (av - bv) e)
  | .mul => pure (if bothInt then intLit (a.1 * b.1) else decLit (a.1 * b.1) (a.2 + b.2))
  | .div =>
      if bv = 0 then none   -- division by zero is an error
      else
        -- six fraction digits, exact for the examples used here
        let q := (av * 1000000) / bv
        pure (decLit q 6)
  | _ => none

def cmpOp (op : Op) (x y : Term) : Option Term :=
  match numOf x, numOf y with
  | some a, some b =>
      let c := cmp a b
      match op with
      | .lt => some (boolLit (c == .lt))
      | .gt => some (boolLit (c == .gt))
      | .le => some (boolLit (c != .gt))
      | .ge => some (boolLit (c != .lt))
      | .eq => some (boolLit (c == .eq))
      | .ne => some (boolLit (c != .eq))
      | _ => none
  | _, _ => match op with
      | .eq => some (boolLit (x == y))
      | .ne => some (boolLit (x != y))
      | _ => none

/-- `xsd:integer(x)`: truncation of a number. -/
def castInt (x : Term) : Option Term := do
  let a ← numOf x
  pure (intLit (a.1 / ((10 ^ a.2 : Nat) : Int)))

def tApply (op : Op) (args : List Term) (_μ : Solution) : Option Term :=
  match op, args with
  | .lt, [x, y] | .gt, [x, y] | .le, [x, y] | .ge, [x, y] | .eq, [x, y] | .ne, [x, y] =>
      cmpOp op x y
  | .add, [x, y] | .sub, [x, y] | .mul, [x, y] | .div, [x, y] => arith op x y
  | .builtin .sameTerm, [x, y] => some (boolLit (x == y))
  | .func f, [x] => if f == xsd "integer" then castInt x else none
  | .not, [x] => match x with
      | .lit l => if l.dt == xsd "boolean" then some (boolLit (l.lex != "true")) else none
      | _ => none
  | _, _ => none

def tEbv : Term → Option Bool
  | .lit l =>
      if l.dt == xsd "boolean" then some (l.lex == "true")
      else if l.dt == xsd "string" then some (l.lex != "")
      else match numOf (.lit l) with
        | some a => some (a.1 != 0)
        | none => none
  | _ => none

def sumAll : List (Option Term) → Option Term → Option Term
  | [], acc => acc
  | x :: xs, acc => match x, acc with
      | some x, some a => sumAll xs (arith .add a x)
      | _, _ => none

def extreme (better : Ordering) : List (Option Term) → Option Term
  | [] => none
  | [x] => x
  | x :: xs => match x, extreme better xs with
      | some x, some y => match numOf x, numOf y with
          | some a, some b => if cmp a b == better then some x else some y
          | _, _ => none
      | _, _ => none

def tEnv : Env where
  apply := tApply
  ebv := tEbv
  boolLit := boolLit
  setMin := extreme .lt
  setMax := extreme .gt
  setSum := fun M => sumAll M (some (intLit 0))

/-- The instance meets the hypotheses of `Env.WF` (it never looks at the solution mapping). -/
theorem tEnv_wf : tEnv.WF := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩

/-- No import support. -/
def noImports : ImportEnv := ⟨.none, fun _ => none⟩

/-! ## Notation for the examples -/

def I (s : String) : Term := .iri s
def P (s : String) : PTerm := .iri s
def V (s : String) : PTerm := .var s
def B (s : String) : PTerm := .bnode (.label s)
def tp (s p o : PTerm) : TriplePattern := ⟨s, p, o⟩
def T (s p o : PTerm) : RuleElement := .tp ⟨s, p, o⟩
def tr (s p o : String) : Triple := ⟨.iri s, .iri p, .iri o⟩
def trL (s p : String) (o : Term) : Triple := ⟨.iri s, .iri p, o⟩
def dec (s : String) : Term := .lit { lex := s, dt := xsd "decimal" }
def int (n : Int) : Term := intLit n
def PL (t : Term) : PTerm := PTerm.ofTerm t
def EV (s : String) : Expr := .var s
def EL (t : Term) : Expr := .term t
def bin (op : Op) (a b : Expr) : Expr := .app op (.cons a (.cons b .nil))
def rule (head : List TriplePattern) (body : List RuleElement) : Rule :=
  { head := head, body := body }
def ruleG (head : List TriplePattern) (body : List RuleElement) : Rule :=
  { head := head, body := body, evalground := true }
def count (v : Var) : AggAssign := ⟨v, ⟨.COUNT, .star, false⟩⟩

/-- Set equality of graphs. -/
def sameSet (A B : Graph) : Bool := A.all (B.contains ·) && B.all (A.contains ·)

/-- `infer` with no import support, fuel 40, compared with an expected graph as a set. -/
def inferIs (G0 : Graph) (rs : RuleSet) (expected : Graph) : Bool :=
  match infer tEnv noImports 40 none G0 rs with
  | .ok GI => sameSet GI expected
  | .error _ => false

end Owl2Verify.SemWeb.Full.SparqlRl.TestEnv
