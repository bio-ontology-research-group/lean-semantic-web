import Owl2Verify.SemWeb.Full.SparqlExpressions.Values
/-
  SPARQL 1.1 Query Language, section 17 (part 2): operand data types (17.1), filter evaluation
  (17.2), effective boolean value (17.2.2), the three-valued error logic, the operator mapping
  table (17.3) and operator extensibility (17.3.1).
  A type error is `none`.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-! ## 17.1 Numeric values -/

/-- The four primitive numeric types, in the order of XPath type promotion. -/
inductive NumKind where
  | int | dec | flt | dbl
  deriving DecidableEq, Repr

def NumKind.rank : NumKind → Nat
  | .int => 0 | .dec => 1 | .flt => 2 | .dbl => 3

/-- A numeric XML Schema typed value.  Derived integer types are `int` (subtype substitution). -/
inductive NumVal (P : Params) where
  | int (n : Int)
  | dec (d : Dec)
  | flt (x : P.Fl)
  | dbl (x : P.Db)

namespace NumVal
variable (P : Params)

def kind : NumVal P → NumKind
  | .int _ => .int | .dec _ => .dec | .flt _ => .flt | .dbl _ => .dbl

/-- XPath numeric type promotion to (at least) kind `k`. -/
def lift (k : NumKind) : NumVal P → NumVal P
  | .int n => match k with
      | .int => .int n
      | .dec => .dec (Dec.ofInt n)
      | .flt => .flt (P.flt.ofInt n)
      | .dbl => .dbl (P.dbl.ofInt n)
  | .dec d => match k with
      | .int => .dec d
      | .dec => .dec d
      | .flt => .flt (P.flt.ofDec d)
      | .dbl => .dbl (P.dbl.ofDec d)
  | .flt x => match k with
      | .dbl => .dbl (P.fltToDbl x)
      | _ => .flt x
  | .dbl x => .dbl x

def maxKind (a b : NumKind) : NumKind := if a.rank ≥ b.rank then a else b

inductive ArithOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

/-- op:numeric-add, -subtract, -multiply, -divide with promotion.  Division of two integers is
xsd:decimal division (17.3 "xsd:decimal if both operands are xsd:integer"); decimal division by zero
and an unrepresentable quotient are errors. -/
def arith (op : ArithOp) (a b : NumVal P) : Option (NumVal P) :=
  let k0 := maxKind a.kind b.kind
  let k := if op == .div && k0 == .int then NumKind.dec else k0
  match lift P k a, lift P k b with
  | .int x, .int y =>
      match op with
      | .add => some (.int (x + y))
      | .sub => some (.int (x - y))
      | .mul => some (.int (x * y))
      | .div => none
  | .dec x, .dec y =>
      match op with
      | .add => some (.dec (Dec.add x y))
      | .sub => some (.dec (Dec.sub x y))
      | .mul => some (.dec (Dec.mul x y))
      | .div => (P.decDiv x y).map NumVal.dec
  | .flt x, .flt y =>
      match op with
      | .add => some (.flt (P.flt.add x y))
      | .sub => some (.flt (P.flt.sub x y))
      | .mul => some (.flt (P.flt.mul x y))
      | .div => some (.flt (P.flt.div x y))
  | .dbl x, .dbl y =>
      match op with
      | .add => some (.dbl (P.dbl.add x y))
      | .sub => some (.dbl (P.dbl.sub x y))
      | .mul => some (.dbl (P.dbl.mul x y))
      | .div => some (.dbl (P.dbl.div x y))
  | _, _ => none

/-- op:numeric-equal -/
def numEq (a b : NumVal P) : Bool :=
  match lift P (maxKind a.kind b.kind) a, lift P (maxKind a.kind b.kind) b with
  | .int x, .int y => x == y
  | .dec x, .dec y => Dec.eq x y
  | .flt x, .flt y => P.flt.eq x y
  | .dbl x, .dbl y => P.dbl.eq x y
  | _, _ => false

/-- op:numeric-less-than -/
def numLt (a b : NumVal P) : Bool :=
  match lift P (maxKind a.kind b.kind) a, lift P (maxKind a.kind b.kind) b with
  | .int x, .int y => decide (x < y)
  | .dec x, .dec y => Dec.lt x y
  | .flt x, .flt y => P.flt.lt x y
  | .dbl x, .dbl y => P.dbl.lt x y
  | _, _ => false

/-- op:numeric-greater-than -/
def numGt (a b : NumVal P) : Bool := numLt P b a

def neg : NumVal P → NumVal P
  | .int n => .int (-n) | .dec d => .dec (Dec.neg d)
  | .flt x => .flt (P.flt.neg x) | .dbl x => .dbl (P.dbl.neg x)

def abs : NumVal P → NumVal P
  | .int n => .int (n.natAbs : Int) | .dec d => .dec (Dec.abs d)
  | .flt x => .flt (P.flt.abs x) | .dbl x => .dbl (P.dbl.abs x)

def floor : NumVal P → NumVal P
  | .int n => .int n | .dec d => .dec (Dec.ofInt (Dec.floorInt d))
  | .flt x => .flt (P.flt.floor x) | .dbl x => .dbl (P.dbl.floor x)

def ceil : NumVal P → NumVal P
  | .int n => .int n | .dec d => .dec (Dec.ofInt (Dec.ceilInt d))
  | .flt x => .flt (P.flt.ceil x) | .dbl x => .dbl (P.dbl.ceil x)

def round : NumVal P → NumVal P
  | .int n => .int n | .dec d => .dec (Dec.ofInt (Dec.roundInt d))
  | .flt x => .flt (P.flt.round x) | .dbl x => .dbl (P.dbl.round x)

/-- EBV of a numeric value: false iff NaN or numerically zero. -/
def isTrue : NumVal P → Bool
  | .int n => n != 0 | .dec d => !Dec.isZero d
  | .flt x => !(P.flt.isNaN x || P.flt.isZero x) | .dbl x => !(P.dbl.isNaN x || P.dbl.isZero x)

/-- Back to an RDF typed literal. -/
def toTerm : NumVal P → Term
  | .int n => .lit (.typed (toString n) xsdInteger)
  | .dec d => .lit (.typed d.lexical xsdDecimal)
  | .flt x => .lit (.typed (P.flt.lex x) xsdFloat)
  | .dbl x => .lit (.typed (P.dbl.lex x) xsdDouble)
end NumVal

/-! ## 17.1 Mapping RDF terms to typed values -/

def inBounds (b : Option Int × Option Int) (v : Int) : Bool :=
  (match b.1 with | some l => decide (l ≤ v) | none => true) &&
  (match b.2 with | some h => decide (v ≤ h) | none => true)

/-- "numeric denotes typed literals with datatypes xsd:integer, xsd:decimal, xsd:float, and
xsd:double", plus the derived integer types; the lexical form must be valid (see isNumeric). -/
def asNum (P : Params) : Term → Option (NumVal P)
  | .lit (.typed lex dt) =>
      match xsdLocal dt with
      | none => none
      | some n =>
        if n == "decimal" then (parseDecimal lex).map NumVal.dec
        else if n == "float" then (P.flt.ofString lex).map NumVal.flt
        else if n == "double" then (P.dbl.ofString lex).map NumVal.dbl
        else match intBounds n with
          | none => none
          | some b => match parseInteger lex with
            | some v => if inBounds b v then some (NumVal.int v) else none
            | none => none
  | _ => none

/-- Datatype IRI of a numeric type (valid or not). -/
def isNumericDatatype (dt : String) : Bool :=
  isIntegerDatatype dt || dt == xsdDecimal || dt == xsdFloat || dt == xsdDouble

def asBool : Term → Option Bool
  | .lit (.typed lex dt) => if dt == xsdBoolean then parseBoolean lex else none
  | _ => none

def asDateTime : Term → Option DateTime
  | .lit (.typed lex dt) => if dt == xsdDateTime then parseDateTime lex else none
  | _ => none

def boolTerm (b : Bool) : Term := .lit (.typed (if b then "true" else "false") xsdBoolean)

/-- Kinds of string literal (17.4.3.1.1): simple literal, plain literal with language tag, or
literal typed xsd:string. -/
inductive StrKind where
  | simple
  | lang (l : String)
  | xsdStr
  deriving DecidableEq, Repr

/-- "string literal": lexical form and kind. -/
def strLit : Term → Option (String × StrKind)
  | .lit (.plain lex none) => some (lex, .simple)
  | .lit (.plain lex (some l)) => some (lex, .lang l)
  | .lit (.typed lex dt) => if dt == xsdString then some (lex, .xsdStr) else none
  | _ => none

/-- Build a string literal of a given kind. -/
def StrKind.mkTerm : StrKind → String → Term
  | .simple, s => .lit (.plain s none)
  | .lang l, s => .lit (.plain s (some l))
  | .xsdStr, s => .lit (.typed s xsdString)

/-! ## 17.2 Filter evaluation: effective boolean value, three-valued logic -/

/-- 17.2.2 Effective Boolean Value. -/
def ebv (P : Params) : Term → Option Bool
  | .lit (.typed lex dt) =>
      if dt == xsdBoolean then
        (match parseBoolean lex with | some b => some b | none => some false)
      else if isNumericDatatype dt then
        (match asNum P (.lit (.typed lex dt)) with | some n => some (NumVal.isTrue P n) | none => some false)
      else if dt == xsdString then some (!lex.isEmpty)
      else none
  | .lit (.plain lex _) => some (!lex.isEmpty)
  | _ => none

/-- EBV lifted to evaluation results: an error stays an error. -/
def ebvOpt (P : Params) (t : Option Term) : Option Bool := t.bind (ebv P)

/-- "A logical-or that encounters an error on only one branch will return TRUE if the other branch
is TRUE and an error if the other branch is FALSE." (`none` = error) -/
def lor : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- "A logical-and that encounters an error on only one branch will return an error if the other
branch is TRUE and FALSE if the other branch is FALSE." -/
def land : Option Bool → Option Bool → Option Bool
  | some false, _ => some false
  | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- The truth table of 17.2 as data: A, B, A || B, A && B (T = some true, F = some false,
E = none). -/
def truthTable : List (Option Bool × Option Bool × Option Bool × Option Bool) :=
  [ (some true, some true, some true, some true),
    (some true, some false, some true, some false),
    (some false, some true, some true, some false),
    (some false, some false, some false, some false),
    (some true, none, some true, none),
    (none, some true, some true, none),
    (some false, none, none, some false),
    (none, some false, none, some false),
    (none, none, none, none) ]

/-! ## 17.3 Operator mapping -/

/-- The operators of the SPARQL grammar listed in the table of 17.3. -/
inductive Operator where
  | not | uplus | uminus | or | and | eq | ne | lt | gt | le | ge | mul | div | add | sub
  deriving DecidableEq, Repr

/-- Operand types of the table ("xsd:boolean (EBV)" is `booleanEBV`, "xsd:string" is `stringT`,
"xsd:boolean" is `booleanT`, "xsd:dateTime" is `dateTimeT`). -/
inductive OperandType where
  | numeric | simpleLiteral | stringT | booleanT | booleanEBV | dateTimeT | rdfTerm
  deriving DecidableEq, Repr

/-- Result types of the table. -/
inductive ResultType where
  | boolean
  | numeric
  /-- "numeric; but xsd:decimal if both operands are xsd:integer" -/
  | numericDecimalIfIntegers
  deriving DecidableEq, Repr

/-- "fn:compare" on codepoint collation (http://www.w3.org/2005/xpath-functions/collation/codepoint). -/
def cmpList : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      if a.toNat < b.toNat then .lt else if b.toNat < a.toNat then .gt else cmpList as bs

def fnCompare (a b : String) : Int :=
  match cmpList a.toList b.toList with
  | .lt => -1 | .eq => 0 | .gt => 1

/-- The "Function" column of the table, as an expression over the operands `A` and `B`. -/
inductive OpFn where
  | argA
  | argB
  /-- fn:not -/
  | fnNot (f : OpFn)
  | logicalOr (f g : OpFn)
  | logicalAnd (f g : OpFn)
  | numericUnaryPlus
  | numericUnaryMinus
  | numericEqual
  | numericLessThan
  | numericGreaterThan
  | numericAdd
  | numericSubtract
  | numericMultiply
  | numericDivide
  | booleanEqual
  | booleanLessThan
  | booleanGreaterThan
  | dateTimeEqual
  | dateTimeLessThan
  | dateTimeGreaterThan
  /-- op:numeric-equal(fn:compare(A, B), k) or, with `viaSTR`, op:numeric-equal(fn:compare(STR(A), STR(B)), k) -/
  | compareIs (viaSTR : Bool) (k : Int)
  | rdftermEqual

/-- One row of the operator mapping table. -/
structure OpRow where
  op : Operator
  tA : OperandType
  tB : Option OperandType
  fn : OpFn
  result : ResultType

/-- The table of 17.3, row by row in document order ("the upper-most viable candidate is the most
specific"). -/
def operatorTable : List OpRow :=
  open Operator OperandType OpFn in
  [ -- XQuery unary operators
    ⟨not, booleanEBV, none, fnNot argA, .boolean⟩,
    ⟨uplus, numeric, none, numericUnaryPlus, .numeric⟩,
    ⟨uminus, numeric, none, numericUnaryMinus, .numeric⟩,
    -- logical connectives
    ⟨or, booleanEBV, some booleanEBV, logicalOr argA argB, .boolean⟩,
    ⟨and, booleanEBV, some booleanEBV, logicalAnd argA argB, .boolean⟩,
    -- XPath tests: =
    ⟨eq, numeric, some numeric, numericEqual, .boolean⟩,
    ⟨eq, simpleLiteral, some simpleLiteral, compareIs false 0, .boolean⟩,
    ⟨eq, stringT, some stringT, compareIs true 0, .boolean⟩,
    ⟨eq, booleanT, some booleanT, booleanEqual, .boolean⟩,
    ⟨eq, dateTimeT, some dateTimeT, dateTimeEqual, .boolean⟩,
    -- !=
    ⟨ne, numeric, some numeric, fnNot numericEqual, .boolean⟩,
    ⟨ne, simpleLiteral, some simpleLiteral, fnNot (compareIs false 0), .boolean⟩,
    ⟨ne, stringT, some stringT, fnNot (compareIs true 0), .boolean⟩,
    ⟨ne, booleanT, some booleanT, fnNot booleanEqual, .boolean⟩,
    ⟨ne, dateTimeT, some dateTimeT, fnNot dateTimeEqual, .boolean⟩,
    -- <
    ⟨lt, numeric, some numeric, numericLessThan, .boolean⟩,
    ⟨lt, simpleLiteral, some simpleLiteral, compareIs false (-1), .boolean⟩,
    ⟨lt, stringT, some stringT, compareIs true (-1), .boolean⟩,
    ⟨lt, booleanT, some booleanT, booleanLessThan, .boolean⟩,
    ⟨lt, dateTimeT, some dateTimeT, dateTimeLessThan, .boolean⟩,
    -- >
    ⟨gt, numeric, some numeric, numericGreaterThan, .boolean⟩,
    ⟨gt, simpleLiteral, some simpleLiteral, compareIs false 1, .boolean⟩,
    ⟨gt, stringT, some stringT, compareIs true 1, .boolean⟩,
    ⟨gt, booleanT, some booleanT, booleanGreaterThan, .boolean⟩,
    ⟨gt, dateTimeT, some dateTimeT, dateTimeGreaterThan, .boolean⟩,
    -- <=
    ⟨le, numeric, some numeric, logicalOr numericLessThan numericEqual, .boolean⟩,
    ⟨le, simpleLiteral, some simpleLiteral, fnNot (compareIs false 1), .boolean⟩,
    ⟨le, stringT, some stringT, fnNot (compareIs true 1), .boolean⟩,
    ⟨le, booleanT, some booleanT, fnNot booleanGreaterThan, .boolean⟩,
    ⟨le, dateTimeT, some dateTimeT, fnNot dateTimeGreaterThan, .boolean⟩,
    -- >=
    ⟨ge, numeric, some numeric, logicalOr numericGreaterThan numericEqual, .boolean⟩,
    ⟨ge, simpleLiteral, some simpleLiteral, fnNot (compareIs false (-1)), .boolean⟩,
    ⟨ge, stringT, some stringT, fnNot (compareIs true (-1)), .boolean⟩,
    ⟨ge, booleanT, some booleanT, fnNot booleanLessThan, .boolean⟩,
    ⟨ge, dateTimeT, some dateTimeT, fnNot dateTimeLessThan, .boolean⟩,
    -- XPath arithmetic
    ⟨mul, numeric, some numeric, numericMultiply, .numeric⟩,
    ⟨div, numeric, some numeric, numericDivide, .numericDecimalIfIntegers⟩,
    ⟨add, numeric, some numeric, numericAdd, .numeric⟩,
    ⟨sub, numeric, some numeric, numericSubtract, .numeric⟩,
    -- SPARQL tests
    ⟨eq, rdfTerm, some rdfTerm, rdftermEqual, .boolean⟩,
    ⟨ne, rdfTerm, some rdfTerm, fnNot rdftermEqual, .boolean⟩ ]

/-- 17.4.1.7 RDFterm-equal: TRUE for the same RDF term, "a type error if the arguments are both
literal but are not the same RDF term", FALSE otherwise. -/
def rdfTermEqual (a b : Term) : Option Bool :=
  if a = b then some true
  else match a, b with
    | .lit _, .lit _ => none
    | _, _ => some false

/-- Does an operand match an operand type?  A typed literal matches a value type only if its
lexical form is valid. -/
def OperandType.matches (P : Params) : OperandType → Term → Bool
  | .numeric, t => (asNum P t).isSome
  | .simpleLiteral, t => match t with | .lit (.plain _ none) => true | _ => false
  | .stringT, t => match t with | .lit (.typed _ dt) => dt == xsdString | _ => false
  | .booleanT, t => (asBool t).isSome
  | .booleanEBV, _ => true
  | .dateTimeT, t => (asDateTime t).isSome
  | .rdfTerm, _ => true

/-- Interpreter of the "Function" column.  Arguments are evaluation results (`none` = error). -/
def OpFn.eval (P : Params) : OpFn → Option Term → Option Term → Option Term
  | .argA, a, _ => a
  | .argB, _, b => b
  | .fnNot f, a, b => (ebvOpt P (f.eval P a b)).map (fun x => boolTerm (!x))
  | .logicalOr f g, a, b =>
      (lor (ebvOpt P (f.eval P a b)) (ebvOpt P (g.eval P a b))).map boolTerm
  | .logicalAnd f g, a, b =>
      (land (ebvOpt P (f.eval P a b)) (ebvOpt P (g.eval P a b))).map boolTerm
  | .numericUnaryPlus, a, _ => a.bind (asNum P) |>.map (NumVal.toTerm P)
  | .numericUnaryMinus, a, _ => a.bind (asNum P) |>.map (fun n => NumVal.toTerm P (NumVal.neg P n))
  | .numericEqual, some a, some b =>
      match asNum P a, asNum P b with
      | some x, some y => some (boolTerm (NumVal.numEq P x y))
      | _, _ => none
  | .numericLessThan, some a, some b =>
      match asNum P a, asNum P b with
      | some x, some y => some (boolTerm (NumVal.numLt P x y))
      | _, _ => none
  | .numericGreaterThan, some a, some b =>
      match asNum P a, asNum P b with
      | some x, some y => some (boolTerm (NumVal.numGt P x y))
      | _, _ => none
  | .numericAdd, some a, some b => arithT P .add a b
  | .numericSubtract, some a, some b => arithT P .sub a b
  | .numericMultiply, some a, some b => arithT P .mul a b
  | .numericDivide, some a, some b => arithT P .div a b
  | .booleanEqual, some a, some b =>
      match asBool a, asBool b with
      | some x, some y => some (boolTerm (x == y))
      | _, _ => none
  | .booleanLessThan, some a, some b =>
      match asBool a, asBool b with
      | some x, some y => some (boolTerm (!x && y))
      | _, _ => none
  | .booleanGreaterThan, some a, some b =>
      match asBool a, asBool b with
      | some x, some y => some (boolTerm (x && !y))
      | _, _ => none
  | .dateTimeEqual, some a, some b => dtCmpIs P .eq a b
  | .dateTimeLessThan, some a, some b => dtCmpIs P .lt a b
  | .dateTimeGreaterThan, some a, some b => dtCmpIs P .gt a b
  | .compareIs _ k, some a, some b =>
      match strLit a, strLit b with
      | some (x, _), some (y, _) => some (boolTerm (fnCompare x y == k))
      | _, _ => none
  | .rdftermEqual, some a, some b => (rdfTermEqual a b).map boolTerm
  | _, _, _ => none
where
  arithT (P : Params) (op : NumVal.ArithOp) (a b : Term) : Option Term :=
    match asNum P a, asNum P b with
    | some x, some y => (NumVal.arith P op x y).map (NumVal.toTerm P)
    | _, _ => none
  dtCmpIs (P : Params) (o : Ordering) (a b : Term) : Option Term :=
    match asDateTime a, asDateTime b with
    | some x, some y => (P.dtCompare x y).map (fun r => boolTerm (r == o))
    | _, _ => none

/-- The row selected for the operands: the upper-most row whose operator and operand types fit. -/
def selectRow (P : Params) (op : Operator) (a : Term) (b : Option Term) : Option OpRow :=
  operatorTable.find? fun r =>
    r.op == op && r.tA.matches P a &&
      (match r.tB, b with
       | none, none => true
       | some tb, some bt => tb.matches P bt
       | _, _ => false)

/-- Unary operators (`!`, unary `+`, unary `-`).  "Any expression other than logical-or or
logical-and that encounters an error will produce that error." -/
def applyUnary (P : Params) (op : Operator) (a : Option Term) : Option Term :=
  match a with
  | none => none
  | some x => (selectRow P op x none).bind (fun r => r.fn.eval P a none)

/-- Binary operators.  `||` and `&&` use the three-valued logic on the EBVs of their operands
(each possibly an error); all other operators propagate errors from operands. -/
def applyBinary (P : Params) (op : Operator) (a b : Option Term) : Option Term :=
  match op with
  | .or => (operatorTable.find? (·.op == .or)).bind (fun r => r.fn.eval P a b)
  | .and => (operatorTable.find? (·.op == .and)).bind (fun r => r.fn.eval P a b)
  | _ =>
    match a, b with
    | some x, some y => (selectRow P op x (some y)).bind (fun r => r.fn.eval P a b)
    | _, _ => none

/-- Name used to look up extension points for an operator (17.3.1). -/
def Operator.name : Operator → String
  | .not => "!" | .uplus => "+u" | .uminus => "-u" | .or => "||" | .and => "&&" | .eq => "="
  | .ne => "!=" | .lt => "<" | .gt => ">" | .le => "<=" | .ge => ">=" | .mul => "*" | .div => "/"
  | .add => "+" | .sub => "-"

/-- 17.3.1 Operator Extensibility: an extension may add rows, but "no additional operator may yield
a result that replaces any result other than a type error".  Extensions are consulted only when the
operands are not errors and the table yields an error. -/
def applyBinaryExt (P : Params) (op : Operator) (a b : Option Term) : Option Term :=
  match applyBinary P op a b with
  | some v => some v
  | none =>
    match a, b with
    | some x, some y => P.extErr op.name [x, y]
    | _, _ => none

/-- The consequence stated in 17.3.1: the extension never changes a non-error result. -/
theorem applyBinaryExt_conservative (P : Params) (op : Operator) (a b : Option Term) (v : Term)
    (h : applyBinary P op a b = some v) : applyBinaryExt P op a b = some v := by
  simp [applyBinaryExt, h]

end Owl2Verify.SemWeb.Full.SparqlExpressions
