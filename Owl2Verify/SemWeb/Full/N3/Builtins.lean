import Owl2Verify.SemWeb.Full.N3.Mapping

/-!
# Notation3 Builtin Functions (W3C N3 CG Final Report, 3 June 2026)

Secondary document (https://w3c.github.io/N3/spec/builtins, saved copy
`src/builtins-cg.html`).  Sections 1-3 (namespaces, argument modes, argument domains, the
builtin theory box) and the individual builtins of section 4 that need no access to the
reasoner.  The builtins that do (`log:collectAllIn`, `log:forAllIn`, `log:includes`,
`log:notIncludes`, `log:conclusion`) are in `Reasoning.lean`.

Reading of section 3.1 "Builtin theory box": a builtin is a function from the builtin
statement's subject and object (after the current substitution, possibly containing variables)
to the list of matching theory-box statements `(s', o')`, "taking into account options for
datatype casting, promotion, or substitution"; the statement is true when the list is not
empty, and each element instantiates the statement.  The argument modes (section 2.1) are
checked first: "In case these constraints are not met, the builtin statement will evaluate to
false."

Parameters (`BParams`): floating point arithmetic and the transcendental functions (xsd:float,
xsd:double), regular expressions ("perl, python style"), Unicode case folding, C `sprintf`
formatting, SHA-1, dereferencing IRIs, the skolem function of a reasoning run.
-/

namespace Owl2Verify.SemWeb.Full.N3

/-! ## 1. Builtin namespaces -/

def cryptoNS : String := "http://www.w3.org/2000/10/swap/crypto#"
def listNS : String := "http://www.w3.org/2000/10/swap/list#"
def mathNS : String := "http://www.w3.org/2000/10/swap/math#"
def stringNS : String := "http://www.w3.org/2000/10/swap/string#"
def timeNS : String := "http://www.w3.org/2000/10/swap/time#"

/-- "Builtins are denoted by a controlled IRI defined in one of the core builtin namespaces". -/
def builtinNamespaces : List String := [cryptoNS, listNS, logNS, mathNS, stringNS, timeNS]

/-! ## 2.1 Argument modes -/

/-- "++: input argument (bound, fully grounded); +: input argument (bound, possibly not fully
grounded); -: output argument (bounded or not bounded); --: output argument (not bounded); ?:
either providing input or accepting output, or both." -/
inductive Mode where
  | inGround | inBound | out | outUnbound | either
  deriving DecidableEq, Repr

/-- A term contains no variable at all. -/
def Term.varFree (t : Term) : Bool := t.fv.isEmpty && match t with
  | .var _ => false
  | _ => true

/-- Whether an argument value satisfies its mode ("bound" = not a variable). -/
def Mode.ok : Mode → Term → Bool
  | .inGround, t => t.varFree
  | .inBound, t => !(match t with | .var _ => true | _ => false)
  | .out, _ => true
  | .outUnbound, t => match t with | .var _ => true | _ => false
  | .either, _ => true

/-- An argument of a schema: its mode, the `[*]` modifier ("can have multiple solutions") and
its domain datatype, if any. -/
structure ArgSpec where
  mode : Mode
  multi : Bool := false
  domain : Option String := none
  deriving Repr

/-- The shape of a subject or object: a single argument, a list with one spec per position
(`( $s.1 $s.2 )`), or a list of any length (`( $s.i )`), each with the mode of the whole. -/
inductive ArgShape where
  | single (a : ArgSpec)
  | fixed (whole : Mode) (elems : List ArgSpec)
  | many (whole : Mode) (elem : ArgSpec)
  deriving Repr

/-- A "Schema" line of section 4. -/
structure Schema where
  iri : String
  subj : ArgShape
  obj : ArgShape
  deriving Repr

def ArgSpec.ok (a : ArgSpec) (t : Term) : Bool := a.mode.ok t

def ArgShape.ok : ArgShape → Term → Bool
  | .single a, t => a.ok t
  | .fixed m es, t => m.ok t && (match t with
      | .list xs => decide (xs.length = es.length) && (es.zip xs).all fun (a, x) => a.ok x
      | .var _ => true
      | _ => true)
  | .many m e, t => m.ok t && (match t with
      | .list xs => xs.all e.ok
      | _ => true)

/-- The modes of the statement are met. -/
def Schema.modesOk (sc : Schema) (s o : Term) : Bool := sc.subj.ok s && sc.obj.ok o

/-! ## 2.2 Argument domains: numbers -/

/-- Rational numbers (unnormalised; `den > 0` for values built here). -/
structure Q where
  num : Int
  den : Nat
  deriving DecidableEq, Repr

namespace Q
def ofInt (i : Int) : Q := ⟨i, 1⟩
def add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def neg (a : Q) : Q := ⟨-a.num, a.den⟩
def sub (a b : Q) : Q := add a (neg b)
def mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def div (a b : Q) : Option Q :=
  if b.num = 0 then none
  else if b.num > 0 then some ⟨a.num * b.den, a.den * b.num.toNat⟩
  else some ⟨-(a.num * b.den), a.den * (-b.num).toNat⟩
def eqv (a b : Q) : Bool := a.num * b.den == b.num * a.den
def lt (a b : Q) : Bool := decide (a.num * b.den < b.num * a.den)
def abs (a : Q) : Q := ⟨if a.num < 0 then -a.num else a.num, a.den⟩
def isInt (a : Q) : Bool := a.den != 0 && a.num % (a.den : Int) == 0
def toInt (a : Q) : Int := a.num / (a.den : Int)
end Q

/-- The numeric datatypes in the promotion order of section 2.2.1: "(xs:integer, xs:decimal,
xs:float, xs:double)". -/
inductive NumType where
  | integer | decimal | float | double
  deriving DecidableEq, Repr, Ord

def NumType.rank : NumType → Nat
  | .integer => 0 | .decimal => 1 | .float => 2 | .double => 3

def NumType.iri : NumType → String
  | .integer => xsdInteger | .decimal => xsdDecimal
  | .float => xsdNS ++ "float" | .double => xsdDouble

/-- Datatypes derived from `xs:integer` and `xs:decimal` (XML Schema Part 2), promoted to their
base ("A numeric value datatype that is derived from the domain datatype can be promoted to the
latter"). -/
def integerDerived : List String :=
  ["nonPositiveInteger", "negativeInteger", "long", "int", "short", "byte", "nonNegativeInteger",
   "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte", "positiveInteger"].map (xsdNS ++ ·)

def NumType.ofIri (d : String) : Option NumType :=
  if d = xsdInteger || integerDerived.contains d then some .integer
  else if d = xsdDecimal then some .decimal
  else if d = xsdNS ++ "float" then some .float
  else if d = xsdDouble then some .double
  else none

/-- What section 2.2 delegates to XML Schema / XPath for floating point: a type of values with
lexical mapping, the operations and the functions used by the math builtins. -/
structure FloatOps where
  F : Type
  ofLex : String → Option F
  toLex : F → String
  ofQ : Q → F
  add : F → F → F
  sub : F → F → F
  mul : F → F → F
  div : F → F → Option F
  neg : F → F
  abs : F → F
  lt : F → F → Bool
  eq : F → F → Bool
  pow : F → F → Option F
  log : F → F → Option F
  sin : F → F
  cos : F → F
  tan : F → F
  asin : F → Option F
  acos : F → Option F
  atan : F → F
  sinh : F → F
  cosh : F → F
  tanh : F → F
  asinh : F → F
  acosh : F → Option F
  atanh : F → Option F
  degrees : F → F
  round : F → Option Int

/-- Lexical value of `xs:integer`: `[+-]?[0-9]+`. -/
def parseInt (s : String) : Option Int :=
  let cs := s.toList
  let (neg, ds) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  if ds.isEmpty || !ds.all Char.isDigit then none
  else
    let n : Nat := ds.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
    some (if neg then -(n : Int) else n)

/-- Lexical value of `xs:decimal`: `[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)`. -/
def parseDecimal (s : String) : Option Q :=
  let cs := s.toList
  let (neg, r) := match cs with
    | '-' :: r => (true, r)
    | '+' :: r => (false, r)
    | r => (false, r)
  let ip := r.takeWhile (· ≠ '.')
  let fp := (r.dropWhile (· ≠ '.')).drop 1
  let hasDot := r.contains '.'
  if (ip.isEmpty && fp.isEmpty) || !ip.all Char.isDigit || !fp.all Char.isDigit ||
     (hasDot && false) then none
  else
    let digits := ip ++ fp
    let n : Nat := digits.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0
    some ⟨if neg then -(n : Int) else n, 10 ^ fp.length⟩

/-- A numeric value of one of the four types. -/
inductive NumVal (FO : FloatOps) where
  | exact (ty : NumType) (q : Q)     -- integer or decimal
  | flt (ty : NumType) (f : FO.F)    -- float or double

def NumVal.ty {FO : FloatOps} : NumVal FO → NumType
  | .exact t _ => t
  | .flt t _ => t

/-- Read a literal as a number of the given datatype. -/
def numOfLit (FO : FloatOps) (l : Literal) : Option (NumVal FO) :=
  match NumType.ofIri l.dt with
  | some .integer => (parseInt l.lex).map fun i => .exact .integer (Q.ofInt i)
  | some .decimal => (parseDecimal l.lex).map fun q => .exact .decimal q
  | some .float => (FO.ofLex l.lex).map fun f => .flt .float f
  | some .double => (FO.ofLex l.lex).map fun f => .flt .double f
  | none => none

def numOfTerm (FO : FloatOps) : Term → Option (NumVal FO)
  | .lit l => numOfLit FO l
  | _ => none

/-- Promotion to a higher type of the list (section 2.2.1): integer to decimal (derivation),
decimal to float or double, float to double. -/
def NumVal.promote {FO : FloatOps} (target : NumType) : NumVal FO → NumVal FO
  | .exact t q => if target.rank ≤ 1 then .exact (if target.rank ≤ t.rank then t else target) q
                  else .flt target (FO.ofQ q)
  | .flt _ f => .flt (if target = .double then .double else target) f

/-- "the builtin can only be applied if all value datatypes can be promoted into a common
numeric datatype in the ordered list (xs:integer, xs:decimal, xs:float, xs:double)": the
common type is the highest type among the values. -/
def commonType {FO : FloatOps} (vs : List (NumVal FO)) : NumType :=
  vs.foldl (fun acc v => if acc.rank < v.ty.rank then v.ty else acc) .integer

/-- Canonical decimal lexical form of a rational with a finite decimal expansion (XML Schema
1.1 canonical mapping: integers without a decimal point, otherwise no trailing zeros); `none`
if the expansion does not terminate within 64 digits. -/
def decimalLex (q : Q) : Option String :=
  if q.den = 0 then none
  else
    let neg := q.num < 0
    let n : Nat := q.num.natAbs
    match (List.range 65).find? (fun k => (n * 10 ^ k) % q.den == 0) with
    | none => none
    | some k =>
      let m : Nat := n * 10 ^ k / q.den
      let ds := (toString m).toList
      let ds := List.replicate (k + 1 - min (k + 1) ds.length) '0' ++ ds
      let ip := ds.take (ds.length - k)
      let fp := ds.drop (ds.length - k)
      let body := if k = 0 then String.ofList ip else String.ofList ip ++ "." ++ String.ofList fp
      some ((if neg && n ≠ 0 then "-" else "") ++ body)

/-- Output literal of a numeric value. -/
def NumVal.toTerm {FO : FloatOps} : NumVal FO → Option Term
  | .exact .integer q => if q.isInt then some (.lit ⟨toString q.toInt, xsdInteger, none⟩) else
      (decimalLex q).map fun s => .lit ⟨s, xsdDecimal, none⟩
  | .exact _ q => (decimalLex q).map fun s => .lit ⟨s, xsdDecimal, none⟩
  | .flt t f => some (.lit ⟨FO.toLex f, t.iri, none⟩)

/-- Lift a binary operation: exact arithmetic on integers/decimals, the parameter on
floats/doubles; the result has the common type ("numeric type substitution"). -/
def numBin {FO : FloatOps} (fq : Q → Q → Option Q) (ff : FO.F → FO.F → Option FO.F)
    (a b : NumVal FO) : Option (NumVal FO) :=
  let t := commonType [a, b]
  match a.promote t, b.promote t with
  | .exact _ x, .exact _ y => (fq x y).map (.exact t)
  | .flt _ x, .flt _ y => (ff x y).map (.flt t)
  | _, _ => none

def numCmp {FO : FloatOps} (fq : Q → Q → Bool) (ff : FO.F → FO.F → Bool) (a b : NumVal FO) : Bool :=
  let t := commonType [a, b]
  match a.promote t, b.promote t with
  | .exact _ x, .exact _ y => fq x y
  | .flt _ x, .flt _ y => ff x y
  | _, _ => false

/-! ## 2.2.2 Strings -/

/-- "A literal will be considered a "string" when it has an xs:string datatype, a
rdf:langString datatype due to the presence of a language tag, or when it lacks a datatype."
"Casting to string: if an input value is an IRI, or any kind of literal ... the value will be
cast to a string" (here: the IRI text, or the lexical form; XPath canonicalisation of
non-string literals is not applied, simplified). -/
def strOf : Term → Option String
  | .lit l => some l.lex
  | .iri i => some i
  | _ => none

def strLit (s : String) : Term := .lit ⟨s, xsdString, none⟩

/-- Unicode code order on strings: lexicographic order of code point sequences. -/
def cpLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else cpLt as bs

def strLt (a b : String) : Bool := cpLt (a.toList.map Char.toNat) (b.toList.map Char.toNat)

def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

def containsL (s sub : List Char) : Bool :=
  (List.range (s.length + 1)).any fun i => isPrefixL sub (s.drop i)

/-- Literal replacement of all non-overlapping occurrences, left to right; fuel = length. -/
def replaceAllL (sub rep : List Char) : Nat → List Char → List Char
  | 0, s => s
  | n + 1, s =>
      if sub.isEmpty then s
      else if isPrefixL sub s then rep ++ replaceAllL sub rep n (s.drop sub.length)
      else match s with
        | [] => []
        | c :: r => c :: replaceAllL sub rep n r

/-! ## xsd:dateTime components (section 4.6) -/

/-- Components of an `xsd:dateTime` lexical form
`-?yyyy-mm-ddThh:mm:ss(.s+)?(Z|(+|-)hh:mm)?`. -/
structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  tz : String
  deriving DecidableEq, Repr

def digitsVal (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all Char.isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)

def parseDateTime (s : String) : Option DateTime := do
  let cs := s.toList
  let (neg, cs) := match cs with | '-' :: r => (true, r) | r => (false, r)
  let y := cs.takeWhile (· ≠ '-')
  let r := (cs.dropWhile (· ≠ '-')).drop 1
  let yv ← digitsVal y
  if y.length < 4 then none
  let mo ← digitsVal (r.take 2)
  let r := r.drop 2
  if r.head? ≠ some '-' then none
  let d ← digitsVal ((r.drop 1).take 2)
  let r := r.drop 3
  if r.head? ≠ some 'T' then none
  let h ← digitsVal ((r.drop 1).take 2)
  let r := r.drop 3
  if r.head? ≠ some ':' then none
  let mi ← digitsVal ((r.drop 1).take 2)
  let r := r.drop 3
  if r.head? ≠ some ':' then none
  let se ← digitsVal ((r.drop 1).take 2)
  let r := r.drop 3
  let r := if r.head? = some '.' then (r.drop 1).dropWhile Char.isDigit else r
  if !(r.isEmpty || r = ['Z'] || ((r.head? = some '+' || r.head? = some '-') && r.length = 6)) then none
  if mo < 1 || mo > 12 || d < 1 || d > 31 || h > 24 || mi > 59 || se > 60 then none
  pure ⟨if neg then -(yv : Int) else yv, mo, d, h, mi, se, String.ofList r⟩

/-! ## Parameters -/

/-- Everything the builtins report delegates. -/
structure BParams where
  fo : FloatOps
  /-- Regular expression matching "perl, python style": `matches s re`. -/
  reMatches : String → String → Bool
  /-- "the first matching group when matching $s.2 as a regular expression against $s.1". -/
  reFirstGroup : String → String → Option String
  /-- Regular-expression replacement (as the `string:replace` example uses). -/
  reReplace : String → String → String → String
  /-- Case folding for the "ignoring case" builtins. -/
  caseFold : String → String
  /-- C `sprintf` with string arguments. -/
  sprintf : String → List String → Option String
  /-- SHA-1, as lowercase hexadecimal. -/
  sha1 : String → String
  /-- Dereferencing an IRI (`log:content`, `log:semantics`). -/
  deref : String → Option String
  /-- Error message of a failed dereference (`log:semanticsOrError`). -/
  derefError : String → String
  /-- "a skolem function ... for one reasoning run, the same subject will always result in the
  same skolem IRI". -/
  skolem : Term → String
  /-- IRI resolution and base for parsing (`log:parsedAsN3`, `log:semantics`). -/
  mp : MapParams

/-! ## 3.1 The theory box reading -/

/-- A builtin: subject and object (possibly with variables) to the matching theory-box
statements. -/
abbrev Builtin := Term → Term → List (Term × Term)

def isVar : Term → Bool
  | .var _ => true
  | _ => false

/-- The literal's numeric value, with casting from a string ("Casting from string: if an input
value has an xs:string datatype that does not match the domain, it may be possible to cast the
string to the domain datatype"; tried as integer, decimal, double in that order, simplified). -/
def numArg (FO : FloatOps) : Term → Option (NumVal FO)
  | .lit l =>
      match numOfLit FO l with
      | some v => some v
      | none =>
        if l.dt = xsdString then
          match parseInt l.lex with
          | some i => some (.exact .integer (Q.ofInt i))
          | none => match parseDecimal l.lex with
            | some q => some (.exact .decimal q)
            | none => (FO.ofLex l.lex).map (.flt .double)
        else none
  | _ => none

def intLit (i : Int) : Term := .lit ⟨toString i, xsdInteger, none⟩

/-- All ways to cut a list into `k` consecutive pieces. -/
def splits {α : Type} : Nat → List α → List (List (List α))
  | 0, [] => [[]]
  | 0, _ :: _ => []
  | k + 1, l => (List.range (l.length + 1)).flatMap fun i =>
      (splits k (l.drop i)).map fun rest => l.take i :: rest

mutual
/-- One-sided matching of a pattern against a value, ignoring repeated variables (the reasoner
unifies afterwards); prunes the candidate theory-box statements. -/
def matchesPat : Term → Term → Bool
  | .var _, _ => true
  | .list xs, .list ys => matchesPatL xs ys
  | p, v => p == v
def matchesPatL : List Term → List Term → Bool
  | [], [] => true
  | x :: xs, y :: ys => matchesPat x y && matchesPatL xs ys
  | _, _ => false
end

/-! ## 4.1 crypto -/

/-- `crypto:sha`: "true if and only if $o is the SHA-1 hash of $s"; `$s+ crypto:sha $o-`. -/
def bCryptoSha (B : BParams) : Builtin := fun s _ =>
  match strOf s with
  | some x => [(s, strLit (B.sha1 x))]
  | none => []

/-! ## 4.2 list -/

/-- `list:append`: "$o is the concatenation of all lists $s.i"; `( $s.i?[*] )+ list:append $o?`.
Forward when every `$s.i` is a list; otherwise every cut of `$o` into as many pieces. -/
def bListAppend : Builtin := fun s o =>
  match s with
  | .list parts =>
      let lists := parts.filterMap fun p => match p with | .list xs => some xs | _ => none
      if lists.length = parts.length then [(s, .list lists.flatten)]
      else match o with
        | .list ys =>
            (splits parts.length ys).filterMap fun cut =>
              let cand := cut.map Term.list
              if matchesPatL parts cand then some (.list cand, o) else none
        | _ => []
  | _ => []

/-- `list:first`: "$s is a list and $o is the first member of that list". -/
def bListFirst : Builtin := fun s _ =>
  match s with
  | .list (x :: _) => [(s, x)]
  | _ => []

/-- `list:last`. -/
def bListLast : Builtin := fun s _ =>
  match s with
  | .list xs => match xs.getLast? with | some x => [(s, x)] | none => []
  | _ => []

/-- `list:in`: "$o is a list and $s is a member of that list"; `$s-[*] list:in $o+`. -/
def bListIn : Builtin := fun _ o =>
  match o with
  | .list xs => xs.map fun x => (x, o)
  | _ => []

/-- `list:iterate`: "$o is a list with two elements: $o.1 is a valid index in list $s (index
starts at 0), and $o.2 is found at that index". -/
def bListIterate : Builtin := fun s _ =>
  match s with
  | .list xs => (xs.zipIdx).map fun (x, i) => (s, .list [intLit i, x])
  | _ => []

/-- `list:length`. -/
def bListLength : Builtin := fun s _ =>
  match s with
  | .list xs => [(s, intLit xs.length)]
  | _ => []

/-- `list:member`: "$s is a list and $o is a member of that list"; `$s+ list:member $o-[*]`. -/
def bListMember : Builtin := fun s _ =>
  match s with
  | .list xs => xs.map fun x => (s, x)
  | _ => []

/-- `list:memberAt`: "$s.1 is a list, $s.2 is a valid index in list $s.1, and $o is found at
that index" (from 0). -/
def bListMemberAt : Builtin := fun s _ =>
  match s with
  | .list [.list xs, _] => (xs.zipIdx).map fun (x, i) => (.list [.list xs, intLit i], x)
  | _ => []

/-- `list:remove`: "$o is a list composed of the members of $s.1 with all occurrences of $s.2
removed". -/
def bListRemove : Builtin := fun s _ =>
  match s with
  | .list [.list xs, y] => [(s, .list (xs.filter (· != y)))]
  | _ => []

/-! ## 4.3 log (those that need no reasoner) -/

def logFormula : Term := .iri (logNS ++ "Formula")
def logLiteral : Term := .iri (logNS ++ "Literal")
def logOther : Term := .iri (logNS ++ "Other")
def rdfList : Term := .iri (rdfNS ++ "List")

/-- `log:conjunction`: "$o is a graph term that is the logical conjunction of each of the graph
terms $s.i (i.e., includes all their triples, removing any duplicates)"; quantification sets
are united. -/
def bLogConjunction : Builtin := fun s _ =>
  match s with
  | .list gs =>
      let parts := gs.filterMap fun g => match g with | .graph U E F => some (U, E, F) | _ => none
      if parts.length = gs.length then
        [(s, .graph (parts.flatMap (·.1)).eraseDups (parts.flatMap (·.2.1)).eraseDups
               (parts.flatMap (·.2.2)).eraseDups)]
      else []
  | _ => []

/-- `log:dtlit`: "$o is a datatyped literal with string value corresponding to $s.1 and datatype
IRI corresponding to $s.2"; `( $s.1? $s.2? )? log:dtlit $o?`. -/
def bLogDtlit : Builtin := fun s o =>
  match s, o with
  | .list [.lit l, .iri d], _ => [(s, .lit ⟨l.lex, d, none⟩)]
  | _, .lit l => [(.list [strLit l.lex, .iri l.dt], o)]
  | _, _ => []

/-- `log:langlit`: "$o is a language-tagged literal with string value corresponding to $s.1 and
language tag corresponding to $s.2". -/
def bLogLanglit : Builtin := fun s o =>
  match s, o with
  | .list [.lit l, .lit t], _ => [(s, .lit ⟨l.lex, rdfLangString, some t.lex⟩)]
  | _, .lit ⟨lex, _, some t⟩ => [(.list [strLit lex, strLit t], o)]
  | _, _ => []

/-- `log:rawType`: "N3 resource types include log:Formula, log:Literal, rdf:List or log:Other." -/
def bLogRawType : Builtin := fun s _ =>
  match s with
  | .graph .. => [(s, logFormula)]
  | .lit _ => [(s, logLiteral)]
  | .list _ => [(s, rdfList)]
  | .var _ => []
  | _ => [(s, logOther)]

/-- `log:uri`: "$o is the string representation of $s"; `$s? log:uri $o?`. -/
def bLogUri : Builtin := fun s o =>
  match s, o with
  | .iri i, _ => [(s, strLit i)]
  | _, .lit l => [(.iri l.lex, o)]
  | _, _ => []

/-- `log:content`: "$o is a string that represents the online resource to which $s is
dereferenced". -/
def bLogContent (B : BParams) : Builtin := fun s _ =>
  match s with
  | .iri i => match B.deref i with
    | some c => [(s, strLit c)]
    | none => []
  | _ => []

/-- The graph term of an N3 text. -/
def parseToGraphTerm (B : BParams) (text : String) : Option Term :=
  match toAbstract B.mp (cps text) with
  | .ok G => some G.term
  | .error _ => none

/-- `log:parsedAsN3`: "$s, when parsed as N3, gives $o". -/
def bLogParsedAsN3 (B : BParams) : Builtin := fun s _ =>
  match s with
  | .lit l => match parseToGraphTerm B l.lex with
    | some g => [(s, g)]
    | none => []
  | _ => []

/-- `log:semantics`: "$o is a graph term that results from parsing the string that results from
dereferencing $s". -/
def bLogSemantics (B : BParams) : Builtin := fun s _ =>
  match s with
  | .iri i => match B.deref i with
    | some c => match parseToGraphTerm B c with
      | some g => [(s, g)]
      | none => []
    | none => []
  | _ => []

/-- `log:semanticsOrError`: the graph term, or "an error message explaining what went wrong". -/
def bLogSemanticsOrError (B : BParams) : Builtin := fun s _ =>
  match s with
  | .iri i => match B.deref i with
    | some c => match parseToGraphTerm B c with
      | some g => [(s, g)]
      | none => [(s, strLit (B.derefError i))]
    | none => [(s, strLit (B.derefError i))]
  | _ => []

/-- `log:skolem`: "$o is a skolem IRI that is produced by applying a skolem function to the
subject". -/
def bLogSkolem (B : BParams) : Builtin := fun s _ =>
  if s.varFree then [(s, .iri (B.skolem s))] else []

/-! ## 4.4 math -/

def unaryNum (B : BParams) (f : NumVal B.fo → Option (NumVal B.fo)) : Builtin := fun s _ =>
  match numArg B.fo s with
  | some v => match f v >>= NumVal.toTerm with
    | some r => [(s, r)]
    | none => []
  | none => []

/-- A unary function usable in both directions (`$s? math:f $o?`): forward when the subject is a
number, otherwise backward through the inverse. -/
def unaryNumInv (B : BParams) (f g : NumVal B.fo → Option (NumVal B.fo)) : Builtin := fun s o =>
  match numArg B.fo s with
  | some v => match f v >>= NumVal.toTerm with
    | some r => [(s, r)]
    | none => []
  | none => match numArg B.fo o with
    | some w => match g w >>= NumVal.toTerm with
      | some r => [(r, o)]
      | none => []
    | none => []

/-- A float function applied after promotion to double. -/
def onDouble (B : BParams) (f : B.fo.F → Option B.fo.F) (v : NumVal B.fo) : Option (NumVal B.fo) :=
  match v.promote .double with
  | .flt _ x => (f x).map (.flt .double)
  | _ => none

/-- `math:absoluteValue`. -/
def bMathAbs (B : BParams) : Builtin := unaryNum B fun v => match v with
  | .exact t q => some (.exact t q.abs)
  | .flt t f => some (.flt t (B.fo.abs f))

def negVal {FO : FloatOps} : NumVal FO → Option (NumVal FO)
  | .exact t q => some (.exact t q.neg)
  | .flt t f => some (.flt t (FO.neg f))

/-- `math:negation` (`$s? math:negation $o?`). -/
def bMathNegation (B : BParams) : Builtin := unaryNumInv B negVal negVal

/-- Fold a list of numbers with a binary operation (`math:sum`, `math:product`). -/
def foldNums {FO : FloatOps} (op : NumVal FO → NumVal FO → Option (NumVal FO)) (unit : NumVal FO) :
    List (NumVal FO) → Option (NumVal FO)
  | [] => some unit
  | v :: vs => (foldNums op unit vs) >>= op v

def numsOfList (FO : FloatOps) : Term → Option (List (NumVal FO))
  | .list xs => xs.mapM (numArg FO)
  | _ => none

/-- `math:sum`: "$o is the arithmetic sum of all numbers $s.i". -/
def bMathSum (B : BParams) : Builtin := fun s _ =>
  match numsOfList B.fo s with
  | some vs => match foldNums (numBin (fun a b => some (a.add b)) (fun a b => some (B.fo.add a b)))
      (.exact .integer (Q.ofInt 0)) vs >>= NumVal.toTerm with
    | some r => [(s, r)]
    | none => []
  | none => []

/-- `math:product`. -/
def bMathProduct (B : BParams) : Builtin := fun s _ =>
  match numsOfList B.fo s with
  | some vs => match foldNums (numBin (fun a b => some (a.mul b)) (fun a b => some (B.fo.mul a b)))
      (.exact .integer (Q.ofInt 1)) vs >>= NumVal.toTerm with
    | some r => [(s, r)]
    | none => []
  | none => []

def binNum (B : BParams) (fq : Q → Q → Option Q) (ff : B.fo.F → B.fo.F → Option B.fo.F) : Builtin :=
  fun s _ =>
    match numsOfList B.fo s with
    | some [a, b] => match numBin fq ff a b >>= NumVal.toTerm with
      | some r => [(s, r)]
      | none => []
    | _ => []

/-- `math:difference`: "$o is the result of subtracting $s.2 from $s.1". -/
def bMathDifference (B : BParams) : Builtin :=
  binNum B (fun a b => some (a.sub b)) (fun a b => some (B.fo.sub a b))

/-- `math:quotient`: "$o is the result of dividing $s.1 by $s.2".  Two integers give an integer
when the division is exact and a decimal otherwise (Observation 12). -/
def bMathQuotient (B : BParams) : Builtin := binNum B Q.div B.fo.div

/-- `math:remainder`: "$o is the remainder of dividing $s.1 by $s.2" (`xsd:integer` domains;
sign of the dividend, as XPath `op:numeric-mod`). -/
def bMathRemainder (B : BParams) : Builtin := fun s _ =>
  match numsOfList B.fo s with
  | some [.exact .integer a, .exact .integer b] =>
      if b.isInt && a.isInt && b.toInt ≠ 0 then [(s, intLit (a.toInt.tmod b.toInt))] else []
  | _ => []

/-- `math:rounded`: "$o is the integer that is closest to $s. If there are two such numbers,
then the one closest to positive infinity is returned." -/
def bMathRounded (B : BParams) : Builtin := fun s _ =>
  match numArg B.fo s with
  | some (.exact _ q) =>
      let twice := Q.add (Q.mul q (Q.ofInt 2)) (Q.ofInt 1)
      -- floor (q + 1/2) = floor ((2q + 1) / 2)
      [(s, intLit (twice.num / ((2 * twice.den : Nat) : Int)))]
  | some (.flt _ f) => match B.fo.round f with
    | some i => [(s, intLit i)]
    | none => []
  | none => []

/-- `math:exponentiation`: "$o is the result of raising $s.1 to the power of $s.2", with
`( $s.1+ $s.2? )+`; with `$s.2` unbound, the logarithm of `$o` to base `$s.1`. -/
def bMathExponentiation (B : BParams) : Builtin := fun s o =>
  match s with
  | .list [a, b] =>
      match numArg B.fo a, numArg B.fo b with
      | some x, some (.exact .integer n) =>
          if n.isInt && 0 ≤ n.toInt then
            match x with
            | .exact t q =>
                let r : Q := ⟨q.num ^ n.toInt.toNat, q.den ^ n.toInt.toNat⟩
                match (NumVal.exact (FO := B.fo) t r).toTerm with
                | some res => [(s, res)]
                | none => []
            | .flt t f => match B.fo.pow f (B.fo.ofQ n) with
              | some r => [(s, .lit ⟨B.fo.toLex r, t.iri, none⟩)]
              | none => []
          else []
      | some x, some y => match numBin (fun _ _ => none) B.fo.pow x y >>= NumVal.toTerm with
        | some r => [(s, r)]
        | none => []
      | some x, none => match numArg B.fo o with
        | some z => match x.promote .double, z.promote .double with
          | .flt _ bx, .flt _ bz => match B.fo.log bx bz with
            | some r => [(.list [a, .lit ⟨B.fo.toLex r, xsdDouble, none⟩], o)]
            | none => []
          | _, _ => []
        | none => []
      | _, _ => []
  | _ => []

def cmpNum (B : BParams) (p : NumVal B.fo → NumVal B.fo → Bool) : Builtin := fun s o =>
  match numArg B.fo s, numArg B.fo o with
  | some a, some b => if p a b then [(s, o)] else []
  | _, _ => []

/-- `math:equalTo`: "$s is the same number as $o". -/
def bMathEqualTo (B : BParams) : Builtin := cmpNum B (numCmp Q.eqv B.fo.eq)
/-- `math:notEqualTo`. -/
def bMathNotEqualTo (B : BParams) : Builtin := cmpNum B fun a b => !numCmp Q.eqv B.fo.eq a b
/-- `math:greaterThan`. -/
def bMathGreaterThan (B : BParams) : Builtin := cmpNum B fun a b => numCmp Q.lt B.fo.lt b a
/-- `math:lessThan`. -/
def bMathLessThan (B : BParams) : Builtin := cmpNum B (numCmp Q.lt B.fo.lt)
/-- `math:notGreaterThan`. -/
def bMathNotGreaterThan (B : BParams) : Builtin := cmpNum B fun a b => !numCmp Q.lt B.fo.lt b a
/-- `math:notLessThan`. -/
def bMathNotLessThan (B : BParams) : Builtin := cmpNum B fun a b => !numCmp Q.lt B.fo.lt a b

/-- The trigonometric and hyperbolic builtins and `math:degrees` (`$s? math:f $o?`): the
parameter's function forward, its inverse backward. -/
def bMathTrig (B : BParams) (f : B.fo.F → Option B.fo.F) (g : B.fo.F → Option B.fo.F) : Builtin :=
  unaryNumInv B (onDouble B f) (onDouble B g)

def bMathSin (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.sin) B.fo.asin
def bMathCos (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.cos) B.fo.acos
def bMathTan (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.tan) (some ∘ B.fo.atan)
def bMathAsin (B : BParams) : Builtin := bMathTrig B B.fo.asin (some ∘ B.fo.sin)
def bMathAcos (B : BParams) : Builtin := bMathTrig B B.fo.acos (some ∘ B.fo.cos)
def bMathAtan (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.atan) (some ∘ B.fo.tan)
def bMathSinh (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.sinh) (some ∘ B.fo.asinh)
def bMathCosh (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.cosh) B.fo.acosh
def bMathTanh (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.tanh) B.fo.atanh
def bMathDegrees (B : BParams) : Builtin := bMathTrig B (some ∘ B.fo.degrees) (fun _ => none)

/-! ## 4.5 string -/

def strsOfList : Term → Option (List String)
  | .list xs => xs.mapM strOf
  | _ => none

def strTest (p : String → String → Bool) : Builtin := fun s o =>
  match strOf s, strOf o with
  | some a, some b => if p a b then [(s, o)] else []
  | _, _ => []

/-- `string:concatenation`: "the string concatenation of $s.i equals $o". -/
def bStrConcatenation : Builtin := fun s _ =>
  match strsOfList s with
  | some xs => [(s, strLit (String.join xs))]
  | none => []

def bStrContains : Builtin := strTest fun a b => containsL a.toList b.toList
def bStrContainsIgnoringCase (B : BParams) : Builtin :=
  strTest fun a b => containsL (B.caseFold a).toList (B.caseFold b).toList
def bStrEndsWith : Builtin := strTest fun a b => isPrefixL b.toList.reverse a.toList.reverse
def bStrStartsWith : Builtin := strTest fun a b => isPrefixL b.toList a.toList
def bStrEqualIgnoringCase (B : BParams) : Builtin := strTest fun a b => B.caseFold a == B.caseFold b
def bStrNotEqualIgnoringCase (B : BParams) : Builtin := strTest fun a b => B.caseFold a != B.caseFold b
/-- "according to Unicode code order". -/
def bStrGreaterThan : Builtin := strTest fun a b => strLt b a
def bStrLessThan : Builtin := strTest strLt
def bStrNotGreaterThan : Builtin := strTest fun a b => !strLt b a
def bStrNotLessThan : Builtin := strTest fun a b => !strLt a b
def bStrMatches (B : BParams) : Builtin := strTest B.reMatches
def bStrNotMatches (B : BParams) : Builtin := strTest fun a b => !B.reMatches a b

/-- `string:format`: "$o is the result of replacing the tags found in $s.(i=1) with the strings
$s.(i>1)" ("See C's sprintf function"). -/
def bStrFormat (B : BParams) : Builtin := fun s _ =>
  match strsOfList s with
  | some (f :: args) => match B.sprintf f args with
    | some r => [(s, strLit r)]
    | none => []
  | _ => []

/-- `string:replace` as its definition states: "$o is the result of replacing all occurrences of
$s.2 in $s.1 with $s.3" (literal occurrences; Observation 11 for the example). -/
def bStrReplace : Builtin := fun s _ =>
  match strsOfList s with
  | some [a, b, c] => [(s, strLit (String.ofList (replaceAllL b.toList c.toList a.length a.toList)))]
  | _ => []

/-- `string:replace` as the report's example behaves: `$s.2` is a regular expression and `$s.3`
may refer to its groups. -/
def bStrReplaceRegex (B : BParams) : Builtin := fun s _ =>
  match strsOfList s with
  | some [a, b, c] => [(s, strLit (B.reReplace a b c))]
  | _ => []

/-- `string:scrape`: "$o is the first matching group when matching $s.2 as a regular expression
against $s.1". -/
def bStrScrape (B : BParams) : Builtin := fun s _ =>
  match strsOfList s with
  | some [a, b] => match B.reFirstGroup a b with
    | some r => [(s, strLit r)]
    | none => []
  | _ => []

/-! ## 4.6 time -/

def dateTimeOf : Term → Option DateTime
  | .lit l => if l.dt = xsdNS ++ "dateTime" || l.dt = xsdString then parseDateTime l.lex else none
  | _ => none

def timePart (f : DateTime → Term) : Builtin := fun s _ =>
  match dateTimeOf s with
  | some d => [(s, f d)]
  | none => []

def bTimeYear : Builtin := timePart fun d => intLit d.year
def bTimeMonth : Builtin := timePart fun d => intLit d.month
def bTimeDay : Builtin := timePart fun d => intLit d.day
def bTimeHour : Builtin := timePart fun d => intLit d.hour
def bTimeMinute : Builtin := timePart fun d => intLit d.minute
def bTimeSecond : Builtin := timePart fun d => intLit d.second
/-- "the trailing timezone offset of the subject xsd:dateTime (e.g., "-05:00")". -/
def bTimeTimeZone : Builtin := timePart fun d => strLit d.tz

/-! ## The schema table (section 4, "Schema" lines) -/

def A (m : Mode) (multi : Bool := false) (d : Option String := none) : ArgSpec := ⟨m, multi, d⟩
def numDom : Option String := some "xsd:decimal | xsd:double | xsd:float"

/-- Every builtin of section 4 with its schema. -/
def schemas : List Schema :=
  [ ⟨cryptoNS ++ "sha", .single (A .inBound false (some xsdString)), .single (A .out)⟩,
    ⟨listNS ++ "append", .many .inBound (A .either true (some (rdfNS ++ "List"))), .single (A .either false (some (rdfNS ++ "List")))⟩,
    ⟨listNS ++ "first", .single (A .inBound false (some (rdfNS ++ "List"))), .single (A .out)⟩,
    ⟨listNS ++ "in", .single (A .out true), .single (A .inBound false (some (rdfNS ++ "List")))⟩,
    ⟨listNS ++ "iterate", .single (A .inBound false (some (rdfNS ++ "List"))), .fixed .either [A .either true (some xsdInteger), A .either true]⟩,
    ⟨listNS ++ "last", .single (A .inBound false (some (rdfNS ++ "List"))), .single (A .out)⟩,
    ⟨listNS ++ "length", .single (A .inBound false (some (rdfNS ++ "List"))), .single (A .out)⟩,
    ⟨listNS ++ "member", .single (A .inBound false (some (rdfNS ++ "List"))), .single (A .out true)⟩,
    ⟨listNS ++ "memberAt", .fixed .inBound [A .inBound false (some (rdfNS ++ "List")), A .either true (some xsdInteger)], .single (A .either true)⟩,
    ⟨listNS ++ "remove", .fixed .inBound [A .inBound false (some (rdfNS ++ "List")), A .inBound], .single (A .out)⟩,
    ⟨logNS ++ "collectAllIn", .fixed .inBound [A .out, A .inBound false (some (logNS ++ "Formula")), A .out false (some (rdfNS ++ "List"))], .single (A .either)⟩,
    ⟨logNS ++ "conclusion", .single (A .inBound false (some (logNS ++ "Formula"))), .single (A .either false (some (logNS ++ "Formula")))⟩,
    ⟨logNS ++ "conjunction", .many .inBound (A .inBound false (some (logNS ++ "Formula"))), .single (A .either false (some (logNS ++ "Formula")))⟩,
    ⟨logNS ++ "content", .single (A .inBound false (some (logNS ++ "Uri"))), .single (A .either false (some xsdString))⟩,
    ⟨logNS ++ "dtlit", .fixed .either [A .either false (some xsdString), A .either false (some (logNS ++ "Uri"))], .single (A .either false (some (logNS ++ "Literal")))⟩,
    ⟨logNS ++ "equalTo", .single (A .either), .single (A .either)⟩,
    ⟨logNS ++ "forAllIn", .fixed .inBound [A .inBound false (some (logNS ++ "Formula")), A .inBound false (some (logNS ++ "Formula"))], .single (A .either)⟩,
    ⟨logNS ++ "includes", .single (A .inBound false (some (logNS ++ "Formula"))), .single (A .inBound false (some (logNS ++ "Formula")))⟩,
    ⟨logNS ++ "langlit", .fixed .either [A .either false (some xsdString), A .either false (some xsdString)], .single (A .either false (some (logNS ++ "Literal")))⟩,
    ⟨logNS ++ "notEqualTo", .single (A .inBound), .single (A .inBound)⟩,
    ⟨logNS ++ "notIncludes", .single (A .inBound false (some (logNS ++ "Formula"))), .single (A .inBound false (some (logNS ++ "Formula")))⟩,
    ⟨logNS ++ "outputString", .single (A .inBound), .single (A .inBound false (some xsdString))⟩,
    ⟨logNS ++ "parsedAsN3", .single (A .inBound false (some xsdString)), .single (A .out false (some (logNS ++ "Formula")))⟩,
    ⟨logNS ++ "rawType", .single (A .inBound), .single (A .out false (some (logNS ++ "Uri")))⟩,
    ⟨logNS ++ "semantics", .single (A .inBound false (some (logNS ++ "Uri"))), .single (A .either false (some (logNS ++ "Formula")))⟩,
    ⟨logNS ++ "semanticsOrError", .single (A .inBound false (some (logNS ++ "Uri"))), .single (A .either)⟩,
    ⟨logNS ++ "skolem", .single (A .inBound), .single (A .out)⟩,
    ⟨logNS ++ "uri", .single (A .either), .single (A .either false (some xsdString))⟩,
    ⟨mathNS ++ "absoluteValue", .single (A .inBound false numDom), .single (A .out false numDom)⟩,
    ⟨mathNS ++ "acos", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "asin", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "atan", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "cos", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "cosh", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "degrees", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "difference", .fixed .inBound [A .inBound false numDom, A .inBound false numDom], .single (A .out false numDom)⟩,
    ⟨mathNS ++ "equalTo", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "exponentiation", .fixed .inBound [A .inBound false numDom, A .either false numDom], .single (A .either false numDom)⟩,
    ⟨mathNS ++ "greaterThan", .single (A .inBound false numDom), .single (A .inBound false numDom)⟩,
    ⟨mathNS ++ "lessThan", .single (A .inBound false numDom), .single (A .inBound false numDom)⟩,
    ⟨mathNS ++ "negation", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "notEqualTo", .single (A .inBound false numDom), .single (A .inBound false numDom)⟩,
    ⟨mathNS ++ "notGreaterThan", .single (A .inBound false numDom), .single (A .inBound false numDom)⟩,
    ⟨mathNS ++ "notLessThan", .single (A .inBound false numDom), .single (A .inBound false numDom)⟩,
    ⟨mathNS ++ "product", .many .inBound (A .inBound false numDom), .single (A .out false numDom)⟩,
    ⟨mathNS ++ "quotient", .fixed .inBound [A .inBound false numDom, A .inBound false numDom], .single (A .out false numDom)⟩,
    ⟨mathNS ++ "remainder", .fixed .inBound [A .inBound false (some xsdInteger), A .inBound false (some xsdInteger)], .single (A .out false (some xsdInteger))⟩,
    ⟨mathNS ++ "rounded", .single (A .inBound false numDom), .single (A .out false (some xsdInteger))⟩,
    ⟨mathNS ++ "sin", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "sinh", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "sum", .many .inBound (A .inBound false numDom), .single (A .out false numDom)⟩,
    ⟨mathNS ++ "tan", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨mathNS ++ "tanh", .single (A .either false numDom), .single (A .either false numDom)⟩,
    ⟨stringNS ++ "concatenation", .many .inBound (A .inBound false (some xsdString)), .single (A .out false (some xsdString))⟩,
    ⟨stringNS ++ "contains", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "containsIgnoringCase", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "endsWith", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "equalIgnoringCase", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "format", .many .inBound (A .inBound false (some xsdString)), .single (A .out false (some xsdString))⟩,
    ⟨stringNS ++ "greaterThan", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "lessThan", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "matches", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "notEqualIgnoringCase", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "notGreaterThan", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "notLessThan", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "notMatches", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨stringNS ++ "replace", .fixed .inBound [A .inBound false (some xsdString), A .inBound false (some xsdString), A .inBound false (some xsdString)], .single (A .out false (some xsdString))⟩,
    ⟨stringNS ++ "scrape", .fixed .inBound [A .inBound false (some xsdString), A .inBound false (some xsdString)], .single (A .out false (some xsdString))⟩,
    ⟨stringNS ++ "startsWith", .single (A .inBound false (some xsdString)), .single (A .inBound false (some xsdString))⟩,
    ⟨timeNS ++ "day", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdInteger))⟩,
    ⟨timeNS ++ "hour", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdInteger))⟩,
    ⟨timeNS ++ "minute", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdInteger))⟩,
    ⟨timeNS ++ "month", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdInteger))⟩,
    ⟨timeNS ++ "second", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdInteger))⟩,
    ⟨timeNS ++ "timeZone", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdString))⟩,
    ⟨timeNS ++ "year", .single (A .inBound false (some (xsdNS ++ "dateTime"))), .single (A .out false (some xsdInteger))⟩ ]

/-- The builtins of section 4 implemented here (the reasoner adds the scoped ones). -/
def basicBuiltins (B : BParams) : List (String × Builtin) :=
  [ (cryptoNS ++ "sha", bCryptoSha B),
    (listNS ++ "append", bListAppend), (listNS ++ "first", bListFirst), (listNS ++ "in", bListIn),
    (listNS ++ "iterate", bListIterate), (listNS ++ "last", bListLast), (listNS ++ "length", bListLength),
    (listNS ++ "member", bListMember), (listNS ++ "memberAt", bListMemberAt), (listNS ++ "remove", bListRemove),
    (logNS ++ "conjunction", bLogConjunction), (logNS ++ "content", bLogContent B),
    (logNS ++ "dtlit", bLogDtlit), (logNS ++ "langlit", bLogLanglit),
    (logNS ++ "parsedAsN3", bLogParsedAsN3 B), (logNS ++ "rawType", bLogRawType),
    (logNS ++ "semantics", bLogSemantics B), (logNS ++ "semanticsOrError", bLogSemanticsOrError B),
    (logNS ++ "skolem", bLogSkolem B), (logNS ++ "uri", bLogUri),
    (mathNS ++ "absoluteValue", bMathAbs B), (mathNS ++ "acos", bMathAcos B), (mathNS ++ "asin", bMathAsin B),
    (mathNS ++ "atan", bMathAtan B), (mathNS ++ "cos", bMathCos B), (mathNS ++ "cosh", bMathCosh B),
    (mathNS ++ "degrees", bMathDegrees B), (mathNS ++ "difference", bMathDifference B),
    (mathNS ++ "equalTo", bMathEqualTo B), (mathNS ++ "exponentiation", bMathExponentiation B),
    (mathNS ++ "greaterThan", bMathGreaterThan B), (mathNS ++ "lessThan", bMathLessThan B),
    (mathNS ++ "negation", bMathNegation B), (mathNS ++ "notEqualTo", bMathNotEqualTo B),
    (mathNS ++ "notGreaterThan", bMathNotGreaterThan B), (mathNS ++ "notLessThan", bMathNotLessThan B),
    (mathNS ++ "product", bMathProduct B), (mathNS ++ "quotient", bMathQuotient B),
    (mathNS ++ "remainder", bMathRemainder B), (mathNS ++ "rounded", bMathRounded B),
    (mathNS ++ "sin", bMathSin B), (mathNS ++ "sinh", bMathSinh B), (mathNS ++ "sum", bMathSum B),
    (mathNS ++ "tan", bMathTan B), (mathNS ++ "tanh", bMathTanh B),
    (stringNS ++ "concatenation", bStrConcatenation), (stringNS ++ "contains", bStrContains),
    (stringNS ++ "containsIgnoringCase", bStrContainsIgnoringCase B), (stringNS ++ "endsWith", bStrEndsWith),
    (stringNS ++ "equalIgnoringCase", bStrEqualIgnoringCase B), (stringNS ++ "format", bStrFormat B),
    (stringNS ++ "greaterThan", bStrGreaterThan), (stringNS ++ "lessThan", bStrLessThan),
    (stringNS ++ "matches", bStrMatches B), (stringNS ++ "notEqualIgnoringCase", bStrNotEqualIgnoringCase B),
    (stringNS ++ "notGreaterThan", bStrNotGreaterThan), (stringNS ++ "notLessThan", bStrNotLessThan),
    (stringNS ++ "notMatches", bStrNotMatches B), (stringNS ++ "replace", bStrReplace),
    (stringNS ++ "scrape", bStrScrape B), (stringNS ++ "startsWith", bStrStartsWith),
    (timeNS ++ "day", bTimeDay), (timeNS ++ "hour", bTimeHour), (timeNS ++ "minute", bTimeMinute),
    (timeNS ++ "month", bTimeMonth), (timeNS ++ "second", bTimeSecond),
    (timeNS ++ "timeZone", bTimeTimeZone), (timeNS ++ "year", bTimeYear) ]

/-- A builtin statement through the modes check ("In case these constraints are not met, the
builtin statement will evaluate to false"). -/
def withModes (iri : String) (b : Builtin) : Builtin := fun s o =>
  match schemas.find? (·.iri == iri) with
  | some sc => if sc.modesOk s o then b s o else []
  | none => b s o

/-! ## Test parameters -/

/-- A stand-in floating point type for the checks: exact rationals (no IEEE rounding, no
transcendental functions).  NOT the xsd:double of the report. -/
def testFloat : FloatOps where
  F := Q
  ofLex := parseDecimal
  toLex := fun q => (decimalLex q).getD "?"
  ofQ := id
  add := Q.add
  sub := Q.sub
  mul := Q.mul
  div := Q.div
  neg := Q.neg
  abs := Q.abs
  lt := Q.lt
  eq := Q.eqv
  pow := fun _ _ => none
  log := fun _ _ => none
  sin := id
  cos := id
  tan := id
  asin := fun _ => none
  acos := fun _ => none
  atan := id
  sinh := id
  cosh := id
  tanh := id
  asinh := id
  acosh := fun _ => none
  atanh := fun _ => none
  degrees := id
  round := fun q => some (q.num / (q.den : Int))

def asciiLower (s : String) : String := s.map Char.toLower

/-- `%s`-only sprintf. -/
def sprintfS : List Char → List String → Option (List Char)
  | [], [] => some []
  | [], _ :: _ => none
  | '%' :: 's' :: r, a :: as => (sprintfS r as).map (a.toList ++ ·)
  | '%' :: 's' :: _, [] => none
  | c :: r, as => (sprintfS r as).map (c :: ·)

/-- Test parameters (regular expressions answer `false`/`none`; only for the checks). -/
def testB : BParams where
  fo := testFloat
  reMatches := fun _ _ => false
  reFirstGroup := fun _ _ => none
  reReplace := fun a _ _ => a
  caseFold := asciiLower
  sprintf := fun f as => (sprintfS f.toList as).map String.ofList
  sha1 := fun _ => "?"
  deref := fun _ => none
  derefError := fun i => "cannot dereference " ++ i
  skolem := fun _ => "http://www.w3.org/2000/10/swap/genid#sk"
  mp := testParams

/-! ## Checks: the report's examples (expected values from the report) -/

def iL (i : Int) : Term := intLit i
def sL (s : String) : Term := strLit s
def run1 (b : Builtin) (s o : Term) : List (Term × Term) := b s o

/-- `list:append` examples: `( (1 2) ?what ) list:append (1 2 3 4)` gives `?what = (3 4)`;
`( ?what (3 4) )` gives `(1 2)`; `( (1) (2 3) (4) ) list:append (1 2 3 4)` is true;
`( (1 2) (3 4) ) list:append ?list` gives `(1 2 3 4)`. -/
theorem list_append_examples :
    bListAppend (.list [.list [iL 1, iL 2], .var "what"]) (.list [iL 1, iL 2, iL 3, iL 4]) =
      [(.list [.list [iL 1, iL 2], .list [iL 3, iL 4]], .list [iL 1, iL 2, iL 3, iL 4])] ∧
    bListAppend (.list [.var "what", .list [iL 3, iL 4]]) (.list [iL 1, iL 2, iL 3, iL 4]) =
      [(.list [.list [iL 1, iL 2], .list [iL 3, iL 4]], .list [iL 1, iL 2, iL 3, iL 4])] ∧
    bListAppend (.list [.list [iL 1], .list [iL 2, iL 3], .list [iL 4]]) (.list [iL 1, iL 2, iL 3, iL 4]) =
      [(.list [.list [iL 1], .list [iL 2, iL 3], .list [iL 4]], .list [iL 1, iL 2, iL 3, iL 4])] ∧
    bListAppend (.list [.list [iL 1, iL 2], .list [iL 3, iL 4]]) (.var "list") =
      [(.list [.list [iL 1, iL 2], .list [iL 3, iL 4]], .list [iL 1, iL 2, iL 3, iL 4])] := by
  decide +kernel

/-- `list:first`, `list:last`, `list:length`, `list:in`, `list:member`, `list:iterate`,
`list:memberAt`, `list:remove` examples. -/
theorem list_examples :
    (bListFirst (.list [.list [sL "a"], .graph [] [] [(ex "a", ex "b", ex "c")], iL 42]) (.var "w")).map (·.2) = [.list [sL "a"]] ∧
    (bListLast (.list [iL 1, iL 2, iL 3, iL 4]) (.var "l")).map (·.2) = [iL 4] ∧
    (bListLength (.list [iL 1, iL 2, iL 3, iL 4]) (.var "l")).map (·.2) = [iL 4] ∧
    (bListIn (.var "w") (.list [sL "dog", sL "penguin", sL "cat"])).map (·.1) = [sL "dog", sL "penguin", sL "cat"] ∧
    (bListMember (.list [sL "dog", sL "penguin", sL "cat"]) (.var "m")).map (·.2) = [sL "dog", sL "penguin", sL "cat"] ∧
    (bListIterate (.list [sL "dog", sL "penguin", sL "cat"]) (.list [.var "i", .var "m"])).map (·.2) =
      [.list [iL 0, sL "dog"], .list [iL 1, sL "penguin"], .list [iL 2, sL "cat"]] ∧
    ((bListMemberAt (.list [.list [sL "dog", sL "cat", sL "penguin", sL "cat"], .var "i"]) (sL "cat")).filter
      (·.2 == sL "cat")).map (·.1) =
      [.list [.list [sL "dog", sL "cat", sL "penguin", sL "cat"], iL 1],
       .list [.list [sL "dog", sL "cat", sL "penguin", sL "cat"], iL 3]] ∧
    (bListRemove (.list [.list [sL "dog", sL "penguin", sL "cat", sL "penguin"], sL "penguin"]) (.var "l")).map (·.2) =
      [.list [sL "dog", sL "cat"]] ∧
    (bListRemove (.list [.list [sL "dog", sL "penguin", sL "cat", sL "penguin"], sL "parakeet"]) (.var "l")).map (·.2) =
      [.list [sL "dog", sL "penguin", sL "cat", sL "penguin"]] := by
  decide +kernel

/-- `math` examples with exact numbers: absoluteValue of -2 is 2, (7 2) difference 5, (7 2)
exponentiation 49, negation of 42 is -42, (2 21) product 42, (2 4 6 8) product 384, (42 2)
quotient 21, (10 3) remainder 1, rounded "3.3" is 3, sum of 1..10 is 55, and the comparisons. -/
theorem math_examples :
    (bMathAbs testB (iL (-2)) (.var "r")).map (·.2) = [iL 2] ∧
    (bMathDifference testB (.list [iL 7, iL 2]) (.var "r")).map (·.2) = [iL 5] ∧
    (bMathExponentiation testB (.list [iL 7, iL 2]) (.var "r")).map (·.2) = [iL 49] ∧
    (bMathNegation testB (iL 42) (.var "r")).map (·.2) = [iL (-42)] ∧
    (bMathProduct testB (.list [iL 2, iL 21]) (.var "r")).map (·.2) = [iL 42] ∧
    (bMathProduct testB (.list [iL 2, iL 4, iL 6, iL 8]) (.var "r")).map (·.2) = [iL 384] ∧
    (bMathQuotient testB (.list [iL 42, iL 2]) (.var "r")).map (·.2) = [iL 21] ∧
    (bMathRemainder testB (.list [iL 10, iL 3]) (.var "r")).map (·.2) = [iL 1] ∧
    (bMathRounded testB (.lit ⟨"3.3", xsdDouble, none⟩) (.var "r")).map (·.2) = [iL 3] ∧
    (bMathSum testB (.list ((List.range 10).map fun (i : Nat) => iL ((i + 1 : Nat) : Int))) (.var "r")).map (·.2) = [iL 55] ∧
    (bMathEqualTo testB (iL 42) (iL 42)).length = 1 ∧ (bMathGreaterThan testB (iL 42) (iL 41)).length = 1 ∧
    (bMathLessThan testB (iL 41) (iL 42)).length = 1 ∧ (bMathNotEqualTo testB (iL 41) (iL 42)).length = 1 ∧
    (bMathNotGreaterThan testB (iL 41) (iL 42)).length = 1 ∧ (bMathNotLessThan testB (iL 42) (iL 41)).length = 1 ∧
    (bMathGreaterThan testB (iL 41) (iL 42)).length = 0 := by
  decide +kernel

/-- Numeric promotion: an integer and a decimal sum to a decimal ("the xs:integer value will be
promoted to xs:decimal as the common numeric datatype ... the calculated value for this output
will also have datatype xs:decimal"); two integers give an integer. -/
theorem promotion_examples :
    (bMathSum testB (.list [iL 1, .lit ⟨"2.5", xsdDecimal, none⟩]) (.var "r")).map (·.2) =
      [.lit ⟨"3.5", xsdDecimal, none⟩] ∧
    (bMathSum testB (.list [iL 1, iL 2]) (.var "r")).map (·.2) = [iL 3] := by
  decide +kernel

/-- Observation 12: the Language report's rule `( ?cm 100 ) math:quotient ?m` on 180 has no
integer result; under "numeric type substitution" the output would be `xs:integer`. -/
theorem quotient_not_integer :
    (bMathQuotient testB (.list [iL 180, iL 100]) (.var "m")).map (·.2) = [.lit ⟨"1.8", xsdDecimal, none⟩] := by
  decide +kernel

/-- `string` examples. -/
theorem string_examples :
    (bStrConcatenation (.list [sL "hello", sL " ", sL "world!"]) (.var "r")).map (·.2) = [sL "hello world!"] ∧
    (bStrContains (sL "hello world!") (sL "llo worl")).length = 1 ∧
    (bStrContainsIgnoringCase testB (sL "hello world!") (sL "lLO woRl")).length = 1 ∧
    (bStrEndsWith (sL "hello world!") (sL "orld!")).length = 1 ∧
    (bStrEqualIgnoringCase testB (sL "hello world!") (sL "hELLo wORld!")).length = 1 ∧
    (bStrFormat testB (.list [sL "%s://%s/%s", sL "https", sL "w3c.github.io", sL "N3/spec/"]) (.var "r")).map (·.2) =
      [sL "https://w3c.github.io/N3/spec/"] ∧
    (bStrGreaterThan (sL "Penguin") (sL "Cat")).length = 1 ∧
    (bStrLessThan (sL "Cat") (sL "Penguin")).length = 1 ∧
    (bStrNotEqualIgnoringCase testB (sL "hello world!") (sL "hELLo dunia!")).length = 1 ∧
    (bStrNotGreaterThan (sL "Cat") (sL "Penguin")).length = 1 ∧
    (bStrNotLessThan (sL "Penguin") (sL "Cat")).length = 1 ∧
    (bStrStartsWith (sL "hello world!") (sL "hello")).length = 1 := by
  decide +kernel

/-- Observation 11: `string:replace` is defined as replacing "all occurrences of the second
string", but its example (`"hello world!"`, `"(l)"`, `"[$1]"`, result `"he[l][l]o wor[l]d!"`)
treats the second string as a regular expression; under the definition the result is the
unchanged input. -/
theorem replace_literal_vs_example :
    (bStrReplace (.list [sL "hello world!", sL "(l)", sL "[$1]"]) (.var "r")).map (·.2) = [sL "hello world!"] ∧
    (bStrReplace (.list [sL "hello world!", sL "l", sL "[l]"]) (.var "r")).map (·.2) = [sL "he[l][l]o wor[l]d!"] := by
  decide +kernel

/-- `time` examples on `"2023-04-01T18:06:04Z"^^xsd:dateTime`. -/
theorem time_examples :
    let d : Term := .lit ⟨"2023-04-01T18:06:04Z", xsdNS ++ "dateTime", none⟩
    (bTimeDay d (.var "r")).map (·.2) = [iL 1] ∧ (bTimeHour d (.var "r")).map (·.2) = [iL 18] ∧
    (bTimeMinute d (.var "r")).map (·.2) = [iL 6] ∧ (bTimeMonth d (.var "r")).map (·.2) = [iL 4] ∧
    (bTimeSecond d (.var "r")).map (·.2) = [iL 4] ∧ (bTimeTimeZone d (.var "r")).map (·.2) = [sL "Z"] ∧
    (bTimeYear d (.var "r")).map (·.2) = [iL 2023] := by
  decide +kernel

/-- `log` examples that need no reasoner: `log:dtlit` both ways, `log:langlit`, `log:rawType`,
`log:uri`, `log:conjunction`. -/
theorem log_examples :
    (bLogDtlit (.list [.var "s", .var "t"]) (.lit ⟨"1971-05-05", xsdNS ++ "date", none⟩)).map (·.1) =
      [.list [sL "1971-05-05", .iri (xsdNS ++ "date")]] ∧
    (bLogDtlit (.list [sL "1971-05-05", .iri (xsdNS ++ "date")]) (.var "x")).map (·.2) =
      [.lit ⟨"1971-05-05", xsdNS ++ "date", none⟩] ∧
    (bLogLanglit (.list [sL "hello", sL "en"]) (.var "x")).map (·.2) = [.lit ⟨"hello", rdfLangString, some "en"⟩] ∧
    ([sL "Hello", iL 42, litTrue, litFalse].flatMap fun t => (bLogRawType t (.var "x")).map (·.2)) =
      [logLiteral, logLiteral, logLiteral, logLiteral] ∧
    (bLogRawType (.iri "http://www.w3c.org") (.var "x")).map (·.2) = [logOther] ∧
    (bLogRawType (.list [iL 1, iL 2, iL 3, iL 4]) (.var "x")).map (·.2) = [rdfList] ∧
    (bLogRawType (.graph [] [] [(ex "s", ex "p", ex "o")]) (.var "x")).map (·.2) = [logFormula] ∧
    (bLogUri (.iri "https://www.w3.org") (.var "x")).map (·.2) = [sL "https://www.w3.org"] ∧
    (bLogConjunction (.list [.graph [] [] [(ex "Felix", rdfType, ex "Cat")], .graph [] [] [(ex "Pluto", rdfType, ex "Dog")],
        .graph [] [] [(ex "Pingu", rdfType, ex "Penguin")]]) (.var "m")).map (·.2) =
      [.graph [] [] [(ex "Felix", rdfType, ex "Cat"), (ex "Pluto", rdfType, ex "Dog"), (ex "Pingu", rdfType, ex "Penguin")]] := by
  decide +kernel

/-- `log:parsedAsN3` example: the string `@prefix : <urn:example:> . :Socrates a :Human .` parses
to `{ <urn:example:Socrates> a <urn:example:Human> . }`. -/
theorem parsedAsN3_example :
    (bLogParsedAsN3 testB (sL "
@prefix : <urn:example:> .
:Socrates a :Human .
") (.var "y")).map (·.2) =
      [.graph [] [] [(.iri "urn:example:Socrates", rdfType, .iri "urn:example:Human")]] := by
  decide +kernel

/-- Modes: `$s+ list:first $o-` is false when the subject is unbound; `$s+ math:greaterThan $o+`
when the object is unbound. -/
theorem modes_examples :
    withModes (listNS ++ "first") bListFirst (.var "x") (.var "y") = [] ∧
    withModes (mathNS ++ "greaterThan") (bMathGreaterThan testB) (iL 1) (.var "y") = [] ∧
    (withModes (listNS ++ "first") bListFirst (.list [iL 1]) (.var "y")).length = 1 := by
  decide +kernel

/-- Every builtin of section 4 has a schema (76 builtins; the 68 implemented here plus the eight
scoped ones in the reasoner). -/
theorem schema_count : schemas.length = 76 ∧ (basicBuiltins testB).length = 68 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.N3
