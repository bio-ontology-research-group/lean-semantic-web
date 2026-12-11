import Owl2Verify.SemWeb.Full.RifDtb.Semantics

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Builtins1
  RIF-DTB Section 4.1-4.7: predicates for all datatypes, guard predicates, negative guards,
  datatype conversion and casting, numeric functions and predicates, boolean functions and
  predicates, string functions and predicates.

  Every built-in is a `FuncSpec`/`PredSpec`: schema IRI, arity and an executable mapping that
  is `none` outside the domain.  The XPath/XQuery operators are re-implemented here for the
  value spaces of this module (integers and decimals exact, strings and booleans exact,
  floating point through the `FloatFormat` parameters, regular expressions through
  `RegexEngine`).
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-! ### Argument decoding -/

def argStr : Obj → Option String
  | .val (.str s) => some s
  | _ => none

def argBool : Obj → Option Bool
  | .val (.bool b) => some b
  | _ => none

/-- The argument is a datum of the value space of `d`. -/
def argIn (P : Params) (d : Dt) : Obj → Option Val
  | .val v => if d.inVS P v then some v else none
  | _ => none

/-- The argument is an integer of the value space of `d` (an integer-derived datatype). -/
def argIntIn (P : Params) (d : Dt) (o : Obj) : Option Int :=
  match argIn P d o with
  | some (.dec q) => some q.num
  | _ => none

/-- Numbers of the value spaces of `xs:integer`, `xs:decimal`, `xs:float`, `xs:double`. -/
inductive Num where
  | dec (q : Q)
  | flt (f : FVal)
  | dbl (f : FVal)
  deriving DecidableEq, Repr

def argNum (P : Params) : Obj → Option Num
  | .val (.dec q) => if q.isDecimal then some (.dec q) else none
  | .val (.flt f) => if fvalOk P.flt f then some (.flt f) else none
  | .val (.dbl f) => if fvalOk P.dbl f then some (.dbl f) else none
  | _ => none

def Num.toVal : Num → Val
  | .dec q => .dec q
  | .flt f => .flt f
  | .dbl f => .dbl f

/-! ### Floating-point arithmetic on `FVal` (IEEE semantics, rounding by the parameter) -/

def FVal.neg : FVal → FVal
  | .nan => .nan
  | .inf n => .inf (!n)
  | .zero n => .zero (!n)
  | .fin r => .fin (Q.neg r)

def FVal.isNeg : FVal → Bool
  | .nan => false
  | .inf n => n
  | .zero n => n
  | .fin r => r.num < 0

/-- The exact value of a finite float (`zero` is `0`). -/
def FVal.toQ? : FVal → Option Q
  | .zero _ => some 0
  | .fin r => some r
  | _ => none

def fAdd (fmt : FloatFormat) : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf a, .inf b => if a == b then .inf a else .nan
  | .inf a, _ => .inf a
  | _, .inf b => .inf b
  | .zero a, .zero b => .zero (a && b)
  | .zero _, .fin r => .fin r
  | .fin r, .zero _ => .fin r
  | .fin r, .fin s => let t := Q.add r s; if t.num == 0 then .zero false else fmt.round t

def fSub (fmt : FloatFormat) (a b : FVal) : FVal := fAdd fmt a b.neg

def fMul (fmt : FloatFormat) : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .zero _ => .nan
  | .zero _, .inf _ => .nan
  | a, b =>
    let neg := a.isNeg != b.isNeg
    match a, b with
    | .inf _, _ => .inf neg
    | _, .inf _ => .inf neg
    | .zero _, _ => .zero neg
    | _, .zero _ => .zero neg
    | .fin r, .fin s => fmt.round (Q.mul r s)
    | _, _ => .nan

def fDiv (fmt : FloatFormat) : FVal → FVal → FVal
  | .nan, _ => .nan
  | _, .nan => .nan
  | .inf _, .inf _ => .nan
  | .zero _, .zero _ => .nan
  | a, b =>
    let neg := a.isNeg != b.isNeg
    match a, b with
    | .inf _, _ => .inf neg
    | _, .inf _ => .zero neg
    | _, .zero _ => .inf neg
    | .zero _, _ => .zero neg
    | .fin r, .fin s => fmt.round (Q.div r s)
    | _, _ => .nan

/-- Compare two floats; `none` if one is NaN (all comparisons then false). -/
def FVal.cmp : FVal → FVal → Option Ordering
  | .nan, _ => none
  | _, .nan => none
  | .inf a, .inf b => some (if a == b then .eq else if a then .lt else .gt)
  | .inf a, _ => some (if a then .lt else .gt)
  | _, .inf b => some (if b then .gt else .lt)
  | a, b => match a.toQ?, b.toQ? with
    | some x, some y => some (Q.cmp x y)
    | _, _ => none

/-! ### Type promotion and numeric operators (Sec. 4.5.1) -/

def Num.toFlt (P : Params) : Num → Num
  | .dec q => .flt (if q.num == 0 then .zero false else P.flt.round q)
  | n => n
def Num.toDbl (P : Params) : Num → Num
  | .dec q => .dbl (if q.num == 0 then .zero false else P.dbl.round q)
  | .flt (.fin r) => .dbl (P.dbl.round r)
  | .flt f => .dbl f
  | n => n

def Num.isDbl : Num → Bool
  | .dbl _ => true
  | _ => false

/-- Sec. 4.5.1: a1', a2': unchanged if both decimal/both float/both double; else promoted to
    `xs:float` if neither is `xs:double`, else to `xs:double`. -/
def promote (P : Params) (a b : Num) : Num × Num :=
  match a, b with
  | .dec _, .dec _ => (a, b)
  | .flt _, .flt _ => (a, b)
  | .dbl _, .dbl _ => (a, b)
  | _, _ =>
    if a.isDbl || b.isDbl then (a.toDbl P, b.toDbl P) else (a.toFlt P, b.toFlt P)

/-- XSD 1.1 Sec. 5.4 (transcribed): "All minimally conforming processors must support decimal
    values whose absolute value can be expressed as i / 10^k, where i and k are nonnegative
    integers such that i < 10^16 and k <= 16 (i.e., those expressible with sixteen total
    digits)."  `q` is within the requirement iff some `k <= 16` makes `|q| * 10^k` an integer
    below `10^16`. -/
def decOk (q : Q) : Bool :=
  (List.range 17).any (fun k =>
    let s := Q.mul (Q.abs q) (Q.powNat 10 k)
    s.isInt && decide (s.num < 10 ^ 16))

inductive NumOp where
  | add | sub | mul | div | idiv | mod
  deriving DecidableEq, Repr

/-- `op:numeric-BINOP` on promoted arguments. -/
def numBin (P : Params) (op : NumOp) : Num × Num → Option Val
  | (.dec x, .dec y) =>
    let res : Option Q :=
      match op with
      | .add => some (x + y)
      | .sub => some (x - y)
      | .mul => some (x * y)
      | .div => if y.num == 0 then none else some (Q.div x y)
      | .idiv => if y.num == 0 then none else some (Q.ofInt (Q.trunc (Q.div x y)))
      | .mod => if y.num == 0 then none
                else some (x - y * Q.ofInt (Q.trunc (Q.div x y)))
    match res with
    | some q => if decOk q then some (.dec q) else none
    | none => none
  | (.flt x, .flt y) => fltBin P.flt Val.flt x y
  | (.dbl x, .dbl y) => fltBin P.dbl Val.dbl x y
  | _ => none
where
  fltBin (fmt : FloatFormat) (mk : FVal → Val) (x y : FVal) : Option Val :=
    match op with
    | .add => some (mk (fAdd fmt x y))
    | .sub => some (mk (fSub fmt x y))
    | .mul => some (mk (fMul fmt x y))
    | .div => some (mk (fDiv fmt x y))
    | .idiv =>
      -- FOAR0001 on zero divisor; FOAR0002 for NaN operands or infinite dividend
      match x, y with
      | .nan, _ => none
      | _, .nan => none
      | .inf _, _ => none
      | _, .zero _ => none
      | _, .inf _ => some (.dec 0)
      | _, _ =>
        match fDiv fmt x y with
        | .fin r => let q := Q.ofInt (Q.trunc r); if decOk q then some (.dec q) else none
        | .zero _ => some (.dec 0)
        | _ => none
    | .mod =>
      match x, y with
      | .nan, _ => some (mk .nan)
      | _, .nan => some (mk .nan)
      | .inf _, _ => some (mk .nan)
      | _, .zero _ => some (mk .nan)
      | a, .inf _ => some (mk a)
      | .zero n, _ => some (mk (.zero n))
      | .fin a, .fin b =>
        let r := a - b * Q.ofInt (Q.trunc (Q.div a b))
        some (mk (if r.num == 0 then .zero (a.num < 0) else fmt.round r))

def numericFunc (name : String) (op : NumOp) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .exactly 2, fun P args =>
    match args with
    | [a, b] => do
      let x ← argNum P a
      let y ← argNum P b
      (numBin P op (promote P x y)).map Obj.val
    | _ => none⟩

/-- Comparison of two numbers after promotion; `none` = NaN involved. -/
def numCmp (P : Params) (a b : Num) : Option Ordering :=
  match promote P a b with
  | (.dec x, .dec y) => some (Q.cmp x y)
  | (.flt x, .flt y) => x.cmp y
  | (.dbl x, .dbl y) => x.cmp y
  | _ => none

/-- A binary numeric predicate over `Option Ordering`. -/
def numericPred (name : String) (g : Option Ordering → Bool) : PredSpec :=
  ⟨Dt.predNs ++ name, .exactly 2, fun P args =>
    match args with
    | [a, b] => do
      let x ← argNum P a
      let y ← argNum P b
      some (g (numCmp P x y))
    | _ => none⟩

/-! ### Casting (Sec. 4.4) -/

/-- Replace tab, line feed, carriage return by a space. -/
def replaceWs (l : CS) : CS :=
  l.map (fun c => if c.toNat == 9 || c.toNat == 10 || c.toNat == 13 then ' ' else c)
/-- XSD `whiteSpace = collapse`. -/
def collapseWs (l : CS) : CS :=
  (((replaceWs l).splitOn ' ').filter (fun p => !p.isEmpty)).intersperse [' '] |>.flatten

/-- XSD 1.1 Sec. 5.4 (transcribed): "All minimally conforming processors must support
    nonnegative year values less than 10000 ... in all datatypes which use the seven-property
    model ... and have a non-absent value for year (i.e. dateTime, dateTimeStamp, date, ...)"
    and "second values to milliseconds (i.e. those expressible with three fraction digits) in
    all datatypes ... (i.e. dateTime, dateTimeStamp, and time)". -/
def yearConf (y : Int) : Bool := 0 ≤ y && y ≤ 9999
def msConf (s : Q) : Bool := (Q.mul s 1000).isInt
def dtConf (d : DTV) : Bool := yearConf d.year && msConf d.second
def dateConf (d : DateV) : Bool := yearConf d.year
def timeConf (t : TimeV) : Bool := msConf t.second

/-- Numeric/boolean source value as an exact rational (for casts between numeric types). -/
def Val.numQ? : Val → Option Q
  | .dec q => some q
  | .bool b => some (if b then 1 else 0)
  | .flt f => f.toQ?
  | .dbl f => f.toQ?
  | _ => none

/-- The casting function to datatype `d` on a value (Sec. 4.4.1-4.4.3, F&O 17.1);
    `none` = outside the domain. -/
def castTo (P : Params) (d : Dt) (v : Val) : Option Val :=
  let strSrc : Option CS := match v with | .str s => some s.toList | _ => none
  let viaLex : Option Val :=
    match v with
    | .str s => d.lexToVal P (mkStr (collapseWs s.toList))
    | _ => none
  -- F&O 17.5 (casting across the type hierarchy) for the types derived from xs:string with a
  -- source that is not a string: cast to xs:string (17.1), then down to the target (17.4),
  -- which succeeds iff the string is in the target's value space (completion pass).
  let viaString : Option Val :=
    match v with
    | .pl _ _ => none
    | .xml _ => none
    | _ => ((v.toStr P).map Val.str).filter (d.inVS P)
  match d with
  | .string => match v with | .pl _ _ => none | _ => (v.toStr P).map Val.str
  | .normalizedString => match strSrc with
    | some l => some (Val.str (mkStr (replaceWs l)))
    | none => viaString
  | .token => match strSrc with
    | some l => some (Val.str (mkStr (collapseWs l)))
    | none => viaString
  | .language | .Name | .NCName | .NMTOKEN => match strSrc with
    | some _ => viaLex
    | none => viaString
  | .plainLiteral => match v with | .pl _ _ => none | .xml _ => none | _ => (v.toStr P).map Val.str
  | .xmlLiteral => match v with
    | .str s => if P.xmlWF s then some (.xml (P.xmlCanon s)) else none
    | _ => none
  | .boolean => match v with
    | .bool b => some (.bool b)
    | .dec q => some (.bool (!q.isZero))
    | .flt f => some (.bool (match f with | .nan => false | .zero _ => false | _ => true))
    | .dbl f => some (.bool (match f with | .nan => false | .zero _ => false | _ => true))
    | _ => viaLex
  | .decimal => match v with
    | .str _ => viaLex.filter (fun r => match r with | .dec q => decOk q | _ => false)
    | _ => (v.numQ?).filter decOk |>.map Val.dec
  | .double => match v with
    | .dbl f => some (.dbl f)
    | .flt (.fin r) => some (.dbl (P.dbl.round r))
    | .flt f => some (.dbl f)
    | .dec q => some (.dbl (if q.num == 0 then .zero false else P.dbl.round q))
    | .bool b => some (.dbl (if b then P.dbl.round 1 else .zero false))
    | _ => viaLex
  | .float => match v with
    | .flt f => some (.flt f)
    | .dbl (.fin r) => some (.flt (P.flt.round r))
    | .dbl f => some (.flt f)
    | .dec q => some (.flt (if q.num == 0 then .zero false else P.flt.round q))
    | .bool b => some (.flt (if b then P.flt.round 1 else .zero false))
    | _ => viaLex
  | .dateTime => match v with
    | .dateTime x => if dtConf x then some v else none
    | .date x => if dateConf x then some (.dateTime ⟨x.year, x.month, x.day, 0, 0, 0, x.tz⟩) else none
    | _ => viaLex.filter (fun r => match r with | .dateTime x => dtConf x | _ => false)
  | .dateTimeStamp => match v with
    | .dateTime x => if dtConf x && x.tz.isSome then some v else none
    | .date x => if x.tz.isSome && dateConf x then some (.dateTime ⟨x.year, x.month, x.day, 0, 0, 0, x.tz⟩) else none
    | _ => viaLex.filter (fun r => match r with | .dateTime x => dtConf x | _ => false)
  | .date => match v with
    | .date x => if dateConf x then some v else none
    | .dateTime x => if yearConf x.year then some (.date ⟨x.year, x.month, x.day, x.tz⟩) else none
    | _ => viaLex.filter (fun r => match r with | .date x => dateConf x | _ => false)
  | .time => match v with
    | .time x => some (.time x)
    | .dateTime x => some (.time ⟨x.hour, x.minute, x.second, x.tz⟩)
    | _ => viaLex
  | .dayTimeDuration => match v with
    | .dur x => some (.dur ⟨0, x.secs⟩)
    | _ => viaLex
  | .yearMonthDuration => match v with
    | .dur x => some (.dur ⟨x.months, 0⟩)
    | _ => viaLex
  | .hexBinary => match v with
    | .hex b => some (.hex b)
    | .b64 b => some (.hex b)
    | _ => viaLex
  | .base64Binary => match v with
    | .b64 b => some (.b64 b)
    | .hex b => some (.b64 b)
    | _ => viaLex
  | .anyURI => match v with
    | .str s => some (.anyURI s)
    | .anyURI s => some (.anyURI s)
    | _ => none
  | _ =>
    -- integer-derived datatypes (including xs:integer, subject to the 16-digit bound)
    let r : Option Val :=
      match v with
      | .str _ => viaLex
      | _ => (v.numQ?).map (fun q => Val.int (Q.trunc q))
    r.filter (fun x => d.inVS P x && (d != .integer || match x with | .dec q => decOk q | _ => false))

/-- Casting function schema `( ?arg; DATATYPE-IRI(?arg) )`; the argument must be a datum of the
    value spaces of XML Schema datatypes (and `xs:string`/`rdf:XMLLiteral` additionally accept
    `rdf:XMLLiteral` values). -/
def castFunc (d : Dt) : FuncSpec :=
  ⟨(if d == .plainLiteral then Dt.rdfNs ++ "PlainLiteral" else d.iri), .exactly 1, fun P args =>
    match args with
    | [.val v] => (castTo P d v).map Obj.val
    | _ => none⟩

/-- `pred:iri-string` (Sec. 4.4.4). -/
def predIriString : PredSpec :=
  ⟨Dt.predNs ++ "iri-string", .exactly 2, fun P args =>
    match args with
    | [iri1, s2] => do
      let str1 ← argStr s2
      some (isAbsIri str1 && iri1 == P.iriDenot str1)
    | _ => none⟩

/-! ### Guards (Sec. 4.1, 4.2, 4.3) -/

/-- `pred:literal-not-identical` (Sec. 4.1.1.1). -/
def predLiteralNotIdentical : PredSpec :=
  ⟨Dt.predNs ++ "literal-not-identical", .exactly 2, fun P args =>
    match args with
    | [.val a, .val b] => some (a.inDTS P && b.inDTS P && a != b)
    | [_, _] => some false
    | _ => none⟩

/-- `pred:is-literal-DATATYPE` (Sec. 4.2). -/
def guardPred (d : Dt) : PredSpec :=
  ⟨Dt.predNs ++ "is-literal-" ++ d.guardName, .exactly 1, fun P args =>
    match args with
    | [.val v] => some (d.inVS P v)
    | [_] => some false
    | _ => none⟩

/-- `pred:is-literal-not-DATATYPE` (Sec. 4.3). -/
def negGuardPred (d : Dt) : PredSpec :=
  ⟨Dt.predNs ++ "is-literal-not-" ++ d.guardName, .exactly 1, fun P args =>
    match args with
    | [.val v] => some (v.inDTS P && !d.inVS P v)
    | [_] => some false
    | _ => none⟩

/-! ### Booleans (Sec. 4.6) -/

def funcNot : FuncSpec :=
  ⟨Dt.funcNs ++ "not", .exactly 1, fun _ args =>
    match args with
    | [a] => (argBool a).map (fun b => Obj.val (.bool (!b)))
    | _ => none⟩

def boolPred (name : String) (g : Bool → Bool → Bool) : PredSpec :=
  ⟨Dt.predNs ++ name, .exactly 2, fun _ args =>
    match args with
    | [a, b] => do
      let x ← argBool a
      let y ← argBool b
      some (g x y)
    | _ => none⟩

/-! ### Strings (Sec. 4.7) -/

/-- Default codepoint collation (F&O 7.3.1): lexicographic by code point. -/
def cpCmp : CS → CS → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs =>
    if a.toNat < b.toNat then .lt else if a.toNat > b.toNat then .gt else cpCmp as bs

def ordInt : Ordering → Int
  | .lt => -1
  | .eq => 0
  | .gt => 1

/-- UTF-8 octets of a code point. -/
def utf8 (n : Nat) : List Nat :=
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

def pctEnc (c : Char) : CS :=
  (utf8 c.toNat).flatMap (fun b => ['%', hexDigitC (b / 16), hexDigitC (b % 16)])

/-- `fn:encode-for-uri`: percent-encode everything except unreserved characters. -/
def encodeForUri (s : String) : String :=
  mkStr (s.toList.flatMap (fun c =>
    let n := c.toNat
    if isAlphaC c || isDigitC c || n == 45 || n == 95 || n == 46 || n == 126 then [c] else pctEnc c))

/-- `fn:iri-to-uri`: percent-encode characters not allowed in a URI. -/
def iriToUri (s : String) : String :=
  mkStr (s.toList.flatMap (fun c =>
    let n := c.toNat
    if 33 ≤ n && n ≤ 126 && n != 34 && n != 60 && n != 62 && n != 92 && n != 94 && n != 96 &&
       n != 123 && n != 124 && n != 125 then [c] else pctEnc c))

/-- `fn:escape-html-uri`: percent-encode everything outside the printable ASCII range 32..126. -/
def escapeHtmlUri (s : String) : String :=
  mkStr (s.toList.flatMap (fun c => if 32 ≤ c.toNat && c.toNat ≤ 126 then [c] else pctEnc c))

/-- Extended reals for `fn:substring` (positions given as `xs:double`s). -/
inductive XR where
  | nan | ninf | pinf
  | fin (q : Q)

def Num.toXR : Num → XR
  | .dec q => .fin q
  | .flt f | .dbl f =>
    match f with
    | .nan => .nan
    | .inf n => if n then .ninf else .pinf
    | .zero _ => .fin 0
    | .fin r => .fin r

def XR.add : XR → XR → XR
  | .nan, _ => .nan
  | _, .nan => .nan
  | .ninf, .pinf => .nan
  | .pinf, .ninf => .nan
  | .ninf, _ => .ninf
  | _, .ninf => .ninf
  | .pinf, _ => .pinf
  | _, .pinf => .pinf
  | .fin a, .fin b => .fin (a + b)

def XR.round : XR → XR
  | .fin q => .fin (Q.ofInt (Q.roundHalfUp q))
  | x => x
def XR.le (x : XR) (p : Q) : Bool :=
  match x with | .nan => false | .ninf => true | .pinf => false | .fin q => Q.ble q p
def XR.gt (x : XR) (p : Q) : Bool :=
  match x with | .nan => false | .ninf => false | .pinf => true | .fin q => Q.blt p q

/-- `fn:substring`: characters at positions `p` (from 1) with `round(start) ≤ p < round(start) +
    round(length)`. -/
def fnSubstring (s : CS) (start : Num) (len : Option Num) : CS :=
  let lo := start.toXR.round
  let hi : XR := match len with | some l => lo.add l.toXR.round | none => .pinf
  ((s.zip (List.range s.length)).filter (fun ci =>
      let p := Q.ofNat' (ci.2 + 1)
      lo.le p && hi.gt p)).map (·.1)

/-- substring before/after the first occurrence of `t` in `s` (codepoint collation). -/
def substrBefore (s t : CS) : CS :=
  match indexOfSub t s with | some k => s.take k | none => []
def substrAfter (s t : CS) : CS :=
  match indexOfSub t s with | some k => s.drop (k + t.length) | none => []

/-- Flags valid following F&O 7.6.1.1: a string over `s`, `m`, `i`, `x`. -/
def validFlags (f : String) : Bool := f.toList.all (fun c => c == 's' || c == 'm' || c == 'i' || c == 'x')

def strFunc (name : String) (ar : Arity) (f : Params → List String → Option String) : FuncSpec :=
  ⟨Dt.funcNs ++ name, ar, fun P args => do
    let ss ← args.mapM argStr
    (f P ss).map Obj.str⟩

/-- Functions on strings taking a collation as an optional last argument whose domain is empty. -/
def collFunc (name : String) (g : CS → CS → Val) : FuncSpec :=
  ⟨Dt.funcNs ++ name, .between 2 3, fun _ args =>
    match args with
    | [a, b] => do
      let x ← argStr a
      let y ← argStr b
      some (.val (g x.toList y.toList))
    | _ => none⟩

def collPred (name : String) (g : CS → CS → Bool) : PredSpec :=
  ⟨Dt.predNs ++ name, .between 2 3, fun _ args =>
    match args with
    | [a, b] => do
      let x ← argStr a
      let y ← argStr b
      some (g x.toList y.toList)
    | _ => none⟩

def funcCompare : FuncSpec := collFunc "compare" (fun a b => Val.int (ordInt (cpCmp a b)))

def funcConcat : FuncSpec :=
  ⟨Dt.funcNs ++ "concat", .atLeast 2, fun P args => do
    let ss ← args.mapM (fun o => match o with
      | .val v => (castTo P Dt.string v).bind (fun r => match r with | .str s => some s | _ => none)
      | _ => none)
    some (Obj.str (String.join ss))⟩

/-- `fn:string-join((s1 ... sn-1), sn)`. -/
def funcStringJoin : FuncSpec :=
  ⟨Dt.funcNs ++ "string-join", .atLeast 2, fun _ args => do
    let ss ← args.mapM argStr
    match ss.reverse with
    | sep :: itemsRev =>
      let items := itemsRev.reverse
      some (Obj.str (mkStr ((items.map String.toList).intersperse sep.toList).flatten))
    | [] => none⟩

def funcSubstring : FuncSpec :=
  ⟨Dt.funcNs ++ "substring", .between 2 3, fun P args =>
    match args with
    | [s, st] => do
      let src ← argStr s
      let a ← argNum P st
      some (Obj.str (mkStr (fnSubstring src.toList a none)))
    | [s, st, ln] => do
      let src ← argStr s
      let a ← argNum P st
      let b ← argNum P ln
      some (Obj.str (mkStr (fnSubstring src.toList a (some b))))
    | _ => none⟩

def funcStringLength : FuncSpec :=
  ⟨Dt.funcNs ++ "string-length", .exactly 1, fun _ args =>
    match args with
    | [a] => (argStr a).map (fun s => Obj.int (s.toList.length : Nat))
    | _ => none⟩

def funcUpper : FuncSpec := strFunc "upper-case" (.exactly 1) (fun P ss => match ss with | [s] => some (P.upper s) | _ => none)
def funcLower : FuncSpec := strFunc "lower-case" (.exactly 1) (fun P ss => match ss with | [s] => some (P.lower s) | _ => none)
def funcEncodeForUri : FuncSpec := strFunc "encode-for-uri" (.exactly 1) (fun _ ss => match ss with | [s] => some (encodeForUri s) | _ => none)
def funcIriToUri : FuncSpec := strFunc "iri-to-uri" (.exactly 1) (fun _ ss => match ss with | [s] => some (iriToUri s) | _ => none)
def funcEscapeHtmlUri : FuncSpec := strFunc "escape-html-uri" (.exactly 1) (fun _ ss => match ss with | [s] => some (escapeHtmlUri s) | _ => none)

def funcSubstringBefore : FuncSpec := collFunc "substring-before" (fun a b => Val.str (mkStr (substrBefore a b)))
def funcSubstringAfter : FuncSpec := collFunc "substring-after" (fun a b => Val.str (mkStr (substrAfter a b)))

def funcReplace : FuncSpec :=
  ⟨Dt.funcNs ++ "replace", .between 3 4, fun P args => do
    let ss ← args.mapM argStr
    match ss with
    | [i, p, r] => (P.regex.replaceP i p r "").map Obj.str
    | [i, p, r, f] => if validFlags f then (P.regex.replaceP i p r f).map Obj.str else none
    | _ => none⟩

def predContains : PredSpec := collPred "contains" (fun a b => (indexOfSub b a).isSome)
def predStartsWith : PredSpec := collPred "starts-with" (fun a b => b.isPrefixOf a)
def predEndsWith : PredSpec := collPred "ends-with" (fun a b => b.reverse.isPrefixOf a.reverse)

def predMatches : PredSpec :=
  ⟨Dt.predNs ++ "matches", .between 2 3, fun P args => do
    let ss ← args.mapM argStr
    match ss with
    | [i, p] => P.regex.matchP i p ""
    | [i, p, f] => if validFlags f then P.regex.matchP i p f else none
    | _ => none⟩

end Owl2Verify.SemWeb.Full.RifDtb
