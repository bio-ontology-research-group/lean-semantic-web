import Owl2Verify.SemWeb.Full.SparqlExpressions.Operators
/-
  SPARQL 1.1 Query Language, section 17.4 (function definitions) and 17.5 (XPath constructor
  functions), 17.6 (extensible value testing), together with the expression language `Expr`
  over which they are evaluated (17.2.1 invocation, functional forms).
  `Expr G` is parametric in the type `G` of graph patterns that occur inside EXISTS / NOT EXISTS.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

/-! ## String helpers (17.4.3) -/

/-- 17.4.3.1.2 Argument Compatibility Rules. -/
def compatible : StrKind → StrKind → Bool
  | .simple, .simple => true
  | .simple, .xsdStr => true
  | .xsdStr, .simple => true
  | .xsdStr, .xsdStr => true
  | .lang l, .lang m => l == m
  | .lang _, .simple => true
  | .lang _, .xsdStr => true
  | _, _ => false

/-- First occurrence of `pat` in `s` (accumulating the reversed prefix). -/
def splitFirstAux (pat : List Char) : List Char → List Char → Option (List Char × List Char)
  | acc, [] => if pat.isPrefixOf [] then some (acc.reverse, []) else none
  | acc, c :: r =>
      if pat.isPrefixOf (c :: r) then some (acc.reverse, (c :: r).drop pat.length)
      else splitFirstAux pat (c :: acc) r

/-- First occurrence of `pat` in `s`: the part before and the part after it. -/
def splitFirst (pat s : List Char) : Option (List Char × List Char) := splitFirstAux pat [] s

/-- fn:substring on integer arguments (1-based). -/
def substrChars (cs : List Char) (start : Int) (len : Option Int) : List Char :=
  let n : Int := cs.length
  let s := max start 1
  let e := match len with
    | none => n + 1
    | some l => min (start + l) (n + 1)
  if e ≤ s then [] else (cs.drop (s - 1).toNat).take (e - s).toNat

/-- 17.4.3.12 CONCAT: kind of the result (with the extension of errata-query-4 to zero arguments). -/
def concatKind : List StrKind → StrKind
  | [] => .simple
  | k :: ks => if ks.all (· == k) then k else .simple

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)
def pctByte (b : UInt8) : List Char := ['%', hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)]
def isUnreservedUri (c : Char) : Bool :=
  c.isAlphanum && c.toNat < 128 || c == '-' || c == '_' || c == '.' || c == '~'

/-- fn:encode-for-uri on a code point. -/
def encodeChar (c : Char) : List Char :=
  if isUnreservedUri c then [c] else (String.singleton c).toUTF8.data.toList.flatMap pctByte

/-- 17.4.3.13 langMatches: basic filtering of RFC 4647 section 3.3.1 (case-insensitive). -/
def langMatchesFn (tag range : String) : Bool :=
  if range == "*" then !tag.isEmpty
  else
    let t := tag.toList.map Char.toLower
    let r := range.toList.map Char.toLower
    t == r || (r ++ ['-']).isPrefixOf t

/-- A basic language range of RFC 4647 section 2.1: `*` or `1*8ALPHA *("-" 1*8alphanum)`. -/
def isBasicRange (s : String) : Bool :=
  s == "*" ||
  (match s.toList.splitOn '-' with
   | [] => false
   | first :: rest =>
      (first.length ≥ 1 && first.length ≤ 8 && first.all Char.isAlpha) &&
      rest.all (fun p => p.length ≥ 1 && p.length ≤ 8 && p.all Char.isAlphanum))

/-! ## 17.4.5 Dates and times -/

/-- Lexical form of the xsd:dayTimeDuration returned by TIMEZONE. -/
def tzDuration (t : Int) : String :=
  let a := t.natAbs
  if a == 0 then "PT0S"
  else (if t < 0 then "-" else "") ++ "PT" ++ (if a / 60 > 0 then toString (a / 60) ++ "H" else "") ++
    (if a % 60 > 0 then toString (a % 60) ++ "M" else "")

/-- Lexical form of the timezone returned by TZ. -/
def tzString : Option Int → String
  | none => ""
  | some 0 => "Z"
  | some t => (if t < 0 then "-" else "+") ++ pad2 (t.natAbs / 60) ++ ":" ++ pad2 (t.natAbs % 60)

/-! ## 17.5 XPath constructor functions (casting) -/

/-- Target types of the casting table (columns). -/
inductive CastTarget where
  | str | flt | dbl | dec | int | dT | bool
  deriving DecidableEq, Repr

/-- Source types of the casting table (rows): `ltrl` = simple literal. -/
inductive CastSrc where
  | str | flt | dbl | dec | int | dT | bool | iri | ltrl
  deriving DecidableEq, Repr

/-- Y = always allowed, N = never allowed, M = dependent on the lexical value. -/
inductive CastAllowed where
  | Y | N | M
  deriving DecidableEq, Repr

/-- The table of 17.5, row by row (columns: str flt dbl dec int dT bool). -/
def castTable : CastSrc → CastTarget → CastAllowed
  | .str, t => match t with
      | .str => .Y | .flt => .M | .dbl => .M | .dec => .M | .int => .M | .dT => .M | .bool => .M
  | .flt, t => match t with
      | .str => .Y | .flt => .Y | .dbl => .Y | .dec => .M | .int => .M | .dT => .N | .bool => .Y
  | .dbl, t => match t with
      | .str => .Y | .flt => .Y | .dbl => .Y | .dec => .M | .int => .M | .dT => .N | .bool => .Y
  | .dec, t => match t with
      | .str => .Y | .flt => .Y | .dbl => .Y | .dec => .Y | .int => .Y | .dT => .N | .bool => .Y
  | .int, t => match t with
      | .str => .Y | .flt => .Y | .dbl => .Y | .dec => .Y | .int => .Y | .dT => .N | .bool => .Y
  | .dT, t => match t with
      | .str => .Y | .flt => .N | .dbl => .N | .dec => .N | .int => .N | .dT => .Y | .bool => .N
  | .bool, t => match t with
      | .str => .Y | .flt => .Y | .dbl => .Y | .dec => .Y | .int => .Y | .dT => .N | .bool => .Y
  | .iri, t => match t with
      | .str => .Y | .flt => .N | .dbl => .N | .dec => .N | .int => .N | .dT => .N | .bool => .N
  | .ltrl, t => match t with
      | .str => .Y | .flt => .M | .dbl => .M | .dec => .M | .int => .M | .dT => .M | .bool => .M

def CastTarget.iri : CastTarget → String
  | .str => xsdString | .flt => xsdFloat | .dbl => xsdDouble | .dec => xsdDecimal
  | .int => xsdInteger | .dT => xsdDateTime | .bool => xsdBoolean

def castTargetOfIri (s : String) : Option CastTarget :=
  [CastTarget.str, .flt, .dbl, .dec, .int, .dT, .bool].find? (·.iri == s)

/-- Classify the operand of a constructor function. -/
def castSrc : Term → Option CastSrc
  | .iri _ => some .iri
  | .bnode _ => none
  | .lit (.plain _ none) => some .ltrl
  | .lit (.plain _ (some _)) => none
  | .lit (.typed _ dt) =>
      if dt == xsdString then some .str
      else if dt == xsdFloat then some .flt
      else if dt == xsdDouble then some .dbl
      else if dt == xsdDecimal then some .dec
      else if isIntegerDatatype dt then some .int
      else if dt == xsdDateTime then some .dT
      else if dt == xsdBoolean then some .bool
      else none

/-- Casting a value to the target type: "Casting an IRI to an xsd:string produces a typed literal
with a lexical value of the codepoints comprising the IRI"; "Casting a simple literal to any XML
Schema datatype is defined as the product of casting an xsd:string with the string value equal to
the lexical value of the literal"; the remaining cells are XPath's casts. -/
def castTo (P : Params) (tgt : CastTarget) (t : Term) : Option Term :=
  match castSrc t with
  | none => none
  | some src =>
    if castTable src tgt == .N then none else
    let fromStr (lex : String) : Option Term :=
      match tgt with
      | .str => some (.lit (.typed lex xsdString))
      | .flt => (P.flt.ofString lex).map (fun x => NumVal.toTerm P (.flt x))
      | .dbl => (P.dbl.ofString lex).map (fun x => NumVal.toTerm P (.dbl x))
      | .dec => (parseDecimal lex).map (fun d => NumVal.toTerm P (.dec d))
      | .int => (parseInteger lex).map (fun n => NumVal.toTerm P (.int n))
      | .dT => (parseDateTime lex).map (fun d => .lit (.typed d.lexical xsdDateTime))
      | .bool => (parseBoolean lex).map boolTerm
    let fromNum (v : NumVal P) : Option Term :=
      match tgt with
      | .str => some (.lit (.typed (match NumVal.toTerm P v with
                                    | .lit (.typed l _) => l
                                    | _ => "") xsdString))
      | .flt => some (NumVal.toTerm P (.flt (match v with
                | .int n => P.flt.ofInt n
                | .dec d => P.flt.ofDec d
                | .flt x => x
                | .dbl x => P.dblToFlt x)))
      | .dbl => some (NumVal.toTerm P (NumVal.lift P .dbl v))
      | .dec => match v with
          | .int n => some (NumVal.toTerm P (.dec (Dec.ofInt n)))
          | .dec d => some (NumVal.toTerm P (.dec d))
          | .flt x => (P.flt.toDec x).map (fun d => NumVal.toTerm P (.dec d))
          | .dbl x => (P.dbl.toDec x).map (fun d => NumVal.toTerm P (.dec d))
      | .int => match v with
          | .int n => some (NumVal.toTerm P (.int n))
          | .dec d => some (NumVal.toTerm P (.int (Dec.truncInt d)))
          | .flt x => (P.flt.toInt x).map (fun n => NumVal.toTerm P (.int n))
          | .dbl x => (P.dbl.toInt x).map (fun n => NumVal.toTerm P (.int n))
      | .bool => some (boolTerm (NumVal.isTrue P v))
      | .dT => none
    match src, t with
    | .iri, .iri s => some (.lit (.typed s xsdString))
    | .ltrl, .lit (.plain lex _) => fromStr lex
    | .str, .lit (.typed lex _) => fromStr lex
    | .bool, _ =>
        match asBool t with
        | none => none
        | some b =>
          match tgt with
          | .str => some (.lit (.typed (if b then "true" else "false") xsdString))
          | .bool => some (boolTerm b)
          | .flt => some (NumVal.toTerm P (.flt (P.flt.ofInt (if b then 1 else 0))))
          | .dbl => some (NumVal.toTerm P (.dbl (P.dbl.ofInt (if b then 1 else 0))))
          | .dec => some (NumVal.toTerm P (.dec (Dec.ofInt (if b then 1 else 0))))
          | .int => some (NumVal.toTerm P (.int (if b then 1 else 0)))
          | .dT => none
    | .dT, _ =>
        match asDateTime t with
        | none => none
        | some d =>
          match tgt with
          | .str => some (.lit (.typed d.lexical xsdString))
          | .dT => some (.lit (.typed d.lexical xsdDateTime))
          | _ => none
    | _, _ =>
        match asNum P t with
        | none => none
        | some v => fromNum v

/-! ## The expression language -/

/-- The built-in functions of 17.4 that are evaluated strictly on RDF terms. -/
inductive Builtin where
  | str | lang | langMatches | datatype | iri | bnode | rand | abs | ceil | floor | round
  | concat | substr | strlen | replace | ucase | lcase | encodeForUri
  | contains | strstarts | strends | strbefore | strafter
  | year | month | day | hours | minutes | seconds | timezone | tz | now | uuid | struuid
  | md5 | sha1 | sha256 | sha384 | sha512 | strlang | strdt
  | isIri | isBlank | isLiteral | isNumeric | regex
  deriving DecidableEq, Repr

def Builtin.name : Builtin → String
  | .str => "STR" | .lang => "LANG" | .langMatches => "LANGMATCHES" | .datatype => "DATATYPE"
  | .iri => "IRI" | .bnode => "BNODE" | .rand => "RAND" | .abs => "ABS" | .ceil => "CEIL"
  | .floor => "FLOOR" | .round => "ROUND" | .concat => "CONCAT" | .substr => "SUBSTR"
  | .strlen => "STRLEN" | .replace => "REPLACE" | .ucase => "UCASE" | .lcase => "LCASE"
  | .encodeForUri => "ENCODE_FOR_URI" | .contains => "CONTAINS" | .strstarts => "STRSTARTS"
  | .strends => "STRENDS" | .strbefore => "STRBEFORE" | .strafter => "STRAFTER"
  | .year => "YEAR" | .month => "MONTH" | .day => "DAY" | .hours => "HOURS"
  | .minutes => "MINUTES" | .seconds => "SECONDS" | .timezone => "TIMEZONE" | .tz => "TZ"
  | .now => "NOW" | .uuid => "UUID" | .struuid => "STRUUID" | .md5 => "MD5" | .sha1 => "SHA1"
  | .sha256 => "SHA256" | .sha384 => "SHA384" | .sha512 => "SHA512" | .strlang => "STRLANG"
  | .strdt => "STRDT" | .isIri => "isIRI" | .isBlank => "isBLANK" | .isLiteral => "isLITERAL"
  | .isNumeric => "isNUMERIC" | .regex => "REGEX"

/-- Aggregate functions (the grammar's `Aggregate`; their evaluation belongs to section 18.5). -/
inductive AggKind where
  | count | sum | min | max | avg | sample | groupConcat
  /-- A custom aggregate: "syntactically a function call", written with DISTINCT (19.8). -/
  | custom (iri : String)
  deriving DecidableEq, Repr

/-- SPARQL expressions (abstract syntax of the grammar's `Expression`), parametric in the type `G`
of graph patterns inside EXISTS / NOT EXISTS.  `site` numbers the call sites of the
non-deterministic functions (BNODE, RAND, UUID, STRUUID). -/
inductive Expr (G : Type) where
  | var (v : String)
  | term (t : Term)
  | unary (op : Operator) (a : Expr G)
  | binary (op : Operator) (a b : Expr G)
  | inList (neg : Bool) (lhs : Expr G) (es : List (Expr G))
  | bound (v : String)
  | ifE (c t e : Expr G)
  | coalesce (es : List (Expr G))
  | exists (neg : Bool) (g : G)
  | sameTerm (a b : Expr G)
  | call (f : Builtin) (site : Nat) (args : List (Expr G))
  | ext (iri : String) (args : List (Expr G))
  | agg (k : AggKind) (distinct : Bool) (args : List (Expr G)) (sep : Option String)

/-- 17.2.1 Invocation context: the solution mapping μ, the solution number, the oracle for
`Exists` (17.4.1.4) and the oracle for aggregates. -/
structure Ctx (G : Type) where
  mu : String → Option Term
  sol : Nat
  existsEval : G → (String → Option Term) → Bool
  aggEval : AggKind → Bool → List (Expr G) → Option String → Option Term

def allSome : List (Option Term) → Option (List Term)
  | [] => some []
  | none :: _ => none
  | some t :: r => (allSome r).map (t :: ·)

/-- The built-in functions applied to already-evaluated arguments. -/
def callBuiltin (P : Params) (sol site : Nat) (f : Builtin) (args : List Term) : Option Term :=
  match f, args with
  -- 17.4.2 functions on RDF terms
  | .isIri, [t] => some (boolTerm (match t with | .iri _ => true | _ => false))
  | .isBlank, [t] => some (boolTerm (match t with | .bnode _ => true | _ => false))
  | .isLiteral, [t] => some (boolTerm (match t with | .lit _ => true | _ => false))
  | .isNumeric, [t] => some (boolTerm (asNum P t).isSome)
  | .str, [t] =>
      match t with
      | .iri s => some (.lit (.plain s none))
      | .lit (.plain lex _) => some (.lit (.plain lex none))
      | .lit (.typed lex _) => some (.lit (.plain lex none))
      | .bnode _ => none
  | .lang, [t] =>
      match t with
      | .lit (.plain _ l) => some (.lit (.plain (l.getD "") none))
      | .lit (.typed _ _) => some (.lit (.plain "" none))
      | _ => none
  | .datatype, [t] =>
      match t with
      | .lit (.typed _ dt) => some (.iri dt)
      | .lit (.plain _ none) => some (.iri xsdString)
      | .lit (.plain _ (some _)) => some (.iri rdfLangString)
      | _ => none
  | .iri, [t] =>
      match t with
      | .iri s => some (.iri s)
      | _ => match strLit t with
        | some (lex, .simple) => (P.resolveIri lex).map Term.iri
        | some (lex, .xsdStr) => (P.resolveIri lex).map Term.iri
        | _ => none
  | .bnode, [] => some (.bnode (P.bnodeAt sol site))
  | .bnode, [t] =>
      match strLit t with
      | some (lex, .simple) => some (.bnode (P.bnodeLabelAt sol lex))
      | some (lex, .xsdStr) => some (.bnode (P.bnodeLabelAt sol lex))
      | _ => none
  | .strdt, [a, b] =>
      match a, b with
      | .lit (.plain lex none), .iri dt => some (.lit (.typed lex dt))
      | _, _ => none
  | .strlang, [a, b] =>
      match a, b with
      | .lit (.plain lex none), .lit (.plain tag none) => some (.lit (.plain lex (some tag)))
      | _, _ => none
  | .uuid, [] => some (.iri ("urn:uuid:" ++ P.uuidAt sol site))
  | .struuid, [] => some (.lit (.plain (P.uuidAt sol site) none))
  -- 17.4.3 functions on strings
  | .strlen, [t] => (strLit t).map (fun p => NumVal.toTerm P (.int (p.1.length : Nat)))
  | .substr, a :: s :: rest =>
      match strLit a, asNum P s with
      | some (lex, k), some (.int st) =>
          match rest with
          | [] => some (k.mkTerm (String.ofList (substrChars lex.toList st none)))
          | [l] => match asNum P l with
              | some (.int ln) => some (k.mkTerm (String.ofList (substrChars lex.toList st (some ln))))
              | _ => none
          | _ => none
      | _, _ => none
  | .ucase, [t] => (strLit t).map (fun p => p.2.mkTerm (P.ucase p.1))
  | .lcase, [t] => (strLit t).map (fun p => p.2.mkTerm (P.lcase p.1))
  | .strstarts, [a, b] =>
      match strLit a, strLit b with
      | some (x, kx), some (y, ky) =>
          if compatible kx ky then some (boolTerm (y.toList.isPrefixOf x.toList)) else none
      | _, _ => none
  | .strends, [a, b] =>
      match strLit a, strLit b with
      | some (x, kx), some (y, ky) =>
          if compatible kx ky then some (boolTerm (y.toList.isSuffixOf x.toList)) else none
      | _, _ => none
  | .contains, [a, b] =>
      match strLit a, strLit b with
      | some (x, kx), some (y, ky) =>
          if compatible kx ky then some (boolTerm (splitFirst y.toList x.toList).isSome) else none
      | _, _ => none
  | .strbefore, [a, b] =>
      match strLit a, strLit b with
      | some (x, kx), some (y, ky) =>
          if compatible kx ky then
            match splitFirst y.toList x.toList with
            | some (bef, _) => some (kx.mkTerm (String.ofList bef))
            | none => some (.lit (.plain "" none))
          else none
      | _, _ => none
  | .strafter, [a, b] =>
      match strLit a, strLit b with
      | some (x, kx), some (y, ky) =>
          if compatible kx ky then
            match splitFirst y.toList x.toList with
            | some (_, aft) => some (kx.mkTerm (String.ofList aft))
            | none => some (.lit (.plain "" none))
          else none
      | _, _ => none
  | .encodeForUri, [t] =>
      (strLit t).map (fun p => .lit (.plain (String.ofList (p.1.toList.flatMap encodeChar)) none))
  | .concat, ts =>
      match ts.mapM strLit with
      | none => none
      | some ps => some ((concatKind (ps.map (·.2))).mkTerm (String.join (ps.map (·.1))))
  | .langMatches, [a, b] =>
      match strLit a, strLit b with
      | some (tag, .simple), some (rng, .simple) =>
          if isBasicRange rng then some (boolTerm (langMatchesFn tag rng)) else none
      | _, _ => none
  | .regex, t :: pat :: rest =>
      match strLit t, strLit pat with
      | some (txt, _), some (p, .simple) =>
          match rest with
          | [] => (P.regexMatches txt p "").map boolTerm
          | [fl] => match strLit fl with
              | some (flags, .simple) => (P.regexMatches txt p flags).map boolTerm
              | _ => none
          | _ => none
      | _, _ => none
  | .replace, t :: pat :: rep :: rest =>
      match strLit t, strLit pat, strLit rep with
      | some (txt, k), some (p, .simple), some (r, .simple) =>
          match rest with
          | [] => (P.regexReplace txt p r "").map (fun s => k.mkTerm s)
          | [fl] => match strLit fl with
              | some (flags, .simple) => (P.regexReplace txt p r flags).map (fun s => k.mkTerm s)
              | _ => none
          | _ => none
      | _, _, _ => none
  -- 17.4.4 functions on numerics
  | .abs, [t] => (asNum P t).map (fun v => NumVal.toTerm P (NumVal.abs P v))
  | .round, [t] => (asNum P t).map (fun v => NumVal.toTerm P (NumVal.round P v))
  | .ceil, [t] => (asNum P t).map (fun v => NumVal.toTerm P (NumVal.ceil P v))
  | .floor, [t] => (asNum P t).map (fun v => NumVal.toTerm P (NumVal.floor P v))
  | .rand, [] => some (NumVal.toTerm P (.dbl (P.randAt sol site)))
  -- 17.4.5 functions on dates and times
  | .now, [] => some (.lit (.typed P.now.lexical xsdDateTime))
  | .year, [t] => (asDateTime t).map (fun d => NumVal.toTerm P (.int d.year))
  | .month, [t] => (asDateTime t).map (fun d => NumVal.toTerm P (.int (d.month : Nat)))
  | .day, [t] => (asDateTime t).map (fun d => NumVal.toTerm P (.int (d.day : Nat)))
  | .hours, [t] => (asDateTime t).map (fun d => NumVal.toTerm P (.int (d.hour : Nat)))
  | .minutes, [t] => (asDateTime t).map (fun d => NumVal.toTerm P (.int (d.minute : Nat)))
  | .seconds, [t] => (asDateTime t).map (fun d => NumVal.toTerm P (.dec d.second))
  | .timezone, [t] =>
      match asDateTime t with
      | some d => match d.tz with
          | some z => some (.lit (.typed (tzDuration z) xsdDayTimeDuration))
          | none => none
      | none => none
  | .tz, [t] => (asDateTime t).map (fun d => .lit (.plain (tzString d.tz) none))
  -- 17.4.6 hash functions
  | .md5, [t] => hashArg P.md5 t
  | .sha1, [t] => hashArg P.sha1 t
  | .sha256, [t] => hashArg P.sha256 t
  | .sha384, [t] => hashArg P.sha384 t
  | .sha512, [t] => hashArg P.sha512 t
  | _, _ => none
where
  hashArg (h : String → String) (t : Term) : Option Term :=
    match strLit t with
    | some (lex, .simple) => some (.lit (.plain (h lex) none))
    | some (lex, .xsdStr) => some (.lit (.plain (h lex) none))
    | _ => none

/-- 17.3.1 / 17.6: an extension may supply a result only where the document gives an error. -/
def withExt (P : Params) (name : String) (args : List Term) (base : Option Term) : Option Term :=
  match base with
  | some v => some v
  | none => P.extErr name args

theorem withExt_conservative (P : Params) (n : String) (args : List Term) (v : Term) :
    withExt P n args (some v) = some v := rfl

mutual
/-- Evaluation of an expression under a solution mapping. -/
def Expr.eval {G : Type} (P : Params) (c : Ctx G) : Expr G → Option Term
  | .var v => c.mu v
  | .term t => some t
  | .unary op a => applyUnary P op (a.eval P c)
  | .binary op a b => applyBinaryExt P op (a.eval P c) (b.eval P c)
  | .inList neg l es =>
      match l.eval P c with
      | none => none
      | some lt =>
          (inEval P c neg lt es (some neg)).map boolTerm
  | .bound v => some (boolTerm (c.mu v).isSome)
  | .ifE k t e =>
      match ebvOpt P (k.eval P c) with
      | some true => t.eval P c
      | some false => e.eval P c
      | none => none
  | .coalesce es => coalesceEval P c es
  | .exists neg g => some (boolTerm (if neg then !(c.existsEval g c.mu) else c.existsEval g c.mu))
  | .sameTerm a b =>
      match a.eval P c, b.eval P c with
      | some x, some y => some (boolTerm (decide (x = y)))
      | _, _ => none
  | .call f site args =>
      match allSome (evalArgs P c args) with
      | none => none
      | some ts => withExt P f.name ts (callBuiltin P c.sol site f ts)
  | .ext iri args =>
      match allSome (evalArgs P c args) with
      | none => none
      | some ts =>
          match castTargetOfIri iri, ts with
          | some tg, [t] => withExt P iri ts (castTo P tg t)
          | _, _ => P.extFun iri ts
  | .agg k d args sep => c.aggEval k d args sep

def evalArgs {G : Type} (P : Params) (c : Ctx G) : List (Expr G) → List (Option Term)
  | [] => []
  | e :: r => e.eval P c :: evalArgs P c r

/-- COALESCE: the first expression that evaluates without error. -/
def coalesceEval {G : Type} (P : Params) (c : Ctx G) : List (Expr G) → Option Term
  | [] => none
  | e :: r => match e.eval P c with
      | some t => some t
      | none => coalesceEval P c r

/-- IN / NOT IN: fold of `(lhs = e1) || (lhs = e2) || ...` (resp. `!=` with `&&`), the
left-hand side being evaluated once. -/
def inEval {G : Type} (P : Params) (c : Ctx G) (neg : Bool) (l : Term) :
    List (Expr G) → Option Bool → Option Bool
  | [], acc => acc
  | e :: r, acc =>
      let cmp := ebvOpt P (applyBinaryExt P (if neg then .ne else .eq) (some l) (e.eval P c))
      inEval P c neg l r (if neg then land acc cmp else lor acc cmp)
end

end Owl2Verify.SemWeb.Full.SparqlExpressions
