import Owl2Verify.SemWeb.Full.RifDtb.Builtins3

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Complete
  Completion pass (December 2026): the text-level grammar of constants (RIF-DTB Section 2.2.2),
  built from the SPARQL 1.0 terminal productions the document reuses (IRI_REF, PNAME_NS,
  PNAME_LN, PN_PREFIX, PN_LOCAL, NumericLiteral, escape sequences), BCP 47 `langtag` (module
  `Grammars`) and XML Names `NCName`; and relative-IRI resolution with RFC 3986 Section 5.2
  (Section 2.2.3).
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

open Pr

/-! ### SPARQL 1.0 terminals reused by the grammar of Section 2.2.2 -/

/-- SPARQL `PN_CHARS_BASE` -/
def pnCharsBase (c : Char) : Bool :=
  let n := c.toNat
  (65 ≤ n && n ≤ 90) || (97 ≤ n && n ≤ 122) || (0xC0 ≤ n && n ≤ 0xD6) || (0xD8 ≤ n && n ≤ 0xF6) ||
  (0xF8 ≤ n && n ≤ 0x2FF) || (0x370 ≤ n && n ≤ 0x37D) || (0x37F ≤ n && n ≤ 0x1FFF) ||
  (0x200C ≤ n && n ≤ 0x200D) || (0x2070 ≤ n && n ≤ 0x218F) || (0x2C00 ≤ n && n ≤ 0x2FEF) ||
  (0x3001 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0xEFFFF)
/-- SPARQL `PN_CHARS_U ::= PN_CHARS_BASE | '_'` -/
def pnCharsU (c : Char) : Bool := pnCharsBase c || c == '_'
/-- SPARQL `PN_CHARS ::= PN_CHARS_U | '-' | [0-9] | #x00B7 | [#x0300-#x036F] | [#x203F-#x2040]` -/
def pnChars (c : Char) : Bool :=
  let n := c.toNat
  pnCharsU c || c == '-' || isDigitC c || n == 0xB7 || (0x300 ≤ n && n ≤ 0x36F) ||
  (0x203F ≤ n && n ≤ 0x2040)
/-- `PN_PREFIX ::= PN_CHARS_BASE ((PN_CHARS|'.')* PN_CHARS)?` -/
def pnPrefixP : Pr :=
  seq (chr pnCharsBase) (opt (seq (many (alt (chr pnChars) (ch '.'))) (chr pnChars)))
/-- `PN_LOCAL ::= ( PN_CHARS_U | [0-9] ) ((PN_CHARS|'.')* PN_CHARS)?` -/
def pnLocalP : Pr :=
  seq (chr (fun c => pnCharsU c || isDigitC c))
      (opt (seq (many (alt (chr pnChars) (ch '.'))) (chr pnChars)))
/-- `PNAME_NS ::= PN_PREFIX? ':'` -/
def pnameNsP : Pr := seq (opt pnPrefixP) (ch ':')
/-- `PNAME_LN ::= PNAME_NS PN_LOCAL` -/
def pnameLnP : Pr := seq pnameNsP pnLocalP
/-- `IRI_REF ::= '<' ([^<>"{}|^`\]-[#x00-#x20])* '>'` -/
def iriRefChar (c : Char) : Bool :=
  0x20 < c.toNat && !['<', '>', '"', '{', '}', '|', '^', '`', '\\'].contains c
def iriRefP : Pr := seqs [ch '<', many (chr iriRefChar), ch '>']
def exponentP : Pr := seqs [chr (fun c => c == 'e' || c == 'E'), opt (chr (fun c => c == '+' || c == '-')), many1 digitP]
/-- `INTEGER ::= [0-9]+` -/
def integerP : Pr := many1 digitP
/-- `DECIMAL ::= [0-9]+ '.' [0-9]* | '.' [0-9]+` -/
def decimalP : Pr := alt (seqs [many1 digitP, ch '.', many digitP]) (seq (ch '.') (many1 digitP))
/-- `DOUBLE` -/
def doubleP : Pr :=
  alts [seqs [many1 digitP, ch '.', many digitP, exponentP], seqs [ch '.', many1 digitP, exponentP],
        seqs [many1 digitP, exponentP]]
/-- `NumericLiteral` (unsigned, positive and negative alternatives) -/
def numericLiteralP : Pr :=
  seq (opt (chr (fun c => c == '+' || c == '-'))) (alts [doubleP, decimalP, integerP])

/-! ### UNICODESTRING -/

/-- The single-character escapes of SPARQL `ECHAR` (`\t \b \n \r \f \\ \" \'`): code point of
    the escaped character. -/
def echarCode : Char → Option Nat
  | 't' => some 9
  | 'b' => some 8
  | 'n' => some 10
  | 'r' => some 13
  | 'f' => some 12
  | '\\' => some 92
  | '"' => some 34
  | '\'' => some 39
  | _ => none

/-- `UNICODESTRING`: "any Unicode string where quotes are escaped and additionally all the other
    escape sequences defined in [SPARQL] grammarEscapes (`\t \b \n \r \f \\ \" \'`) and
    codepointEscape (`\uXXXX`, `\UXXXXXXXX`) are allowed".  Scans the body of a quoted string
    after its opening quote; returns the decoded characters and the rest after the closing quote.
    Raw line feeds are accepted (Observation 29). -/
def scanString : Nat → CS → CS → Option (CS × CS)
  | 0, _, _ => none
  | _ + 1, acc, '"' :: r => some (acc.reverse, r)
  | n + 1, acc, '\\' :: c :: r =>
    -- `codepointEscape`: `\uXXXX` and `\UXXXXXXXX`
    let k : Nat := if c == 'u' then 4 else if c == 'U' then 8 else 0
    if k != 0 then
      let ds := r.take k
      if ds.length == k && ds.all (fun d => (hexVal d).isSome) then
        let v := ds.foldl (fun a d => a * 16 + (hexVal d).getD 0) 0
        if Nat.isValidChar v then scanString n (Char.ofNat v :: acc) (r.drop k) else none
      else none
    else
      match echarCode c with
      | some x => scanString n (Char.ofNat x :: acc) r
      | none => none
  | n + 1, acc, c :: r => scanString n (c :: acc) r
  | _ + 1, _, [] => none

/-! ### The EBNF of Section 2.2.2 -/

/-- `SYMSPACE ::= ANGLEBRACKIRI | CURIE`, `ANGLEBRACKIRI ::= IRI_REF`, `CURIE ::= PNAME_LN | PNAME_NS` -/
def parseSymRef (l : CS) : Option SymRef :=
  match l with
  | '<' :: _ =>
    if Pr.full iriRefP l then some (.angle (mkStr ((l.drop 1).dropLast))) else none
  | _ =>
    match l.span (· != ':') with
    | (p, ':' :: loc) =>
      if (p.isEmpty || Pr.full pnPrefixP p) && (loc.isEmpty || Pr.full pnLocalP loc)
      then some (.curie (mkStr p) (mkStr loc)) else none
    | _ => none

/-- `Const ::= '"' UNICODESTRING '"^^' SYMSPACE | CONSTSHORT` and
    `CONSTSHORT ::= ANGLEBRACKIRI | CURIE | '"' UNICODESTRING '"' | NumericLiteral | '_' NCName
                  | '"' UNICODESTRING '"' '@' langtag`, as a recogniser that also reads off the
    abstract syntax (`ConstSyntax`). -/
def parseConstText (s : String) : Option ConstSyntax :=
  let l := s.toList
  match l with
  | '"' :: r =>
    match scanString (r.length + 1) [] r with
    | some (str, rest) =>
      match rest with
      | [] => some (.shortString (mkStr str))
      | '@' :: lt => if Pr.full langtagP lt then some (.shortPlain (mkStr str) (mkStr lt)) else none
      | '^' :: '^' :: sy => (parseSymRef sy).map (fun sr => .long (mkStr str) sr)
      | _ => none
    | none => none
  | '<' :: _ => (parseSymRef l).map .shortIri
  | '_' :: r => if isNCName r then some (.shortLocal (mkStr r)) else none
  | c :: _ =>
    if isDigitC c || c == '.' || c == '+' || c == '-' then
      if Pr.full numericLiteralP l then some (.shortNumeric s) else none
    else (parseSymRef l).map .shortIri
  | [] => none

/-- Expansion of a constant given as text, resolving relative IRIs with RFC 3986 Section 5.2
    (Section 2.2.3: "using only the basic algorithm in Section 5.2"). -/
def Directives.expandText (P : Params) (d : Directives) (s : String) : Option Const :=
  (parseConstText s).bind (Directives.expand P resolveRfc3986 d)

/-! ### 4.11.2 Item comparison -/

/-- Section 4.11.2: list items are compared "using normal RIF equality testing, not datatype
    equality": in a semantic structure `I(a = b) = t` iff `I(a) = I(b)`, i.e. equality of the
    domain elements (`Obj`), so `1` (an `xs:integer`/`xs:decimal` value) and `1.0e0` (an
    `xs:double` value) are different items although `pred:numeric-equal` holds for them. -/
def itemEq (a b : Obj) : Bool := a == b

/-- Section 4.1.1: "Identity for typed literals is defined as being the same point in the value
    space for that type"; RIF-BLD: `Itruth(I(x = y)) = t` iff `I(x) = I(y)`. -/
def rifEquality (a b : Obj) : Bool := a == b

/-! ### 2.3 xs:double and xs:float (XSD 1.1 Sections 3.3.4, 3.3.5) -/

/-- XSD 1.1 Sec. 3.3.5: the finite values of `xs:double` are "m × 2^e, where m is an integer whose
    absolute value is less than 2^53, and e is an integer between −1074 and 971, inclusive",
    and the lexical mapping rounds with `floatingPointRound(nV, 53, −1074, 971)` (round half to
    even).  In IEEE terms: 53 significand bits, exponents −1022 .. 1023 (−1074 = −1022 − 52,
    971 = 1023 − 52).  Overflow: the algorithm's last step returns `s × nV` only "when
    nV < 2^cWidth × 2^eMax" and ±INF otherwise, so a number that rounds up to 2^1024 gives INF,
    as in IEEE 754 (Observation 36, refuted on review: XSD 1.1 has no defect here). -/
def xsdDouble : FloatFormat := FloatFormat.ieee 53 (-1022) 1023
/-- XSD 1.1 Sec. 3.3.4: `xs:float`, |m| < 2^24, −149 ≤ e ≤ 104, `floatingPointRound(nV, 24, −149, 104)`. -/
def xsdFloat : FloatFormat := FloatFormat.ieee 24 (-126) 127

/-- The floating-point parameters are those XSD 1.1 defines.  Every statement about a dialect
    that implements XSD floating point can assume this. -/
def Params.XsdFloats (P : Params) : Prop := P.dbl = xsdDouble ∧ P.flt = xsdFloat

theorem Params.ref_xsdFloats : Params.ref.XsdFloats := ⟨rfl, rfl⟩


end Owl2Verify.SemWeb.Full.RifDtb
