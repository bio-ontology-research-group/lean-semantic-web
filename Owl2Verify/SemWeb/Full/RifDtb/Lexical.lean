import Owl2Verify.SemWeb.Full.RifDtb.Values

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Lexical
  RIF-DTB Sections 2.1, 2.2.1, 2.3: the parameters of the translation, value spaces,
  lexical spaces and lexical-to-value mappings of every datatype of the list in Section 2.3,
  the symbol spaces `rif:iri` and `rif:local`, canonical string forms (used by casting).
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-! ### Parameters -/

/-- PARAMETER: the XPath regular-expression machinery (F&O Section 7.6).  `matchP input pattern
    flags` is `fn:matches`, `replaceP input pattern replacement flags` is `fn:replace`; `none`
    stands for an XPath error (invalid pattern, zero-length match for `replace`, ...). -/
structure RegexEngine where
  matchP : String → String → String → Option Bool
  replaceP : String → String → String → String → Option String

/-- Everything RIF-DTB delegates to other specifications or to the implementation.  Where the
    text assumes properties of these, they are proof fields. -/
structure Params where
  /-- `DTS`, the set of datatypes of the dialect (Sec. 2.3) -/
  dts : List Dt
  /-- `xs:double` format (floating point is delegated to XSD) -/
  dbl : FloatFormat
  /-- `xs:float` format -/
  flt : FloatFormat
  /-- implicit timezone of the XPath dynamic context (minutes), used when comparing date/time
      values of which one has no timezone -/
  implicitTz : Int
  /-- BCP 47 well-formed language tags (Sec. 4.10) -/
  langTag : String → Bool
  /-- lexical space of `rdf:XMLLiteral` (RDF Concepts: well-balanced XML content) -/
  xmlWF : String → Bool
  /-- canonical (exclusive C14N) form; the XML value of a lexical form is represented by it -/
  xmlCanon : String → String
  xml_canon_wf : ∀ s, xmlWF s = true → xmlWF (xmlCanon s) = true
  xml_canon_idem : ∀ s, xmlWF s = true → xmlCanon (xmlCanon s) = xmlCanon s
  xml_nonempty : ∃ s, xmlWF s = true
  /-- lexical space of `rif:iri`: absolute IRIs (RFC 3987) -/
  absIri : String → Bool
  iri_nonempty : ∃ s, absIri s = true
  /-- the interpretation `IC("str"^^rif:iri)` of IRI constants (used by `pred:iri-string`) -/
  iriDenot : String → Obj
  /-- Unicode case mappings (`fn:upper-case`, `fn:lower-case`) -/
  upper : String → String
  lower : String → String
  /-- XPath regular expressions -/
  regex : RegexEngine

/-! ### Lexical spaces and lexical-to-value mappings -/

def parseSign : CS → Bool × CS
  | '+' :: r => (false, r)
  | '-' :: r => (true, r)
  | r => (false, r)

/-- `[0-9]+ ('.' [0-9]*)? | '.' [0-9]+` as an exact rational. -/
def parseDecimalMag (l : CS) : Option Q :=
  let (ip, rest) := l.span isDigitC
  match rest with
  | [] => if ip.isEmpty then none else some (Q.ofNat' (natOfDigits ip))
  | '.' :: fp =>
    if !(fp.all isDigitC) || (ip.isEmpty && fp.isEmpty) then none
    else some (Q.mk' ((natOfDigits (ip ++ fp) : Nat) : Int) (10 ^ fp.length))
  | _ => none

/-- Lexical mapping of `xs:decimal`: `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)`. -/
def decimalLex (l : CS) : Option Q :=
  let (neg, r) := parseSign l
  (parseDecimalMag r).map (fun q => if neg then Q.neg q else q)

/-- Lexical mapping of `xs:integer`: `(\+|-)?[0-9]+`. -/
def integerLex (l : CS) : Option Int :=
  let (neg, r) := parseSign l
  if allDigits r then some (if neg then -(natOfDigits r : Int) else (natOfDigits r : Int)) else none

/-- Lexical mapping of `xs:float`/`xs:double`:
    `(\+|-)?([0-9]+(\.[0-9]*)?|\.[0-9]+)([Ee](\+|-)?[0-9]+)? | (\+|-)?INF | NaN`. -/
def floatLex (fmt : FloatFormat) (l : CS) : Option FVal :=
  if l == "NaN".toList then some .nan else
  let (neg, r) := parseSign l
  if r == "INF".toList then some (.inf neg) else
  let (mant, ex) := r.span (fun c => c != 'e' && c != 'E')
  match parseDecimalMag mant with
  | none => none
  | some m =>
    let e? : Option Int :=
      match ex with
      | [] => some 0
      | _ :: es => integerLex es
    match e? with
    | none => none
    | some e =>
      if m.num == 0 then some (.zero neg)
      else
        let v := Q.mul m (Q.zpow 10 e)
        some (fmt.round (if neg then Q.neg v else v))

def boolLex (l : CS) : Option Bool :=
  if l == "true".toList || l == "1".toList then some true
  else if l == "false".toList || l == "0".toList then some false else none

def hexLex (l : CS) : Option (List Nat) :=
  let rec go : Nat → CS → Option (List Nat)
    | _, [] => some []
    | 0, _ => none
    | f + 1, a :: b :: r =>
      match hexVal a, hexVal b with
      | some x, some y => (go f r).map (fun t => (x * 16 + y) :: t)
      | _, _ => none
    | _, _ => none
  go l.length l

def b64Val (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 71)
  else if 48 ≤ n && n ≤ 57 then some (n + 4)
  else if n == 43 then some 62
  else if n == 47 then some 63 else none

/-- `xs:base64Binary` lexical mapping (spaces removed, then quadruples with `=` padding). -/
def b64Lex (l0 : CS) : Option (List Nat) :=
  let l := l0.filter (· != ' ')
  let rec go : Nat → CS → Option (List Nat)
    | _, [] => some []
    | 0, _ => none
    | f + 1, a :: b :: c :: d :: rest =>
      match b64Val a, b64Val b with
      | some x, some y =>
        if c == '=' then
          (if d == '=' && rest.isEmpty && y % 16 == 0 then some [x * 4 + y / 16] else none)
        else
          match b64Val c with
          | none => none
          | some z =>
            if d == '=' then
              (if rest.isEmpty && z % 4 == 0 then some [x * 4 + y / 16, (y % 16) * 16 + z / 4]
               else none)
            else
              match b64Val d with
              | none => none
              | some w =>
                (go f rest).map
                  (fun t => (x * 4 + y / 16) :: ((y % 16) * 16 + z / 4) :: ((z % 4) * 64 + w) :: t)
      | _, _ => none
    | _, _ => none
  go l.length l

def parseFixed (n : Nat) (l : CS) : Option (Nat × CS) :=
  let p := l.splitAt n
  if p.1.length == n && p.1.all isDigitC then some (natOfDigits p.1, p.2) else none

/-- `-?([1-9][0-9]{3,}|0[0-9]{3})`. -/
def parseYear (l : CS) : Option (Int × CS) :=
  let (neg, r) : Bool × CS := match l with | '-' :: r => (true, r) | _ => (false, l)
  let (ds, rest) := r.span isDigitC
  if ds.length < 4 || (ds.length > 4 && ds.head? == some '0') then none
  else some ((if neg then -(natOfDigits ds : Int) else (natOfDigits ds : Int)), rest)

/-- Timezone: `Z | (+|-)hh:mm` with `hh:mm` in `00:00 .. 14:00`; `some none` = absent. -/
def parseTz : CS → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | [s, h1, h2, ':', m1, m2] =>
    if (s == '+' || s == '-') && allDigits [h1, h2] && allDigits [m1, m2] then
      let h := natOfDigits [h1, h2]
      let m := natOfDigits [m1, m2]
      if (h ≤ 13 && m ≤ 59) || (h == 14 && m == 0) then
        some (some ((if s == '-' then -1 else 1) * (((h * 60 + m : Nat)) : Int)))
      else none
    else none
  | _ => none

/-- `ss ('.' s+)?` -/
def parseSecs : CS → Option (Q × CS)
  | a :: b :: rest =>
    if isDigitC a && isDigitC b then
      let w := natOfDigits [a, b]
      match rest with
      | '.' :: r =>
        let (fd, r') := r.span isDigitC
        if fd.isEmpty then none
        else some (Q.mk' ((w * 10 ^ fd.length + natOfDigits fd : Nat) : Int) (10 ^ fd.length), r')
      | _ => some (Q.ofNat' w, rest)
    else none
  | _ => none

/-- `hh:mm:ss('.' s+)?`, returns the rest. -/
def parseTimeBody (l : CS) : Option (Nat × Nat × Q × CS) := do
  let (h, r1) ← parseFixed 2 l
  let ':' :: r2 := r1 | none
  let (mi, r3) ← parseFixed 2 r2
  let ':' :: r4 := r3 | none
  let (s, r5) ← parseSecs r4
  some (h, mi, s, r5)

/-- Lexical mapping of `xs:dateTime` (including `24:00:00`, which maps to the next day). -/
def dateTimeLex (l : CS) : Option DTV := do
  let (y, r1) ← parseYear l
  let '-' :: r2 := r1 | none
  let (mo, r3) ← parseFixed 2 r2
  let '-' :: r4 := r3 | none
  let (d, r5) ← parseFixed 2 r4
  let 'T' :: r6 := r5 | none
  let (h, mi, s, r7) ← parseTimeBody r6
  let tz ← parseTz r7
  if h == 24 then
    if mi == 0 && s.num == 0 && 1 ≤ mo && mo ≤ 12 && 1 ≤ d && d ≤ daysInMonth y mo then
      let (y', m', d') := civilFromDays (daysFromCivil y mo d + 1)
      let v : DTV := ⟨y', m', d', 0, 0, 0, tz⟩
      if v.valid then some v else none
    else none
  else
    let v : DTV := ⟨y, mo, d, h, mi, s, tz⟩
    if v.valid then some v else none

/-- Lexical mapping of `xs:date`. -/
def dateLex (l : CS) : Option DateV := do
  let (y, r1) ← parseYear l
  let '-' :: r2 := r1 | none
  let (mo, r3) ← parseFixed 2 r2
  let '-' :: r4 := r3 | none
  let (d, r5) ← parseFixed 2 r4
  let tz ← parseTz r5
  let v : DateV := ⟨y, mo, d, tz⟩
  if v.valid then some v else none

/-- Lexical mapping of `xs:time` (`24:00:00` maps to `00:00:00`). -/
def timeLex (l : CS) : Option TimeV := do
  let (h, mi, s, r) ← parseTimeBody l
  let tz ← parseTz r
  if h == 24 then
    if mi == 0 && s.num == 0 then some ⟨0, 0, 0, tz⟩ else none
  else
    let v : TimeV := ⟨h, mi, s, tz⟩
    if v.valid then some v else none

def optField (c : Char) (l : CS) : Option Nat × CS :=
  let (ds, r) := l.span isDigitC
  if !ds.isEmpty && r.head? == some c then (some (natOfDigits ds), r.tail) else (none, l)

def optSecField (l : CS) : Option Q × CS :=
  let (ip, r) := l.span isDigitC
  if ip.isEmpty then (none, l) else
  match r with
  | 'S' :: r' => (some (Q.ofNat' (natOfDigits ip)), r')
  | '.' :: r' =>
    let (fp, r'') := r'.span isDigitC
    if !fp.isEmpty && r''.head? == some 'S' then
      (some (Q.mk' ((natOfDigits (ip ++ fp) : Nat) : Int) (10 ^ fp.length)), r''.tail)
    else (none, l)
  | _ => (none, l)

/-- Lexical mapping of `xs:duration`:  `-?P(nY)?(nM)?(nD)?(T(nH)?(nM)?(n(.n)?S)?)?`.  The two
    flags say whether a year/month part and a day/time part occurs. -/
def durLex (l : CS) : Option (Dur × Bool × Bool) :=
  let (neg, r) : Bool × CS := match l with | '-' :: r => (true, r) | _ => (false, l)
  match r with
  | 'P' :: r1 =>
    let (y, r2) := optField 'Y' r1
    let (mo, r3) := optField 'M' r2
    let (d, r4) := optField 'D' r3
    let (hasT, r5) : Bool × CS := match r4 with | 'T' :: t => (true, t) | _ => (false, r4)
    let (h, r6) := if hasT then optField 'H' r5 else (none, r5)
    let (mi, r7) := if hasT then optField 'M' r6 else (none, r6)
    let (s, r8) := if hasT then optSecField r7 else (none, r7)
    let anyYM := y.isSome || mo.isSome
    let anyDate := anyYM || d.isSome
    let anyTime := h.isSome || mi.isSome || s.isSome
    if !r8.isEmpty then none
    else if !anyDate && !anyTime then none
    else if hasT && !anyTime then none
    else
      let months : Int := 12 * ((y.getD 0 : Nat) : Int) + ((mo.getD 0 : Nat) : Int)
      let secs : Q := Q.ofNat' (d.getD 0 * 86400 + h.getD 0 * 3600 + mi.getD 0 * 60) + s.getD 0
      some (⟨if neg then -months else months, if neg then Q.neg secs else secs⟩,
            anyYM, d.isSome || anyTime)
  | _ => none

def lowerAscii (s : String) : String := mkStr (s.toList.map Char.toLower)

/-- Float value space membership. -/
def fvalOk (f : FloatFormat) : FVal → Bool
  | .fin r => f.isFinite r
  | _ => true

/-- The value space of datatype `d` (Sec. 2.3): which values `Val` belong to it. -/
def Dt.inVS (P : Params) (d : Dt) (v : Val) : Bool :=
  match d, v with
  | .anyURI, .anyURI _ => true
  | .base64Binary, .b64 bs => bs.all (· < 256)
  | .hexBinary, .hex bs => bs.all (· < 256)
  | .boolean, .bool _ => true
  | .date, .date x => x.valid
  | .dateTime, .dateTime x => x.valid
  | .dateTimeStamp, .dateTime x => x.valid && x.tz.isSome
  | .time, .time x => x.valid
  | .double, .dbl f => fvalOk P.dbl f
  | .float, .flt f => fvalOk P.flt f
  | .decimal, .dec q => q.isDecimal
  | .dayTimeDuration, .dur x => x.valid && x.months == 0
  | .yearMonthDuration, .dur x => x.valid && x.secs.isZero
  | .string, .str _ => true
  | .normalizedString, .str s => isNormalized s.toList
  | .token, .str s => isTokenCS s.toList
  | .language, .str s => isLanguageCS s.toList
  | .Name, .str s => isName s.toList
  | .NCName, .str s => isNCName s.toList
  | .NMTOKEN, .str s => isNMTOKEN s.toList
  | .plainLiteral, .str _ => true
  | .plainLiteral, .pl _ l => !l.isEmpty && P.langTag l && l == lowerAscii l
  | .xmlLiteral, .xml s => P.xmlWF s && P.xmlCanon s == s
  | d, .dec q =>
    match d.intRange with
    | none => false
    | some (lo, hi) =>
      q.isInt &&
      (match lo with | none => true | some a => decide (a ≤ q.num)) &&
      (match hi with | none => true | some b => decide (q.num ≤ b))
  | _, _ => false

/-- `rdf:PlainLiteral` lexical mapping: `"s@lang"`; empty language gives the string `s`,
    otherwise the pair `<s, lower-cased lang>` (split at the last `@`). -/
def plainLex (P : Params) (l : CS) : Option Val :=
  match l.reverse.span (· != '@') with
  | (langRev, '@' :: sRev) =>
    let lang := mkStr langRev.reverse
    let s := mkStr sRev.reverse
    if lang.isEmpty then some (.str s)
    else if P.langTag lang then some (.pl s (lowerAscii lang)) else none
  | _ => none

/-- The lexical-to-value mapping `L[dt]` of datatype `d` (Sec. 2.3); `none` outside the lexical
    space.  Lexical spaces of derived datatypes are those strings of the base lexical space that
    map into the derived value space. -/
def Dt.lexToVal (P : Params) (d : Dt) (s : String) : Option Val :=
  let l := s.toList
  let raw : Option Val :=
    match d with
    | .anyURI => some (.anyURI s)
    | .base64Binary => (b64Lex l).map .b64
    | .hexBinary => (hexLex l).map .hex
    | .boolean => (boolLex l).map .bool
    | .date => (dateLex l).map .date
    | .dateTime => (dateTimeLex l).map .dateTime
    | .dateTimeStamp => (dateTimeLex l).map .dateTime
    | .time => (timeLex l).map .time
    | .double => (floatLex P.dbl l).map .dbl
    | .float => (floatLex P.flt l).map .flt
    | .decimal => (decimalLex l).map .dec
    | .dayTimeDuration =>
      match durLex l with | some (x, ym, _) => if ym then none else some (.dur x) | none => none
    | .yearMonthDuration =>
      match durLex l with | some (x, _, dt) => if dt then none else some (.dur x) | none => none
    | .plainLiteral => plainLex P l
    | .xmlLiteral => if P.xmlWF s then some (.xml (P.xmlCanon s)) else none
    | .string | .normalizedString | .token | .language | .Name | .NCName | .NMTOKEN =>
      some (.str s)
    | _ => (integerLex l).map (fun i => Val.int i)
  raw.filter (Dt.inVS P d)

/-- Membership of a string in the lexical space of `d`. -/
def Dt.inLex (P : Params) (d : Dt) (s : String) : Bool := (d.lexToVal P s).isSome

/-- The `xs:` datatype of a constant if its symbol space is one of the standard ones. -/
def Dt.ofIri (i : String) : Option Dt := Dt.all.find? (fun d => d.iri == i)

/-- Datatypes of the dialect whose value space contains `v`. -/
def Val.typesIn (P : Params) (v : Val) : List Dt := P.dts.filter (fun d => d.inVS P v)

/-- `v` is in the value space of some datatype of `DTS`. -/
def Val.inDTS (P : Params) (v : Val) : Bool := P.dts.any (fun d => d.inVS P v)

/-! ### Symbol spaces (Sec. 2.2.1) -/

/-- Symbol space of a datatype. -/
def Dt.symbolSpace (P : Params) (d : Dt) : SymbolSpace :=
  ⟨d.iri, d.shortName, d.inLex P⟩

/-- `rif:iri`: lexical space = absolute IRIs. -/
def rifIriSpace (P : Params) : SymbolSpace := ⟨Dt.rifNs ++ "iri", "iri", P.absIri⟩
/-- `rif:local`: lexical space = that of `xs:string`. -/
def rifLocalSpace (_P : Params) : SymbolSpace := ⟨Dt.rifNs ++ "local", "local", fun _ => true⟩

/-- The symbol spaces RIF dialects are expected to include (Sec. 2.2.1): the 35 datatypes
    listed plus `rif:iri` and `rif:local`. -/
def stdSymbolSpaces (P : Params) : List SymbolSpace :=
  Dt.all.map (Dt.symbolSpace P) ++ [rifIriSpace P, rifLocalSpace P]

/-- A constant `"lit"^^<space>` is syntactically valid iff `lit` is in the lexical space of the
    symbol space identified by `space` (Sec. 2.1). -/
def Const.valid (sps : List SymbolSpace) (c : Const) : Bool :=
  sps.any (fun sp => sp.id == c.space && sp.lexical c.lex)

/-- A set of symbol spaces is well formed: "Different symbol spaces supported by a dialect cannot
    share the same identifier or short name" (Sec. 2.2.1). -/
def SymbolSpace.distinctIds (sps : List SymbolSpace) : Bool :=
  (sps.map (·.id)).eraseDups.length == sps.length
def SymbolSpace.distinctShortNames (sps : List SymbolSpace) : Bool :=
  (sps.map (·.shortName)).eraseDups.length == sps.length

/-- Semantic content of a constant of a datatype symbol space: `I(C("lit"^^dt)) = L[dt](lit)`. -/
def Const.value (P : Params) (c : Const) : Option Val :=
  match Dt.ofIri c.space with
  | some d => d.lexToVal P c.lex
  | none => none

/-! ### Canonical string forms (for the casting functions of Sec. 4.4) -/

def padNat (n : Nat) (w : Nat) : CS :=
  let ds := Nat.toDigits 10 n
  List.replicate (w - ds.length) '0' ++ ds

/-- Decimal representation of a terminating decimal rational (no trailing `.0`). -/
def fmtDecimal (q : Q) : Option String :=
  if !q.isDecimal then none else
  let rec go : Nat → Nat → Option String
    | 0, _ => none
    | f + 1, k =>
      let s := Q.mul q (Q.powNat 10 k)
      if s.isInt then
        let ds := padNat s.num.natAbs (k + 1)
        let ip := ds.take (ds.length - k)
        let fp := ds.drop (ds.length - k)
        some (mkStr ((if q.num < 0 then ['-'] else []) ++ ip ++ (if k == 0 then [] else '.' :: fp)))
      else go f (k + 1)
  go (q.den + 1) 0

def fmtTz : Option Int → CS
  | none => []
  | some 0 => ['Z']
  | some t => (if t < 0 then '-' else '+') :: (padNat (t.natAbs / 60) 2 ++ ':' :: padNat (t.natAbs % 60) 2)

def fmtSecs (s : Q) : CS :=
  let n := (Q.floor s).toNat
  let frac := s - Q.ofNat' n
  if frac.isZero then padNat n 2
  else match fmtDecimal frac with
    | some f => padNat n 2 ++ (f.toList.drop 1)
    | none => padNat n 2

def fmtYear (y : Int) : CS := (if y < 0 then ['-'] else []) ++ padNat y.natAbs 4

def fmtDateTime (d : DTV) : String :=
  mkStr (fmtYear d.year ++ '-' :: padNat d.month 2 ++ '-' :: padNat d.day 2 ++ 'T' :: padNat d.hour 2 ++
    ':' :: padNat d.minute 2 ++ ':' :: fmtSecs d.second ++ fmtTz d.tz)
def fmtDate (d : DateV) : String :=
  mkStr (fmtYear d.year ++ '-' :: padNat d.month 2 ++ '-' :: padNat d.day 2 ++ fmtTz d.tz)
def fmtTime (d : TimeV) : String :=
  mkStr (padNat d.hour 2 ++ ':' :: padNat d.minute 2 ++ ':' :: fmtSecs d.second ++ fmtTz d.tz)

/-- Canonical `xs:duration` form (XSD 1.1 canonical mapping); `PT0S` for the zero duration. -/
def fmtDur (d : Dur) : String :=
  let neg := d.months < 0 || d.secs.num < 0
  let m := d.months.natAbs
  let sAbs := Q.abs d.secs
  let days := (Q.floor (Q.div sAbs 86400)).toNat
  let r1 := sAbs - Q.ofNat' (days * 86400)
  let hours := (Q.floor (Q.div r1 3600)).toNat
  let r2 := r1 - Q.ofNat' (hours * 3600)
  let mins := (Q.floor (Q.div r2 60)).toNat
  let secs := r2 - Q.ofNat' (mins * 60)
  let ymPart : CS :=
    (if m / 12 != 0 then Nat.toDigits 10 (m / 12) ++ ['Y'] else []) ++
    (if m % 12 != 0 then Nat.toDigits 10 (m % 12) ++ ['M'] else [])
  let dPart : CS := if days != 0 then Nat.toDigits 10 days ++ ['D'] else []
  let secStr : CS :=
    if secs.isZero then [] else
    (match fmtDecimal secs with | some f => f.toList | none => []) ++ ['S']
  let tPart : CS :=
    (if hours != 0 then Nat.toDigits 10 hours ++ ['H'] else []) ++
    (if mins != 0 then Nat.toDigits 10 mins ++ ['M'] else []) ++ secStr
  let body : CS := ymPart ++ dPart ++ (if tPart.isEmpty then [] else 'T' :: tPart)
  mkStr ((if neg then ['-'] else []) ++ 'P' :: (if body.isEmpty then "T0S".toList else body))

def hexDigitC (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)
def fmtHex (bs : List Nat) : String := mkStr (bs.flatMap (fun b => [hexDigitC (b / 16), hexDigitC (b % 16)]))
def b64Char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n) else if n < 52 then Char.ofNat (71 + n)
  else if n < 62 then Char.ofNat (n - 4) else if n == 62 then '+' else '/'
def fmtB64 : List Nat → CS
  | a :: b :: c :: r =>
    b64Char (a / 4) :: b64Char ((a % 4) * 16 + b / 16) :: b64Char ((b % 16) * 4 + c / 64) ::
      b64Char (c % 64) :: fmtB64 r
  | [a, b] => [b64Char (a / 4), b64Char ((a % 4) * 16 + b / 16), b64Char ((b % 16) * 4), '=']
  | [a] => [b64Char (a / 4), b64Char ((a % 4) * 16), '=', '=']
  | [] => []

/-- The string form of a value as produced by the casts to `xs:string` of F&O 17.1 (canonical
    lexical form; a float/double only if its format has a canonical form for it). -/
def Val.toStr (P : Params) : Val → Option String
  | .str s => some s
  | .pl _ _ => none
  | .bool b => some (if b then "true" else "false")
  | .dec q => fmtDecimal q
  | .flt f => P.flt.canon f
  | .dbl f => P.dbl.canon f
  | .dateTime d => some (fmtDateTime d)
  | .date d => some (fmtDate d)
  | .time t => some (fmtTime t)
  | .dur d => some (fmtDur d)
  | .b64 bs => some (mkStr (fmtB64 bs))
  | .hex bs => some (fmtHex bs)
  | .anyURI s => some s
  | .xml s => some s

/-! ### String search helpers (shared with Section 4.7) -/

/-- Index of the first occurrence of `needle` in `hay` (codepoint-wise). -/
def indexOfSub (needle hay : CS) : Option Nat :=
  let rec go : CS → Nat → Option Nat
    | [], i => if needle.isPrefixOf [] then some i else none
    | h@(_ :: t), i => if needle.isPrefixOf h then some i else go t (i + 1)
  go hay 0

/-! ### Reference instance of the parameters (used only by examples and tests)

  This is a *test fixture*, not a claim about any real implementation: IEEE 754 binary32/64 for
  the floating-point types, `xs:language`-shaped language tags, "XML" = a string between `<`
  and `>` with the identity as canonical form, absolute IRIs = `scheme:` followed by characters
  without spaces, ASCII case mapping and a regular-expression engine that understands only
  literal patterns without flags. -/

/-- Approximation of `isAbsoluteIRI` (RFC 3987) for tests. -/
def approxAbsIri (s : String) : Bool :=
  match s.toList with
  | c :: r =>
    let (_sch, rest) := r.span (fun x => isAlphaC x || isDigitC x || x == '+' || x == '-' || x == '.')
    isAlphaC c && rest.head? == some ':' &&
      rest.tail.all (fun x => x.toNat > 32 && !['<', '>', '"', '{', '}', '|', '\\', '^', '`'].contains x)
  | [] => false

/-- Replace every non-overlapping occurrence of `needle` (left to right). -/
def replaceAllSub (needle rep : CS) (hay : CS) : CS :=
  let rec go : Nat → CS → CS
    | 0, h => h
    | f + 1, h =>
      if needle.isPrefixOf h then rep ++ go f (h.drop needle.length)
      else match h with
        | [] => []
        | c :: t => c :: go f t
  go (hay.length + 1) hay

/-- Test engine: patterns are literal strings, no flags (so `fn:matches` is substring search and
    `fn:replace` replaces every occurrence of the literal). -/
def RegexEngine.literalOnly : RegexEngine where
  matchP i p f := if f.isEmpty then some ((indexOfSub p.toList i.toList).isSome) else none
  replaceP i p r f :=
    if f.isEmpty && !p.isEmpty then some (mkStr (replaceAllSub p.toList r.toList i.toList)) else none

/-- Reference parameters for examples (see the note above). -/
def Params.ref : Params where
  dts := Dt.all
  dbl := FloatFormat.ieee 53 (-1022) 1023
  flt := FloatFormat.ieee 24 (-126) 127
  implicitTz := 0
  langTag := fun s => isLanguageCS s.toList
  xmlWF := fun s => s.toList.head? == some '<' && s.toList.getLast? == some '>'
  xmlCanon := fun s => s
  xml_canon_wf := by intro s h; exact h
  xml_canon_idem := by intro s _; rfl
  xml_nonempty := ⟨"<a/>", by decide⟩
  absIri := approxAbsIri
  iri_nonempty := ⟨"http://a.org/", by decide⟩
  iriDenot := fun s => .ind (s.toList.foldl (fun a c => (a * 31 + c.toNat) % 1000003) 7)
  upper := fun s => mkStr (s.toList.map Char.toUpper)
  lower := fun s => mkStr (s.toList.map Char.toLower)
  regex := RegexEngine.literalOnly

end Owl2Verify.SemWeb.Full.RifDtb
