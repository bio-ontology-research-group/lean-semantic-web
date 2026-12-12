import Owl2Verify.SemWeb.Full.ActivityStreams.Base
/-!
# Activity Streams 2.0: lexical grammars

* Core 2.3, the date-time grammar `as2-date-time` (with the RFC 3339 productions it uses, and the
  restrictions "An uppercase "T" character MUST be used ... an uppercase "Z" character MUST be
  used"), in the Recommendation's form and in the form proposed by the errata.
* Vocab `duration`: "The value MUST be expressed as an xsd:duration as defined by
  [xmlschema11-2], section 3.3.6" (the lexical space `durationLexicalRep`).
* Core 4.7 / Vocab `hreflang`: well-formed [BCP47] language tags (RFC 5646 Section 2.1 ABNF).
* Core 4.2 / Vocab `rel`: link relations valid both for [RFC5988] (`relation-type`) and [HTML5].
* Vocab `mediaType`: MIME media type names (RFC 6838 Section 4.2 `restricted-name`).
* Core 8.1: the `profile` media type parameter grammar and the media type rules of Core 8.1 and
  Appendix B.

All recognisers work on `List Char` and are structurally recursive.
-/
namespace Owl2Verify.SemWeb.Full.ActivityStreams

/-! ## Core 2.3 Date and Times -/

/-- RFC 3339 Section 5.7: leap year. -/
def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- RFC 3339 Section 5.7: maximum day of month `m` in year `y`. -/
def maxDay (y m : Nat) : Nat :=
  if m == 2 then (if isLeap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- RFC 3339 `full-date = date-fullyear "-" date-month "-" date-mday` (4DIGIT, 01-12, 01-28/29/30/31
"based on month/year"). -/
def fullDate : List Char → Bool
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    allDigits [y1, y2, y3, y4, m1, m2, d1, d2] &&
      (let y := digitsVal [y1, y2, y3, y4]
       let m := digitsVal [m1, m2]
       let d := digitsVal [d1, d2]
       1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ maxDay y m)
  | _ => false

/-- RFC 3339 `time-hour` (00-23). -/
def timeHour (a b : Char) : Bool := allDigits [a, b] && digitsVal [a, b] ≤ 23
/-- RFC 3339 `time-minute` (00-59). -/
def timeMinute (a b : Char) : Bool := allDigits [a, b] && digitsVal [a, b] ≤ 59
/-- RFC 3339 `time-second` (00-58, 00-59, 00-60 based on leap second rules; the leap second
table is not modelled, 60 is always accepted). -/
def timeSecond (a b : Char) : Bool := allDigits [a, b] && digitsVal [a, b] ≤ 60

/-- Offset flavour: AS2 requires upper-case `Z`; RFC 3339 ABNF literals are case-insensitive
(RFC 3339 Section 5.6 NOTE: "T" and "Z" may alternatively be lower case). -/
structure DtFlavour where
  /-- accept lower-case `t` and `z` (plain RFC 3339) -/
  lowerOk : Bool
  /-- seconds may be omitted (AS2) -/
  secOptional : Bool
  /-- `time-secfrac` only after `time-second` (errata form) -/
  fracNeedsSec : Bool

/-- RFC 3339 `time-offset = "Z" / time-numoffset`, `time-numoffset = ("+" / "-") time-hour ":"
time-minute`. -/
def timeOffset (fl : DtFlavour) : List Char → Bool
  | ['Z'] => true
  | ['z'] => fl.lowerOk
  | [s, h1, h2, ':', m1, m2] => (s == '+' || s == '-') && timeHour h1 h2 && timeMinute m1 m2
  | _ => false

/-- `time-secfrac = "." 1*DIGIT` followed by the offset: split the fraction off. -/
def fracThenOffset (fl : DtFlavour) : List Char → Bool
  | '.' :: rest =>
    let ds := rest.takeWhile isDigit
    !ds.isEmpty && timeOffset fl (rest.drop ds.length)
  | cs => timeOffset fl cs

/-- `as2-full-time = as2-partial-time time-offset` with
`as2-partial-time = time-hour ":" time-minute [":" time-second] [time-secfrac]`
(Core 2.3; with `fracNeedsSec` the errata form
`time-hour ":" time-minute [":" time-second [time-secfrac]]`). -/
def fullTime (fl : DtFlavour) : List Char → Bool
  | h1 :: h2 :: ':' :: m1 :: m2 :: rest =>
    timeHour h1 h2 && timeMinute m1 m2 &&
      (match rest with
       | ':' :: s1 :: s2 :: rest' => timeSecond s1 s2 && fracThenOffset fl rest'
       | _ => fl.secOptional && (if fl.fracNeedsSec then timeOffset fl rest else fracThenOffset fl rest))
  | _ => false

/-- `date-time` / `as2-date-time = full-date "T" as2-full-time`. -/
def dateTimeWith (fl : DtFlavour) (s : String) : Bool :=
  let cs := s.toList
  match cs.drop 10 with
  | t :: rest => fullDate (cs.take 10) && (t == 'T' || (fl.lowerOk && t == 't')) && fullTime fl rest
  | [] => false

/-- Core 2.3 as published: seconds optional, `time-secfrac` allowed without seconds, upper-case
`T` and `Z` only. -/
def as2Flavour : DtFlavour := { lowerOk := false, secOptional := true, fracNeedsSec := false }
/-- The errata form of `as2-partial-time`. -/
def as2ErrataFlavour : DtFlavour := { lowerOk := false, secOptional := true, fracNeedsSec := true }
/-- RFC 3339 `date-time` (seconds required, lower-case allowed). -/
def rfc3339Flavour : DtFlavour := { lowerOk := true, secOptional := false, fracNeedsSec := true }

/-- Core 2.3: "All properties with date and time values MUST conform to the "date-time"
production in [RFC3339] with the one exception that seconds MAY be omitted." -/
def as2DateTime (s : String) : Bool := dateTimeWith as2Flavour s
/-- The errata grammar. -/
def as2DateTimeErrata (s : String) : Bool := dateTimeWith as2ErrataFlavour s
/-- Plain RFC 3339 `date-time`. -/
def rfc3339DateTime (s : String) : Bool := dateTimeWith rfc3339Flavour s

/-- Checks of the grammar on the values of the text and on the stated restrictions. -/
theorem dateTime_checks :
    as2DateTime "2015-02-10T15:04:55Z" = true ∧
    as2DateTime "2014-12-12T12:12Z" = true ∧          -- seconds omitted (Core 2.3 exception)
    rfc3339DateTime "2014-12-12T12:12Z" = false ∧
    as2DateTime "2015-02-10t15:04:55Z" = false ∧      -- upper-case T required
    rfc3339DateTime "2015-02-10t15:04:55z" = true ∧
    as2DateTime "2015-02-10T15:04:55z" = false ∧      -- upper-case Z required
    as2DateTime "2015-02-10T15:04:55+05:30" = true ∧
    as2DateTime "2015-02-10T15:04:55.123Z" = true ∧
    as2DateTime "2015-02-29T15:04:55Z" = false ∧      -- 2015 is not a leap year
    as2DateTime "2016-02-29T15:04:55Z" = true ∧
    as2DateTime "2015-02-10" = false := by decide

/-- The errata observation, reproduced: the published `as2-partial-time` admits a fraction
without seconds (`12:12.5`), the corrected grammar does not. -/
theorem secfrac_without_seconds :
    as2DateTime "2014-12-12T12:12.5Z" = true ∧ as2DateTimeErrata "2014-12-12T12:12.5Z" = false ∧
    as2DateTimeErrata "2014-12-12T12:12:01.5Z" = true := by decide

/-! ## xsd:duration (Vocab `duration`; [xmlschema11-2] Section 3.3.6.1 `durationLexicalRep`) -/

/-- Duration components: digits, optional fraction digits, designator. -/
def durComponents : Nat → List Char → Option (List (List Char × Option (List Char) × Char))
  | _, [] => some []
  | 0, _ :: _ => none
  | f + 1, cs =>
    let ds := cs.takeWhile isDigit
    if ds.isEmpty then none
    else match cs.drop ds.length with
      | '.' :: rest =>
        let fr := rest.takeWhile isDigit
        match rest.drop fr.length with
        | d :: rest' =>
          if fr.isEmpty then none
          else (durComponents f rest').map (fun l => (ds, some fr, d) :: l)
        | [] => none
      | d :: rest => (durComponents f rest).map (fun l => (ds, none, d) :: l)
      | [] => none

/-- Strictly increasing positions of designators in `order`, fraction only on `S`. -/
def designatorsOk (order : List Char) : List (List Char × Option (List Char) × Char) → Bool
  | [] => true
  | (_, fr, d) :: rest =>
    match order.dropWhile (· != d) with
    | _ :: order' => (fr.isNone || d == 'S') && designatorsOk order' rest
    | [] => false

/-- `durationLexicalRep`: `-?P` then a date part over `Y M D` and an optional `T` part over `H M S`,
with at least one component overall and at least one after `T`. -/
def xsdDuration (s : String) : Bool :=
  let cs := s.toList
  let cs := match cs with | '-' :: r => r | r => r
  match cs with
  | 'P' :: rest =>
    let (datePart, timePart) := splitFirst 'T' rest
    match durComponents (datePart.length + 1) datePart with
    | none => false
    | some dc =>
      designatorsOk ['Y', 'M', 'D'] dc &&
      (match timePart with
       | none => !dc.isEmpty
       | some tp =>
         match durComponents (tp.length + 1) tp with
         | none => false
         | some tc => !tc.isEmpty && designatorsOk ['H', 'M', 'S'] tc)
  | _ => false

/-- Values of the vocabulary (`PT5S`, Vocab Example 119 `PT2H`, Example 102 `PT2H30M`, `PT1M`) and
grammar edge cases. -/
theorem duration_checks :
    xsdDuration "PT5S" = true ∧ xsdDuration "PT2H" = true ∧ xsdDuration "PT2H30M" = true ∧
    xsdDuration "PT1M" = true ∧ xsdDuration "P1Y2M3DT4H5M6.7S" = true ∧ xsdDuration "-P3D" = true ∧
    xsdDuration "P" = false ∧ xsdDuration "PT" = false ∧ xsdDuration "P1D2Y" = false ∧
    xsdDuration "PT1.5H" = false ∧ xsdDuration "5S" = false := by decide

/-! ## BCP 47 language tags (RFC 5646 Section 2.1) -/

/-- RFC 5646 `irregular` and `regular` grandfathered tags, lower-cased. -/
def grandfathered : List String :=
  ["en-gb-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
   "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-be-fr", "sgn-be-nl", "sgn-ch-de",
   "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka", "zh-min", "zh-min-nan",
   "zh-xiang"]

/-- `n*m ALPHA` -/
def alphaLen (lo hi : Nat) (t : List Char) : Bool := lo ≤ t.length && t.length ≤ hi && t.all isAlpha
/-- `n*m alphanum` -/
def alnumLen (lo hi : Nat) (t : List Char) : Bool := lo ≤ t.length && t.length ≤ hi && t.all isAlnum
/-- `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A` (one alphanumeric, not x). -/
def singletonTag (t : List Char) : Bool :=
  match t with
  | [c] => isAlnum c && c != 'x' && c != 'X'
  | _ => false
/-- `script = 4ALPHA` -/
def scriptTag (t : List Char) : Bool := alphaLen 4 4 t
/-- `region = 2ALPHA / 3DIGIT` -/
def regionTag (t : List Char) : Bool := alphaLen 2 2 t || (t.length == 3 && t.all isDigit)
/-- `variant = 5*8alphanum / (DIGIT 3alphanum)` -/
def variantTag (t : List Char) : Bool :=
  alnumLen 5 8 t || (match t with | [d, _, _, _] => isDigit d && t.all isAlnum | _ => false)
/-- `x` -/
def isX (t : List Char) : Bool := t == ['x'] || t == ['X']

/-- The tail of a `langtag` after `language`, as a state machine. States: 1 after language (may
take extlang while `ext < 3` and `extOk`), 2 after script, 3 after region, 4 after a variant,
5 after a singleton (needs a subtag), 6 inside an extension, 7 after `x` (needs a subtag), 8 inside
the private use part. -/
def langRest (extOk : Bool) : Nat → Nat → List (List Char) → Bool
  | st, _, [] => st == 1 || st == 2 || st == 3 || st == 4 || st == 6 || st == 8
  | st, ext, t :: ts =>
    if st == 7 || st == 8 then alnumLen 1 8 t && langRest extOk 8 ext ts
    else if st == 5 then alnumLen 2 8 t && langRest extOk 6 ext ts
    else if st == 6 then
      (if singletonTag t then langRest extOk 5 ext ts
       else if isX t then langRest extOk 7 ext ts
       else alnumLen 2 8 t && langRest extOk 6 ext ts)
    else if st == 1 && extOk && ext < 3 && alphaLen 3 3 t then langRest extOk 1 (ext + 1) ts
    else if st == 1 && scriptTag t then langRest extOk 2 ext ts
    else if (st == 1 || st == 2) && regionTag t then langRest extOk 3 ext ts
    else if variantTag t then langRest extOk 4 ext ts
    else if singletonTag t then langRest extOk 5 ext ts
    else if isX t then langRest extOk 7 ext ts
    else false

/-- RFC 5646 `privateuse = "x" 1*("-" (1*8alphanum))`. -/
def privateUse (ts : List (List Char)) : Bool :=
  match ts with
  | t :: rest => isX t && !rest.isEmpty && rest.all (alnumLen 1 8)
  | [] => false

/-- RFC 5646 `Language-Tag = langtag / privateuse / grandfathered` (well-formedness, Section 2.2.9
"well-formed" = conforms to the ABNF). -/
def bcp47 (s : String) : Bool :=
  let ts := splitOnChar '-' s.toList
  grandfathered.contains (String.ofList (lowerList s.toList)) || privateUse ts ||
    (match ts with
     | l :: rest =>
       (alphaLen 2 3 l && langRest true 1 0 rest) || (alphaLen 4 8 l && langRest false 1 0 rest)
     | [] => false)

/-- Tags of the text (`en`, `fr`, `es`, `ga`, `und`, `en-US`) and of the test suite: the failing
test `content-map-with-invalid-language-tag` uses `de-419-DE` ("invalid per RFC 5646"). -/
theorem bcp47_checks :
    bcp47 "en" = true ∧ bcp47 "ga" = true ∧ bcp47 "und" = true ∧ bcp47 "en-US" = true ∧
    bcp47 "zh-Hant-TW" = true ∧ bcp47 "sl-rozaj-biske" = true ∧ bcp47 "de-CH-x-phonebk" = true ∧
    bcp47 "i-klingon" = true ∧ bcp47 "x-whatever" = true ∧ bcp47 "en-a-bbb-x-a-ccc" = true ∧
    bcp47 "de-419-DE" = false ∧ bcp47 "a-DE" = false ∧ bcp47 "" = false ∧
    bcp47 "en-" = false ∧ bcp47 "ar-a-aaa-b-bbb-a-ccc" = true := by decide

/-! ## Link relations (Core 4.2; Vocab `rel`) -/

/-- [HTML5] (as quoted in Core 4.2): "any string that does not contain the "space" U+0020, "tab"
(U+0009), "LF" (U+000A), "FF" (U+000C), "CR" (U+000D) or "," (U+002C) characters can be used as a
valid link relation". The empty string is excluded (a relation is a non-empty token). -/
def html5LinkRel (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => !(c == ' ' || c == '\t' || c == '\n' || c.toNat == 12 ||
    c == '\r' || c == ','))

/-- [RFC5988] Section 5: `relation-type = reg-rel-type | ext-rel-type`,
`reg-rel-type = LOALPHA *( LOALPHA | DIGIT | "." | "-" )`, `ext-rel-type = URI` (URI syntax is a
parameter). -/
def rfc5988LinkRel (isUri : String → Bool) (s : String) : Bool :=
  (match s.toList with
   | c :: cs => isLower c && cs.all (fun d => isLower d || isDigit d || d == '.' || d == '-')
   | [] => false) || isUri s

/-- Core 4.2: "Activity Streams 2.0 implementations MUST only use link relations that are
syntactically valid in terms of both the [RFC5988] and [HTML5] definitions." -/
def validLinkRel (isUri : String → Bool) (s : String) : Bool :=
  rfc5988LinkRel isUri s && html5LinkRel s

/-! ## MIME media types (Vocab `mediaType`, Range "MIME Media Type"; RFC 6838 Section 4.2) -/

/-- `restricted-name = restricted-name-first *126restricted-name-chars`. -/
def restrictedName (cs : List Char) : Bool :=
  match cs with
  | c :: rest => isAlnum c && rest.length ≤ 126 &&
      rest.all (fun d => isAlnum d || "!#$&-^_.+".toList.contains d)
  | [] => false

/-- `type-name "/" subtype-name`, optionally followed by `;` parameters (parameters are not
analysed further). -/
def mimeType (s : String) : Bool :=
  let (main, _) := splitFirst ';' s.toList
  match splitFirst '/' (trimSpaces main) with
  | (t, some st) => restrictedName t && restrictedName st
  | _ => false

theorem mime_checks :
    mimeType "image/jpeg" = true ∧ mimeType "text/html" = true ∧ mimeType "video/mkv" = true ∧
    mimeType "text/html; charset=utf-8" = true ∧ mimeType "html" = false ∧
    mimeType "image/" = false := by decide

/-! ## Core 8.1: the media type and its `profile` parameter -/

/-- Core 8.1: `profile-value = <"> profile-URI 0*( 1*SP profile-URI ) <">`, `profile-URI = URI`
("The "profile" media type parameter MUST be quoted. It contains a non-empty list of
space-separated URIs"). -/
def profileValue (isUri : String → Bool) (cs : List Char) : Bool :=
  match cs with
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: inner =>
      let uris := (splitOnChar ' ' inner.reverse).filter (fun w => !w.isEmpty)
      !uris.isEmpty && (inner.head? != some ' ') && (inner.reverse.head? != some ' ') &&
        uris.all (fun w => isUri (String.ofList w))
    | _ => false
  | _ => false

/-- Core 8.1: `profile-param = "profile=" profile-value`. -/
def profileParam (isUri : String → Bool) (s : String) : Bool :=
  match dropPrefix? "profile=" s with
  | some v => profileValue isUri v.toList
  | none => false

/-- A media type split into lower-cased `type/subtype` and its parameters (name, raw value). -/
def parseMediaType (s : String) : String × List (String × String) :=
  match splitOnChar ';' s.toList with
  | main :: ps =>
    (String.ofList (lowerList (trimSpaces main)),
     ps.map (fun p => let (n, v) := splitFirst '=' (trimSpaces p)
       (String.ofList (lowerList (trimSpaces n)), String.ofList ((v.getD []))) ))
  | [] => ("", [])

/-- The processing rules that apply to a serialization, by media type (Core Appendix B: "The
2.0 syntax and processing rules apply only when handling serializations using the
"application/activity+json" media type"; "application/stream+json" or "application/json" MUST
follow [AS1]). -/
inductive Rules where
  | as2
  | as1
  | other
deriving DecidableEq, Repr

/-- The normative context URLs (Core 2.1). -/
def nsHttps : String := "https://www.w3.org/ns/activitystreams"
/-- The alternative URL (Core 2.1 "MAY use the alternative URL"). -/
def nsHttp : String := "http://www.w3.org/ns/activitystreams"

/-- Does a profile parameter value name the AS2 profile? -/
def profileNamesAs2 (v : String) : Bool :=
  let inner := (v.toList.filter (· != '"'))
  (splitOnChar ' ' inner).any (fun w => String.ofList w == nsHttps)

/-- Core 8.1 and Appendix B: which rules apply to a media type. Core 8.1: "Implementations SHOULD
consider the `application/ld+json; profile="https://www.w3.org/ns/activitystreams"` media type as
being equivalent to `application/activity+json`" (the SHOULD is followed here). -/
def rulesFor (mt : String) : Rules :=
  let (main, ps) := parseMediaType mt
  if main == "application/activity+json" then .as2
  else if main == "application/ld+json" && ps.any (fun p => p.1 == "profile" && profileNamesAs2 p.2)
    then .as2
  else if main == "application/stream+json" || main == "application/json" then .as1
  else .other

/-- A crude URI test for examples: a scheme and only printable ASCII without spaces. RFC 3986 is a
parameter of the checks; this is the instance used for the examples. -/
def simpleUri (s : String) : Bool :=
  hasScheme s && s.toList.all (fun c => 0x21 ≤ c.toNat && c.toNat < 0x7F && c != '"')

theorem mediaType_checks :
    rulesFor "application/activity+json" = .as2 ∧
    rulesFor "application/ld+json; profile=\"https://www.w3.org/ns/activitystreams\"" = .as2 ∧
    rulesFor "application/ld+json" = .other ∧
    rulesFor "application/stream+json" = .as1 ∧ rulesFor "application/json" = .as1 ∧
    profileParam simpleUri "profile=\"https://www.w3.org/ns/activitystreams http://example.org/p\"" = true ∧
    profileParam simpleUri "profile=https://www.w3.org/ns/activitystreams" = false ∧
    profileParam simpleUri "profile=\"\"" = false := by decide

theorem linkRel_checks :
    validLinkRel simpleUri "thumbnail" = true ∧ validLinkRel simpleUri "canonical" = true ∧
    validLinkRel simpleUri "http://example.org/rel" = true ∧
    validLinkRel simpleUri "Thumbnail" = false ∧       -- not LOALPHA, not a URI
    validLinkRel simpleUri "a,b" = false ∧ validLinkRel simpleUri "a b" = false := by decide

end Owl2Verify.SemWeb.Full.ActivityStreams
