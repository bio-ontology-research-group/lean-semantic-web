import Owl2Verify.SemWeb.Full.RoCrate.Basic
/-!
  Owl2Verify.SemWeb.Full.RoCrate.Uri

  The identifier machinery RO-Crate 1.2 relies on but delegates to RFC 3986 / RFC 3987 and
  ISO 8601 ("Terminology": URI, URI Path; "Encoding file paths in @ids"; "APPENDIX: Handling
  relative URI references"; dates of "Direct properties of the Root Data Entity" and of
  "Recording changes to RO-Crates").

  These are other specifications. They are given here as a reference implementation of the
  parts the RO-Crate text uses, and every rule that consumes them takes them through the
  `UriOps` structure (`Model.lean`), so a different implementation can be substituted:

  * `classify`: absolute URI / relative reference / `#` local identifier / `_:` blank node;
  * `validUriRef`: a character-level check of RFC 3986 `URI-reference` widened to IRIs
    (simplified: any non-ASCII character is accepted as `ucschar`);
  * `parseParts`, `recompose`, `removeDotSegments`, `resolve`: RFC 3986 Appendix B and
    sections 5.2.2-5.2.4, 5.3 (strict resolution, no normalisation);
  * `relativize`: the inverse used by JSON-LD compaction against `@base` (appendix
    "Relativizing absolute URIs within RO-Crate Root");
  * `percentDecode` / `encodePathSegment` / `windowsPathToId`: percent-encoding with UTF-8;
  * `iso8601Date`, `iso8601DayPrecision`: the ISO 8601 date and date-time forms the
    specification's examples use (simplified: extended format only, no week or ordinal
    dates, no durations).
-/

namespace Owl2Verify.SemWeb.Full.RoCrate

/-! ## Classification of `@id` values -/

/-- The kinds of identifier the specification distinguishes ("Data Entities": "@id is an
absolute URI or a relative URI" / "a local identifier beginning with a #"; "APPENDIX: RO-Crate
JSON-LD": blank node identifiers `_:`). -/
inductive IdKind where
  | absolute
  | relative
  | local
  | blank
  deriving DecidableEq, Repr

/-- RFC 3986 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` followed by `:`, as the
first component of the reference. Returns the scheme. -/
def schemeOf : Str → Option Str
  | [] => none
  | c :: cs =>
    if !isAlpha c then none
    else
      let rec go : Str → Str → Option Str
        | [], _ => none
        | ':' :: _, acc => some acc.reverse
        | d :: ds, acc =>
          if isAlpha d || isDigit d || d == '+' || d == '-' || d == '.' then go ds (d :: acc)
          else none
      go cs [c]

/-- Classification of an identifier. -/
def classify (s : Str) : IdKind :=
  if isPrefixL (cs! "_:") s then .blank
  else if isPrefixL (cs! "#") s then .local
  else if (schemeOf s).isSome then .absolute
  else .relative

/-- Absolute URI (has a scheme). -/
def isAbsoluteUri (s : Str) : Bool := classify s == .absolute

/-- Characters allowed in an RFC 3986 URI reference outside percent-encodings, widened to
IRIs: unreserved, gen-delims, sub-delims, and any non-ASCII character (simplified `ucschar`). -/
def uriChar (c : Char) : Bool :=
  isAlpha c || isDigit c || memL [c] [cs! "-", cs! ".", cs! "_", cs! "~", cs! ":", cs! "/",
    cs! "?", cs! "#", cs! "[", cs! "]", cs! "@", cs! "!", cs! "$", cs! "&", cs! "'", cs! "(",
    cs! ")", cs! "*", cs! "+", cs! ",", cs! ";", cs! "="] || c.toNat ≥ 0xA0

/-- Every character is allowed and every `%` starts a two-digit escape. -/
def uriCharsOk : Str → Bool
  | [] => true
  | '%' :: a :: b :: r => isHex a && isHex b && uriCharsOk r
  | '%' :: _ => false
  | c :: r => uriChar c && uriCharsOk r

/-- At most one `#`. -/
def atMostOneHash (s : Str) : Bool := (s.filter (· == '#')).length ≤ 1

/-- "all @id identifiers must be valid URI references" (simplified RFC 3986/3987 check): the
characters are allowed, at most one fragment delimiter, and a relative reference does not
have a `:` in its first segment (RFC 3986 `segment-nz-nc`). Blank node identifiers are JSON-LD
syntax and are accepted. -/
def validUriRef (s : Str) : Bool :=
  match classify s with
  | .blank => uriCharsOk (s.drop 2)
  | .absolute | .local => uriCharsOk s && atMostOneHash s
  | .relative =>
    uriCharsOk s && atMostOneHash s &&
      !(match splitFirst ':' s with
        | none => false
        | some (before, _) => !before.any (fun c => c == '/' || c == '?' || c == '#'))

/-! ## RFC 3986 components, resolution and relativization -/

/-- The five components of RFC 3986 Appendix B. -/
structure UriParts where
  scheme : Option Str
  authority : Option Str
  path : Str
  query : Option Str
  fragment : Option Str
  deriving DecidableEq, Repr

/-- Take characters until one in `stop` (exclusive). -/
def takeUntil (stop : Str) : Str → Str × Str
  | [] => ([], [])
  | c :: cs => if memL [c] (stop.map fun d => [d]) then ([], c :: cs)
    else let (a, b) := takeUntil stop cs; (c :: a, b)

/-- Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def parseParts (s : Str) : UriParts :=
  let (sch, r1) := match takeUntil (cs! ":/?#") s with
    | (a, ':' :: rest) => if a.isEmpty then (none, s) else (some a, rest)
    | _ => (none, s)
  let (auth, r2) := match r1 with
    | '/' :: '/' :: rest => let (a, b) := takeUntil (cs! "/?#") rest; (some a, b)
    | _ => (none, r1)
  let (path, r3) := takeUntil (cs! "?#") r2
  let (q, r4) := match r3 with
    | '?' :: rest => let (a, b) := takeUntil (cs! "#") rest; (some a, b)
    | _ => (none, r3)
  let frag := match r4 with
    | '#' :: rest => some rest
    | _ => none
  ⟨sch, auth, path, q, frag⟩

/-- Section 5.3, component recomposition. -/
def recompose (p : UriParts) : Str :=
  (match p.scheme with | some s => s ++ [':'] | none => []) ++
  (match p.authority with | some a => cs! "//" ++ a | none => []) ++ p.path ++
  (match p.query with | some q => '?' :: q | none => []) ++
  (match p.fragment with | some f => '#' :: f | none => [])

/-- Remove the last segment and its preceding `/` from the output buffer (5.2.4 step C). -/
def dropLastSegment (out : Str) : Str :=
  match splitFirst '/' out.reverse with
  | some (_, rest) => rest.reverse
  | none => []

/-- The first path segment of the input buffer, with its initial `/` if any (step E). -/
def firstSegment : Str → Str × Str
  | '/' :: r => let (a, b) := takeUntil (cs! "/") r; ('/' :: a, b)
  | r => takeUntil (cs! "/") r

/-- Section 5.2.4 `remove_dot_segments`, literally. Each step shortens the input buffer, so
fuel `length + 1` suffices (modelling note). -/
def rdsLoop : Nat → Str → Str → Str
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, input, out =>
    match input with
    | '.' :: '.' :: '/' :: r => rdsLoop n r out
    | '.' :: '/' :: r => rdsLoop n r out
    | '/' :: '.' :: '/' :: r => rdsLoop n ('/' :: r) out
    | ['/', '.'] => rdsLoop n ['/'] out
    | '/' :: '.' :: '.' :: '/' :: r => rdsLoop n ('/' :: r) (dropLastSegment out)
    | ['/', '.', '.'] => rdsLoop n ['/'] (dropLastSegment out)
    | ['.'] => out
    | ['.', '.'] => out
    | _ => let (seg, rest) := firstSegment input; rdsLoop n rest (out ++ seg)

/-- `remove_dot_segments`. -/
def removeDotSegments (p : Str) : Str := rdsLoop (p.length + 1) p []

/-- Section 5.2.3, merge. -/
def mergePaths (base : UriParts) (ref : Str) : Str :=
  if base.authority.isSome && base.path.isEmpty then '/' :: ref
  else match splitFirst '/' base.path.reverse with
    | some (_, rest) => rest.reverse ++ ['/'] ++ ref
    | none => ref

/-- Section 5.2.2, strict transformation of references (the base must be absolute). -/
def resolveParts (base r : UriParts) : UriParts :=
  if r.scheme.isSome then { r with path := removeDotSegments r.path }
  else if r.authority.isSome then
    { r with scheme := base.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    { scheme := base.scheme, authority := base.authority, path := base.path,
      query := if r.query.isSome then r.query else base.query, fragment := r.fragment }
  else if isPrefixL (cs! "/") r.path then
    { scheme := base.scheme, authority := base.authority, path := removeDotSegments r.path,
      query := r.query, fragment := r.fragment }
  else
    { scheme := base.scheme, authority := base.authority,
      path := removeDotSegments (mergePaths base r.path), query := r.query,
      fragment := r.fragment }

/-- Resolve a reference against a base URI (RFC 3986 section 5). Blank node identifiers are
left alone (JSON-LD). -/
def resolve (base ref : Str) : Str :=
  if classify ref == .blank then ref
  else recompose (resolveParts (parseParts base) (parseParts ref))

/-- RFC 3986 checks (section 5.4.1 "Normal Examples", a sample). -/
example : resolve (cs! "http://a/b/c/d;p?q") (cs! "../g") = cs! "http://a/b/g" := by decide +kernel
example : resolve (cs! "http://a/b/c/d;p?q") (cs! "./") = cs! "http://a/b/c/" := by decide +kernel
example : resolve (cs! "http://a/b/c/d;p?q") (cs! "#s") = cs! "http://a/b/c/d;p?q#s" := by
  decide +kernel
example : resolve (cs! "http://a/b/c/d;p?q") (cs! "../../../g") = cs! "http://a/g" := by
  decide +kernel

/-- Path segments of a path (`/a/b/` gives `["", "a", "b", ""]`). -/
def segments (p : Str) : List Str := splitOn '/' p

/-- Drop the common prefix of two lists. -/
def dropCommon : List Str → List Str → List Str × List Str
  | x :: xs, y :: ys => if x == y then dropCommon xs ys else (x :: xs, y :: ys)
  | xs, ys => (xs, ys)

/-- Relativize an absolute URI against a base, as JSON-LD compaction does with `@base`
(appendix "Relativizing absolute URIs within RO-Crate Root"): only when scheme and authority
agree; the result climbs with `../` out of the base's directory where needed (the case the
appendix warns about); the base directory itself becomes `./`. -/
def relativize (base target : Str) : Str :=
  let b := parseParts base
  let t := parseParts target
  if b.scheme != t.scheme || b.authority != t.authority || t.scheme.isNone then target
  else
    let bdir := (segments b.path).dropLast
    let tseg := segments t.path
    let (bRest, tRest) := dropCommon bdir tseg
    let ups := bRest.map fun _ => cs! "../"
    let rel := (ups.foldr (· ++ ·) []) ++ joinWith '/' tRest
    let rel := if rel.isEmpty then cs! "./" else rel
    let rel := if (schemeOf rel).isSome || (match splitFirst ':' rel with
        | some (a, _) => !a.any (· == '/') | none => false) then cs! "./" ++ rel else rel
    rel ++ (match t.query with | some q => '?' :: q | none => []) ++
      (match t.fragment with | some f => '#' :: f | none => [])

/-! ## Percent-encoding -/

/-- Percent-decode to bytes (UTF-8 for non-ASCII characters). -/
def pctBytes : Str → Option (List Nat)
  | [] => some []
  | '%' :: a :: b :: r =>
    if isHex a && isHex b then (pctBytes r).map ((hexVal a * 16 + hexVal b) :: ·) else none
  | '%' :: _ => none
  | c :: r => (pctBytes r).map (utf8Bytes c ++ ·)

/-- Percent-decode a URI path to text (`none` if an escape is malformed or the bytes are not
UTF-8). -/
def percentDecode (s : Str) : Option Str := (pctBytes s).bind utf8Decode

/-- RFC 3986 `pchar` minus `%`, for ASCII characters. -/
def pcharAscii (c : Char) : Bool :=
  isAlpha c || isDigit c || memL [c] [cs! "-", cs! ".", cs! "_", cs! "~", cs! "!", cs! "$",
    cs! "&", cs! "'", cs! "(", cs! ")", cs! "*", cs! "+", cs! ",", cs! ";", cs! "=", cs! ":",
    cs! "@"]

/-- Percent-encode one path segment: ASCII characters outside `pchar` (space, `%`, ...) are
escaped; non-ASCII characters are kept ("international characters in identifiers SHOULD be
written using native UTF-8 characters (IRIs)"). -/
def encodePathSegment : Str → Str
  | [] => []
  | c :: r =>
    if c.toNat ≥ 0x80 || pcharAscii c then c :: encodePathSegment r
    else '%' :: hexDigit (c.toNat / 16) :: hexDigit (c.toNat % 16) :: encodePathSegment r

/-- A file-system path to an `@id` ("Care must be taken to express any relative paths using /
separator ... and escape special characters like space (%20) and percent (%25)"): Windows `\`
separators become `/`, each segment is percent-encoded. -/
def windowsPathToId (p : Str) : Str :=
  joinWith '/' ((splitOn '/' (p.map fun c => if c == '\\' then '/' else c)).map encodePathSegment)

/-! ## ISO 8601 (the forms used by the specification) -/

/-- Exactly `n` digits at the front, with their value. -/
def takeDigits : Nat → Str → Option (Nat × Str)
  | 0, s => some (0, s)
  | n + 1, c :: r =>
    if isDigit c then (takeDigits n r).map fun (v, r') => ((c.toNat - 48) * 10 ^ n + v, r')
    else none
  | _ + 1, [] => none

/-- Gregorian leap year. -/
def leap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Days in a month. -/
def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- A calendar date in extended format with reduced precision allowed: `YYYY`, `YYYY-MM`,
`YYYY-MM-DD`. Returns the precision (1 year, 2 month, 3 day) and the rest. -/
def isoDate (s : Str) : Option (Nat × Str) :=
  match takeDigits 4 s with
  | none => none
  | some (y, r) =>
    match r with
    | '-' :: r1 =>
      match takeDigits 2 r1 with
      | none => none
      | some (m, r2) =>
        if m < 1 || m > 12 then none
        else match r2 with
          | '-' :: r3 =>
            match takeDigits 2 r3 with
            | none => none
            | some (d, r4) => if d < 1 || d > daysIn y m then none else some (3, r4)
          | _ => some (2, r2)
    | _ => some (1, r)

/-- A time zone designator: `Z`, `±hh`, `±hh:mm`, `±hhmm`. -/
def isoZone : Str → Bool
  | [] => true
  | ['Z'] => true
  | c :: r =>
    if c == '+' || c == '-' then
      match takeDigits 2 r with
      | some (h, []) => h ≤ 14
      | some (h, ':' :: r') => h ≤ 14 && (match takeDigits 2 r' with
          | some (m, []) => m < 60 | _ => false)
      | some (h, r') => h ≤ 14 && (match takeDigits 2 r' with
          | some (m, []) => m < 60 | _ => false)
      | none => false
    else false

/-- Fraction digits after `.`, then the zone. -/
def isoFracZone : Str → Bool
  | '.' :: r => let (d, r') := pDigits r; !d.isEmpty && isoZone r'
  | r => isoZone r

/-- A time of day `hh:mm[:ss[.fff]]` followed by an optional zone. -/
def isoTime (s : Str) : Bool :=
  match takeDigits 2 s with
  | some (h, ':' :: r) =>
    h ≤ 24 && (match takeDigits 2 r with
      | some (m, ':' :: r') => m < 60 && (match takeDigits 2 r' with
          | some (sec, r'') => sec ≤ 60 && isoFracZone r''
          | none => false)
      | some (m, r') => m < 60 && isoZone r'
      | none => false)
  | _ => false

/-- "ISO 8601 date format ... MAY be a timestamp": a date, or a full date followed by `T` and
a time. -/
def iso8601Date (s : Str) : Bool :=
  match isoDate s with
  | some (_, []) => true
  | some (3, 'T' :: r) => isoTime r
  | _ => false

/-- "SHOULD be specified to at least the precision of a day". -/
def iso8601DayPrecision (s : Str) : Bool :=
  iso8601Date s && (match isoDate s with | some (3, _) => true | _ => false)

example : iso8601Date (cs! "2017") = true := by decide +kernel
example : iso8601DayPrecision (cs! "2017") = false := by decide +kernel
example : iso8601DayPrecision (cs! "2017-06-11T12:56:14+10:00") = true := by decide +kernel
example : iso8601Date (cs! "2016-02-30") = false := by decide +kernel

end Owl2Verify.SemWeb.Full.RoCrate
