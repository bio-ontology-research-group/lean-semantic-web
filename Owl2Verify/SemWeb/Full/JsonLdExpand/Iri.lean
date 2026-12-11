import Owl2Verify.SemWeb.Full.JsonLdExpand.Json

/-!
  Owl2Verify.SemWeb.Full.JsonLdExpand.Iri

  Part 8 of the JSON-LD 1.1 translation: transcriptions of the three small normative
  references that the JSON-LD documents delegate to and that the earlier version of this
  module left as bare parameters.

  * RFC 3987 §2.2 (IRI syntax): `IRI`, `IRI-reference` and every production they use, as
    recognisers over the characters of a string (`rfc3987IsIRI`, `rfc3987IsIRIReference`).
    JSON-LD API §1.4: "IRI: The absolute form of an IRI containing a scheme along with a path
    and optional query and fragment segments"; "IRI reference: Denotes the common usage of an
    IRI.  An IRI reference may be absolute or relative".
  * RFC 3986 §5.2 (reference resolution, with RFC 3987 §6.5: characters additionally allowed
    in IRIs are treated like unreserved characters), as `rfc3986Resolve`.  JSON-LD API §5.2.2
    step 8: "Only the basic algorithm in section 5.2 of [RFC3986] is used; neither
    Syntax-Based Normalization nor Scheme-Based Normalization are performed."
  * RFC 5646 §2.1 (language tag syntax; §2.2.9 "well-formed" = conforms to the ABNF), as
    `bcp47WellFormed`.  JSON-LD Syntax §8, §9.5, §9.8, §9.15; API §4.1.2 step 5.9.3.

  The algorithms of Parts 2-3 still take these as fields of `Env` (so that a caller may plug
  in another implementation); `Env.standard` is the instance built from these transcriptions.

  The decomposition of a reference into scheme, authority, path, query and fragment follows
  RFC 3986 Appendix B (the same decomposition the ABNF induces, because the delimiters
  ":", "/", "?", "#" cannot occur inside the components where they would be ambiguous); each
  component is then checked against its production.
-/

namespace Owl2Verify.SemWeb.Full.JsonLdExpand

/-! ## RFC 3986 / RFC 3987 character classes -/

/-- RFC 5234 `HEXDIG`. -/
def isHexDigChar (c : Char) : Bool :=
  isDigitChar c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- RFC 3986 §2.3 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def isUnreservedChar (c : Char) : Bool :=
  isAlphaChar c || isDigitChar c || c == '-' || c == '.' || c == '_' || c == '~'

/-- RFC 3986 §2.2 `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" /
"="`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' ||
  c == '+' || c == ',' || c == ';' || c == '='

/-- `lo ≤ c ≤ hi` on code points. -/
def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- RFC 3987 §2.2 `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD /
%x20000-2FFFD / %x30000-3FFFD / %x40000-4FFFD / %x50000-5FFFD / %x60000-6FFFD /
%x70000-7FFFD / %x80000-8FFFD / %x90000-9FFFD / %xA0000-AFFFD / %xB0000-BFFFD /
%xC0000-CFFFD / %xD0000-DFFFD / %xE1000-EFFFD`. -/
def isUcschar (c : Char) : Bool :=
  inRange c 0xA0 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFEF ||
  inRange c 0x10000 0x1FFFD || inRange c 0x20000 0x2FFFD || inRange c 0x30000 0x3FFFD ||
  inRange c 0x40000 0x4FFFD || inRange c 0x50000 0x5FFFD || inRange c 0x60000 0x6FFFD ||
  inRange c 0x70000 0x7FFFD || inRange c 0x80000 0x8FFFD || inRange c 0x90000 0x9FFFD ||
  inRange c 0xA0000 0xAFFFD || inRange c 0xB0000 0xBFFFD || inRange c 0xC0000 0xCFFFD ||
  inRange c 0xD0000 0xDFFFD || inRange c 0xE1000 0xEFFFD

/-- RFC 3987 §2.2 `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD`. -/
def isIprivate (c : Char) : Bool :=
  inRange c 0xE000 0xF8FF || inRange c 0xF0000 0xFFFFD || inRange c 0x100000 0x10FFFD

/-- RFC 3987 §2.2 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def isIunreserved (c : Char) : Bool := isUnreservedChar c || isUcschar c

/-- A sequence of characters each of which is either accepted by `ok` or starts an RFC 3986
§2.1 `pct-encoded = "%" HEXDIG HEXDIG`. -/
def allPct (ok : Char → Bool) : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => isHexDigChar a && isHexDigChar b && allPct ok rest
  | c :: rest => c != '%' && ok c && allPct ok rest

/-- RFC 3987 §2.2 `ipchar = iunreserved / pct-encoded / sub-delims / ":" / "@"` (one
non-percent character). -/
def isIpcharBase (c : Char) : Bool := isIunreserved c || isSubDelim c || c == ':' || c == '@'

/-- RFC 3987 `isegment = *ipchar`. -/
def isIsegment (s : List Char) : Bool := allPct isIpcharBase s

/-- RFC 3987 `isegment-nz = 1*ipchar`. -/
def isIsegmentNz (s : List Char) : Bool := !s.isEmpty && isIsegment s

/-- RFC 3987 `isegment-nz-nc = 1*( iunreserved / pct-encoded / sub-delims / "@" )`. -/
def isIsegmentNzNc (s : List Char) : Bool :=
  !s.isEmpty && allPct (fun c => isIunreserved c || isSubDelim c || c == '@') s

/-- RFC 3987 `iquery = *( ipchar / iprivate / "/" / "?" )`. -/
def isIquery (s : List Char) : Bool :=
  allPct (fun c => isIpcharBase c || isIprivate c || c == '/' || c == '?') s

/-- RFC 3987 `ifragment = *( ipchar / "/" / "?" )`. -/
def isIfragment (s : List Char) : Bool :=
  allPct (fun c => isIpcharBase c || c == '/' || c == '?') s

/-- RFC 3986 §3.1 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def isScheme : List Char → Bool
  | c :: cs => isAlphaChar c &&
      cs.all (fun d => isAlphaChar d || isDigitChar d || d == '+' || d == '-' || d == '.')
  | [] => false

/-! ## RFC 3986 §3.2.2 hosts -/

/-- Split a character list at every occurrence of `sep`. -/
def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitOn sep cs with
    | [] => [[]]
    | seg :: segs => if c == sep then [] :: seg :: segs else (c :: seg) :: segs

/-- RFC 3986 `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25"
%x30-35`. -/
def isDecOctet : List Char → Bool
  | [d] => isDigitChar d
  | [a, b] => '1' ≤ a && a ≤ '9' && isDigitChar b
  | ['1', b, c] => isDigitChar b && isDigitChar c
  | ['2', b, c] => ('0' ≤ b && b ≤ '4' && isDigitChar c) || (b == '5' && '0' ≤ c && c ≤ '5')
  | _ => false

/-- RFC 3986 `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet`. -/
def isIPv4address (s : List Char) : Bool :=
  match splitOn '.' s with
  | [a, b, c, d] => isDecOctet a && isDecOctet b && isDecOctet c && isDecOctet d
  | _ => false

/-- RFC 3986 `h16 = 1*4HEXDIG`. -/
def isH16 (s : List Char) : Bool := 1 ≤ s.length && s.length ≤ 4 && s.all isHexDigChar

/-- The number of 16-bit pieces a colon-separated group list stands for, if every group is an
`h16`, except that the last group may be an `IPv4address` (`ls32`), which counts twice. -/
def h16Pieces (allowV4Last : Bool) : List (List Char) → Option Nat
  | [] => some 0
  | [g] => if isH16 g then some 1 else if allowV4Last && isIPv4address g then some 2 else none
  | g :: gs => if isH16 g then (h16Pieces allowV4Last gs).map (· + 1) else none

/-- The first occurrence of "::" in a character list: the parts before and after it. -/
def splitDoubleColon : List Char → Option (List Char × List Char)
  | ':' :: ':' :: rest => some ([], rest)
  | c :: rest => (splitDoubleColon rest).map (fun (a, b) => (c :: a, b))
  | [] => none

/-- RFC 3986 `IPv6address` (all nine alternatives): without "::", exactly eight 16-bit pieces
(`6( h16 ":" ) ls32`); with one "::", at most seven pieces on the two sides together (the
alternatives `[ *k( h16 ":" ) h16 ] "::" ...`), the `ls32` (possibly an IPv4 address) only at
the very end. -/
def isIPv6address (s : List Char) : Bool :=
  match splitDoubleColon s with
  | none => h16Pieces true (splitOn ':' s) == some 8
  | some (l, r) =>
    (splitDoubleColon r).isNone &&
    (let left := if l.isEmpty then some 0 else h16Pieces false (splitOn ':' l)
     let right := if r.isEmpty then some 0 else h16Pieces true (splitOn ':' r)
     match left, right with
     | some a, some b => a + b ≤ 7
     | _, _ => false)

/-- RFC 3986 `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def isIPvFuture : List Char → Bool
  | v :: rest =>
    (v == 'v' || v == 'V') &&
    (match splitAtFirst '.' rest with
     | some (h, t) => !h.isEmpty && h.all isHexDigChar && !t.isEmpty &&
         t.all (fun c => isUnreservedChar c || isSubDelim c || c == ':')
     | none => false)
  | [] => false

/-- RFC 3986 `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` (the part inside the
brackets). -/
def isIPLiteralInner (s : List Char) : Bool := isIPv6address s || isIPvFuture s

/-- RFC 3987 `ireg-name = *( iunreserved / pct-encoded / sub-delims )`. -/
def isIregName (s : List Char) : Bool := allPct (fun c => isIunreserved c || isSubDelim c) s

/-- RFC 3987 `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]`, `iuserinfo = *( iunreserved
/ pct-encoded / sub-delims / ":" )`, `ihost = IP-literal / IPv4address / ireg-name`, `port =
*DIGIT`.  (`IPv4address` is contained in `ireg-name`.) -/
def isIauthority (a : List Char) : Bool :=
  -- iuserinfo cannot contain "@", nor can ihost or port: split at the first "@"
  let (userinfo, hostport) := match splitAtFirst '@' a with
    | some (u, h) => (some u, h)
    | none => (none, a)
  let userOk := match userinfo with
    | some u => allPct (fun c => isIunreserved c || isSubDelim c || c == ':') u
    | none => true
  let portOk : List Char → Bool := fun p => p.all isDigitChar
  let hostOk := match hostport with
    | '[' :: rest =>
      match splitAtFirst ']' rest with
      | some (inner, after) =>
        isIPLiteralInner inner &&
        (match after with
         | [] => true
         | ':' :: p => portOk p
         | _ => false)
      | none => false
    | hp =>
      match splitAtFirst ':' hp with
      | some (h, p) => isIregName h && portOk p
      | none => isIregName hp
  userOk && hostOk

/-! ## RFC 3986 Appendix B decomposition -/

/-- RFC 3986 §5.3 / Appendix B: the five components of a reference (undefined = `none`). -/
structure IriParts where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)

/-- Characters up to the first one satisfying `stop`, and the rest. -/
def spanTo (stop : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if stop c then ([], c :: cs) else
      let (a, b) := spanTo stop cs
      (c :: a, b)

/-- RFC 3986 Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def iriDecompose (s : List Char) : IriParts :=
  let (sch, rest) :=
    let (a, b) := spanTo (fun c => c == ':' || c == '/' || c == '?' || c == '#') s
    match b with
    | ':' :: b' => if a.isEmpty then (none, s) else (some a, b')
    | _ => (none, s)
  let (authority, rest) := match rest with
    | '/' :: '/' :: r =>
      let (a, b) := spanTo (fun c => c == '/' || c == '?' || c == '#') r
      (some a, b)
    | r => (none, r)
  let (path, rest) := spanTo (fun c => c == '?' || c == '#') rest
  let (query, rest) := match rest with
    | '?' :: r =>
      let (q, b) := spanTo (fun c => c == '#') r
      (some q, b)
    | r => (none, r)
  let fragment := match rest with
    | '#' :: f => some f
    | _ => none
  { scheme := sch, authority, path, query, fragment }

/-- RFC 3987 path productions: `ipath-abempty = *( "/" isegment )`. -/
def isIpathAbempty (p : List Char) : Bool :=
  match p with
  | [] => true
  | '/' :: rest => (splitOn '/' rest).all isIsegment
  | _ => false

/-- RFC 3987 `ipath-absolute = "/" [ isegment-nz *( "/" isegment ) ]`. -/
def isIpathAbsolute (p : List Char) : Bool :=
  match p with
  | ['/'] => true
  | '/' :: rest =>
    match splitOn '/' rest with
    | first :: others => isIsegmentNz first && others.all isIsegment
    | [] => false
  | _ => false

/-- RFC 3987 `ipath-rootless = isegment-nz *( "/" isegment )`. -/
def isIpathRootless (p : List Char) : Bool :=
  match splitOn '/' p with
  | first :: others => isIsegmentNz first && others.all isIsegment
  | [] => false

/-- RFC 3987 `ipath-noscheme = isegment-nz-nc *( "/" isegment )`. -/
def isIpathNoscheme (p : List Char) : Bool :=
  match splitOn '/' p with
  | first :: others => isIsegmentNzNc first && others.all isIsegment
  | [] => false

/-- RFC 3987 `ihier-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless /
ipath-empty` (on the decomposed parts). -/
def isIhierPart (x : IriParts) : Bool :=
  match x.authority with
  | some a => isIauthority a && isIpathAbempty x.path
  | none => x.path.isEmpty || isIpathAbsolute x.path || isIpathRootless x.path

/-- RFC 3987 `irelative-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-noscheme
/ ipath-empty`. -/
def isIrelativePart (x : IriParts) : Bool :=
  match x.authority with
  | some a => isIauthority a && isIpathAbempty x.path
  | none => x.path.isEmpty || isIpathAbsolute x.path || isIpathNoscheme x.path

/-- Optional component check. -/
def optOk (p : List Char → Bool) : Option (List Char) → Bool
  | some x => p x
  | none => true

/-- RFC 3987 `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]`. -/
def rfc3987IsIRI (s : String) : Bool :=
  let x := iriDecompose s.toList
  match x.scheme with
  | some sc => isScheme sc && isIhierPart x && optOk isIquery x.query && optOk isIfragment x.fragment
  | none => false

/-- RFC 3987 `irelative-ref = irelative-part [ "?" iquery ] [ "#" ifragment ]`. -/
def rfc3987IsRelativeRef (s : String) : Bool :=
  let x := iriDecompose s.toList
  x.scheme.isNone && isIrelativePart x && optOk isIquery x.query && optOk isIfragment x.fragment

/-- RFC 3987 `IRI-reference = IRI / irelative-ref`. -/
def rfc3987IsIRIReference (s : String) : Bool := rfc3987IsIRI s || rfc3987IsRelativeRef s

/-! ## RFC 3986 §5.2 reference resolution -/

/-- RFC 3986 §5.2.4 step 2C: "remove the last segment and its preceding "/" (if any) from the
output buffer". -/
def removeLastSegment (out : List Char) : List Char :=
  (out.reverse.dropWhile (· != '/')).drop 1 |>.reverse

/-- RFC 3986 §5.2.4 step 2, the loop (fuel: the input buffer shrinks or is rewritten to a
shorter one at every iteration, so its length plus one suffices). -/
def removeDotSegmentsLoop : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | n + 1, inp, out =>
    match inp with
    | [] => out
    -- A. "If the input buffer begins with a prefix of "../" or "./", then remove that prefix"
    | '.' :: '.' :: '/' :: r => removeDotSegmentsLoop n r out
    | '.' :: '/' :: r => removeDotSegmentsLoop n r out
    -- B. "if the input buffer begins with a prefix of "/./" or "/.", where "." is a complete
    --    path segment, then replace that prefix with "/""
    | '/' :: '.' :: '/' :: r => removeDotSegmentsLoop n ('/' :: r) out
    | ['/', '.'] => removeDotSegmentsLoop n ['/'] out
    -- C. "if the input buffer begins with a prefix of "/../" or "/..", where ".." is a
    --    complete path segment, then replace that prefix with "/" in the input buffer and
    --    remove the last segment and its preceding "/" (if any) from the output buffer"
    | '/' :: '.' :: '.' :: '/' :: r => removeDotSegmentsLoop n ('/' :: r) (removeLastSegment out)
    | ['/', '.', '.'] => removeDotSegmentsLoop n ['/'] (removeLastSegment out)
    -- D. "if the input buffer consists only of "." or "..", then remove that"
    | ['.'] => out
    | ['.', '.'] => out
    -- E. "move the first path segment in the input buffer to the end of the output buffer,
    --    including the initial "/" character (if any) and any subsequent characters up to, but
    --    not including, the next "/" character or the end of the input buffer."
    | c :: r =>
      let (seg, rest) := spanTo (· == '/') r
      removeDotSegmentsLoop n rest (out ++ c :: seg)

/-- RFC 3986 §5.2.4 `remove_dot_segments` (step 1: empty output buffer; step 3: return it). -/
def removeDotSegments (p : List Char) : List Char := removeDotSegmentsLoop (p.length + 1) p []

/-- RFC 3986 §5.2.3 "Merge Paths". -/
def mergePath (base : IriParts) (r : List Char) : List Char :=
  -- "If the base URI has a defined authority component and an empty path, then return a
  -- string consisting of "/" concatenated with the reference's path"
  if base.authority.isSome && base.path.isEmpty then '/' :: r
  -- "otherwise, return a string consisting of the reference's path component appended to all
  -- but the last segment of the base URI's path"
  else (base.path.reverse.dropWhile (· != '/')).reverse ++ r

/-- RFC 3986 §5.3 "Component Recomposition". -/
def recomposeParts (t : IriParts) : List Char :=
  (match t.scheme with | some s => s ++ [':'] | none => []) ++
  (match t.authority with | some a => ['/', '/'] ++ a | none => []) ++ t.path ++
  (match t.query with | some q => '?' :: q | none => []) ++
  (match t.fragment with | some f => '#' :: f | none => [])

/-- RFC 3986 §5.2.2 "Transform References" (strict parser), with the result recomposed by
§5.3.  `rfc3986Resolve r b` is "the result of resolving r against b". -/
def rfc3986Resolve (r b : String) : String :=
  let R := iriDecompose r.toList
  let Base := iriDecompose b.toList
  let T : IriParts :=
    -- "if defined(R.scheme) then T.scheme = R.scheme; T.authority = R.authority; T.path =
    -- remove_dot_segments(R.path); T.query = R.query;"
    if R.scheme.isSome then { R with path := removeDotSegments R.path }
    -- "if defined(R.authority) then T.authority = R.authority; T.path =
    -- remove_dot_segments(R.path); T.query = R.query;"  (and T.scheme = Base.scheme)
    else if R.authority.isSome then
      { R with scheme := Base.scheme, path := removeDotSegments R.path }
    -- "if (R.path == "") then T.path = Base.path; if defined(R.query) then T.query =
    -- R.query; else T.query = Base.query;"
    else if R.path.isEmpty then
      { scheme := Base.scheme, authority := Base.authority, path := Base.path,
        query := if R.query.isSome then R.query else Base.query, fragment := R.fragment }
    -- "if (R.path starts-with "/") then T.path = remove_dot_segments(R.path);"
    else if R.path.head? == some '/' then
      { scheme := Base.scheme, authority := Base.authority, path := removeDotSegments R.path,
        query := R.query, fragment := R.fragment }
    -- "else T.path = merge(Base.path, R.path); T.path = remove_dot_segments(T.path);"
    else
      { scheme := Base.scheme, authority := Base.authority,
        path := removeDotSegments (mergePath Base R.path), query := R.query,
        fragment := R.fragment }
  String.ofList (recomposeParts T)

/-! ## RFC 5646 §2.1 language tags (BCP47 well-formedness, §2.2.9) -/

/-- RFC 5234 `ALPHA` / `alphanum = (ALPHA / DIGIT)`. -/
def isAlphanumChar (c : Char) : Bool := isAlphaChar c || isDigitChar c

/-- `n*m` characters from a class. -/
def lenBetween (s : List Char) (lo hi : Nat) (p : Char → Bool) : Bool :=
  lo ≤ s.length && s.length ≤ hi && s.all p

/-- Lower-case ASCII (tags are case-insensitive, RFC 5646 §2.1.1). -/
def asciiLower (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- RFC 5646 `grandfathered = irregular / regular` (the 26 tags, compared case-insensitively). -/
def grandfatheredTags : List String :=
  -- irregular
  ["en-gb-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
   "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-be-fr", "sgn-be-nl",
   "sgn-ch-de",
   -- regular
   "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka", "zh-min",
   "zh-min-nan", "zh-xiang"]

/-- RFC 5646 `privateuse = "x" 1*("-" (1*8alphanum))`, given the subtags after "x". -/
def privateuseRest (subtags : List (List Char)) : Bool :=
  !subtags.isEmpty && subtags.all (fun t => lenBetween t 1 8 isAlphanumChar)

/-- RFC 5646 `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A`. -/
def isSingleton (t : List Char) : Bool :=
  match t with
  | [c] => isAlphanumChar c && c != 'x' && c != 'X'
  | _ => false

/-- The tail of a `langtag` after the variants: `*("-" extension) ["-" privateuse]`, with
`extension = singleton 1*("-" (2*8alphanum))`.  (Fuel: the number of subtags.) -/
def extensionsAndPrivate : Nat → List (List Char) → Bool
  | _, [] => true
  | 0, _ => false
  | n + 1, t :: rest =>
    if t == ['x'] || t == ['X'] then privateuseRest rest
    else if isSingleton t then
      -- 1*("-" (2*8alphanum))
      let body := rest.takeWhile (fun u => 2 ≤ u.length && lenBetween u 2 8 isAlphanumChar)
      !body.isEmpty && extensionsAndPrivate n (rest.drop body.length)
    else false

/-- RFC 5646 `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def isVariant (t : List Char) : Bool :=
  lenBetween t 5 8 isAlphanumChar ||
  (match t with
   | [d, a, b, c] => isDigitChar d && isAlphanumChar a && isAlphanumChar b && isAlphanumChar c
   | _ => false)

/-- RFC 5646 `langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
["-" privateuse]`, with `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA`, `extlang =
3ALPHA *2("-" 3ALPHA)`, `script = 4ALPHA`, `region = 2ALPHA / 3DIGIT`.  The subtag kinds are
distinguished by length and character class, so a left-to-right reading is deterministic. -/
def isLangtag (subtags : List (List Char)) : Bool :=
  match subtags with
  | [] => false
  | lang :: rest =>
    -- language
    if lenBetween lang 2 3 isAlphaChar || lenBetween lang 4 8 isAlphaChar then
      -- ["-" extlang] only after 2*3ALPHA: up to three 3ALPHA subtags
      let ext := if lang.length ≤ 3 then (rest.takeWhile (fun t => lenBetween t 3 3 isAlphaChar)) else []
      if ext.length > 3 then false else
      let rest := rest.drop ext.length
      -- ["-" script]
      let rest := match rest with
        | t :: r => if lenBetween t 4 4 isAlphaChar then r else t :: r
        | [] => []
      -- ["-" region]
      let rest := match rest with
        | t :: r => if lenBetween t 2 2 isAlphaChar || lenBetween t 3 3 isDigitChar then r else t :: r
        | [] => []
      -- *("-" variant)
      let vars := rest.takeWhile isVariant
      let rest := rest.drop vars.length
      extensionsAndPrivate (rest.length + 1) rest
    else false

/-- RFC 5646 §2.1 `Language-Tag = langtag / privateuse / grandfathered`; §2.2.9: "A tag is
considered "well-formed" if it conforms to the ABNF".  Case-insensitive (§2.1.1). -/
def bcp47WellFormed (tag : String) : Bool :=
  let cs := tag.toList
  let lower := String.ofList (cs.map asciiLower)
  grandfatheredTags.contains lower ||
  (let subtags := splitOn '-' cs
   match subtags with
   | t :: rest => if t == ['x'] || t == ['X'] then privateuseRest rest else isLangtag subtags
   | [] => false)

/-! ## The standard instance of the parameters -/

/-- The parameters of `Env` built from the transcriptions above.  The LoadDocumentCallback and
the processor-defined limit of API §4.1.2 step 5.2.3 remain arguments: the first needs HTTP,
the second is left to the processor by the specification. -/
def Env.standard (loader : String → Option RemoteDocument) (maxRemoteContexts : Nat) : Env where
  isIRI := rfc3987IsIRI
  isIRIReference := rfc3987IsIRIReference
  resolve := rfc3986Resolve
  loadDocument := loader
  isWellFormedLanguageTag := bcp47WellFormed
  maxRemoteContexts := maxRemoteContexts

/-! ## Checks -/

/-- RFC 3986 §5.4.1 "Normal Examples" (all 23) against the base `http://a/b/c/d;p?q`. -/
theorem rfc3986_normal_examples :
    let b := "http://a/b/c/d;p?q"
    rfc3986Resolve "g:h" b = "g:h" ∧ rfc3986Resolve "g" b = "http://a/b/c/g" ∧
    rfc3986Resolve "./g" b = "http://a/b/c/g" ∧ rfc3986Resolve "g/" b = "http://a/b/c/g/" ∧
    rfc3986Resolve "/g" b = "http://a/g" ∧ rfc3986Resolve "//g" b = "http://g" ∧
    rfc3986Resolve "?y" b = "http://a/b/c/d;p?y" ∧ rfc3986Resolve "g?y" b = "http://a/b/c/g?y" ∧
    rfc3986Resolve "#s" b = "http://a/b/c/d;p?q#s" ∧ rfc3986Resolve "g#s" b = "http://a/b/c/g#s" ∧
    rfc3986Resolve "g?y#s" b = "http://a/b/c/g?y#s" ∧ rfc3986Resolve ";x" b = "http://a/b/c/;x" ∧
    rfc3986Resolve "g;x" b = "http://a/b/c/g;x" ∧
    rfc3986Resolve "g;x?y#s" b = "http://a/b/c/g;x?y#s" ∧
    rfc3986Resolve "" b = "http://a/b/c/d;p?q" ∧ rfc3986Resolve "." b = "http://a/b/c/" ∧
    rfc3986Resolve "./" b = "http://a/b/c/" ∧ rfc3986Resolve ".." b = "http://a/b/" ∧
    rfc3986Resolve "../" b = "http://a/b/" ∧ rfc3986Resolve "../g" b = "http://a/b/g" ∧
    rfc3986Resolve "../.." b = "http://a/" ∧ rfc3986Resolve "../../" b = "http://a/" ∧
    rfc3986Resolve "../../g" b = "http://a/g" := by decide +kernel

/-- RFC 3986 §5.4.2 "Abnormal Examples" (the strict-parser results). -/
theorem rfc3986_abnormal_examples :
    let b := "http://a/b/c/d;p?q"
    rfc3986Resolve "../../../g" b = "http://a/g" ∧ rfc3986Resolve "../../../../g" b = "http://a/g" ∧
    rfc3986Resolve "/./g" b = "http://a/g" ∧ rfc3986Resolve "/../g" b = "http://a/g" ∧
    rfc3986Resolve "g." b = "http://a/b/c/g." ∧ rfc3986Resolve ".g" b = "http://a/b/c/.g" ∧
    rfc3986Resolve "g.." b = "http://a/b/c/g.." ∧ rfc3986Resolve "..g" b = "http://a/b/c/..g" ∧
    rfc3986Resolve "./../g" b = "http://a/b/g" ∧ rfc3986Resolve "./g/." b = "http://a/b/c/g/" ∧
    rfc3986Resolve "g/./h" b = "http://a/b/c/g/h" ∧ rfc3986Resolve "g/../h" b = "http://a/b/c/h" ∧
    rfc3986Resolve "g;x=1/./y" b = "http://a/b/c/g;x=1/y" ∧
    rfc3986Resolve "g;x=1/../y" b = "http://a/b/c/y" ∧
    rfc3986Resolve "g?y/./x" b = "http://a/b/c/g?y/./x" ∧
    rfc3986Resolve "g?y/../x" b = "http://a/b/c/g?y/../x" ∧
    rfc3986Resolve "g#s/./x" b = "http://a/b/c/g#s/./x" ∧
    rfc3986Resolve "g#s/../x" b = "http://a/b/c/g#s/../x" ∧
    rfc3986Resolve "http:g" b = "http:g" := by decide +kernel

/-- RFC 3987 IRIs and IRI references: the examples of RFC 3986 §1.1.2 are IRIs; an IRI with
non-ASCII characters is an IRI; a string with a space, a relative reference, a bad
percent-encoding, a bad port and a bad IPv6 literal are not; relative references are IRI
references. -/
theorem rfc3987_examples :
    rfc3987IsIRI "ftp://ftp.is.co.za/rfc/rfc1808.txt" = true ∧
    rfc3987IsIRI "ldap://[2001:db8::7]/c=GB?objectClass?one" = true ∧
    rfc3987IsIRI "mailto:John.Doe@example.com" = true ∧
    rfc3987IsIRI "urn:oasis:names:specification:docbook:dtd:xml:4.1.2" = true ∧
    rfc3987IsIRI "telnet://192.0.2.16:80/" = true ∧
    rfc3987IsIRI "http://example.com/résumé#ß" = true ∧
    rfc3987IsIRI "http://[::ffff:192.0.2.1]/" = true ∧
    rfc3987IsIRI "http://example.com/baz z" = false ∧
    rfc3987IsIRI "../g" = false ∧
    rfc3987IsIRI "http://example.com/%zz" = false ∧
    rfc3987IsIRI "http://example.com:8x/" = false ∧
    rfc3987IsIRI "http://[1:2:3:4:5:6:7:8:9]/" = false ∧
    rfc3987IsIRIReference "../g" = true ∧ rfc3987IsIRIReference "#frag" = true ∧
    rfc3987IsIRIReference "" = true ∧ rfc3987IsIRIReference "a b" = false := by decide +kernel

/-- RFC 5646 §2.1 / Appendix A examples: well-formed and ill-formed tags. -/
theorem bcp47_examples :
    bcp47WellFormed "de" = true ∧ bcp47WellFormed "zh-Hant" = true ∧
    bcp47WellFormed "zh-cmn-Hans-CN" = true ∧ bcp47WellFormed "sr-Latn-RS" = true ∧
    bcp47WellFormed "sl-rozaj-biske" = true ∧ bcp47WellFormed "de-CH-1901" = true ∧
    bcp47WellFormed "hy-Latn-IT-arevela" = true ∧ bcp47WellFormed "es-419" = true ∧
    bcp47WellFormed "en-US-u-islamcal" = true ∧ bcp47WellFormed "x-whatever" = true ∧
    bcp47WellFormed "qaa-Qaaa-QM-x-southern" = true ∧ bcp47WellFormed "i-klingon" = true ∧
    bcp47WellFormed "en-a-myext-b-another" = true ∧ bcp47WellFormed "ar-EG" = true ∧
    bcp47WellFormed "de-419-DE" = false ∧ bcp47WellFormed "a-DE" = false ∧
    bcp47WellFormed "" = false ∧ bcp47WellFormed "en-" = false ∧
    bcp47WellFormed "en_US" = false := by decide +kernel

end Owl2Verify.SemWeb.Full.JsonLdExpand
