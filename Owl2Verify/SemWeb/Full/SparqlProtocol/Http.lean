import Owl2Verify.SemWeb.Full.SparqlProtocol.Common

/-!
# HTTP, URI and IRI rules used by the two protocols (completion pass, December 2026)

The two Recommendations delegate these to other documents.  The parts that are small enough are
transcribed here from their own normative text (saved under
`semweb-audit-scratch/full/sparql-protocol/src/`):

* RFC 2616 6.1.1: the status codes defined by HTTP/1.1 (Protocol 2.1.6 and 2.2.4 "The SPARQL
  Protocol uses the response status codes defined in HTTP"; Graph Store HTTP Protocol 5.1
  "Implementations MUST use the response status codes defined in HTTP [RFC2616]").
* RFC 2616 3.9 and 14.1: quality values and the `Accept` header with media-range precedence
  (Protocol 2.1.5 content negotiation; Graph Store HTTP Protocol 5.2 "preferred representation
  formats specified in the Accept request-header field", 406).
* RFC 3986 Appendix B, 5.2.1 to 5.3: parsing a URI reference into its five components and the
  reference resolution algorithm (Protocol 2.3 "resolve relative IRIs per RFC 3986").
* RFC 3986 3.4 and 2: the `query` production (Protocol 2.1.1 "clients must URL percent encode all
  parameters").
* RFC 3987 3.1 step 2: mapping an IRI to a URI (Graph Store HTTP Protocol 2 "Before an IRI found in
  a document is used by HTTP, the IRI is first converted to a URI").

All functions are structurally recursive (with explicit fuel where the RFC's loop is not
structural) so that every check reduces in the kernel.
-/

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-! ## RFC 2616 6.1.1 Status codes -/

/-- RFC 2616 6.1.1: the `Status-Code` values defined for HTTP/1.1 (the alternatives of the
production other than `extension-code`). -/
def rfc2616StatusCodes : List Nat :=
  [100, 101,
   200, 201, 202, 203, 204, 205, 206,
   300, 301, 302, 303, 304, 305, 307,
   400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417,
   500, 501, 502, 503, 504, 505]

/-- A status code "defined in HTTP [RFC2616]". -/
def Status.definedInRfc2616 (s : Nat) : Bool := rfc2616StatusCodes.contains s

/-- RFC 2616 6.1.1 `extension-code = 3DIGIT`: any three-digit code is syntactically a status code. -/
def Status.wellFormed (s : Nat) : Bool := 100 ≤ s && s < 1000

/-- RFC 2616 6.1.1: the class of a status code is its first digit. -/
def Status.cls (s : Nat) : Nat := s / 100

/-! ## RFC 2616 3.9 Quality values and 14.1 Accept -/

def isDigitC (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- RFC 2616 3.9: `qvalue = ( "0" [ "." 0*3DIGIT ] ) | ( "1" [ "." 0*3("0") ] )`, as thousandths. -/
def parseQValue? : List Char → Option Nat
  | ['0'] => some 0
  | '0' :: '.' :: ds =>
    if ds.length ≤ 3 && ds.all isDigitC then
      some ((ds ++ List.replicate (3 - ds.length) '0').foldl (fun n c => 10 * n + (c.toNat - 48)) 0)
    else none
  | ['1'] => some 1000
  | '1' :: '.' :: ds => if ds.length ≤ 3 && ds.all (· == '0') then some 1000 else none
  | _ => none

/-- Lower-case and trim a character list. -/
def lowTrim (l : List Char) : String := lower (trim (String.ofList l))

/-- One `name=value` parameter (value with surrounding double quotes removed). -/
def parseParam (p : List Char) : String × String :=
  (lowTrim (p.takeWhile (· ≠ '=')),
   String.ofList ((trim (String.ofList ((p.dropWhile (· ≠ '=')).drop 1))).toList.filter (· ≠ '"')))

/-- A media range of an `Accept` header (RFC 2616 14.1): type, subtype, media-range parameters
(those before the first `q`), and the quality factor in thousandths (default 1). -/
structure MediaRange where
  type : String
  subtype : String
  params : List (String × String)
  q : Nat
  deriving DecidableEq, Repr

/-- Split `type/subtype` (lower-cased). -/
def splitType (s : List Char) : String × String :=
  (lowTrim (s.takeWhile (· ≠ '/')), lowTrim ((s.dropWhile (· ≠ '/')).drop 1))

/-- Parameters up to the first `q` parameter, and the `q` value ("The first "q" parameter (if any)
separates the media-range parameter(s) from the accept-params"); later accept-extensions are
ignored. -/
def splitAtQ : List (String × String) → List (String × String) × Option String
  | [] => ([], none)
  | (k, v) :: rest =>
    if k == "q" then ([], some v)
    else let r := splitAtQ rest; ((k, v) :: r.1, r.2)

/-- Parse one element of the `Accept` list.  Modelling note: an element whose `q` value does not
match the `qvalue` grammar is ignored (`none`); commas inside quoted strings are not handled. -/
def parseMediaRange (el : List Char) : Option MediaRange :=
  match splitOnChar ';' el with
  | [] => none
  | mr :: ps =>
    let ty := splitType mr
    let r := splitAtQ (ps.map parseParam)
    let q? : Option Nat := match r.2 with
      | none => some 1000
      | some v => parseQValue? v.toList
    if ty.1.isEmpty || ty.2.isEmpty then none
    else q?.map fun q => { type := ty.1, subtype := ty.2, params := r.1, q := q }

/-- The media ranges of an `Accept` header value. -/
def parseAccept (a : String) : List MediaRange :=
  (splitOnChar ',' a.toList).filterMap fun el =>
    if (trim (String.ofList el)).isEmpty then none else parseMediaRange el

/-- A media type with parameters, e.g. `text/html;level=1`. -/
def parseMediaType (mt : String) : String × String × List (String × String) :=
  match splitOnChar ';' mt.toList with
  | [] => ("", "", [])
  | t :: ps => let ty := splitType t; (ty.1, ty.2, ps.map parseParam)

/-- RFC 2616 14.1: a media range applies to a media type: `*/*`, `type/*`, or the same
`type/subtype`, and every parameter of the range is a parameter of the type.  Modelling note: a
`charset` parameter of the range is not compared (the RDF and results formats the two protocols
produce have a fixed encoding, UTF-8, so `text/turtle; charset=utf-8` as in the Graph Store
examples accepts the service's Turtle). -/
def MediaRange.matches (r : MediaRange) (mt : String) : Bool :=
  let (t, st, ps) := parseMediaType mt
  ((r.type == "*" && r.subtype == "*") || (r.type == t && (r.subtype == "*" || r.subtype == st))) &&
  r.params.all (fun p => p.1 == "charset" || ps.contains p)

/-- Precedence of a media range: "the most specific reference has precedence" (`*/*` lowest, then
`type/*`, then `type/subtype`, then more parameters). -/
def MediaRange.specificity (r : MediaRange) : Nat :=
  if r.type == "*" then 0 else if r.subtype == "*" then 1 else 2 + r.params.length

/-- Among the ranges, the one of highest precedence matching `mt` (first one on ties). -/
def bestRange (mt : String) : List MediaRange → Option MediaRange
  | [] => none
  | r :: rs =>
    let rest := bestRange mt rs
    if r.matches mt then
      match rest with
      | some b => if b.specificity > r.specificity then some b else some r
      | none => some r
    else rest

/-- RFC 2616 14.1: "The media type quality factor associated with a given type is determined by
finding the media range with the highest precedence which matches that type."  No `Accept` header:
"it is assumed that the client accepts all media types" (quality 1); no matching range: 0. -/
def acceptQuality (accept : Option String) (mt : String) : Nat :=
  match accept with
  | none => 1000
  | some a => match bestRange mt (parseAccept a) with
    | some r => r.q
    | none => 0

/-- Quality of a media type for a request. -/
def Request.acceptQuality (r : Request) (mt : String) : Nat :=
  SparqlProtocol.acceptQuality (hdr r.headers "Accept") mt

/-- A media type is acceptable when its quality is above 0 (RFC 2616 3.9: "a value of 0 means "not
acceptable""). -/
def Request.acceptsQ (r : Request) (mt : String) : Bool := r.acceptQuality mt > 0

/-! ## RFC 3986: components, query syntax, reference resolution -/

/-- RFC 3986 3: the five components of a URI reference; `none` is "undefined" (its delimiter is
absent), the path is never undefined. -/
structure URIRef where
  scheme : Option String := none
  authority : Option String := none
  path : String := ""
  query : Option String := none
  fragment : Option String := none
  deriving DecidableEq, Repr

/-- Characters that end the scheme candidate in the Appendix B expression `[^:/?#]+`. -/
def isGenStop (c : Char) : Bool := c == ':' || c == '/' || c == '?' || c == '#'

/-- RFC 3986 Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`, transcribed as
a left-to-right split (the expression is deterministic). -/
def parseURIRef (s : String) : URIRef :=
  let l := s.toList
  -- (([^:/?#]+):)?
  let cand := l.takeWhile (fun c => !isGenStop c)
  let after := l.dropWhile (fun c => !isGenStop c)
  let (scheme, r1) : Option String × List Char :=
    match cand, after with
    | _ :: _, ':' :: rest => (some (String.ofList cand), rest)
    | _, _ => (none, l)
  -- (//([^/?#]*))?
  let (authority, r2) : Option String × List Char :=
    match r1 with
    | '/' :: '/' :: rest =>
      (some (String.ofList (rest.takeWhile (fun c => !(c == '/' || c == '?' || c == '#')))),
       rest.dropWhile (fun c => !(c == '/' || c == '?' || c == '#')))
    | _ => (none, r1)
  -- ([^?#]*)
  let path := r2.takeWhile (fun c => !(c == '?' || c == '#'))
  let r3 := r2.dropWhile (fun c => !(c == '?' || c == '#'))
  -- (\?([^#]*))?
  let (query, r4) : Option String × List Char :=
    match r3 with
    | '?' :: rest => (some (String.ofList (rest.takeWhile (· ≠ '#'))), rest.dropWhile (· ≠ '#'))
    | _ => (none, r3)
  -- (#(.*))?
  let fragment : Option String :=
    match r4 with
    | '#' :: rest => some (String.ofList rest)
    | _ => none
  { scheme, authority, path := String.ofList path, query, fragment }

/-- Remove the last segment and its preceding "/" (if any) from the output buffer (5.2.4 step 2C). -/
def dropLastSegment (out : List Char) : List Char :=
  match (out.reverse.dropWhile (· ≠ '/')) with
  | [] => []
  | _ :: rest => rest.reverse

/-- 5.2.4 step 2E: the first path segment of the input buffer (with its initial "/", if any) and
the remaining input. -/
def firstSegment : List Char → List Char × List Char
  | '/' :: rest => ('/' :: rest.takeWhile (· ≠ '/'), rest.dropWhile (· ≠ '/'))
  | l => (l.takeWhile (· ≠ '/'), l.dropWhile (· ≠ '/'))

/-- RFC 3986 5.2.4 Remove Dot Segments, the two-buffer loop of step 2.  Every step shortens the
input buffer, so `fuel` = input length + 1 suffices (modelling note: fuel instead of a `while`). -/
def removeDotLoop : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, inp, out =>
    match inp with
    -- A. prefix "../" or "./"
    | '.' :: '.' :: '/' :: rest => removeDotLoop n rest out
    | '.' :: '/' :: rest => removeDotLoop n rest out
    -- B. prefix "/./" or "/." (complete segment)
    | '/' :: '.' :: '/' :: rest => removeDotLoop n ('/' :: rest) out
    | ['/', '.'] => removeDotLoop n ['/'] out
    -- C. prefix "/../" or "/.." (complete segment)
    | '/' :: '.' :: '.' :: '/' :: rest => removeDotLoop n ('/' :: rest) (dropLastSegment out)
    | ['/', '.', '.'] => removeDotLoop n ['/'] (dropLastSegment out)
    -- D. only "." or ".."
    | ['.'] => removeDotLoop n [] out
    | ['.', '.'] => removeDotLoop n [] out
    -- E. move the first segment
    | _ => let (seg, rest) := firstSegment inp; removeDotLoop n rest (out ++ seg)

/-- RFC 3986 5.2.4 `remove_dot_segments`. -/
def removeDotSegments (p : String) : String :=
  String.ofList (removeDotLoop (p.length + 1) p.toList [])

/-- RFC 3986 5.2.3 Merge Paths. -/
def mergePaths (base : URIRef) (rpath : String) : String :=
  if base.authority.isSome && base.path.isEmpty then "/" ++ rpath
  else String.ofList ((base.path.toList.reverse.dropWhile (· ≠ '/')).reverse) ++ rpath

/-- RFC 3986 5.2.2 Transform References, strict parser (the scheme of the reference is never
ignored). -/
def transformReference (base r : URIRef) : URIRef :=
  if r.scheme.isSome then
    { scheme := r.scheme, authority := r.authority, path := removeDotSegments r.path,
      query := r.query, fragment := r.fragment }
  else if r.authority.isSome then
    { scheme := base.scheme, authority := r.authority, path := removeDotSegments r.path,
      query := r.query, fragment := r.fragment }
  else if r.path.isEmpty then
    { scheme := base.scheme, authority := base.authority, path := base.path,
      query := if r.query.isSome then r.query else base.query, fragment := r.fragment }
  else if r.path.startsWith "/" then
    { scheme := base.scheme, authority := base.authority, path := removeDotSegments r.path,
      query := r.query, fragment := r.fragment }
  else
    { scheme := base.scheme, authority := base.authority,
      path := removeDotSegments (mergePaths base r.path), query := r.query, fragment := r.fragment }

/-- RFC 3986 5.3 Component Recomposition. -/
def URIRef.recompose (u : URIRef) : String :=
  (match u.scheme with | some s => s ++ ":" | none => "") ++
  (match u.authority with | some a => "//" ++ a | none => "") ++
  u.path ++
  (match u.query with | some q => "?" ++ q | none => "") ++
  (match u.fragment with | some f => "#" ++ f | none => "")

/-- RFC 3986 5.2: resolve a reference against a base URI (pre-parse, transform, recompose). -/
def rfc3986Resolve (base ref : String) : String :=
  (transformReference (parseURIRef base) (parseURIRef ref)).recompose

/-- RFC 3986 2.2 `sub-delims`. -/
def isSubDelim (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' ||
  c == '*' || c == '+' || c == ',' || c == ';' || c == '='

/-- RFC 3986 3.4 `query = *( pchar / "/" / "?" )` with `pchar = unreserved / pct-encoded /
sub-delims / ":" / "@"` and `pct-encoded = "%" HEXDIG HEXDIG`. -/
def isQueryString : List Char → Bool
  | [] => true
  | '%' :: h :: l :: rest => (hexVal? h).isSome && (hexVal? l).isSome && isQueryString rest
  | '%' :: _ => false
  | c :: rest =>
    (isUnreserved c || isSubDelim c || c == ':' || c == '@' || c == '/' || c == '?') && isQueryString rest

/-- Protocol 2.1.1 / 2.1.2 / 2.2.1: "clients must URL percent encode [RFC3986] all parameters":
the query component (and a form body) is a well-formed RFC 3986 `query`. -/
def Request.queryWellEncoded (r : Request) : Bool :=
  match r.query with
  | none => true
  | some q => isQueryString q.toList

/-! ## RFC 3987 3.1 Mapping of IRIs to URIs -/

/-- RFC 3987 2.2 `ucschar`. -/
def isUcschar (c : Char) : Bool :=
  let n := c.toNat
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (0x10000 ≤ n && n ≤ 0xDFFFD && n % 0x10000 ≤ 0xFFFD) || (0xE1000 ≤ n && n ≤ 0xEFFFD)

/-- RFC 3987 2.2 `iprivate`. -/
def isIprivate (c : Char) : Bool :=
  let n := c.toNat
  (0xE000 ≤ n && n ≤ 0xF8FF) || (0xF0000 ≤ n && n ≤ 0xFFFFD) || (0x100000 ≤ n && n ≤ 0x10FFFD)

/-- RFC 3987 3.1 step 2: every `ucschar` or `iprivate` character is replaced by the `%HH` triplets
of its UTF-8 octets (upper-case hexadecimal).  Step 1 (NFC normalisation for non-Unicode input) is
delegated: the input is taken to be a Unicode character sequence already (variant c). -/
def iriToUri (iri : String) : String :=
  String.ofList (iri.toList.flatMap fun c =>
    if isUcschar c || isIprivate c then
      (utf8Encode c).flatMap (fun b => ['%', hexDigit (b / 16), hexDigit (b % 16)])
    else [c])

end Owl2Verify.SemWeb.Full.SparqlProtocol
