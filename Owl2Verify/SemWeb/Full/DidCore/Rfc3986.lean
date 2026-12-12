import Owl2Verify.SemWeb.Full.DidCore.Syntax
/-!
# DID Core v1.0, 3.2.2: relative DID URLs and the RFC 3986 machinery they rely on

3.2.2 requires that "When resolving a relative DID URL reference, the algorithm specified in
RFC3986 Section 5: Reference Resolution MUST be used."  That algorithm is short and fully
specified, so it is translated here rather than made a parameter:

* `parseRef` : the component split of RFC 3986 Appendix B (the regular expression
  `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`);
* `removeDotSegments` : RFC 3986 5.2.4, with fuel (the input buffer shrinks every round, so
  fuel = length + 1 suffices; modelling note);
* `merge` : RFC 3986 5.2.3; `transform` : 5.2.2 (strict parser); `recompose` : 5.3;
* `resolveRef` : the composition (5.2.1 with a base that is already parsed).

The DID-specific reading of 3.2.2 ("The scheme is did. The authority is a combination of
<method-name>:<method-specific-id>") is `didBaseSpecReading`; `didBaseRfc` is the base as
RFC 3986 parses the DID string itself.  The two disagree (Observation 3).

Also here: an approximate recogniser `uriApprox` for "a URI conforming to [RFC3986]" (the
authority sub-grammar, IP literals and the path variants are not checked: simplified, and
the property checks take the recogniser as a parameter), and the syntax-based normalisation
check of RFC 3986 6.2.2 used by 5.4 `serviceEndpoint`.
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## Components (RFC 3986 Appendix B, 5.3) -/

/-- The five components of a URI reference (RFC 3986 3, 5.2.1); `none` is "undefined". -/
structure URIRef where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

/-- `[^:/?#]` -/
def notSchemeEnd (c : Char) : Bool := c != ':' && c != '/' && c != '?' && c != '#'

/-- `[^/?#]` -/
def notAuthEnd (c : Char) : Bool := c != '/' && c != '?' && c != '#'

/-- Parse a reference into components with the regular expression of RFC 3986 Appendix B. -/
def parseRef (s : List Char) : URIRef :=
  -- `(([^:/?#]+):)?`
  let pre := s.takeWhile notSchemeEnd
  let (scheme, r1) : Option (List Char) × List Char :=
    match s.dropWhile notSchemeEnd with
    | ':' :: rest => if pre.isEmpty then (none, s) else (some pre, rest)
    | _ => (none, s)
  -- `(//([^/?#]*))?`
  let (authority, r2) : Option (List Char) × List Char :=
    match r1 with
    | '/' :: '/' :: rest => (some (rest.takeWhile notAuthEnd), rest.dropWhile notAuthEnd)
    | _ => (none, r1)
  -- `([^?#]*)(\?([^#]*))?(#(.*))?`
  let t := splitTail r2
  { scheme := scheme, authority := authority, path := t.1, query := t.2.1, fragment := t.2.2 }

/-- RFC 3986 5.3 Component Recomposition. -/
def recompose (r : URIRef) : List Char :=
  (match r.scheme with | some s => s ++ [':'] | none => []) ++
  (match r.authority with | some a => '/' :: '/' :: a | none => []) ++
  r.path ++
  (match r.query with | some q => '?' :: q | none => []) ++
  (match r.fragment with | some f => '#' :: f | none => [])

/-! ## RFC 3986 5.2.4 Remove Dot Segments -/

/-- Remove the last segment and its preceding `/` (if any) from the output buffer
(5.2.4 step 2C). -/
def dropLastSegment (out : List Char) : List Char :=
  let rev := out.reverse
  let rest := rev.dropWhile (· != '/')
  match rest with
  | [] => []
  | _ :: r => r.reverse

/-- The first path segment of the input, including an initial `/` (5.2.4 step 2E). -/
def firstSegment (inp : List Char) : List Char × List Char :=
  match inp with
  | '/' :: r => ('/' :: r.takeWhile (· != '/'), r.dropWhile (· != '/'))
  | r => (r.takeWhile (· != '/'), r.dropWhile (· != '/'))

/-- One round of the loop of 5.2.4 step 2 on (input buffer, output buffer). -/
def rdsStep (inp out : List Char) : List Char × List Char :=
  match inp with
  -- A: "../" or "./" prefix
  | '.' :: '.' :: '/' :: r => (r, out)
  | '.' :: '/' :: r => (r, out)
  -- B: "/./" or "/." complete segment
  | '/' :: '.' :: '/' :: r => ('/' :: r, out)
  | ['/', '.'] => (['/'], out)
  -- C: "/../" or "/.." complete segment
  | '/' :: '.' :: '.' :: '/' :: r => ('/' :: r, dropLastSegment out)
  | ['/', '.', '.'] => (['/'], dropLastSegment out)
  -- D: "." or ".."
  | ['.'] => ([], out)
  | ['.', '.'] => ([], out)
  -- E: move the first segment
  | _ => let (seg, rest) := firstSegment inp; (rest, out ++ seg)

/-- The loop of 5.2.4, with fuel. -/
def rdsLoop : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, inp, out => let (i', o') := rdsStep inp out; rdsLoop n i' o'

/-- RFC 3986 5.2.4 `remove_dot_segments`.  Fuel: every round removes at least one input
character, so `length + 1` rounds suffice. -/
def removeDotSegments (p : List Char) : List Char := rdsLoop (p.length + 1) p []

/-- RFC 3986 5.2.3 Merge Paths. -/
def merge (base : URIRef) (refPath : List Char) : List Char :=
  if base.authority.isSome && base.path.isEmpty then '/' :: refPath
  else
    let rev := base.path.reverse
    match rev.dropWhile (· != '/') with
    | [] => refPath
    | r => r.reverse ++ refPath

/-- RFC 3986 5.2.2 Transform References (strict parser). -/
def transform (base r : URIRef) : URIRef :=
  if r.scheme.isSome then
    { r with path := removeDotSegments r.path }
  else if r.authority.isSome then
    { r with scheme := base.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    { scheme := base.scheme, authority := base.authority, path := base.path,
      query := if r.query.isSome then r.query else base.query, fragment := r.fragment }
  else if r.path.head? == some '/' then
    { scheme := base.scheme, authority := base.authority, path := removeDotSegments r.path,
      query := r.query, fragment := r.fragment }
  else
    { scheme := base.scheme, authority := base.authority,
      path := removeDotSegments (merge base r.path), query := r.query, fragment := r.fragment }

/-- RFC 3986 5.2: resolve the reference `ref` against an (already parsed) base URI. -/
def resolveRefWith (base : URIRef) (ref : List Char) : List Char :=
  recompose (transform { base with fragment := none } (parseRef ref))

/-- RFC 3986 5.2: resolve `ref` against the base URI `base` (both strings). -/
def resolveRef (base ref : String) : String :=
  String.ofList (resolveRefWith (parseRef base.toList) ref.toList)

/-! ## 3.2.2 Relative DID URLs -/

/-- 3.2.2 "A relative DID URL is any URL value in a DID document that does not start with
did:<method-name>:<method-specific-id>.  More specifically, it is any URL value that does
not start with the ABNF defined in 3.1 DID Syntax."  A value starts with the `did` rule iff
some prefix of it is a DID; since the method-specific id may stop early, the check looks at
every prefix. -/
def startsWithDid (s : List Char) : Bool :=
  (List.range (s.length + 1)).any (fun n => isDidL (s.take n))

def isRelativeDidUrl (s : String) : Bool := !startsWithDid s.toList

/-- The base of 3.2.2 as RFC 3986 parses the DID itself: scheme `did`, no authority, path
`<method-name>:<method-specific-id>`. -/
def didBaseRfc (did : String) : URIRef := parseRef did.toList

/-- The base of 3.2.2 as the text describes it: "The scheme is did.  The authority is a
combination of <method-name>:<method-specific-id>, and the path, query, and fragment values
are those defined in Path, Query, and Fragment" (for a DID: empty path, no query, no
fragment). -/
def didBaseSpecReading (did : String) : URIRef :=
  match didUrlParts? did with
  | some u => { scheme := some ['d', 'i', 'd'], authority := some (u.method ++ [':'] ++ u.msid),
                path := u.path, query := u.query, fragment := u.fragment }
  | none => parseRef did.toList

/-- 3.2.2 "When resolving a relative DID URL reference, the algorithm specified in RFC3986
Section 5: Reference Resolution MUST be used.  The base URI value is the DID that is
associated with the DID subject" (RFC 3986 reading of the base). -/
def resolveDidUrl (did ref : String) : String :=
  String.ofList (resolveRefWith (didBaseRfc did) ref.toList)

/-- The same resolution with the base components as 3.2.2 describes them. -/
def resolveDidUrlSpecReading (did ref : String) : String :=
  String.ofList (resolveRefWith (didBaseSpecReading did) ref.toList)

/-- Absolutise a URL value of a DID document: absolute values are kept, relative DID URLs
are resolved against the DID of the subject. -/
def absolutize (did v : String) : String :=
  if isRelativeDidUrl v then resolveDidUrl did v else v

/-! ## "A URI conforming to [RFC3986]" (approximation) and normalisation -/

/-- RFC 3986 3.1 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def schemeOk : List Char → Bool
  | [] => false
  | c :: r => isALPHA c && r.all (fun d => isALPHA d || isDIGIT d || d == '+' || d == '-' || d == '.')

/-- Characters allowed anywhere in a URI (RFC 3986 2: reserved, unreserved, `%`). -/
def uriPlain (c : Char) : Bool := isUnreserved c || isGenDelim c || isSubDelim c

/-- Approximate recogniser for an absolute URI (RFC 3986 3 `URI`): a valid scheme, a `:`,
only URI characters with well-formed percent-encodings, at most one `#`.  The authority
sub-grammar (userinfo, IP literals, port) and the four path variants are not checked
(simplified). -/
def uriApprox (s : String) : Bool :=
  let r := parseRef s.toList
  match r.scheme with
  | none => false
  | some sc =>
    schemeOk sc && pctOk (fun c => uriPlain c && c != '%') s.toList &&
      (s.toList.filter (· == '#')).length ≤ 1

/-- Upper-case hexadecimal digit (RFC 3986 6.2.2.1: percent-encodings use upper case). -/
def isUpperHex (c : Char) : Bool := isDIGIT c || ('A' ≤ c && c ≤ 'F')

/-- Hex digit value. -/
def hexVal (c : Char) : Nat :=
  if isDIGIT c then c.toNat - '0'.toNat
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else c.toNat - 'a'.toNat + 10

/-- RFC 3986 6.2.2.1 and 6.2.2.2: percent-encodings are upper case and do not encode an
unreserved character. -/
def pctNormalized : List Char → Bool
  | [] => true
  | c :: r =>
    if c = '%' then
      match r with
      | a :: b :: r' =>
        isUpperHex a && isUpperHex b &&
          !isUnreserved (Char.ofNat (hexVal a * 16 + hexVal b)) && pctNormalized r'
      | _ => false
    else pctNormalized r

/-- RFC 3986 6.2.2 syntax-based normalisation, as a check: lower-case scheme, lower-case
authority (approximating "host"; userinfo is case-sensitive in RFC 3986, simplified),
normalised percent-encodings, and a path without dot segments (6.2.2.3). -/
def syntaxNormalized (s : String) : Bool :=
  let r := parseRef s.toList
  (match r.scheme with | some sc => sc.all (fun c => !('A' ≤ c && c ≤ 'Z')) | none => true) &&
  (match r.authority with | some a => a.all (fun c => !('A' ≤ c && c ≤ 'Z')) | none => true) &&
  pctNormalized s.toList &&
  removeDotSegments r.path == r.path

end Owl2Verify.SemWeb.Full.DidCore
