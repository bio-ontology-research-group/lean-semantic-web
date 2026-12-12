import Owl2Verify.SemWeb.Full.Did11.SyntaxProofs
/-!
# DID v1.1, 3.2.1 Relative DID URLs

"When resolving a relative DID URL reference, the algorithm specified in RFC3986 Section 5:
Reference Resolution MUST be used.  The base URI value is the DID that is associated with the
DID subject ...  The scheme is did.  The authority is a combination of
<method-name>:<method-specific-id>, and the path, query, and fragment values are those defined
in Path, Query, and Fragment, respectively."

RFC 3986 Section 5 is written out here (Appendix B component split, 5.2.2 strict transform,
5.2.3 merge, 5.2.4 remove_dot_segments, 5.3 recomposition) and checked on RFC 3986 5.4
examples.  The base URI is built in two ways:

* `didBaseRfc`: the DID parsed as RFC 3986 parses it (no `//`, so no authority; the path is
  `<method-name>:<method-specific-id>`);
* `didBaseSpec`: as the sentence quoted above says (authority `<method-name>:<method-specific-id>`,
  empty path).

Example 6 works with the first and fails with the second; path references fail with both
(see the coverage file, Observations).
-/

namespace Owl2Verify.SemWeb.Full.Did11

/-- RFC 3986 components of a URI reference (Appendix B / 5.2.1).  `none` = undefined. -/
structure UriParts where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

/-- RFC 3986 Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def parseUriRef (l : List Char) : UriParts :=
  -- scheme
  let (s0, r0) := splitFirst (fun c => c == ':' || c == '/' || c == '?' || c == '#') l
  let (scheme, r1) : Option (List Char) × List Char :=
    match r0 with
    | ':' :: r => if s0.isEmpty then (none, l) else (some s0, r)
    | _ => (none, l)
  -- authority
  let (authority, r2) : Option (List Char) × List Char :=
    match r1 with
    | '/' :: '/' :: r =>
      let (a, r') := splitFirst (fun c => c == '/' || c == '?' || c == '#') r
      (some a, r')
    | _ => (none, r1)
  let (path, r3) := splitFirst (fun c => c == '?' || c == '#') r2
  let (query, r4) : Option (List Char) × List Char :=
    match r3 with
    | '?' :: r =>
      let (q, r') := splitFirst (· == '#') r
      (some q, r')
    | _ => (none, r3)
  let fragment : Option (List Char) :=
    match r4 with
    | '#' :: f => some f
    | _ => none
  { scheme, authority, path, query, fragment }

/-- Remove the last segment and its preceding `/` (if any) from the output buffer
(RFC 3986 5.2.4 step 2C). -/
def dropLastSeg (out : List Char) : List Char :=
  ((out.reverse.dropWhile (· != '/')).drop 1).reverse

/-- RFC 3986 5.2.4 `remove_dot_segments`, steps 2A-2E, with fuel.  Modelling note: every step
removes at least one character from the input buffer, so fuel `input.length + 1` suffices
(`removeDotSegments`). -/
def rds : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, inp, out =>
    match inp with
    | '.' :: '.' :: '/' :: r => rds n r out
    | '.' :: '/' :: r => rds n r out
    | '/' :: '.' :: '/' :: r => rds n ('/' :: r) out
    | ['/', '.'] => rds n ['/'] out
    | '/' :: '.' :: '.' :: '/' :: r => rds n ('/' :: r) (dropLastSeg out)
    | ['/', '.', '.'] => rds n ['/'] (dropLastSeg out)
    | ['.'] => out
    | ['.', '.'] => out
    | '/' :: r =>
      let (seg, rest) := splitFirst (· == '/') r
      rds n rest (out ++ '/' :: seg)
    | r =>
      let (seg, rest) := splitFirst (· == '/') r
      rds n rest (out ++ seg)

/-- RFC 3986 5.2.4. -/
def removeDotSegments (p : List Char) : List Char := rds (p.length + 1) p []

/-- RFC 3986 5.2.3 merge. -/
def mergePaths (base : UriParts) (rpath : List Char) : List Char :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rpath
  else
    let kept := (base.path.reverse.dropWhile (· != '/')).reverse
    kept ++ rpath

/-- RFC 3986 5.2.2 "Transform References" (strict parser). -/
def transformRef (base r : UriParts) : UriParts :=
  if r.scheme.isSome then
    { r with path := removeDotSegments r.path }
  else if r.authority.isSome then
    { r with scheme := base.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    { scheme := base.scheme, authority := base.authority, path := base.path,
      query := if r.query.isSome then r.query else base.query, fragment := r.fragment }
  else
    let p := if r.path.head? == some '/' then removeDotSegments r.path
             else removeDotSegments (mergePaths base r.path)
    { scheme := base.scheme, authority := base.authority, path := p, query := r.query,
      fragment := r.fragment }

/-- RFC 3986 5.3 component recomposition. -/
def recompose (u : UriParts) : List Char :=
  (match u.scheme with | some s => s ++ [':'] | none => []) ++
  (match u.authority with | some a => '/' :: '/' :: a | none => []) ++
  u.path ++
  (match u.query with | some q => '?' :: q | none => []) ++
  (match u.fragment with | some f => '#' :: f | none => [])

/-- RFC 3986 5.2: resolve reference `r` against `base` (strings). -/
def resolveRef (base r : String) : String :=
  String.ofList (recompose (transformRef (parseUriRef base.toList) (parseUriRef r.toList)))

/-! ## 3.2.1 -/

/-- 3.2.1 "A relative DID URL is any URL value in a DID document that does not start with
did:<method-name>:<method-specific-id>.  More specifically, it is any URL value that does not
start with the ABNF defined in 3.1 DID Syntax." -/
def isRelativeDidUrl (s : String) : Bool :=
  let l := s.toList
  !((List.range (l.length + 1)).any (fun n => isDidL (l.take n)))

/-- The base URI as RFC 3986 parses the DID (the reading this translation uses). -/
def didBaseRfc (did : String) : UriParts := parseUriRef did.toList

/-- The base URI as the 3.2.1 text describes it: scheme `did`, authority
`<method-name>:<method-specific-id>`, empty path, no query or fragment. -/
def didBaseSpec (did : String) : UriParts :=
  { scheme := some "did".toList, authority := some (did.toList.drop 4), path := [],
    query := none, fragment := none }

/-- 3.2.1 resolution of a relative DID URL against the DID subject (RFC reading). -/
def resolveRelativeDidUrl (did rel : String) : String :=
  String.ofList (recompose (transformRef (didBaseRfc did) (parseUriRef rel.toList)))

/-- The same with the base URI read as the text describes it. -/
def resolveRelativeDidUrlSpec (did rel : String) : String :=
  String.ofList (recompose (transformRef (didBaseSpec did) (parseUriRef rel.toList)))

/-! ## Checks -/

/-- RFC 3986 5.4.1 normal examples (a sample), base `http://a/b/c/d;p?q`. -/
theorem rfc3986_normal_examples :
    resolveRef "http://a/b/c/d;p?q" "g" = "http://a/b/c/g" ∧
    resolveRef "http://a/b/c/d;p?q" "./g" = "http://a/b/c/g" ∧
    resolveRef "http://a/b/c/d;p?q" "/g" = "http://a/g" ∧
    resolveRef "http://a/b/c/d;p?q" "//g" = "http://g" ∧
    resolveRef "http://a/b/c/d;p?q" "?y" = "http://a/b/c/d;p?y" ∧
    resolveRef "http://a/b/c/d;p?q" "#s" = "http://a/b/c/d;p?q#s" ∧
    resolveRef "http://a/b/c/d;p?q" "" = "http://a/b/c/d;p?q" ∧
    resolveRef "http://a/b/c/d;p?q" "../g" = "http://a/b/g" ∧
    resolveRef "http://a/b/c/d;p?q" "../.." = "http://a/" ∧
    resolveRef "http://a/b/c/d;p?q" "g;x=1/../y" = "http://a/b/c/y" := by
  decide +kernel

/-- RFC 3986 5.4.2 abnormal examples (a sample). -/
theorem rfc3986_abnormal_examples :
    resolveRef "http://a/b/c/d;p?q" "../../../g" = "http://a/g" ∧
    resolveRef "http://a/b/c/d;p?q" "/./g" = "http://a/g" ∧
    resolveRef "http://a/b/c/d;p?q" "g." = "http://a/b/c/g." ∧
    resolveRef "http://a/b/c/d;p?q" "./g/." = "http://a/b/c/g/" := by
  decide +kernel

/-- Example 6: "#key-1" resolves to "did:example:123456789abcdefghi#key-1" (RFC reading). -/
theorem example6_rfc :
    isRelativeDidUrl "#key-1" = true ∧
    resolveRelativeDidUrl "did:example:123456789abcdefghi" "#key-1" =
      "did:example:123456789abcdefghi#key-1" := by
  decide +kernel

/-- A query reference also works under the RFC reading. -/
theorem query_ref_rfc :
    resolveRelativeDidUrl "did:example:123" "?versionId=1" = "did:example:123?versionId=1" := by
  decide +kernel

/-- 3.2.1 says relative DID URLs "MAY contain relative path components", but under the RFC
reading a path reference loses the method name and id: the result is not a DID URL. -/
theorem relative_path_breaks :
    resolveRelativeDidUrl "did:example:123" "/path" = "did:/path" ∧
    resolveRelativeDidUrl "did:example:123" "key-1" = "did:key-1" ∧
    isDidUrl "did:/path" = false ∧ isDidUrl "did:key-1" = false := by
  decide +kernel

/-- Reading the authority as the text says, RFC 3986 5.3 recomposition writes `//`, so even
Example 6 does not give the DID URL the text expects. -/
theorem spec_reading_breaks :
    resolveRelativeDidUrlSpec "did:example:123456789abcdefghi" "#key-1" =
      "did://example:123456789abcdefghi#key-1" ∧
    isDidUrl "did://example:123456789abcdefghi#key-1" = false := by
  decide +kernel

/-- Absolute DID URLs are not relative DID URLs; a DID followed by a path is not relative
either ("does not start with" the DID ABNF). -/
theorem relative_classification :
    isRelativeDidUrl "did:example:123#key-1" = false ∧
    isRelativeDidUrl "did:example:123/path" = false ∧
    isRelativeDidUrl "?versionId=1" = true ∧
    isRelativeDidUrl "https://example.com/" = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Did11
