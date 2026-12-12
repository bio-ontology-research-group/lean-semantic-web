import Owl2Verify.SemWeb.Full.R2rml.Core

/-!
  Owl2Verify.SemWeb.Full.R2rml.Resolve

  R2RML translation, completion part: RFC 3986 §5.2 relative resolution (with the Appendix B
  component parser and §5.3 recomposition), transcribed from the saved RFC 3986 text, so that
  the §4 statement "Both algorithms are equivalent if all of the following are true" can be
  checked against it.

  RFC 3986 is cited by R2RML §4 ("the more complex algorithm for resolution of relative URIs
  defined in Section 5.2 of [RFC3986]").  The parse of Appendix B is the regular expression
  `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`, transcribed by hand; it does
  not validate the reference.  Resolution is the "strict" variant of §5.2.2.
-/

namespace Owl2Verify.SemWeb.Full.R2rml

/-- RFC 3986 §3 the five components; `none` = undefined, `some ""` = present but empty
    (§5.3 "we are careful to preserve the distinction between a component that is undefined
    ... and a component that is empty"). -/
structure UriRef where
  scheme : Option String
  authority : Option String
  path : String
  query : Option String
  fragment : Option String
  deriving DecidableEq, Repr

/-- Longest prefix of characters not satisfying `stop`, and the rest. -/
def spanNot (stop : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if stop c then ([], c :: cs) else
      let (a, b) := spanNot stop cs
      (c :: a, b)

/-- RFC 3986 Appendix B: `(([^:/?#]+):)?` — a scheme is present iff the string starts with
    one or more characters other than `:/?#` followed by `:`. -/
def parseScheme (l : List Char) : Option String × List Char :=
  match spanNot (fun c => c == ':' || c == '/' || c == '?' || c == '#') l with
  | (s, ':' :: rest) => if s.isEmpty then (none, l) else (some (String.ofList s), rest)
  | _ => (none, l)

/-- RFC 3986 Appendix B parse of a URI reference into (scheme, authority, path, query,
    fragment) = ($2, $4, $5, $7, $9). -/
def parseUriRef (s : String) : UriRef :=
  let (sch, r1) := parseScheme s.toList
  let (auth, r2) : Option String × List Char := match r1 with
    | '/' :: '/' :: r =>
      let (a, b) := spanNot (fun c => c == '/' || c == '?' || c == '#') r
      (some (String.ofList a), b)
    | r => (none, r)
  let (p, r3) := spanNot (fun c => c == '?' || c == '#') r2
  let (q, r4) : Option String × List Char := match r3 with
    | '?' :: r =>
      let (a, b) := spanNot (fun c => c == '#') r
      (some (String.ofList a), b)
    | r => (none, r)
  let frag : Option String := match r4 with
    | '#' :: r => some (String.ofList r)
    | _ => none
  ⟨sch, auth, String.ofList p, q, frag⟩

/-- Remove the last segment and its preceding "/" (if any) from the output buffer
    (§5.2.4 step 2C). -/
def dropLastSegment (out : List Char) : List Char :=
  (out.reverse.dropWhile (· != '/') |>.drop 1).reverse

/-- §5.2.4 step 2E: the first path segment of the input buffer, "including the initial "/"
    character (if any) and any subsequent characters up to, but not including, the next "/"
    character or the end of the input buffer". -/
def firstSegment : List Char → List Char × List Char
  | '/' :: rest => let (a, b) := spanNot (· == '/') rest; ('/' :: a, b)
  | l => spanNot (· == '/') l

/-- RFC 3986 §5.2.4 remove_dot_segments, "a simple method using two string buffers".
    Modelling note: `fuel` bounds the loop; every step removes at least one character from
    the input buffer, so fuel = length of the input + 1 suffices (`removeDotSegments`). -/
def removeDotSegmentsAux : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _, [], out => out
  | fuel + 1, inp, out =>
    match inp with
    -- A. prefix "../" or "./"
    | '.' :: '.' :: '/' :: rest => removeDotSegmentsAux fuel rest out
    | '.' :: '/' :: rest => removeDotSegmentsAux fuel rest out
    -- B. prefix "/./" or "/." (complete segment)
    | '/' :: '.' :: '/' :: rest => removeDotSegmentsAux fuel ('/' :: rest) out
    | ['/', '.'] => removeDotSegmentsAux fuel ['/'] out
    -- C. prefix "/../" or "/.." (complete segment)
    | '/' :: '.' :: '.' :: '/' :: rest =>
      removeDotSegmentsAux fuel ('/' :: rest) (dropLastSegment out)
    | ['/', '.', '.'] => removeDotSegmentsAux fuel ['/'] (dropLastSegment out)
    -- D. only "." or ".."
    | ['.'] => removeDotSegmentsAux fuel [] out
    | ['.', '.'] => removeDotSegmentsAux fuel [] out
    -- E. move the first segment
    | _ => let (seg, rest) := firstSegment inp; removeDotSegmentsAux fuel rest (out ++ seg)

def removeDotSegments (p : String) : String :=
  String.ofList (removeDotSegmentsAux (p.length + 1) p.toList [])

/-- RFC 3986 §5.2.3 merge: "If the base URI has a defined authority component and an empty
    path, then return a string consisting of "/" concatenated with the reference's path;
    otherwise, return a string consisting of the reference's path component appended to all
    but the last segment of the base URI's path". -/
def mergePaths (base : UriRef) (rpath : String) : String :=
  if base.authority.isSome && base.path == "" then "/" ++ rpath
  else String.ofList (base.path.toList.reverse.dropWhile (· != '/')).reverse ++ rpath

/-- RFC 3986 §5.2.2 Transform References (strict parser). -/
def transformReference (base r : UriRef) : UriRef :=
  if r.scheme.isSome then
    ⟨r.scheme, r.authority, removeDotSegments r.path, r.query, r.fragment⟩
  else if r.authority.isSome then
    ⟨base.scheme, r.authority, removeDotSegments r.path, r.query, r.fragment⟩
  else if r.path == "" then
    ⟨base.scheme, base.authority, base.path, if r.query.isSome then r.query else base.query,
      r.fragment⟩
  else if strStartsWith r.path "/" then
    ⟨base.scheme, base.authority, removeDotSegments r.path, r.query, r.fragment⟩
  else
    ⟨base.scheme, base.authority, removeDotSegments (mergePaths base r.path), r.query,
      r.fragment⟩

/-- RFC 3986 §5.3 Component Recomposition. -/
def UriRef.recompose (u : UriRef) : String :=
  (match u.scheme with | some s => s ++ ":" | none => "") ++
  (match u.authority with | some a => "//" ++ a | none => "") ++
  u.path ++
  (match u.query with | some q => "?" ++ q | none => "") ++
  (match u.fragment with | some f => "#" ++ f | none => "")

/-- RFC 3986 §5.2 relative resolution of reference `r` against base `b` (strings). -/
def rfc3986Resolve (b r : String) : String :=
  (transformReference (parseUriRef b) (parseUriRef r)).recompose

/-! ## Checks -/

/-- RFC 3986 Appendix B worked parse of `http://www.ics.uci.edu/pub/ietf/uri/#Related`. -/
theorem rfc3986_appendixB_example :
    parseUriRef "http://www.ics.uci.edu/pub/ietf/uri/#Related" =
      ⟨some "http", some "www.ics.uci.edu", "/pub/ietf/uri/", none, some "Related"⟩ := by
  decide

/-- RFC 3986 §5.2.4 the two buffer traces: `/a/b/c/./../../g` ↦ `/a/g`,
    `mid/content=5/../6` ↦ `mid/6`. -/
theorem rfc3986_remove_dot_segments_examples :
    removeDotSegments "/a/b/c/./../../g" = "/a/g" ∧
    removeDotSegments "mid/content=5/../6" = "mid/6" := by decide

/-- RFC 3986 §5.4.1 "Normal Examples" (all 23), base `http://a/b/c/d;p?q`. -/
theorem rfc3986_normal_examples :
    [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"),
     ("g/", "http://a/b/c/g/"), ("/g", "http://a/g"), ("//g", "http://g"),
     ("?y", "http://a/b/c/d;p?y"), ("g?y", "http://a/b/c/g?y"), ("#s", "http://a/b/c/d;p?q#s"),
     ("g#s", "http://a/b/c/g#s"), ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"),
     ("g;x", "http://a/b/c/g;x"), ("g;x?y#s", "http://a/b/c/g;x?y#s"),
     ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"), ("./", "http://a/b/c/"),
     ("..", "http://a/b/"), ("../", "http://a/b/"), ("../g", "http://a/b/g"),
     ("../..", "http://a/"), ("../../", "http://a/"), ("../../g", "http://a/g")].all
      (fun (r, t) => rfc3986Resolve "http://a/b/c/d;p?q" r == t) = true := by decide

/-- R2RML §4: "To obtain an absolute IRI from a relative IRI, the term generation rules of
    R2RML use simple string concatenation ... Both algorithms are equivalent if all of the
    following are true: The base IRI does not contain question marks or hashes, the base IRI
    ends in a slash, the relative IRI does not start with a slash, and the relative IRI does
    not contain any "." or ".." path segments."  Checked on cases that meet the four
    conditions (the R2RML examples' base and relative IRIs, an empty relative IRI, query and
    fragment parts, percent-encoded values, a base with a path). -/
theorem concat_eq_resolution_cases :
    [("http://data.example.com/", "department/10"),
     ("http://data.example.com/", "site/NEW%20YORK"),
     ("http://example.com/base/", "Venus"),
     ("http://example.com/base/", ""),
     ("http://example.com/base/", "a/b/c"),
     ("http://example.com/base/", "a?x=1"),
     ("http://example.com/base/", "?x"),
     ("http://example.com/base/", "#frag"),
     ("http://example.com/a/b/", "c..d/.e/f."),
     ("http://example.com/", "Hello%20World%21")].all
      (fun (b, r) => concatEqualsResolution b r && rfc3986Resolve b r == b ++ r) = true := by
  decide

/-- The four §4 conditions do not exclude a colon in the first segment of the relative IRI.
    A string such as `1:x` is not an absolute IRI (a scheme starts with a letter), so the
    §11.2 rules prepend the base IRI and produce `http://example.com/1:x`; but `1:x` is not a
    relative reference either (RFC 3986 §4.2: the first segment of a relative-path reference
    contains no colon), and parsing it with Appendix B treats `1` as a scheme, so §5.2
    resolution returns `1:x`.  The equivalence sentence of §4 (explanatory; §11.2 fixes
    processor behaviour) therefore needs a further condition (Observation O14 in the coverage
    file; see also `concat_ne_resolution_dotbase`). -/
theorem concat_ne_resolution_colon :
    concatEqualsResolution "http://example.com/" "1:x" = true ∧
    rfc3986Resolve "http://example.com/" "1:x" = "1:x" ∧
    "http://example.com/" ++ "1:x" = "http://example.com/1:x" := by decide

/-- When the conditions fail the algorithms can differ: a base IRI not ending in `/`
    (`http://example.com/base` + `x`), and a `..` segment. -/
theorem concat_ne_resolution_when_conditions_fail :
    concatEqualsResolution "http://example.com/base" "x" = false ∧
    rfc3986Resolve "http://example.com/base" "x" = "http://example.com/x" ∧
    concatEqualsResolution "http://example.com/a/" "../x" = false ∧
    rfc3986Resolve "http://example.com/a/" "../x" = "http://example.com/x" := by decide

/-- The four §4 conditions say nothing about dot segments in the base IRI (review XMAP-5).
    Base `http://example.com/a/../` (no `?` or `#`, ends in `/`) and relative IRI `r/1` (no
    leading `/`, no `.` or `..` segment) meet all four, yet §11.2 concatenation gives
    `http://example.com/a/../r/1` and RFC 3986 §5.2 (merge, then remove_dot_segments) gives
    `http://example.com/r/1`.  Processors follow §11.2 and concatenate; the §4 sentence is
    explanatory and false here. -/
theorem concat_ne_resolution_dotbase :
    concatEqualsResolution "http://example.com/a/../" "r/1" = true ∧
    rfc3986Resolve "http://example.com/a/../" "r/1" = "http://example.com/r/1" ∧
    "http://example.com/a/../" ++ "r/1" = "http://example.com/a/../r/1" := by decide

end Owl2Verify.SemWeb.Full.R2rml
