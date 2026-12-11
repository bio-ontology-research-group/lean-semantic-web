import Owl2Verify.SemWeb.Full.TurtleFamily.Base

/-!
# RFC 3986 section 5 (reference resolution), as used by Turtle §6.3 and TriG §4.3

Turtle §6.3 and TriG §4.3: "Relative IRIs are resolved with base IRIs as per Uniform Resource
Identifier (URI): Generic Syntax [RFC3986] using only the basic algorithm in section 5.2.
Neither Syntax-Based Normalization nor Scheme-Based Normalization ... are performed.  Characters
additionally allowed in IRI references are treated in the same way that unreserved characters
are treated in URI references, per section 6.5 of [RFC3987]."

The basic algorithm is small, so it is transcribed here from RFC 3986 (January 2005, saved under
`semweb-audit-scratch/full/turtle-family/complete/src/rfc3986.txt`):
* Appendix B: splitting a reference into its five components (the regular expression
  `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`);
* §5.1: the order of precedence for the base URI;
* §5.2.2: transform references (strict and non-strict);
* §5.2.3: merge paths;
* §5.2.4: remove_dot_segments;
* §5.3: component recomposition.

Characters outside ASCII are simply carried along, which is what "treated in the same way that
unreserved characters are treated" amounts to for the basic algorithm (no normalisation).

`Params.resolve` stays a parameter of the parsers (the documents only fix the algorithm, and the
earlier examples were checked with a naive resolver); `rfcParams` below instantiates it with this
transcription.
-/

namespace Owl2Verify.SemWeb.Full.TurtleFamily

/-- The five components of a URI reference (RFC 3986 §3).  "A component is undefined if its
associated delimiter does not appear in the URI reference; the path component is never
undefined, though it may be empty" (§5.2.1). -/
structure UriRef where
  scheme : Option Text
  authority : Option Text
  path : Text
  query : Option Text
  fragment : Option Text
  deriving DecidableEq, Repr

/-- Not one of the delimiters `/`, `?`, `#`. -/
def notDelim (c : Nat) : Bool := c != 0x2F && c != 0x3F && c != 0x23

/-- RFC 3986 Appendix B: "parsing a URI reference with a regular expression",
`^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`, as a greedy left-to-right split
(the regular expression is deterministic). -/
def UriRef.parse (s : Text) : UriRef :=
  let sc := s.takeWhile fun c => c != 0x3A && notDelim c
  let (scheme, r1) :=
    if !sc.isEmpty && (s.drop sc.length).head? == some 0x3A then (some sc, s.drop (sc.length + 1))
    else (none, s)
  let (auth, r2) :=
    match r1 with
    | 0x2F :: 0x2F :: r =>
        let a := r.takeWhile notDelim
        (some a, r.drop a.length)
    | _ => (none, r1)
  let p := r2.takeWhile fun c => c != 0x3F && c != 0x23
  let r3 := r2.drop p.length
  let (q, r4) :=
    match r3 with
    | 0x3F :: r => let q := r.takeWhile (· != 0x23); (some q, r.drop q.length)
    | _ => (none, r3)
  let f := match r4 with | 0x23 :: r => some r | _ => none
  ⟨scheme, auth, p, q, f⟩

/-- §5.2.4 step 2C: "remove the last segment and its preceding "/" (if any) from the output
buffer". -/
def dropLastSeg (out : Text) : Text :=
  let r := out.reverse
  (r.dropWhile (· != 0x2F)).drop 1 |>.reverse

/-- §5.2.4 remove_dot_segments, with the input buffer `inp` and the output buffer `out`.
Steps 2A-2E in order:
A. prefix `../` or `./`: remove it;
B. prefix `/./` or `/.` (complete segment): replace by `/`;
C. prefix `/../` or `/..` (complete segment): replace by `/` and drop the last output segment;
D. input is exactly `.` or `..`: remove it;
E. move the first segment (with its initial `/`, if any) to the output.
Modelling note: the loop runs on fuel; every step shortens the input buffer by at least one code
point, so `length + 1` units are enough (`removeDotSegments` supplies that). -/
def removeDots : Nat → Text → Text → Text
  | 0, inp, out => out ++ inp
  | n + 1, inp, out =>
      if inp.isEmpty then out else
      match inp with
      | 0x2E :: 0x2E :: 0x2F :: r => removeDots n r out                       -- A "../"
      | 0x2E :: 0x2F :: r => removeDots n r out                               -- A "./"
      | 0x2F :: 0x2E :: 0x2F :: r => removeDots n (0x2F :: r) out             -- B "/./"
      | [0x2F, 0x2E] => removeDots n [0x2F] out                               -- B "/."
      | 0x2F :: 0x2E :: 0x2E :: 0x2F :: r => removeDots n (0x2F :: r) (dropLastSeg out)  -- C "/../"
      | [0x2F, 0x2E, 0x2E] => removeDots n [0x2F] (dropLastSeg out)           -- C "/.."
      | [0x2E] => out                                                         -- D "."
      | [0x2E, 0x2E] => out                                                   -- D ".."
      | _ =>                                                                  -- E
        let first := match inp with
          | 0x2F :: r => 0x2F :: r.takeWhile (· != 0x2F)
          | r => r.takeWhile (· != 0x2F)
        removeDots n (inp.drop first.length) (out ++ first)

/-- §5.2.4 remove_dot_segments: "The input buffer is initialized with the now-appended path
components and the output buffer is initialized to the empty string." -/
def removeDotSegments (p : Text) : Text := removeDots (p.length + 1) p []

/-- §5.2.3 Merge Paths: "If the base URI has a defined authority component and an empty path,
then return a string consisting of "/" concatenated with the reference's path; otherwise, return
a string consisting of the reference's path component appended to all but the last segment of
the base URI's path". -/
def mergePath (base : UriRef) (rel : Text) : Text :=
  if base.authority.isSome && base.path.isEmpty then 0x2F :: rel
  else (base.path.reverse.dropWhile (· != 0x2F)).reverse ++ rel

/-- §5.3 Component Recomposition. -/
def UriRef.toText (u : UriRef) : Text :=
  (match u.scheme with | some s => s ++ [0x3A] | none => []) ++
  (match u.authority with | some a => 0x2F :: 0x2F :: a | none => []) ++ u.path ++
  (match u.query with | some q => 0x3F :: q | none => []) ++
  (match u.fragment with | some f => 0x23 :: f | none => [])

/-- §5.2.2 Transform References, on parsed components.  `strict = false` is the permitted
non-strict variant: "A non-strict parser may ignore a scheme in the reference if it is identical
to the base URI's scheme." -/
def transformRef (strict : Bool) (b r0 : UriRef) : UriRef :=
  let r := if !strict && r0.scheme.isSome && r0.scheme == b.scheme then { r0 with scheme := none } else r0
  if r.scheme.isSome then
    { r with path := removeDotSegments r.path }
  else if r.authority.isSome then
    { r with scheme := b.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    { scheme := b.scheme, authority := b.authority, path := b.path,
      query := if r.query.isSome then r.query else b.query, fragment := r.fragment }
  else if r.path.head? == some 0x2F then
    { r with scheme := b.scheme, authority := b.authority, path := removeDotSegments r.path }
  else
    { r with scheme := b.scheme, authority := b.authority,
             path := removeDotSegments (mergePath b r.path) }

/-- §5.2 resolution of a reference against a base, as text (parse, transform, recompose).
`strict` selects the strict algorithm (the one the RFC's examples use). -/
def rfc3986ResolveWith (strict : Bool) (base ref : Text) : Text :=
  (transformRef strict (UriRef.parse base) (UriRef.parse ref)).toText

/-- The strict basic algorithm: the instance of `Params.resolve` that Turtle §6.3 and TriG §4.3
call for. -/
def rfc3986Resolve (base ref : Text) : Text := rfc3986ResolveWith true base ref

/-- §5.1 Establishing a Base URI, in order of precedence: §5.1.1 base URI embedded in content,
§5.1.2 base URI from the encapsulating entity, §5.1.3 base URI from the retrieval URI, §5.1.4
default base URI ("application-dependent").  For Turtle/TriG the embedded base is given by
`@base`/`BASE` and is handled in the parser state; this function gives the parser's
`initialBase`. -/
def establishBase (embedded encapsulating retrieval : Option Text) (dflt : Text) : Text :=
  match embedded, encapsulating, retrieval with
  | some b, _, _ => b
  | none, some b, _ => b
  | none, none, some b => b
  | none, none, none => dflt

/-- Parameters with the RFC 3986 resolver, the given initial base and the scheme test for
absolute IRIs. -/
def rfcParams (base : Text) : Params := ⟨rfc3986Resolve, base, hasScheme⟩

/-! ## Validation: the RFC's own examples -/

section Validation

/-- §5.2.4: the two traced examples of remove_dot_segments. -/
theorem removeDots_traces :
    removeDotSegments (cps! "/a/b/c/./../../g") = cps! "/a/g" ∧
    removeDotSegments (cps! "mid/content=5/../6") = cps! "mid/6" := by decide +kernel

/-- Appendix B: "http://www.ics.uci.edu/pub/ietf/uri/#Related" splits into scheme `http`,
authority `www.ics.uci.edu`, path `/pub/ietf/uri/`, no query, fragment `Related`. -/
theorem appendixB_example :
    UriRef.parse (cps! "http://www.ics.uci.edu/pub/ietf/uri/#Related") =
      ⟨some (cps! "http"), some (cps! "www.ics.uci.edu"), cps! "/pub/ietf/uri/", none,
       some (cps! "Related")⟩ := by decide +kernel

/-- §5.4: base URI of all examples. -/
def rfcBase : Text := cps! "http://a/b/c/d;p?q"

/-- §5.4.1 Normal Examples (all 23). -/
theorem normal_examples :
    rfc3986Resolve rfcBase (cps! "g:h") = cps! "g:h" ∧
    rfc3986Resolve rfcBase (cps! "g") = cps! "http://a/b/c/g" ∧
    rfc3986Resolve rfcBase (cps! "./g") = cps! "http://a/b/c/g" ∧
    rfc3986Resolve rfcBase (cps! "g/") = cps! "http://a/b/c/g/" ∧
    rfc3986Resolve rfcBase (cps! "/g") = cps! "http://a/g" ∧
    rfc3986Resolve rfcBase (cps! "//g") = cps! "http://g" ∧
    rfc3986Resolve rfcBase (cps! "?y") = cps! "http://a/b/c/d;p?y" ∧
    rfc3986Resolve rfcBase (cps! "g?y") = cps! "http://a/b/c/g?y" ∧
    rfc3986Resolve rfcBase (cps! "#s") = cps! "http://a/b/c/d;p?q#s" ∧
    rfc3986Resolve rfcBase (cps! "g#s") = cps! "http://a/b/c/g#s" ∧
    rfc3986Resolve rfcBase (cps! "g?y#s") = cps! "http://a/b/c/g?y#s" ∧
    rfc3986Resolve rfcBase (cps! ";x") = cps! "http://a/b/c/;x" ∧
    rfc3986Resolve rfcBase (cps! "g;x") = cps! "http://a/b/c/g;x" ∧
    rfc3986Resolve rfcBase (cps! "g;x?y#s") = cps! "http://a/b/c/g;x?y#s" ∧
    rfc3986Resolve rfcBase (cps! "") = cps! "http://a/b/c/d;p?q" ∧
    rfc3986Resolve rfcBase (cps! ".") = cps! "http://a/b/c/" ∧
    rfc3986Resolve rfcBase (cps! "./") = cps! "http://a/b/c/" ∧
    rfc3986Resolve rfcBase (cps! "..") = cps! "http://a/b/" ∧
    rfc3986Resolve rfcBase (cps! "../") = cps! "http://a/b/" ∧
    rfc3986Resolve rfcBase (cps! "../g") = cps! "http://a/b/g" ∧
    rfc3986Resolve rfcBase (cps! "../..") = cps! "http://a/" ∧
    rfc3986Resolve rfcBase (cps! "../../") = cps! "http://a/" ∧
    rfc3986Resolve rfcBase (cps! "../../g") = cps! "http://a/g" := by decide +kernel

/-- §5.4.2 Abnormal Examples (all 19, with the strict reading of "http:g"; the non-strict
alternative "http://a/b/c/g" is checked separately). -/
theorem abnormal_examples :
    rfc3986Resolve rfcBase (cps! "../../../g") = cps! "http://a/g" ∧
    rfc3986Resolve rfcBase (cps! "../../../../g") = cps! "http://a/g" ∧
    rfc3986Resolve rfcBase (cps! "/./g") = cps! "http://a/g" ∧
    rfc3986Resolve rfcBase (cps! "/../g") = cps! "http://a/g" ∧
    rfc3986Resolve rfcBase (cps! "g.") = cps! "http://a/b/c/g." ∧
    rfc3986Resolve rfcBase (cps! ".g") = cps! "http://a/b/c/.g" ∧
    rfc3986Resolve rfcBase (cps! "g..") = cps! "http://a/b/c/g.." ∧
    rfc3986Resolve rfcBase (cps! "..g") = cps! "http://a/b/c/..g" ∧
    rfc3986Resolve rfcBase (cps! "./../g") = cps! "http://a/b/g" ∧
    rfc3986Resolve rfcBase (cps! "./g/.") = cps! "http://a/b/c/g/" ∧
    rfc3986Resolve rfcBase (cps! "g/./h") = cps! "http://a/b/c/g/h" ∧
    rfc3986Resolve rfcBase (cps! "g/../h") = cps! "http://a/b/c/h" ∧
    rfc3986Resolve rfcBase (cps! "g;x=1/./y") = cps! "http://a/b/c/g;x=1/y" ∧
    rfc3986Resolve rfcBase (cps! "g;x=1/../y") = cps! "http://a/b/c/y" ∧
    rfc3986Resolve rfcBase (cps! "g?y/./x") = cps! "http://a/b/c/g?y/./x" ∧
    rfc3986Resolve rfcBase (cps! "g?y/../x") = cps! "http://a/b/c/g?y/../x" ∧
    rfc3986Resolve rfcBase (cps! "g#s/./x") = cps! "http://a/b/c/g#s/./x" ∧
    rfc3986Resolve rfcBase (cps! "g#s/../x") = cps! "http://a/b/c/g#s/../x" ∧
    rfc3986Resolve rfcBase (cps! "http:g") = cps! "http:g" := by decide +kernel

/-- §5.4.2: "http:g" gives "http://a/b/c/g" "for backward compatibility" in the non-strict
variant. -/
theorem nonstrict_example :
    rfc3986ResolveWith false rfcBase (cps! "http:g") = cps! "http://a/b/c/g" := by decide +kernel

/-- §5.2.3 first case: base with authority and empty path. -/
theorem merge_empty_base_path :
    rfc3986Resolve (cps! "http://a") (cps! "g") = cps! "http://a/g" := by decide +kernel

/-- §5.1: precedence of the four sources of a base URI. -/
theorem establishBase_order :
    establishBase (some (cps! "e")) (some (cps! "c")) (some (cps! "r")) (cps! "d") = cps! "e" ∧
    establishBase none (some (cps! "c")) (some (cps! "r")) (cps! "d") = cps! "c" ∧
    establishBase none none (some (cps! "r")) (cps! "d") = cps! "r" ∧
    establishBase none none none (cps! "d") = cps! "d" := by decide +kernel

/-- Where the naive test resolver of `Base.lean` and RFC 3986 differ: dot segments
(`simpleResolve` keeps them). -/
theorem naive_resolver_differs :
    simpleResolve (cps! "http://a/b/c") (cps! "../d") = cps! "http://a/b/../d" ∧
    rfc3986Resolve (cps! "http://a/b/c") (cps! "../d") = cps! "http://a/d" := by decide +kernel

end Validation

end Owl2Verify.SemWeb.Full.TurtleFamily
