/-
RDFa Core 1.1, helper part: the two pieces of RFC 3987 / RFC 3986 that RDFa Core delegates and
that are small enough to transcribe.

1. The ABNF of RFC 3987 §2.2 (IRI references and IRIs), transcribed production by production
   as non-deterministic recognisers (a recogniser maps an input to the list of all possible
   remainders; an input is accepted if the empty remainder is among them). RDFa Core §6 uses it
   for the `reference` production of CURIEs ("ipath-absolute / ipath-rootless / ipath-empty"),
   for "absolute IRI" and for "syntactically valid IRI".
2. The reference resolution of RFC 3986 §5.2 (parsing with the regular expression of Appendix B,
   transform, merge, remove_dot_segments, recomposition). RDFa Core §7.4 requires "the algorithm
   defined in section 6.5 of RFC 3987", which says "the algorithms of [RFC3986] can be applied
   directly, treating the characters additionally allowed in IRI references in the same way that
   unreserved characters are in URI references".

Unicode normalisation, IRI-to-URI mapping (RFC 3987 §3) and scheme-specific syntax are not
modelled.
-/
import Owl2Verify.SemWeb.Full.Rdfa.Syntax

namespace Owl2Verify.SemWeb.Full.Rdfa

/-! ## ABNF recognisers -/

/-- A recogniser: all possible remainders after matching a prefix of the input. -/
abbrev Rec := List Char → List (List Char)

def rChr (f : Char → Bool) : Rec
  | c :: r => if f c then [r] else []
  | [] => []

def rLit (s : List Char) : Rec
  | l => if s.isPrefixOf l then [l.drop s.length] else []

def rEps : Rec := fun l => [l]
def rSeq (a b : Rec) : Rec := fun l => (a l).flatMap b
def rAlt (a b : Rec) : Rec := fun l => a l ++ b l
def rOpt (a : Rec) : Rec := rAlt a rEps

/-- `*a`: zero or more, each repetition consuming input (fuel: the input length). -/
def rManyAux (a : Rec) : Nat → Rec
  | 0, l => [l]
  | n + 1, l => l :: (a l).flatMap (fun r => if r.length < l.length then rManyAux a n r else [])

def rMany (a : Rec) : Rec := fun l => rManyAux a (l.length + 1) l

/-- `1*a`. -/
def rMany1 (a : Rec) : Rec := rSeq a (rMany a)

/-- `n*a` exactly `n` repetitions. -/
def rRep : Nat → Rec → Rec
  | 0, _ => rEps
  | n + 1, a => rSeq a (rRep n a)

/-- `*n a`: at most `n` repetitions. -/
def rUpTo : Nat → Rec → Rec
  | 0, _ => rEps
  | n + 1, a => rOpt (rSeq a (rUpTo n a))

def rAll (a : Rec) (l : List Char) : Bool := (a l).any (·.isEmpty)

/-- Concatenation of a list of recognisers. -/
def rSeqs : List Rec → Rec
  | [] => rEps
  | a :: as => rSeq a (rSeqs as)

def rAlts : List Rec → Rec
  | [] => fun _ => []
  | a :: as => rAlt a (rAlts as)

def rc (c : Char) : Rec := rChr (· == c)
def rs (s : List Char) : Rec := rLit s

/-! ### Terminals (RFC 3986 / RFC 3987) -/

def rALPHA : Rec := rChr (fun c => inRange c 0x41 0x5A || inRange c 0x61 0x7A)
def rDIGIT : Rec := rChr (fun c => inRange c 0x30 0x39)
def rHEXDIG : Rec := rChr isHexDigit

/-- `ucschar`. -/
def ucschar (c : Char) : Bool :=
  inRange c 0xA0 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFEF ||
  inRange c 0x10000 0x1FFFD || inRange c 0x20000 0x2FFFD || inRange c 0x30000 0x3FFFD ||
  inRange c 0x40000 0x4FFFD || inRange c 0x50000 0x5FFFD || inRange c 0x60000 0x6FFFD ||
  inRange c 0x70000 0x7FFFD || inRange c 0x80000 0x8FFFD || inRange c 0x90000 0x9FFFD ||
  inRange c 0xA0000 0xAFFFD || inRange c 0xB0000 0xBFFFD || inRange c 0xC0000 0xCFFFD ||
  inRange c 0xD0000 0xDFFFD || inRange c 0xE1000 0xEFFFD

/-- `iprivate`. -/
def iprivate (c : Char) : Bool :=
  inRange c 0xE000 0xF8FF || inRange c 0xF0000 0xFFFFD || inRange c 0x100000 0x10FFFD

def isAlphaC (c : Char) : Bool := inRange c 0x41 0x5A || inRange c 0x61 0x7A

/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"`. -/
def unreservedC (c : Char) : Bool :=
  isAlphaC c || inRange c 0x30 0x39 || c == '-' || c == '.' || c == '_' || c == '~'

/-- `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar`. -/
def iunreservedC (c : Char) : Bool := unreservedC c || ucschar c

/-- `sub-delims`. -/
def subDelimsC (c : Char) : Bool :=
  c == '!' || c == '$' || c == '&' || c == '\'' || c == '(' || c == ')' || c == '*' || c == '+' ||
  c == ',' || c == ';' || c == '='

def rPctEncoded : Rec := rSeqs [rc '%', rHEXDIG, rHEXDIG]
def rIunreserved : Rec := rChr iunreservedC
def rSubDelims : Rec := rChr subDelimsC

/-- `ipchar = iunreserved / pct-encoded / sub-delims / ":" / "@"`. -/
def rIpchar : Rec := rAlts [rIunreserved, rPctEncoded, rSubDelims, rc ':', rc '@']

def rIsegment : Rec := rMany rIpchar
def rIsegmentNz : Rec := rMany1 rIpchar
/-- `isegment-nz-nc = 1*( iunreserved / pct-encoded / sub-delims / "@" )`. -/
def rIsegmentNzNc : Rec := rMany1 (rAlts [rIunreserved, rPctEncoded, rSubDelims, rc '@'])

/-- `ipath-abempty = *( "/" isegment )`. -/
def rIpathAbempty : Rec := rMany (rSeq (rc '/') rIsegment)
/-- `ipath-absolute = "/" [ isegment-nz *( "/" isegment ) ]`. -/
def rIpathAbsolute : Rec := rSeq (rc '/') (rOpt (rSeq rIsegmentNz (rMany (rSeq (rc '/') rIsegment))))
/-- `ipath-noscheme = isegment-nz-nc *( "/" isegment )`. -/
def rIpathNoscheme : Rec := rSeq rIsegmentNzNc (rMany (rSeq (rc '/') rIsegment))
/-- `ipath-rootless = isegment-nz *( "/" isegment )`. -/
def rIpathRootless : Rec := rSeq rIsegmentNz (rMany (rSeq (rc '/') rIsegment))
/-- `ipath-empty = 0<ipchar>`. -/
def rIpathEmpty : Rec := rEps

/-- `iquery = *( ipchar / iprivate / "/" / "?" )`. -/
def rIquery : Rec := rMany (rAlts [rIpchar, rChr iprivate, rc '/', rc '?'])
/-- `ifragment = *( ipchar / "/" / "?" )`. -/
def rIfragment : Rec := rMany (rAlts [rIpchar, rc '/', rc '?'])

/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )`. -/
def rScheme : Rec := rSeq rALPHA (rMany (rAlts [rALPHA, rDIGIT, rc '+', rc '-', rc '.']))
def rPort : Rec := rMany rDIGIT

/-- `dec-octet`. -/
def rDecOctet : Rec :=
  rAlts [rDIGIT, rSeq (rChr (fun c => inRange c 0x31 0x39)) rDIGIT, rSeqs [rc '1', rDIGIT, rDIGIT],
    rSeqs [rc '2', rChr (fun c => inRange c 0x30 0x34), rDIGIT], rSeqs [rs (cs% "25"), rChr (fun c => inRange c 0x30 0x35)]]

def rIPv4address : Rec := rSeqs [rDecOctet, rc '.', rDecOctet, rc '.', rDecOctet, rc '.', rDecOctet]
/-- `h16 = 1*4HEXDIG`. -/
def rH16 : Rec := rSeq rHEXDIG (rUpTo 3 rHEXDIG)
/-- `ls32 = ( h16 ":" h16 ) / IPv4address`. -/
def rLs32 : Rec := rAlt (rSeqs [rH16, rc ':', rH16]) rIPv4address
def rH16c : Rec := rSeq rH16 (rc ':')

/-- `IPv6address` (the nine alternatives of RFC 3986 §3.2.2). -/
def rIPv6address : Rec :=
  rAlts [
    rSeq (rRep 6 rH16c) rLs32,
    rSeqs [rs (cs% "::"), rRep 5 rH16c, rLs32],
    rSeqs [rOpt rH16, rs (cs% "::"), rRep 4 rH16c, rLs32],
    rSeqs [rOpt (rSeq (rUpTo 1 rH16c) rH16), rs (cs% "::"), rRep 3 rH16c, rLs32],
    rSeqs [rOpt (rSeq (rUpTo 2 rH16c) rH16), rs (cs% "::"), rRep 2 rH16c, rLs32],
    rSeqs [rOpt (rSeq (rUpTo 3 rH16c) rH16), rs (cs% "::"), rH16c, rLs32],
    rSeqs [rOpt (rSeq (rUpTo 4 rH16c) rH16), rs (cs% "::"), rLs32],
    rSeqs [rOpt (rSeq (rUpTo 5 rH16c) rH16), rs (cs% "::"), rH16],
    rSeqs [rOpt (rSeq (rUpTo 6 rH16c) rH16), rs (cs% "::")]]

/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def rIPvFuture : Rec :=
  rSeqs [rc 'v', rMany1 rHEXDIG, rc '.', rMany1 (rAlts [rChr unreservedC, rSubDelims, rc ':'])]

/-- `IP-literal = "[" ( IPv6address / IPvFuture ) "]"`. -/
def rIPLiteral : Rec := rSeqs [rc '[', rAlt rIPv6address rIPvFuture, rc ']']

def rIuserinfo : Rec := rMany (rAlts [rIunreserved, rPctEncoded, rSubDelims, rc ':'])
def rIregName : Rec := rMany (rAlts [rIunreserved, rPctEncoded, rSubDelims])
def rIhost : Rec := rAlts [rIPLiteral, rIPv4address, rIregName]

/-- `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]`. -/
def rIauthority : Rec :=
  rSeqs [rOpt (rSeq rIuserinfo (rc '@')), rIhost, rOpt (rSeq (rc ':') rPort)]

/-- `ihier-part`. -/
def rIhierPart : Rec :=
  rAlts [rSeqs [rs (cs% "//"), rIauthority, rIpathAbempty], rIpathAbsolute, rIpathRootless, rIpathEmpty]

def optQF : Rec := rSeq (rOpt (rSeq (rc '?') rIquery)) (rOpt (rSeq (rc '#') rIfragment))

/-- `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]`. -/
def rIRI : Rec := rSeqs [rScheme, rc ':', rIhierPart, optQF]

/-- `absolute-IRI = scheme ":" ihier-part [ "?" iquery ]`. -/
def rAbsoluteIRI : Rec := rSeqs [rScheme, rc ':', rIhierPart, rOpt (rSeq (rc '?') rIquery)]

/-- `irelative-part`. -/
def rIrelativePart : Rec :=
  rAlts [rSeqs [rs (cs% "//"), rIauthority, rIpathAbempty], rIpathAbsolute, rIpathNoscheme, rIpathEmpty]

/-- `irelative-ref = irelative-part [ "?" iquery ] [ "#" ifragment ]`. -/
def rIrelativeRef : Rec := rSeq rIrelativePart optQF

/-- `IRI-reference = IRI / irelative-ref`. -/
def rIRIReference : Rec := rAlt rIRI rIrelativeRef

/-- RDFa Core §6 `reference ::= ( ipath-absolute / ipath-rootless / ipath-empty ) [ "?" iquery ]
[ "#" ifragment ]`. -/
def rReference : Rec := rSeq (rAlts [rIpathAbsolute, rIpathRootless, rIpathEmpty]) optQF

def rfcIsIRIReference (s : Str) : Bool := rAll rIRIReference s
/-- "absolute IRI" in the sense of TERMorCURIEorAbsIRI: an IRI with a scheme (RFC 3987 `IRI`;
the `absolute-IRI` production would exclude a fragment, which RDFa datatype IRIs such as
`http://www.w3.org/2001/XMLSchema#date` need; see Observations). -/
def rfcIsAbsIRI (s : Str) : Bool := rAll rIRI s
def rfcIsReference (s : Str) : Bool := rAll rReference s

/-! ## Reference resolution (RFC 3986 §5.2, applied to IRIs as RFC 3987 §6.5 says) -/

/-- The five components of a reference; `none` is "undefined" (RFC 3986 §5.3 keeps it distinct
from empty). -/
structure UriParts where
  scheme : Option Str
  authority : Option Str
  path : Str
  query : Option Str
  fragment : Option Str
  deriving DecidableEq, Repr

def takeWhileNot (stop : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if stop c then ([], c :: cs) else (let r := takeWhileNot stop cs; (c :: r.1, r.2))

/-- RFC 3986 Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def parseUri (s : Str) : UriParts :=
  let (a, r0) := takeWhileNot (fun c => c == ':' || c == '/' || c == '?' || c == '#') s
  let (scheme, r1) :=
    match r0 with
    | ':' :: r => if a.isEmpty then (none, s) else (some a, r)
    | _ => (none, s)
  let (authority, r2) :=
    match r1 with
    | '/' :: '/' :: r => let p := takeWhileNot (fun c => c == '/' || c == '?' || c == '#') r; (some p.1, p.2)
    | r => (none, r)
  let (path, r3) := takeWhileNot (fun c => c == '?' || c == '#') r2
  let (query, r4) :=
    match r3 with
    | '?' :: r => let p := takeWhileNot (fun c => c == '#') r; (some p.1, p.2)
    | r => (none, r)
  let fragment := match r4 with | '#' :: r => some r | _ => none
  { scheme := scheme, authority := authority, path := path, query := query, fragment := fragment }

/-- RFC 3986 §5.3 component recomposition. -/
def recompose (u : UriParts) : Str :=
  (match u.scheme with | some s => s ++ [':'] | none => []) ++
  (match u.authority with | some a => ['/', '/'] ++ a | none => []) ++ u.path ++
  (match u.query with | some q => '?' :: q | none => []) ++
  (match u.fragment with | some f => '#' :: f | none => [])

/-- Remove the last segment and its preceding "/" (if any) from the output buffer, which is kept
reversed. -/
def dropLastSegmentRev (outRev : List Char) : List Char :=
  match outRev.dropWhile (· != '/') with
  | '/' :: rest => rest
  | rest => rest

/-- RFC 3986 §5.2.4 `remove_dot_segments`, steps 2A to 2E; `outRev` is the output buffer
reversed. `fuel` bounds the loop (every step consumes input; the input length suffices). -/
def removeDotAux : Nat → List Char → List Char → List Char
  | 0, inp, outRev => outRev.reverse ++ inp
  | n + 1, inp, outRev =>
    match inp with
    | [] => outRev.reverse
    | '.' :: '.' :: '/' :: r => removeDotAux n r outRev                       -- 2A
    | '.' :: '/' :: r => removeDotAux n r outRev                              -- 2A
    | '/' :: '.' :: '/' :: r => removeDotAux n ('/' :: r) outRev              -- 2B
    | ['/', '.'] => removeDotAux n ['/'] outRev                               -- 2B
    | '/' :: '.' :: '.' :: '/' :: r => removeDotAux n ('/' :: r) (dropLastSegmentRev outRev)  -- 2C
    | ['/', '.', '.'] => removeDotAux n ['/'] (dropLastSegmentRev outRev)     -- 2C
    | ['.'] => removeDotAux n [] outRev                                       -- 2D
    | ['.', '.'] => removeDotAux n [] outRev                                  -- 2D
    | c :: r =>                                                               -- 2E
      let seg := takeWhileNot (· == '/') r
      removeDotAux n seg.2 ((c :: seg.1).reverse ++ outRev)

def removeDotSegments (p : Str) : Str := removeDotAux (p.length + 1) p []

/-- RFC 3986 §5.2.3 `merge`. -/
def mergePaths (base : UriParts) (rpath : Str) : Str :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rpath
  else (base.path.reverse.dropWhile (· != '/')).reverse ++ rpath

/-- RFC 3986 §5.2.2 "Transform References" (strict parser). -/
def transform (base : UriParts) (r : UriParts) : UriParts :=
  match r.scheme with
  | some _ => { r with path := removeDotSegments r.path }
  | none =>
    match r.authority with
    | some _ => { r with scheme := base.scheme, path := removeDotSegments r.path }
    | none =>
      if r.path.isEmpty then
        { scheme := base.scheme, authority := base.authority, path := base.path,
          query := (match r.query with | some q => some q | none => base.query), fragment := r.fragment }
      else if r.path.head? == some '/' then
        { scheme := base.scheme, authority := base.authority, path := removeDotSegments r.path,
          query := r.query, fragment := r.fragment }
      else
        { scheme := base.scheme, authority := base.authority,
          path := removeDotSegments (mergePaths base r.path), query := r.query, fragment := r.fragment }

/-- The resolver `Host.resolve` of RDFa Core §7.4: "any relative IRIs MUST be resolved relative to
the base IRI, using the algorithm defined in section 6.5 of RFC 3987" (= RFC 3986 §5.2). -/
def rfc3986Resolve (base ref : Str) : IRI := recompose (transform (parseUri base) (parseUri ref))

/-! ### Checks: RFC 3986 §5.4 (normal and abnormal examples) -/

def rfcBase : Str := cs% "http://a/b/c/d;p?q"

def rfcPairs : List (Str × Str) := [
  (cs% "g:h", cs% "g:h"), (cs% "g", cs% "http://a/b/c/g"), (cs% "./g", cs% "http://a/b/c/g"),
  (cs% "g/", cs% "http://a/b/c/g/"), (cs% "/g", cs% "http://a/g"), (cs% "//g", cs% "http://g"),
  (cs% "?y", cs% "http://a/b/c/d;p?y"), (cs% "g?y", cs% "http://a/b/c/g?y"),
  (cs% "#s", cs% "http://a/b/c/d;p?q#s"), (cs% "g#s", cs% "http://a/b/c/g#s"),
  (cs% "g?y#s", cs% "http://a/b/c/g?y#s"), (cs% ";x", cs% "http://a/b/c/;x"),
  (cs% "g;x", cs% "http://a/b/c/g;x"), (cs% "g;x?y#s", cs% "http://a/b/c/g;x?y#s"),
  (cs% "", cs% "http://a/b/c/d;p?q"), (cs% ".", cs% "http://a/b/c/"), (cs% "./", cs% "http://a/b/c/"),
  (cs% "..", cs% "http://a/b/"), (cs% "../", cs% "http://a/b/"), (cs% "../g", cs% "http://a/b/g"),
  (cs% "../..", cs% "http://a/"), (cs% "../../", cs% "http://a/"), (cs% "../../g", cs% "http://a/g"),
  -- abnormal examples
  (cs% "../../../g", cs% "http://a/g"), (cs% "../../../../g", cs% "http://a/g"),
  (cs% "/./g", cs% "http://a/g"), (cs% "/../g", cs% "http://a/g"), (cs% "g.", cs% "http://a/b/c/g."),
  (cs% ".g", cs% "http://a/b/c/.g"), (cs% "g..", cs% "http://a/b/c/g.."), (cs% "..g", cs% "http://a/b/c/..g"),
  (cs% "./../g", cs% "http://a/b/g"), (cs% "./g/.", cs% "http://a/b/c/g/"), (cs% "g/./h", cs% "http://a/b/c/g/h"),
  (cs% "g/../h", cs% "http://a/b/c/h"), (cs% "g;x=1/./y", cs% "http://a/b/c/g;x=1/y"),
  (cs% "g;x=1/../y", cs% "http://a/b/c/y"), (cs% "g?y/./x", cs% "http://a/b/c/g?y/./x"),
  (cs% "g?y/../x", cs% "http://a/b/c/g?y/../x"), (cs% "g#s/./x", cs% "http://a/b/c/g#s/./x"),
  (cs% "g#s/../x", cs% "http://a/b/c/g#s/../x"), (cs% "http:g", cs% "http:g")]

/-- RFC 3986 §5.4.1 and §5.4.2: all 23 normal and 20 abnormal examples (strict parser). -/
def chk_rfc3986_examples : Bool := rfcPairs.all (fun p => rfc3986Resolve rfcBase p.1 == p.2)

/-- RFC 3986 §5.2.4: the two worked remove_dot_segments examples. -/
def chk_remove_dots : Bool :=
  removeDotSegments (cs% "/a/b/c/./../../g") == cs% "/a/g" &&
  removeDotSegments (cs% "mid/content=5/../6") == cs% "mid/6"

/-- RFC 3987 §2.2 recognisers on a few IRIs: with ucschar, IPv6 literals, a fragment, relative
references; and rejection of spaces, a stray `%`, and a space in the CURIE `reference`. -/
def chk_rfc3987_abnf : Bool :=
  rfcIsAbsIRI (cs% "http://example.org/a/b?q=1#frag") &&
  rfcIsAbsIRI (cs% "http://[2001:db8::7]/c") &&
  rfcIsAbsIRI (cs% "http://[::ffff:192.0.2.128]:8080/") &&
  rfcIsAbsIRI (cs% "mailto:john@example.org") &&
  rfcIsAbsIRI (cs% "http://résumé.example.org/中") &&
  !rfcIsAbsIRI (cs% "http://example.org/a b") &&
  !rfcIsAbsIRI (cs% "relative/path") &&
  !rfcIsAbsIRI (cs% "http://example.org/%zz") &&
  !rfcIsAbsIRI (cs% "http://[1:2:3]/") &&
  rfcIsIRIReference (cs% "../x?y#z") && rfcIsIRIReference (cs% "") && rfcIsIRIReference (cs% "//host/p") &&
  !rfcIsIRIReference (cs% "a:b c") &&
  rfcIsReference (cs% "Albert_Einstein") && rfcIsReference (cs% "/abs/path?q#f") && rfcIsReference (cs% "") &&
  !rfcIsReference (cs% "//authority") && !rfcIsReference (cs% "a b")

theorem chk_rfc3986_examples_holds : chk_rfc3986_examples = true := by decide +kernel
theorem chk_remove_dots_holds : chk_remove_dots = true := by decide +kernel
theorem chk_rfc3987_abnf_holds : chk_rfc3987_abnf = true := by decide +kernel

/-- The host parameters that RDFa Core delegates to RFC 3986/3987, instantiated with the
transcriptions above: IRI resolution, the CURIE `reference` production, absolute IRIs and
syntactically valid IRIs. -/
def Host.withRfc3987 (h : Host) : Host :=
  { h with resolve := rfc3986Resolve, isIReference := rfcIsReference, isAbsIRI := rfcIsAbsIRI,
           isIRI := rfcIsIRIReference }

end Owl2Verify.SemWeb.Full.Rdfa
