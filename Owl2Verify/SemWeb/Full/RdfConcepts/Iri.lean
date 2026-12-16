import Owl2Verify.SemWeb.Full.RdfConcepts.Abnf
import Owl2Verify.SemWeb.Full.RdfConcepts.Syntax

/-!
  Owl2Verify.SemWeb.Full.RdfConcepts.Iri

  The IRI machinery that RDF 1.1 Concepts section 3.2 delegates, transcribed from its own
  normative sources, plus the IRI-related items of sections 1.4, 3.2, 3.5 and 6.
  * RFC 3987 (January 2005) section 2.2: every production of the IRI grammar (`Rfc3987`).
  * RFC 3987 section 3.1: the mapping of IRIs to URIs (`iriToUri`).
  * RFC 3986 (January 2005) Appendix B (parsing into five components), section 5.2
    (relative resolution: transform references, merge, remove_dot_segments) and section 5.3
    (recomposition) (`Rfc3986`), checked on all examples of section 5.4.
  * RDF 1.1 Concepts 3.2 "IRI normalization": the list of non-normalized forms that are best
    avoided (`NormIssue`, `normIssues`).
  * RDF 1.1 Concepts 1.4 namespace prefixes, 3.5 well-known IRIs after IRI-to-URI mapping,
    6 fragment identifiers.
  The interface `Params` of `Syntax.lean` is kept; `Params.Faithful` states that a parameter
  record agrees with these transcriptions.

  Modelling notes
  * Strings are sequences of Unicode scalar values (Lean `Char`), so RFC 3987 step 1 (getting
    a UCS character sequence) is the identity: variant c ("do not normalize").
  * remove_dot_segments loops "While the input buffer is not empty"; it is run with fuel
    `length + 1`, and every step removes at least one character from the input buffer.
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts

open Abnf

namespace Rfc3987

/-! ## RFC 3987 section 2.2, rules that are the same as in RFC 3986 -/

/-- `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="` -/
def subDelims : Rx := oneOf "!$&'()*+,;="
/-- `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"` -/
def genDelims : Rx := oneOf ":/?#[]@"
/-- `reserved = gen-delims / sub-delims` -/
def reserved : Rx := alts [genDelims, subDelims]
/-- `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` -/
def unreserved : Rx := alts [ALPHA, DIGIT, oneOf "-._~"]
/-- `pct-encoded = "%" HEXDIG HEXDIG` -/
def pctEncoded : Rx := seqs [chr '%', HEXDIG, HEXDIG]
/-- `dec-octet = DIGIT / %x31-39 DIGIT / "1" 2DIGIT / "2" %x30-34 DIGIT / "25" %x30-35` -/
def decOctet : Rx :=
  alts [DIGIT, seqs [.cls [(0x31, 0x39)], DIGIT], seqs [chr '1', exactly 2 DIGIT],
        seqs [chr '2', .cls [(0x30, 0x34)], DIGIT], seqs [str "25", .cls [(0x30, 0x35)]]]
/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
def IPv4address : Rx :=
  seqs [decOctet, chr '.', decOctet, chr '.', decOctet, chr '.', decOctet]
/-- `h16 = 1*4HEXDIG` -/
def h16 : Rx := .rep 1 (some 4) HEXDIG
/-- `ls32 = ( h16 ":" h16 ) / IPv4address` -/
def ls32 : Rx := alts [seqs [h16, chr ':', h16], IPv4address]
private def h16c : Rx := seqs [h16, chr ':']
/-- `[ *n( h16 ":" ) h16 ]` -/
private def pre (n : Nat) : Rx := opt (seqs [.rep 0 (some n) h16c, h16])
/-- `IPv6address`, the nine alternatives. -/
def IPv6address : Rx :=
  alts [seqs [exactly 6 h16c, ls32],
        seqs [str "::", exactly 5 h16c, ls32],
        seqs [opt h16, str "::", exactly 4 h16c, ls32],
        seqs [pre 1, str "::", exactly 3 h16c, ls32],
        seqs [pre 2, str "::", exactly 2 h16c, ls32],
        seqs [pre 3, str "::", h16c, ls32],
        seqs [pre 4, str "::", ls32],
        seqs [pre 5, str "::", h16],
        seqs [pre 6, str "::"]]
/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
def IPvFuture : Rx :=
  seqs [str "v", plus HEXDIG, chr '.', plus (alts [unreserved, subDelims, chr ':'])]
/-- `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
def IPliteral : Rx := seqs [chr '[', alts [IPv6address, IPvFuture], chr ']']
/-- `port = *DIGIT` -/
def port : Rx := star DIGIT
/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def scheme : Rx := seqs [ALPHA, star (alts [ALPHA, DIGIT, oneOf "+-."])]

/-! ## RFC 3987 section 2.2, rules that differ from RFC 3986 -/

/-- `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD / ... / %xE1000-EFFFD` -/
def ucscharRanges : List (Nat × Nat) :=
  [(0xA0, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFEF), (0x10000, 0x1FFFD), (0x20000, 0x2FFFD),
   (0x30000, 0x3FFFD), (0x40000, 0x4FFFD), (0x50000, 0x5FFFD), (0x60000, 0x6FFFD),
   (0x70000, 0x7FFFD), (0x80000, 0x8FFFD), (0x90000, 0x9FFFD), (0xA0000, 0xAFFFD),
   (0xB0000, 0xBFFFD), (0xC0000, 0xCFFFD), (0xD0000, 0xDFFFD), (0xE1000, 0xEFFFD)]
def ucschar : Rx := .cls ucscharRanges
/-- `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD` -/
def iprivateRanges : List (Nat × Nat) := [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)]
def iprivate : Rx := .cls iprivateRanges
/-- `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar` -/
def iunreserved : Rx := alts [ALPHA, DIGIT, oneOf "-._~", ucschar]
/-- `ipchar = iunreserved / pct-encoded / sub-delims / ":" / "@"` -/
def ipchar : Rx := alts [iunreserved, pctEncoded, subDelims, chr ':', chr '@']
/-- `isegment = *ipchar` -/
def isegment : Rx := star ipchar
/-- `isegment-nz = 1*ipchar` -/
def isegmentNz : Rx := plus ipchar
/-- `isegment-nz-nc = 1*( iunreserved / pct-encoded / sub-delims / "@" )` -/
def isegmentNzNc : Rx := plus (alts [iunreserved, pctEncoded, subDelims, chr '@'])
/-- `ipath-abempty = *( "/" isegment )` -/
def ipathAbempty : Rx := star (seqs [chr '/', isegment])
/-- `ipath-absolute = "/" [ isegment-nz *( "/" isegment ) ]` -/
def ipathAbsolute : Rx := seqs [chr '/', opt (seqs [isegmentNz, ipathAbempty])]
/-- `ipath-noscheme = isegment-nz-nc *( "/" isegment )` -/
def ipathNoscheme : Rx := seqs [isegmentNzNc, ipathAbempty]
/-- `ipath-rootless = isegment-nz *( "/" isegment )` -/
def ipathRootless : Rx := seqs [isegmentNz, ipathAbempty]
/-- `ipath-empty = 0<ipchar>` -/
def ipathEmpty : Rx := .eps
/-- `ipath = ipath-abempty / ipath-absolute / ipath-noscheme / ipath-rootless / ipath-empty` -/
def ipath : Rx := alts [ipathAbempty, ipathAbsolute, ipathNoscheme, ipathRootless, ipathEmpty]
/-- `iquery = *( ipchar / iprivate / "/" / "?" )` -/
def iquery : Rx := star (alts [ipchar, iprivate, chr '/', chr '?'])
/-- `ifragment = *( ipchar / "/" / "?" )` -/
def ifragment : Rx := star (alts [ipchar, chr '/', chr '?'])
/-- `ireg-name = *( iunreserved / pct-encoded / sub-delims )` -/
def iregName : Rx := star (alts [iunreserved, pctEncoded, subDelims])
/-- `ihost = IP-literal / IPv4address / ireg-name` -/
def ihost : Rx := alts [IPliteral, IPv4address, iregName]
/-- `iuserinfo = *( iunreserved / pct-encoded / sub-delims / ":" )` -/
def iuserinfo : Rx := star (alts [iunreserved, pctEncoded, subDelims, chr ':'])
/-- `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]` -/
def iauthority : Rx := seqs [opt (seqs [iuserinfo, chr '@']), ihost, opt (seqs [chr ':', port])]
/-- `ihier-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless / ipath-empty` -/
def ihierPart : Rx :=
  alts [seqs [str "//", iauthority, ipathAbempty], ipathAbsolute, ipathRootless, ipathEmpty]
/-- `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]` -/
def IRI : Rx :=
  seqs [scheme, chr ':', ihierPart, opt (seqs [chr '?', iquery]), opt (seqs [chr '#', ifragment])]
/-- `absolute-IRI = scheme ":" ihier-part [ "?" iquery ]` -/
def absoluteIRI : Rx := seqs [scheme, chr ':', ihierPart, opt (seqs [chr '?', iquery])]
/-- `irelative-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-noscheme /
    ipath-empty` -/
def irelativePart : Rx :=
  alts [seqs [str "//", iauthority, ipathAbempty], ipathAbsolute, ipathNoscheme, ipathEmpty]
/-- `irelative-ref = irelative-part [ "?" iquery ] [ "#" ifragment ]` -/
def irelativeRef : Rx :=
  seqs [irelativePart, opt (seqs [chr '?', iquery]), opt (seqs [chr '#', ifragment])]
/-- `IRI-reference = IRI / irelative-ref` -/
def IRIreference : Rx := alts [IRI, irelativeRef]

end Rfc3987

/-- RDF 1.1 Concepts 3.2: an IRI "conforms to the syntax defined in RFC 3987" and "MUST be
    absolute, and MAY contain a fragment identifier": the `IRI` production. -/
def isIri3987 (s : String) : Bool := accepts Rfc3987.IRI s

/-- RFC 3987 `IRI-reference` (absolute or relative). -/
def isIriRef3987 (s : String) : Bool := accepts Rfc3987.IRIreference s

/-! ## RFC 3987 section 3.1: mapping of IRIs to URIs -/

/-- RFC 3629: UTF-8 octets of a Unicode scalar value. -/
def utf8Octets (c : Char) : List Nat :=
  let n := c.toNat
  if n < 0x80 then [n]
  else if n < 0x800 then [0xC0 + n / 64, 0x80 + n % 64]
  else if n < 0x10000 then [0xE0 + n / 4096, 0x80 + (n / 64) % 64, 0x80 + n % 64]
  else [0xF0 + n / 262144, 0x80 + (n / 4096) % 64, 0x80 + (n / 64) % 64, 0x80 + n % 64]

/-- Upper-case hexadecimal digits ("To reduce variability, the hexadecimal notation SHOULD use
    uppercase letters"). -/
def hexDigits : List Char := "0123456789ABCDEF".toList

def hexDigit (d : Nat) : Char := hexDigits.getD d '0'

/-- Step 2.2: "Convert each octet to %HH". -/
def pctOctet (o : Nat) : List Char := ['%', hexDigit (o / 16), hexDigit (o % 16)]

/-- Step 2: "For each character in 'ucschar' or 'iprivate'" apply 2.1-2.3. -/
def needsMapping (c : Char) : Bool :=
  inRanges Rfc3987.ucscharRanges c || inRanges Rfc3987.iprivateRanges c

def mapChar (c : Char) : List Char :=
  if needsMapping c then (utf8Octets c).flatMap pctOctet else [c]

/-- RFC 3987 section 3.1, steps 1 (variant c, identity on a character sequence) and 2. The
    optional ("MAY") conversion of `ireg-name` with ToASCII (Punycode) is not modelled. -/
def iriToUri (s : String) : String := String.ofList (s.toList.flatMap mapChar)

private theorem hexDigit_small (d : Nat) : (hexDigit d).toNat < 0x80 := by
  unfold hexDigit
  rw [List.getD_eq_getElem?_getD]
  cases h : hexDigits[d]? with
  | none => decide
  | some c =>
    have hm : c ∈ hexDigits := List.mem_of_getElem? h
    have : ∀ x ∈ hexDigits, x.toNat < 0x80 := by decide
    exact this c hm

private theorem inRanges_false (rs : List (Nat × Nat)) (c : Char) (h : ∀ r ∈ rs, c.toNat < r.1) :
    inRanges rs c = false := by
  simp only [inRanges, List.any_eq_false]
  intro r hr
  have := h r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
  intro h1; omega

private theorem not_needs_small (c : Char) (h : c.toNat < 0x80) : needsMapping c = false := by
  have hu : ∀ r ∈ Rfc3987.ucscharRanges, 0x80 ≤ r.1 := by decide
  have hp : ∀ r ∈ Rfc3987.iprivateRanges, 0x80 ≤ r.1 := by decide
  simp only [needsMapping,
    inRanges_false _ c (fun r hr => Nat.lt_of_lt_of_le h (hu r hr)),
    inRanges_false _ c (fun r hr => Nat.lt_of_lt_of_le h (hp r hr)), Bool.or_self]

private theorem mapChar_small (c : Char) (h : c.toNat < 0x80) : mapChar c = [c] := by
  simp [mapChar, not_needs_small c h]

private theorem mapChar_idem (c : Char) : (mapChar c).flatMap mapChar = mapChar c := by
  by_cases hn : needsMapping c = true
  · have hall : ∀ x ∈ (utf8Octets c).flatMap pctOctet, x.toNat < 0x80 := by
      intro x hx
      simp only [List.mem_flatMap, pctOctet, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨_, _, hx⟩ := hx
      rcases hx with rfl | rfl | rfl
      · decide
      · exact hexDigit_small _
      · exact hexDigit_small _
    simp only [mapChar, hn, ite_true]
    generalize (utf8Octets c).flatMap pctOctet = l at hall
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [mapChar_small x (hall x (by simp)), ih (fun y hy => hall y (by simp [hy]))]
      rfl
  · simp [mapChar, hn]

/-- RFC 3987 section 3.1: "The mapping is also an identity transformation for URIs and is
    idempotent; applying the mapping a second time will not change anything." (the
    idempotence half, proved). -/
theorem iriToUri_idempotent (s : String) : iriToUri (iriToUri s) = iriToUri s := by
  unfold iriToUri
  rw [String.toList_ofList]
  congr 1
  rw [List.flatMap_assoc]
  congr 1
  funext c
  exact mapChar_idem c

/-- The identity half: an ASCII string (every URI is ASCII) is unchanged. -/
theorem iriToUri_ascii (s : String) (h : ∀ c ∈ s.toList, c.toNat < 0x80) : iriToUri s = s := by
  unfold iriToUri
  have : s.toList.flatMap mapChar = s.toList := by
    generalize s.toList = l at h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [mapChar_small x (h x (by simp)), ih (fun y hy => h y (by simp [hy]))]
      rfl
  rw [this, String.ofList_toList]

/-! ## RFC 3986 Appendix B, sections 5.2 and 5.3: parsing and relative resolution -/

namespace Rfc3986

/-- The five components; `none` = undefined ("its associated delimiter does not appear"). -/
structure Ref where
  scheme : Option (List Char)
  authority : Option (List Char)
  path : List Char
  query : Option (List Char)
  fragment : Option (List Char)
  deriving DecidableEq, Repr

/-- Longest prefix without any of the stop characters. -/
def spanNot (stop : List Char) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if c ∈ stop then ([], c :: cs) else
      let r := spanNot stop cs
      (c :: r.1, r.2)

/-- Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?` with
    scheme = $2, authority = $4, path = $5, query = $7, fragment = $9. -/
def parse (s : List Char) : Ref :=
  -- (([^:/?#]+):)?
  let (sch, rest0) :=
    match spanNot [':', '/', '?', '#'] s with
    | (c :: cs, ':' :: rest) => (some (c :: cs), rest)
    | _ => (none, s)
  -- (//([^/?#]*))?
  let (auth, rest1) :=
    match rest0 with
    | '/' :: '/' :: r => let p := spanNot ['/', '?', '#'] r; (some p.1, p.2)
    | r => (none, r)
  -- ([^?#]*)
  let (path, rest2) := spanNot ['?', '#'] rest1
  -- (\?([^#]*))?
  let (qry, rest3) :=
    match rest2 with
    | '?' :: r => let p := spanNot ['#'] r; (some p.1, p.2)
    | r => (none, r)
  -- (#(.*))?
  let frag := match rest3 with
    | '#' :: r => some r
    | _ => none
  ⟨sch, auth, path, qry, frag⟩

/-- Section 5.3, component recomposition. -/
def recompose (r : Ref) : List Char :=
  (match r.scheme with | some s => s ++ [':'] | none => []) ++
  (match r.authority with | some a => ['/', '/'] ++ a | none => []) ++
  r.path ++
  (match r.query with | some q => '?' :: q | none => []) ++
  (match r.fragment with | some f => '#' :: f | none => [])

/-- Section 5.2.4 step 2C: "remove the last segment and its preceding "/" (if any) from the
    output buffer". -/
def removeLastSegment (out : List Char) : List Char :=
  ((out.reverse.dropWhile (· ≠ '/')).drop 1).reverse

/-- Section 5.2.4 step 2E: the first path segment of the input buffer, "including the initial
    "/" character (if any) and any subsequent characters up to, but not including, the next
    "/" character or the end of the input buffer". -/
def firstSegment : List Char → List Char × List Char
  | '/' :: r => let p := spanNot ['/'] r; ('/' :: p.1, p.2)
  | r => spanNot ['/'] r

/-- Section 5.2.4, remove_dot_segments, steps 2A-2E, with fuel. -/
def removeDotsLoop : Nat → List Char → List Char → List Char
  | 0, _, out => out
  | _ + 1, [], out => out
  | fuel + 1, inp, out =>
    match inp with
    -- A. prefix "../" or "./": remove it
    | '.' :: '.' :: '/' :: r => removeDotsLoop fuel r out
    | '.' :: '/' :: r => removeDotsLoop fuel r out
    -- B. prefix "/./" or "/." (complete segment): replace by "/"
    | '/' :: '.' :: '/' :: r => removeDotsLoop fuel ('/' :: r) out
    | ['/', '.'] => removeDotsLoop fuel ['/'] out
    -- C. prefix "/../" or "/.." (complete segment): replace by "/", drop last output segment
    | '/' :: '.' :: '.' :: '/' :: r => removeDotsLoop fuel ('/' :: r) (removeLastSegment out)
    | ['/', '.', '.'] => removeDotsLoop fuel ['/'] (removeLastSegment out)
    -- D. input is "." or "..": remove it
    | ['.'] => removeDotsLoop fuel [] out
    | ['.', '.'] => removeDotsLoop fuel [] out
    -- E. move the first path segment to the output buffer
    | _ =>
      let p := firstSegment inp
      removeDotsLoop fuel p.2 (out ++ p.1)

/-- Section 5.2.4: remove_dot_segments. -/
def removeDotSegments (p : List Char) : List Char := removeDotsLoop (p.length + 1) p []

/-- Section 5.2.3, merge. -/
def merge (base : Ref) (rpath : List Char) : List Char :=
  if base.authority.isSome ∧ base.path = [] then '/' :: rpath
  else ((base.path.reverse.dropWhile (· ≠ '/')).reverse) ++ rpath

/-- Section 5.2.2, transform references (strict parser). -/
def resolve (base R : Ref) : Ref :=
  if R.scheme.isSome then
    ⟨R.scheme, R.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else if R.authority.isSome then
    ⟨base.scheme, R.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else if R.path = [] then
    ⟨base.scheme, base.authority, base.path, (if R.query.isSome then R.query else base.query),
      R.fragment⟩
  else if R.path.head? = some '/' then
    ⟨base.scheme, base.authority, removeDotSegments R.path, R.query, R.fragment⟩
  else
    ⟨base.scheme, base.authority, removeDotSegments (merge base R.path), R.query, R.fragment⟩

/-- Resolution of a reference string against a base string (5.2.1 pre-parse, 5.2.2, 5.3). -/
def resolveStr (base ref : String) : String :=
  String.ofList (recompose (resolve (parse base.toList) (parse ref.toList)))

/-! ### Checks: RFC 3986 sections 5.2.4 and 5.4 -/

/-- Section 5.2.4, the two worked examples of remove_dot_segments. -/
theorem removeDotSegments_examples :
    removeDotSegments "/a/b/c/./../../g".toList = "/a/g".toList ∧
    removeDotSegments "mid/content=5/../6".toList = "mid/6".toList := by and_intros <;> decide +kernel

/-- Appendix B example: `http://www.ics.uci.edu/pub/ietf/uri/#Related`. -/
theorem parse_example :
    parse "http://www.ics.uci.edu/pub/ietf/uri/#Related".toList =
      ⟨some "http".toList, some "www.ics.uci.edu".toList, "/pub/ietf/uri/".toList, none,
        some "Related".toList⟩ := by and_intros <;> decide +kernel

def exampleBase : String := "http://a/b/c/d;p?q"

/-- Section 5.4.1, "Normal Examples". -/
def normalExamples : List (String × String) :=
  [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"),
   ("g/", "http://a/b/c/g/"), ("/g", "http://a/g"), ("//g", "http://g"),
   ("?y", "http://a/b/c/d;p?y"), ("g?y", "http://a/b/c/g?y"), ("#s", "http://a/b/c/d;p?q#s"),
   ("g#s", "http://a/b/c/g#s"), ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"),
   ("g;x", "http://a/b/c/g;x"), ("g;x?y#s", "http://a/b/c/g;x?y#s"),
   ("", "http://a/b/c/d;p?q"), (".", "http://a/b/c/"), ("./", "http://a/b/c/"),
   ("..", "http://a/b/"), ("../", "http://a/b/"), ("../g", "http://a/b/g"),
   ("../..", "http://a/"), ("../../", "http://a/"), ("../../g", "http://a/g")]

/-- Section 5.4.2, "Abnormal Examples" (strict parser for "http:g"). -/
def abnormalExamples : List (String × String) :=
  [("../../../g", "http://a/g"), ("../../../../g", "http://a/g"), ("/./g", "http://a/g"),
   ("/../g", "http://a/g"), ("g.", "http://a/b/c/g."), (".g", "http://a/b/c/.g"),
   ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"), ("./../g", "http://a/b/g"),
   ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"), ("g/../h", "http://a/b/c/h"),
   ("g;x=1/./y", "http://a/b/c/g;x=1/y"), ("g;x=1/../y", "http://a/b/c/y"),
   ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"),
   ("g#s/./x", "http://a/b/c/g#s/./x"), ("g#s/../x", "http://a/b/c/g#s/../x"),
   ("http:g", "http:g")]

/-- Section 5.4.1: every normal example (groups of six). -/
theorem normalExamples_ok_1 :
    resolveStr exampleBase "g:h" = "g:h" ∧
    resolveStr exampleBase "g" = "http://a/b/c/g" ∧
    resolveStr exampleBase "./g" = "http://a/b/c/g" ∧
    resolveStr exampleBase "g/" = "http://a/b/c/g/" ∧
    resolveStr exampleBase "/g" = "http://a/g" ∧
    resolveStr exampleBase "//g" = "http://g" := by
  and_intros <;> decide +kernel

theorem normalExamples_ok_2 :
    resolveStr exampleBase "?y" = "http://a/b/c/d;p?y" ∧
    resolveStr exampleBase "g?y" = "http://a/b/c/g?y" ∧
    resolveStr exampleBase "#s" = "http://a/b/c/d;p?q#s" ∧
    resolveStr exampleBase "g#s" = "http://a/b/c/g#s" ∧
    resolveStr exampleBase "g?y#s" = "http://a/b/c/g?y#s" ∧
    resolveStr exampleBase ";x" = "http://a/b/c/;x" := by
  and_intros <;> decide +kernel

theorem normalExamples_ok_3 :
    resolveStr exampleBase "g;x" = "http://a/b/c/g;x" ∧
    resolveStr exampleBase "g;x?y#s" = "http://a/b/c/g;x?y#s" ∧
    resolveStr exampleBase "" = "http://a/b/c/d;p?q" ∧
    resolveStr exampleBase "." = "http://a/b/c/" ∧
    resolveStr exampleBase "./" = "http://a/b/c/" ∧
    resolveStr exampleBase ".." = "http://a/b/" := by
  and_intros <;> decide +kernel

theorem normalExamples_ok_4 :
    resolveStr exampleBase "../" = "http://a/b/" ∧
    resolveStr exampleBase "../g" = "http://a/b/g" ∧
    resolveStr exampleBase "../.." = "http://a/" ∧
    resolveStr exampleBase "../../" = "http://a/" ∧
    resolveStr exampleBase "../../g" = "http://a/g" := by
  and_intros <;> decide +kernel


/-- Section 5.4.2: every abnormal example (groups of six). -/
theorem abnormalExamples_ok_1 :
    resolveStr exampleBase "../../../g" = "http://a/g" ∧
    resolveStr exampleBase "../../../../g" = "http://a/g" ∧
    resolveStr exampleBase "/./g" = "http://a/g" ∧
    resolveStr exampleBase "/../g" = "http://a/g" ∧
    resolveStr exampleBase "g." = "http://a/b/c/g." ∧
    resolveStr exampleBase ".g" = "http://a/b/c/.g" := by
  and_intros <;> decide +kernel

theorem abnormalExamples_ok_2 :
    resolveStr exampleBase "g.." = "http://a/b/c/g.." ∧
    resolveStr exampleBase "..g" = "http://a/b/c/..g" ∧
    resolveStr exampleBase "./../g" = "http://a/b/g" ∧
    resolveStr exampleBase "./g/." = "http://a/b/c/g/" ∧
    resolveStr exampleBase "g/./h" = "http://a/b/c/g/h" ∧
    resolveStr exampleBase "g/../h" = "http://a/b/c/h" := by
  and_intros <;> decide +kernel

theorem abnormalExamples_ok_3 :
    resolveStr exampleBase "g;x=1/./y" = "http://a/b/c/g;x=1/y" ∧
    resolveStr exampleBase "g;x=1/../y" = "http://a/b/c/y" ∧
    resolveStr exampleBase "g?y/./x" = "http://a/b/c/g?y/./x" ∧
    resolveStr exampleBase "g?y/../x" = "http://a/b/c/g?y/../x" ∧
    resolveStr exampleBase "g#s/./x" = "http://a/b/c/g#s/./x" ∧
    resolveStr exampleBase "g#s/../x" = "http://a/b/c/g#s/../x" := by
  and_intros <;> decide +kernel

theorem abnormalExamples_ok_4 :
    resolveStr exampleBase "http:g" = "http:g" := by
  and_intros <;> decide +kernel


end Rfc3986

/-! ## The parameter record agrees with the transcriptions -/

/-- A `Params` record is faithful to the delegated IRI specifications when its IRI and
    IRI-reference predicates are the RFC 3987 productions and its resolution function is RFC
    3986 section 5.2 on valid inputs.  (BCP 47 is `Params.LangFaithful` in `LangTag`'s user,
    the top file; NFC stays a parameter.) -/
def Params.IriFaithful (P : Params) : Prop :=
  (∀ s, P.isIRI s ↔ isIri3987 s = true) ∧ (∀ s, P.isIRIRef s ↔ isIriRef3987 s = true) ∧
  ∀ b r, isIri3987 b = true → isIriRef3987 r = true → P.resolve b r = Rfc3986.resolveStr b r

/-! ## Checks of section 3.2 against the grammar -/

/-- Section 3.2: IRIs "MUST be absolute, and MAY contain a fragment identifier": absolute
    IRIs with and without fragment are IRIs; a relative reference is an IRI reference but not
    an IRI; non-ASCII characters (ucschar) are allowed; a space is not. -/
theorem iri_grammar_examples :
    isIri3987 "http://example.org/" = true ∧ isIri3987 "http://example.org/foo#bar" = true ∧
    isIri3987 "foo#bar" = false ∧ isIriRef3987 "foo#bar" = true ∧ isIriRef3987 "#chapter1" = true ∧
    isIri3987 "http://例え.jp/é" = true ∧ isIri3987 "http://a b/" = false ∧
    isIri3987 "urn:isbn:0451450523" = true := by and_intros <;> decide +kernel

/-- RFC 3986 host forms: IPv4, IPv6, port, user information. -/
theorem iri_host_examples :
    isIri3987 "http://192.168.0.1:8080/x" = true ∧ isIri3987 "http://[2001:db8::7]/c=GB?q" = true ∧
    isIri3987 "ftp://user:pw@ftp.example.org/" = true ∧ isIri3987 "http://[::1/" = false := by
  and_intros <;> decide +kernel

/-- Private-use characters are allowed only in the query (RFC 3987: "private UCS characters
    can occur only in query parts"). -/
theorem iprivate_only_in_query :
    isIri3987 "http://a/?\uE000" = true ∧ isIri3987 "http://a/\uE000" = false := by and_intros <;> decide +kernel

/-- The resolved results of a sample of the RFC 3986 examples are IRIs (RFC 3986 claims this
    in general; `Params.resolve_isIRI` assumes it; not proved here in general). -/
theorem resolve_results_are_iris :
    isIri3987 (Rfc3986.resolveStr Rfc3986.exampleBase "g") = true ∧
    isIri3987 (Rfc3986.resolveStr Rfc3986.exampleBase "../g") = true ∧
    isIri3987 (Rfc3986.resolveStr Rfc3986.exampleBase "//g") = true ∧
    isIri3987 (Rfc3986.resolveStr Rfc3986.exampleBase "?y") = true ∧
    isIri3987 (Rfc3986.resolveStr Rfc3986.exampleBase "#s") = true ∧
    isIri3987 (Rfc3986.resolveStr Rfc3986.exampleBase "../../../g") = true := by
  and_intros <;> decide +kernel

/-! ## RFC 3987 section 3.1 checks (the IRI-to-URI note of section 3.2) -/

/-- "The mapping involves UTF-8 encoding of non-ASCII characters": `é` (U+00E9) becomes
    `%C3%A9`, a character outside the BMP four octets, ASCII is unchanged. -/
theorem iriToUri_examples :
    iriToUri "http://example.org/é" = "http://example.org/%C3%A9" ∧
    iriToUri "http://a/𐀀" = "http://a/%F0%90%80%80" ∧
    iriToUri "http://a/b?c#d" = "http://a/b?c#d" := by and_intros <;> decide +kernel

/-! ## Section 3.2 "IRI normalization": non-normalized forms that are best avoided -/

/-- The eight bullet points of section 3.2 ("Non-normalized forms that are best avoided
    include: ..."). -/
inductive NormIssue where
  /-- "Uppercase characters in scheme names and domain names" -/
  | upperScheme | upperHost
  /-- "Percent-encoding of characters where it is not required by IRI syntax" -/
  | needlessPct
  /-- "Explicitly stated HTTP default port (http://example.com:80/)" -/
  | httpDefaultPort
  /-- "Completely empty path in HTTP IRIs (http://example.com)" -/
  | httpEmptyPath
  /-- "“/./” or “/../” in the path component of an IRI" -/
  | dotSegment
  /-- "Lowercase hexadecimal letters within percent-encoding triplets" -/
  | lowerHexPct
  /-- "Punycode-encoding of Internationalized Domain Names in IRIs" -/
  | punycodeHost
  deriving DecidableEq, Repr

private def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

/-- The percent-encoding triplets of a string. -/
def pctTriplets : List Char → List (Char × Char)
  | '%' :: a :: b :: r => (a, b) :: pctTriplets r
  | _ :: r => pctTriplets r
  | [] => []

/-- Runs of consecutive percent-encoding triplets, as octet lists. -/
def pctRuns : List Char → List Nat → List (List Nat)
  | '%' :: a :: b :: r, cur =>
    match hexVal a, hexVal b with
    | some x, some y => pctRuns r (cur ++ [x * 16 + y])
    | _, _ => cur :: pctRuns r []
  | _ :: r, cur => cur :: pctRuns r []
  | [], cur => [cur]

private def cont (c : Nat) : Bool := 0x80 ≤ c && c < 0xC0

/-- RFC 3629 decoding of an octet run into code points (ill-formed or overlong sequences
    encode no character and are skipped octet by octet).  Fuel: the run's length. -/
def decodeUtf8Aux : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: r =>
    if b < 0x80 then b :: decodeUtf8Aux fuel r
    else if 0xC2 ≤ b && b < 0xE0 then
      match r with
      | c :: r' => if cont c then ((b - 0xC0) * 64 + (c - 0x80)) :: decodeUtf8Aux fuel r'
                   else decodeUtf8Aux fuel r
      | [] => []
    else if 0xE0 ≤ b && b < 0xF0 then
      match r with
      | c :: d :: r' =>
        let cp := (b - 0xE0) * 4096 + (c - 0x80) * 64 + (d - 0x80)
        if cont c && cont d && 0x800 ≤ cp && !(0xD800 ≤ cp && cp ≤ 0xDFFF) then cp :: decodeUtf8Aux fuel r'
        else decodeUtf8Aux fuel r
      | _ => []
    else if 0xF0 ≤ b && b < 0xF5 then
      match r with
      | c :: d :: e :: r' =>
        let cp := (b - 0xF0) * 262144 + (c - 0x80) * 4096 + (d - 0x80) * 64 + (e - 0x80)
        if cont c && cont d && cont e && 0x10000 ≤ cp && cp ≤ 0x10FFFF then cp :: decodeUtf8Aux fuel r'
        else decodeUtf8Aux fuel r
      | _ => []
    else decodeUtf8Aux fuel r

def decodeUtf8 (l : List Nat) : List Nat := decodeUtf8Aux (l.length + 1) l

private def inR (rs : List (Nat × Nat)) (n : Nat) : Bool := rs.any (fun r => r.1 ≤ n && n ≤ r.2)

/-- A code point that IRI syntax never requires to be percent-encoded: `iunreserved`
    (ALPHA, DIGIT, "-", ".", "_", "~", ucschar); in the query also `iprivate`
    (RFC 3987 section 5.3.2.3, percent-encoding normalization). -/
def needlessCp (inQuery : Bool) (n : Nat) : Bool :=
  inR [(0x41, 0x5A), (0x61, 0x7A), (0x30, 0x39), (0x2D, 0x2E), (0x5F, 0x5F), (0x7E, 0x7E)] n ||
    inR Rfc3987.ucscharRanges n || (inQuery && inR Rfc3987.iprivateRanges n)

def needlessPctIn (inQuery : Bool) (part : List Char) : Bool :=
  (pctRuns part []).any (fun run => (decodeUtf8 run).any (needlessCp inQuery))

/-- The host of an authority: after the last "@", before a ":port" (not inside "[...]"). -/
def hostOf (auth : List Char) : List Char :=
  let afterAt := (auth.reverse.takeWhile (· ≠ '@')).reverse
  match afterAt with
  | '[' :: _ => afterAt
  | _ => (Rfc3986.spanNot [':'] afterAt).1

def portOf (auth : List Char) : Option (List Char) :=
  let afterAt := (auth.reverse.takeWhile (· ≠ '@')).reverse
  match afterAt with
  | '[' :: _ => match (Rfc3986.spanNot [']'] afterAt).2 with
    | ']' :: ':' :: p => some p
    | _ => none
  | _ => match (Rfc3986.spanNot [':'] afterAt).2 with
    | ':' :: p => some p
    | _ => none

private def isInfix (p s : List Char) : Bool :=
  (List.range (s.length + 1)).any (fun i => (s.drop i).take p.length == p)

private def lowerL (s : List Char) : List Char := s.map Char.toLower

/-- The non-normalized forms present in an IRI (the decidable bullet points; NFC is
    `Params.isNFC`). -/
def normIssues (iri : String) : List NormIssue :=
  let r := Rfc3986.parse iri.toList
  let sch := r.scheme.getD []
  let host := (r.authority.map hostOf).getD []
  let isHttp := lowerL sch == "http".toList
  let labels := (host.splitOn '.')
  let all := iri.toList
  (if sch.any isUpper then [NormIssue.upperScheme] else []) ++
  (if host.any isUpper then [.upperHost] else []) ++
  (if needlessPctIn false (all.takeWhile (· ≠ '?')) || needlessPctIn true ((r.query.getD []))
    then [.needlessPct] else []) ++
  (if isHttp && (r.authority.bind portOf) == some "80".toList then [.httpDefaultPort] else []) ++
  (if isHttp && r.authority.isSome && r.path.isEmpty then [.httpEmptyPath] else []) ++
  (if isInfix "/./".toList r.path || isInfix "/../".toList r.path then [.dotSegment] else []) ++
  (if (pctTriplets all).any (fun t => ('a' ≤ t.1 && t.1 ≤ 'f') || ('a' ≤ t.2 && t.2 ≤ 'f'))
    then [.lowerHexPct] else []) ++
  (if labels.any (fun l => (lowerL l).take 4 == "xn--".toList) then [.punycodeHost] else [])

/-- Section 3.2: "Interoperability problems can be avoided by minting only IRIs that are
    normalized": none of the listed forms, and NFC. -/
def MintingAdvice (P : Params) (iri : String) : Prop := normIssues iri = [] ∧ P.isNFC iri

/-- Each example of section 3.2 is flagged, and its "preferable" form is not. -/
theorem normalization_examples :
    normIssues "http://example.com:80/" = [.httpDefaultPort] ∧
    normIssues "http://example.com/" = [] ∧
    normIssues "http://example.com" = [.httpEmptyPath] ∧
    normIssues "http://a/%3f" = [.lowerHexPct] ∧ normIssues "http://a/%3F" = [] ∧
    normIssues "HTTP://Example.com/" = [.upperScheme, .upperHost] ∧
    normIssues "http://a/b/./c" = [.dotSegment] ∧ normIssues "http://a/%41" = [.needlessPct] ∧
    normIssues "http://xn--r8jz45g.jp/" = [.punycodeHost] ∧
    normIssues "http://a/%C3%A9" = [.needlessPct] ∧ normIssues "http://a/%2F" = [] ∧
    normIssues "http://a/?%EE%80%80" = [.needlessPct] ∧ normIssues "http://a/%EE%80%80" = [] := by
  and_intros <;> decide +kernel

/-! ## Section 1.4: namespace prefixes -/

/-- Section 1.4, table "Some example namespace prefixes and IRIs". -/
def prefixTable : List (String × String) :=
  [("rdf", rdfNs), ("rdfs", rdfsNs), ("xsd", xsdNs)]

/-- Expanding `prefix:local` with the table (the convention of "some serialization
    formats"). -/
def expandPName (pn : String) : Option String :=
  match Rfc3986.spanNot [':'] pn.toList with
  | (pre, ':' :: loc) =>
    (prefixTable.find? (fun e => e.1.toList == pre)).map (fun e => abbreviate e.2 (String.ofList loc))
  | _ => none

/-- Abbreviating an IRI that starts with a namespace IRI of the table. -/
def abbreviateIri (iri : String) : Option String :=
  (prefixTable.find? (fun e => e.2.toList.isPrefixOf iri.toList)).map
    (fun e => e.1 ++ ":" ++ String.ofList (iri.toList.drop e.2.length))

/-- Section 1.4: "the IRI http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral would be
    abbreviated as rdf:XMLLiteral". -/
theorem xmlLiteral_abbreviation :
    abbreviateIri "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral" = some "rdf:XMLLiteral" ∧
    expandPName "rdf:XMLLiteral" = some "http://www.w3.org/1999/02/22-rdf-syntax-ns#XMLLiteral" := by
  and_intros <;> decide +kernel

/-- Section 1.4: "Note however that these abbreviations are not valid IRIs".  Against the RFC
    3987 grammar they are syntactically valid (absolute) IRIs, with scheme `rdf` or `xsd`:
    they are IRIs that denote something else, not ill-formed strings (Observation 12). -/
theorem abbreviations_match_IRI_grammar :
    isIri3987 "rdf:XMLLiteral" = true ∧ isIri3987 "xsd:string" = true := by and_intros <;> decide +kernel

/-! ## Section 3.5: well-known IRIs, after IRI-to-URI mapping -/

/-- Section 3.5 with its Note: "a well-known IRI is any IRI that results in a well-known URI
    after IRI-to-URI mapping [RFC3987]", using "the HTTP or HTTPS scheme, or another scheme
    that has been specified to use well-known IRIs" (`others`, an external registry), "and
    whose path component starts with /.well-known/genid/".  Scheme names compare
    case-insensitively (RFC 3986 section 3.1). -/
def isWellKnownGenidIri (others : List String) (iri : String) : Bool :=
  let r := Rfc3986.parse (iriToUri iri).toList
  match r.scheme, r.authority with
  | some s, some _ =>
    ((["http", "https"] ++ others).any (fun x => x.toList == lowerL s)) &&
      "/.well-known/genid/".toList.isPrefixOf r.path
  | _, _ => false

/-- The example of section 3.5, and a non-ASCII host that maps to a well-known URI. -/
theorem genid_iri_examples :
    isWellKnownGenidIri [] "http://example.com/.well-known/genid/d26a2d0e98334696f4ad70a677abc1f6" = true ∧
    isWellKnownGenidIri [] "https://例え.jp/.well-known/genid/x" = true ∧
    isWellKnownGenidIri [] "http://example.com/genid/x" = false ∧
    isWellKnownGenidIri [] "ftp://example.com/.well-known/genid/x" = false := by and_intros <;> decide +kernel

/-! ## Section 3.2 note: Punycode in the IRI to URI mapping -/

/-- RFC 3987 section 3.1 as the Note of section 3.2 cites it ("UTF-8 encoding of non-ASCII
    characters, %-encoding of octets not allowed in URIs, and Punycode-encoding of domain
    names"): step 1 converts the `ireg-name` of the authority with `toAscii` (the ToASCII
    operation of RFC 3490 with Nameprep and Punycode, a parameter: it needs the IDNA tables),
    step 2 is `iriToUri`.  A host that is an IP-literal or an IPv4 address is not an `ireg-name`
    and is left alone. -/
def iriToUriWith (toAscii : List Char → List Char) (s : String) : String :=
  let r := Rfc3986.parse s.toList
  let r' := match r.authority with
    | none => r
    | some a =>
      let afterAt := (a.reverse.takeWhile (· ≠ '@')).reverse
      let pre := a.take (a.length - afterAt.length)
      let host := hostOf a
      let rest := afterAt.drop host.length
      if accepts Rfc3987.iregName (String.ofList host) && !accepts Rfc3987.IPv4address (String.ofList host)
      then { r with authority := some (pre ++ toAscii host ++ rest) }
      else r
  iriToUri (String.ofList (Rfc3986.recompose r'))

/-- The mapping with the identity as `toAscii` agrees with `iriToUri` (checked on examples),
    and a conversion of the host is applied to the `ireg-name` only. -/
theorem iriToUriWith_examples :
    iriToUriWith id "http://例え.jp/a/é" = iriToUri "http://例え.jp/a/é" ∧
    iriToUriWith (fun h => "xn--".toList ++ h) "http://user@example.com:80/p" = "http://user@xn--example.com:80/p" ∧
    iriToUriWith (fun h => "xn--".toList ++ h) "http://192.0.2.1/p" = "http://192.0.2.1/p" ∧
    iriToUriWith (fun h => "xn--".toList ++ h) "urn:isbn:1" = "urn:isbn:1" := by
  and_intros <;> decide +kernel

/-! ## Section 1.3: the referent of an IRI -/

/-- Section 1.3: "For some IRIs with particular meanings, such as those identifying XSD
    datatypes, the referent is fixed by this specification. For all other IRIs, what exactly is
    denoted by any given IRI is not defined by this specification."  What an IRI denotes is the
    parameter `referent` (a function of the IRI alone, since "IRIs have global scope"); the part
    fixed by the specification is `fixed`, which `referent` must respect. -/
structure Referents (R : Type) where
  referent : String → R
  fixed : String → Option R
  respects_fixed : ∀ i r, fixed i = some r → referent i = r

/-- Section 1.3: "two different appearances of an IRI denote the same resource. Violating this
    principle constitutes an IRI collision": an assignment of resources to the appearances of
    IRIs (an index into a list of the IRI of each appearance) in which two appearances of one IRI
    denote different resources. -/
def IriCollision {R : Type} (iriAt : Nat → String) (denotes : Nat → R) : Prop :=
  ∃ i j, iriAt i = iriAt j ∧ denotes i ≠ denotes j

/-- Under any `Referents`, reading each appearance's resource off its IRI gives no collision. -/
theorem no_collision_of_referents {R : Type} (A : Referents R) (iriAt : Nat → String) :
    ¬ IriCollision iriAt (fun n => A.referent (iriAt n)) := by
  rintro ⟨i, j, h, hne⟩
  exact hne (congrArg A.referent h)

/-- A fixed referent is the referent (e.g. an XSD datatype IRI). -/
theorem Referents.fixed_referent {R : Type} (A : Referents R) {i : String} {r : R}
    (h : A.fixed i = some r) : A.referent i = r := A.respects_fixed i r h

/-! ## Section 6: fragment identifiers -/

/-- Section 6: in a representation of `<foo>`, the fragment `bar` identifies the resource
    denoted by `<foo#bar>`; the relative IRI `<#chapter1>` of the example resolves to the
    primary resource's IRI with that fragment (resolution against the document IRI). -/
theorem fragment_examples :
    Rfc3986.resolveStr "http://example.org/foo" "#bar" = secondaryResourceIri "http://example.org/foo" "bar" ∧
    Rfc3986.resolveStr "http://example.org/book" "#chapter1" = "http://example.org/book#chapter1" ∧
    (Rfc3986.parse "http://example.org/foo#bar".toList).fragment = some "bar".toList := by
  and_intros <;> decide +kernel

end Owl2Verify.SemWeb.Full.RdfConcepts
