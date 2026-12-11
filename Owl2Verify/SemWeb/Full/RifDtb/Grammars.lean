import Owl2Verify.SemWeb.Full.RifDtb.Values

/-!
  Owl2Verify.SemWeb.Full.RifDtb.Grammars
  Completion pass (December 2026).  The grammars and algorithms of other specifications that the
  lexical spaces of RIF-DTB point to and that are small and exact enough to be transcribed:

  * RFC 3987 Section 2.2 (ABNF for IRI references and IRIs): lexical space of `rif:iri`
    ("all absolute IRIs as specified in [RFC-3987]");
  * RFC 5646 Section 2.1 (ABNF of `langtag`): lexical space of the language tags of
    `rdf:PlainLiteral` ("a string matching the langtag production from BCP 47", well-formed
    class, RDF-PLAINLITERAL Section 2);
  * RFC 3986 Section 5.2 (reference resolution) and Appendix B (parsing a URI reference), used
    by RIF-DTB Section 2.2.3 ("using only the basic algorithm in Section 5.2");
  * RFC 4647 Section 3.3.2 (extended filtering) used by `plfn:matches-language-range`.

  The recognisers are backtracking parser combinators: a parser maps the input to the list of
  all possible remainders (ABNF alternatives are all explored, so the ambiguity of the "first
  match wins" productions does not matter for membership).
-/
namespace Owl2Verify.SemWeb.Full.RifDtb

/-! ### Parser combinators over lists of characters -/

/-- A recogniser: the list of all remainders after matching a prefix of the input. -/
abbrev Pr := CS → List CS

namespace Pr

def eps : Pr := fun l => [l]
def chr (p : Char → Bool) : Pr := fun l =>
  match l with
  | c :: r => if p c then [r] else []
  | [] => []
def ch (c : Char) : Pr := chr (· == c)
/-- case-insensitive ASCII letter (ABNF string literals are case-insensitive) -/
def chi (c : Char) : Pr := chr (fun x => x.toLower == c.toLower)
def lit (s : String) : Pr := fun l =>
  let t := s.toList
  if t.isPrefixOf l then [l.drop t.length] else []
def liti (s : String) : Pr := fun l =>
  let t := s.toList
  if (l.take t.length).map Char.toLower == t.map Char.toLower && t.length ≤ l.length
  then [l.drop t.length] else []
def seq (p q : Pr) : Pr := fun l => (p l).flatMap q
def alt (p q : Pr) : Pr := fun l => p l ++ q l
def opt (p : Pr) : Pr := alt p eps
def alts (ps : List Pr) : Pr := fun l => ps.flatMap (fun p => p l)
def seqs (ps : List Pr) : Pr := ps.foldr seq eps
/-- zero or more; only progressing iterations are taken, so it terminates (fuel = input length) -/
def many (p : Pr) : Pr := fun l =>
  let rec go : Nat → CS → List CS
    | 0, r => [r]
    | n + 1, r => r :: (p r).flatMap (fun r' => if r'.length < r.length then go n r' else [])
  go l.length l
def many1 (p : Pr) : Pr := seq p (many p)
/-- exactly `n` repetitions -/
def rep : Nat → Pr → Pr
  | 0, _ => eps
  | n + 1, p => seq p (rep n p)
/-- between `lo` and `hi` repetitions -/
def repBetween (lo hi : Nat) (p : Pr) : Pr :=
  alts ((List.range (hi - lo + 1)).map (fun k => rep (lo + k) p))
/-- the whole input is matched -/
def full (p : Pr) (l : CS) : Bool := (p l).any List.isEmpty

end Pr

open Pr

/-- XML 1.0 `Char ::= #x9 | #xA | #xD | [#x20-#xD7FF] | [#xE000-#xFFFD] | [#x10000-#x10FFFF]`:
    the characters of the lexical space of `xs:string` and `xs:anyURI` (XSD 1.1 Secs. 3.3.1,
    3.3.17: "sequences of zero or more characters that match the Char production"). -/
def xmlCharC (c : Char) : Bool :=
  let n := c.toNat
  n == 9 || n == 10 || n == 13 || (0x20 ≤ n && n ≤ 0xD7FF) || (0xE000 ≤ n && n ≤ 0xFFFD) ||
  (0x10000 ≤ n && n ≤ 0x10FFFF)
def allXmlChars (s : String) : Bool := s.toList.all xmlCharC

/-! ### RFC 3987 Section 2.2: IRIs -/

def alphaP : Pr := chr isAlphaC
def digitP : Pr := chr isDigitC
def hexdigP : Pr := chr (fun c => isDigitC c || (65 ≤ c.toNat && c.toNat ≤ 70) || (97 ≤ c.toNat && c.toNat ≤ 102))

/-- `ucschar` -/
def ucschar (c : Char) : Bool :=
  let n := c.toNat
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (0x10000 ≤ n && n ≤ 0xDFFFF && n % 0x10000 ≤ 0xFFFD) ||
  (0xE1000 ≤ n && n ≤ 0xEFFFD)
/-- `iprivate` -/
def iprivate (c : Char) : Bool :=
  let n := c.toNat
  (0xE000 ≤ n && n ≤ 0xF8FF) || (0xF0000 ≤ n && n ≤ 0xFFFFD) || (0x100000 ≤ n && n ≤ 0x10FFFD)
/-- `unreserved` -/
def unreservedC (c : Char) : Bool := isAlphaC c || isDigitC c || c == '-' || c == '.' || c == '_' || c == '~'
/-- `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar` -/
def iunreservedC (c : Char) : Bool := unreservedC c || ucschar c
/-- `sub-delims` -/
def subDelimsC (c : Char) : Bool := "!$&'()*+,;=".toList.contains c
/-- `pct-encoded = "%" HEXDIG HEXDIG` -/
def pctEncoded : Pr := seqs [ch '%', hexdigP, hexdigP]

def iunreservedP : Pr := chr iunreservedC
def ipcharP : Pr := alts [iunreservedP, pctEncoded, chr subDelimsC, ch ':', ch '@']
def isegment : Pr := many ipcharP
def isegmentNz : Pr := many1 ipcharP
def isegmentNzNc : Pr := many1 (alts [iunreservedP, pctEncoded, chr subDelimsC, ch '@'])
def ipathAbempty : Pr := many (seq (ch '/') isegment)
def ipathAbsolute : Pr := seq (ch '/') (opt (seq isegmentNz (many (seq (ch '/') isegment))))
def ipathRootless : Pr := seq isegmentNz (many (seq (ch '/') isegment))
def ipathEmpty : Pr := eps
def iquery : Pr := many (alts [ipcharP, chr iprivate, ch '/', ch '?'])
def ifragment : Pr := many (alts [ipcharP, ch '/', ch '?'])

def decOctet : Pr :=
  alts [ digitP,
         seq (chr (fun c => 0x31 ≤ c.toNat && c.toNat ≤ 0x39)) digitP,
         seqs [ch '1', digitP, digitP],
         seqs [ch '2', chr (fun c => 0x30 ≤ c.toNat && c.toNat ≤ 0x34), digitP],
         seqs [lit "25", chr (fun c => 0x30 ≤ c.toNat && c.toNat ≤ 0x35)] ]
def ipv4address : Pr := seqs [decOctet, ch '.', decOctet, ch '.', decOctet, ch '.', decOctet]
def h16 : Pr := repBetween 1 4 hexdigP
def ls32 : Pr := alt (seqs [h16, ch ':', h16]) ipv4address
/-- `IPv6address` (nine alternatives of RFC 3986 / 3987) -/
def ipv6address : Pr :=
  let h16c : Pr := seq h16 (ch ':')
  alts
    [ seq (rep 6 h16c) ls32
    , seqs [lit "::", rep 5 h16c, ls32]
    , seqs [opt h16, lit "::", rep 4 h16c, ls32]
    , seqs [opt (seq (repBetween 0 1 h16c) h16), lit "::", rep 3 h16c, ls32]
    , seqs [opt (seq (repBetween 0 2 h16c) h16), lit "::", rep 2 h16c, ls32]
    , seqs [opt (seq (repBetween 0 3 h16c) h16), lit "::", h16c, ls32]
    , seqs [opt (seq (repBetween 0 4 h16c) h16), lit "::", ls32]
    , seqs [opt (seq (repBetween 0 5 h16c) h16), lit "::", h16]
    , seqs [opt (seq (repBetween 0 6 h16c) h16), lit "::"] ]
def ipvFuture : Pr :=
  seqs [chi 'v', many1 hexdigP, ch '.', many1 (chr (fun c => unreservedC c || subDelimsC c || c == ':'))]
def ipLiteral : Pr := seqs [ch '[', alt ipv6address ipvFuture, ch ']']
def iregName : Pr := many (alts [iunreservedP, pctEncoded, chr subDelimsC])
def ihost : Pr := alts [ipLiteral, ipv4address, iregName]
def iuserinfo : Pr := many (alts [iunreservedP, pctEncoded, chr subDelimsC, ch ':'])
def port : Pr := many digitP
def iauthority : Pr :=
  seqs [opt (seq iuserinfo (ch '@')), ihost, opt (seq (ch ':') port)]
/-- `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def scheme : Pr := seq alphaP (many (chr (fun c => isAlphaC c || isDigitC c || c == '+' || c == '-' || c == '.')))
/-- `ihier-part` -/
def ihierPart : Pr :=
  alts [seqs [lit "//", iauthority, ipathAbempty], ipathAbsolute, ipathRootless, ipathEmpty]
/-- `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]` -/
def iriP : Pr :=
  seqs [scheme, ch ':', ihierPart, opt (seq (ch '?') iquery), opt (seq (ch '#') ifragment)]
/-- `absolute-IRI = scheme ":" ihier-part [ "?" iquery ]` -/
def absoluteIriP : Pr := seqs [scheme, ch ':', ihierPart, opt (seq (ch '?') iquery)]
def irelativePart : Pr :=
  alts [seqs [lit "//", iauthority, ipathAbempty], ipathAbsolute,
        seq isegmentNzNc (many (seq (ch '/') isegment)), ipathEmpty]
def irelativeRef : Pr :=
  seqs [irelativePart, opt (seq (ch '?') iquery), opt (seq (ch '#') ifragment)]
/-- `IRI-reference = IRI / irelative-ref` -/
def iriReferenceP : Pr := alt iriP irelativeRef

/-- The lexical space of `rif:iri` (Sec. 2.2.1: "all absolute IRIs as specified in [RFC-3987]"):
    the `IRI` production (see Observation 28 for the choice over `absolute-IRI`). -/
def isAbsIri (s : String) : Bool := Pr.full iriP s.toList
def isIriReference (s : String) : Bool := Pr.full iriReferenceP s.toList

/-! ### RFC 5646 Section 2.1: well-formed language tags -/

def alphanum : Pr := chr (fun c => isAlphaC c || isDigitC c)
def singletonP : Pr :=
  chr (fun c => isDigitC c || (let n := c.toLower.toNat; (97 ≤ n && n ≤ 119) || (121 ≤ n && n ≤ 122)))
def privateuseP : Pr := seqs [chi 'x', many1 (seq (ch '-') (repBetween 1 8 alphanum))]
def extlangP : Pr := seqs [rep 3 alphaP, repBetween 0 2 (seq (ch '-') (rep 3 alphaP))]
def languageP : Pr :=
  alts [seq (repBetween 2 3 alphaP) (opt (seq (ch '-') extlangP)), rep 4 alphaP, repBetween 5 8 alphaP]
def scriptP : Pr := rep 4 alphaP
def regionP : Pr := alt (rep 2 alphaP) (rep 3 digitP)
def variantP : Pr := alt (repBetween 5 8 alphanum) (seq digitP (rep 3 alphanum))
def extensionP : Pr := seqs [singletonP, many1 (seq (ch '-') (repBetween 2 8 alphanum))]
/-- `langtag` of RFC 5646 Section 2.1 -/
def langtagP : Pr :=
  seqs [languageP, opt (seq (ch '-') scriptP), opt (seq (ch '-') regionP),
        many (seq (ch '-') variantP), many (seq (ch '-') extensionP),
        opt (seq (ch '-') privateuseP)]
/-- The well-formed language tags of RDF-PLAINLITERAL Section 2: strings matching `langtag`. -/
def bcp47WF (s : String) : Bool := Pr.full langtagP s.toList

/-! ### RFC 3986: parsing (Appendix B) and reference resolution (Section 5.2) -/

/-- A parsed URI reference (Appendix B: `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`). -/
structure UriRef where
  scheme : Option CS
  authority : Option CS
  path : CS
  query : Option CS
  fragment : Option CS
  deriving DecidableEq, Repr

def parseUriRef (l : CS) : UriRef :=
  let (beforeFrag, frag) := match l.span (· != '#') with
    | (a, '#' :: f) => (a, some f)
    | (a, _) => (a, none)
  let (beforeQ, qry) := match beforeFrag.span (· != '?') with
    | (a, '?' :: q) => (a, some q)
    | (a, _) => (a, none)
  -- scheme: `([^:/?#]+):` at the start
  let (sch, afterSch) :=
    match beforeQ.span (fun c => c != ':' && c != '/') with
    | (s, ':' :: r) => if s.isEmpty then (none, beforeQ) else (some s, r)
    | _ => (none, beforeQ)
  let (auth, path) :=
    match afterSch with
    | '/' :: '/' :: r => let (a, p) := r.span (· != '/'); (some a, p)
    | _ => (none, afterSch)
  ⟨sch, auth, path, qry, frag⟩

/-- Section 5.3 component recomposition -/
def UriRef.recompose (u : UriRef) : CS :=
  (match u.scheme with | some s => s ++ [':'] | none => []) ++
  (match u.authority with | some a => ['/', '/'] ++ a | none => []) ++
  u.path ++
  (match u.query with | some q => '?' :: q | none => []) ++
  (match u.fragment with | some f => '#' :: f | none => [])

/-- Section 5.2.4 `remove_dot_segments`, rules A-E applied to the input buffer (fuel: the input
    length plus one, each step shortens the buffer). -/
def removeDotSegmentsAux : Nat → CS → CS → CS
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, inp, out =>
    if ['.', '.', '/'].isPrefixOf inp then removeDotSegmentsAux n (inp.drop 3) out
    else if ['.', '/'].isPrefixOf inp then removeDotSegmentsAux n (inp.drop 2) out
    else if ['/', '.', '/'].isPrefixOf inp then removeDotSegmentsAux n ('/' :: inp.drop 3) out
    else if inp == ['/', '.'] then removeDotSegmentsAux n ['/'] out
    else if ['/', '.', '.', '/'].isPrefixOf inp then
      removeDotSegmentsAux n ('/' :: inp.drop 4) (dropLastSegment out)
    else if inp == ['/', '.', '.'] then removeDotSegmentsAux n ['/'] (dropLastSegment out)
    else if inp == ['.'] || inp == ['.', '.'] then removeDotSegmentsAux n [] out
    else
      -- E: move the first path segment (with its initial "/") to the output
      let (seg, rest) :=
        match inp with
        | '/' :: r => let (s, t) := r.span (· != '/'); ('/' :: s, t)
        | r => r.span (· != '/')
      removeDotSegmentsAux n rest (out ++ seg)
where
  /-- remove the last segment and its preceding "/" from the output buffer -/
  dropLastSegment (out : CS) : CS :=
    match out.reverse.span (· != '/') with
    | (_, '/' :: r) => r.reverse
    | _ => []
def removeDotSegments (p : CS) : CS := removeDotSegmentsAux (p.length + 2) p []

/-- Section 5.2.3 `merge` -/
def mergePaths (base : UriRef) (rpath : CS) : CS :=
  if base.authority.isSome && base.path.isEmpty then '/' :: rpath
  else (base.path.reverse.dropWhile (· != '/')).reverse ++ rpath

/-- Section 5.2.2 transform references (strict).  `T.fragment = R.fragment`. -/
def resolveRef (base r : UriRef) : UriRef :=
  if r.scheme.isSome then { r with path := removeDotSegments r.path }
  else if r.authority.isSome then
    { r with scheme := base.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    { scheme := base.scheme, authority := base.authority, path := base.path,
      query := if r.query.isSome then r.query else base.query, fragment := r.fragment }
  else if r.path.head? == some '/' then
    { r with scheme := base.scheme, authority := base.authority, path := removeDotSegments r.path }
  else
    { r with scheme := base.scheme, authority := base.authority,
             path := removeDotSegments (mergePaths base r.path) }

/-- The resolver of RIF-DTB Section 2.2.3: the basic algorithm of RFC 3986 Section 5.2 and no
    normalisation. -/
def resolveRfc3986 (base rel : String) : String :=
  mkStr (resolveRef (parseUriRef base.toList) (parseUriRef rel.toList)).recompose

/-! ### RFC 4647 Section 3.3.2: extended filtering -/

/-- `extended filtering` of a language tag against an extended language range. -/
def extendedFilter (range tag : String) : Bool :=
  let rs := (lowerAscii' range).toList.splitOn '-'
  let ts := (lowerAscii' tag).toList.splitOn '-'
  match rs, ts with
  | r1 :: rrest, t1 :: trest =>
    (r1 == ['*'] || r1 == t1) && go rrest trest (rrest.length + trest.length + 1)
  | _, _ => false
where
  lowerAscii' (s : String) : String := mkStr (s.toList.map Char.toLower)
  go : List CS → List CS → Nat → Bool
    | [], _, _ => true
    | _, _, 0 => false
    | r :: rs, ts, fuel + 1 =>
      if r == ['*'] then go rs ts fuel
      else match ts with
        | [] => false
        | t :: ts' =>
          if r == t then go rs ts' fuel
          else if t.length == 1 then false
          else go (r :: rs) ts' fuel

end Owl2Verify.SemWeb.Full.RifDtb
