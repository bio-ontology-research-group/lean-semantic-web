import Owl2Verify.SemWeb.Full.IriLang.Resolve

/-!
  Owl2Verify.SemWeb.Full.IriLang.Normalize

  RFC 3986 section 6 (Normalization and Comparison) and Appendix C (Delimiting a URI in
  Context):

  * §6.2.1 simple string comparison;
  * §6.2.2 syntax-based normalization: case normalization (§6.2.2.1), percent-encoding
    normalization (§6.2.2.2), path segment normalization (§6.2.2.3), applied in this order;
  * §6.2.3 scheme-based normalization, with the scheme facts (default port, default
    authority, further scheme-specific rules) as a parameter;
  * §6.2.4 protocol-based normalization: the observations of a protocol are a parameter;
  * the ladder: each rung is implied by the one below it;
  * §6.1: references are resolved before comparison; fragments are dropped for retrieval;
  * Appendix C: extracting a URI from running text.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## Percent-encoding normalization helpers -/

/-- §6.2.2.1: "the hexadecimal digits within a percent-encoding triplet (e.g., "%3a" versus
"%3A") are case-insensitive and therefore should be normalized to use uppercase letters for
the digits A-F." -/
def upperPctHex : Str → Str
  | '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then '%' :: upperC a :: upperC b :: upperPctHex r
    else '%' :: upperPctHex (a :: b :: r)
  | c :: r => c :: upperPctHex r
  | [] => []

/-- §6.2.2.2: "These URIs should be normalized by decoding any percent-encoded octet that
corresponds to an unreserved character, as described in Section 2.3." -/
def decodeUnreservedPct : Str → Str
  | '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b && isUnreserved (Char.ofNat (hexVal a * 16 + hexVal b)) then
      Char.ofNat (hexVal a * 16 + hexVal b) :: decodeUnreservedPct r
    else '%' :: decodeUnreservedPct (a :: b :: r)
  | c :: r => c :: decodeUnreservedPct r
  | [] => []

/-! ## §6.2.2 Syntax-based normalization -/

/-- §6.2.2.1 Case normalization of the components: "the scheme and host are case-insensitive
and therefore should be normalized to lowercase"; percent-encodings to upper case. -/
def caseNormalize (u : URIRef) : URIRef :=
  { u with scheme := u.scheme.map lowerS,
           authority := u.authority.map (fun a =>
             let p := parseAuthority a
             showAuthority { p with host := lowerS p.host }) }

/-- §6.2.2 syntax-based normalization: case normalization, then percent-encoding
normalization, then path segment normalization ("URI normalizers should remove dot-segments
by applying the remove_dot_segments algorithm to the path"). -/
def syntaxNormalize (s : Str) : Str :=
  let s1 := upperPctHex (recompose (caseNormalize (parse s)))
  let s2 := decodeUnreservedPct s1
  let u := parse s2
  recompose { u with path := removeDotSegments u.path }

/-! ## §6.2.3 Scheme-based normalization -/

/-- What a scheme specification defines (§6.2.3): a default port ("the "http" scheme ...
has a default port of "80""), possibly a default authority, and any other scheme-specific
normalization ("Other scheme-specific normalizations are possible").  A parameter. -/
structure SchemeRules where
  defaultPort : Str → Option Str
  defaultAuthority : Str → Option Str
  extra : URIRef → URIRef

/-- §6.2.3: "In general, a URI that uses the generic syntax for authority with an empty path
should be normalized to a path of "/".  Likewise, an explicit ":port", for which the port is
empty or the default for the scheme, is equivalent to one where the port and its ":"
delimiter are elided and thus should be removed"; "When a scheme defines a default for
authority and a URI reference to that default is desired, the reference should be normalized
to an empty authority ... If, however, either the userinfo or port subcomponents are
non-empty, then the host should be given explicitly"; "Normalization should not remove
delimiters when their associated component is empty unless licensed to do so by the scheme
specification" (only the cases licensed above are removed); "The fragment component is not
subject to any scheme-based normalization". -/
def schemeNormalizeRef (R : SchemeRules) (u : URIRef) : URIRef :=
  match u.authority with
  | none => R.extra u
  | some a =>
    let sc := (u.scheme.getD [])
    let p := parseAuthority a
    let p1 : AuthorityParts :=
      match p.port with
      | some pt => if pt.isEmpty || R.defaultPort sc == some pt then { p with port := none } else p
      | none => p
    let a1 := showAuthority p1
    let a2 := if p1.userinfo.isNone && p1.port.isNone && R.defaultAuthority sc == some a1
              then [] else a1
    R.extra { u with authority := some a2, path := if u.path.isEmpty then S "/" else u.path }

/-- §6.2.3 applied after §6.2.2. -/
def schemeNormalize (R : SchemeRules) (s : Str) : Str :=
  recompose (schemeNormalizeRef R (parse (syntaxNormalize s)))

/-! ## §6.2 The comparison ladder -/

/-- §6.2.1 Simple String Comparison: "If two URIs, when considered as character strings, are
identical, then it is safe to conclude that they are equivalent" (code point by code point). -/
def eqSimple (a b : Str) : Prop := a = b
/-- §6.2.2 equivalence after syntax-based normalization. -/
def eqSyntax (a b : Str) : Prop := syntaxNormalize a = syntaxNormalize b
/-- §6.2.3 equivalence after scheme-based normalization. -/
def eqScheme (R : SchemeRules) (a b : Str) : Prop := schemeNormalize R a = schemeNormalize R b
/-- §6.2.4 Protocol-based normalization: "only appropriate when equivalence is clearly
indicated by both the result of accessing the resources and the common conventions of their
scheme's dereference algorithm" — the observed equivalences are a parameter. -/
def eqProtocol (R : SchemeRules) (observed : Str → Str → Prop) (a b : Str) : Prop :=
  eqScheme R a b ∨ observed a b

instance (a b : Str) : Decidable (eqSimple a b) := inferInstanceAs (Decidable (a = b))
instance (a b : Str) : Decidable (eqSyntax a b) := inferInstanceAs (Decidable (_ = _))
instance (R : SchemeRules) (a b : Str) : Decidable (eqScheme R a b) :=
  inferInstanceAs (Decidable (_ = _))

/-- §6.2: the ladder — each rung "proceeding to those that have higher computational cost and
lower risk of false negatives" accepts everything the rung below accepts. -/
theorem ladder_simple_syntax (a b : Str) (h : eqSimple a b) : eqSyntax a b := by
  unfold eqSimple at h; subst h; rfl
theorem ladder_syntax_scheme (R : SchemeRules) (a b : Str) (h : eqSyntax a b) :
    eqScheme R a b := by
  unfold eqSyntax at h; unfold eqScheme schemeNormalize; rw [h]
theorem ladder_scheme_protocol (R : SchemeRules) (o : Str → Str → Prop) (a b : Str)
    (h : eqScheme R a b) : eqProtocol R o a b := Or.inl h

/-- Each rung is an equivalence relation (the normalizations are functions). -/
theorem eqSyntax_equiv : Equivalence eqSyntax :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
theorem eqScheme_equiv (R : SchemeRules) : Equivalence (eqScheme R) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-! ## §6.1 Equivalence -/

/-- §6.1: "applications should not directly compare relative references; the references
should be converted to their respective target URIs before comparison." -/
def eqRefs (strict : Bool) (base : Str) (cmp : Str → Str → Prop) (a b : Str) : Prop :=
  cmp (resolve strict base a) (resolve strict base b)

/-- §6.1: "When URIs are compared to select (or avoid) a network action, such as retrieval of
a representation, fragment components (if any) should be excluded from the comparison." -/
def eqForRetrieval (cmp : Str → Str → Prop) (a b : Str) : Prop :=
  cmp (stripFragment a) (stripFragment b)

/-! ## Scheme facts used in the examples (the RFC's own statements about "http") -/

/-- §6.2.3: "the "http" scheme makes use of an authority component, has a default port of
"80", and defines an empty path to be equivalent to "/"". -/
def httpRules : SchemeRules where
  defaultPort sc := if sc == S "http" then some (S "80") else none
  defaultAuthority _ := none
  extra u := u

/-- §6.2.3 mailto example: "URI schemes that define a subcomponent of path to contain an
Internet hostname, such as the "mailto" URI scheme, cause that subcomponent to be
case-insensitive" — the domain after "@" is lower-cased. -/
def mailtoRules : SchemeRules where
  defaultPort _ := none
  defaultAuthority _ := none
  extra u :=
    if u.scheme == some (S "mailto") then
      { u with path := u.path.takeWhile (· != '@') ++ lowerS (u.path.dropWhile (· != '@')) }
    else u

/-! ## Checks -/

/-- §6.2.2: "an application using this approach could reasonably consider the following two
URIs equivalent: example://a/b/c/%7Bfoo%7D and eXAMPLE://a/./b/../b/%63/%7bfoo%7d". -/
theorem example_6_2_2 :
    syntaxNormalize (S "eXAMPLE://a/./b/../b/%63/%7bfoo%7d") = S "example://a/b/c/%7Bfoo%7D" ∧
    eqSyntax (S "example://a/b/c/%7Bfoo%7D") (S "eXAMPLE://a/./b/../b/%63/%7bfoo%7d") := by
  decide +kernel

/-- §6.2.2.1: "the URI <HTTP://www.EXAMPLE.com/> is equivalent to <http://www.example.com/>";
the other components stay case-sensitive. -/
theorem example_6_2_2_1 :
    eqSyntax (S "HTTP://www.EXAMPLE.com/") (S "http://www.example.com/") ∧
    ¬ eqSyntax (S "http://a/B") (S "http://a/b") ∧
    syntaxNormalize (S "http://a/%3a") = S "http://a/%3A" := by decide +kernel

/-- §2.3/§6.2.2.2: percent-encoded unreserved characters are equivalent to the characters;
§2.2: "URIs that differ in the replacement of a reserved character with its corresponding
percent-encoded octet are not equivalent". -/
theorem pct_unreserved_vs_reserved :
    eqSyntax (S "http://a/%7Euser") (S "http://a/~user") ∧
    ¬ eqSyntax (S "http://a/a%2Fb") (S "http://a/a/b") := by decide +kernel

/-- §6.2.3: "the following four URIs are equivalent: http://example.com http://example.com/
http://example.com:/ http://example.com:80/ ... the second URI above is the normal form for the
"http" scheme." -/
theorem example_6_2_3_http :
    [S "http://example.com", S "http://example.com/", S "http://example.com:/",
     S "http://example.com:80/"].all
      (fun s => schemeNormalize httpRules s == S "http://example.com/") = true := by decide +kernel

/-- §6.2.3: "the URI "http://example.com/?" cannot be assumed to be equivalent to any of the
examples above"; "two URIs that differ only by the suffix "#" are considered different
regardless of the scheme". -/
theorem example_6_2_3_delims :
    ¬ eqScheme httpRules (S "http://example.com/?") (S "http://example.com/") ∧
    ¬ eqScheme httpRules (S "http://example.com/#") (S "http://example.com/") := by decide +kernel

/-- §6.2.3: ""mailto:Joe@Example.COM" is equivalent to "mailto:Joe@example.com"" under the
mailto rules, but not under syntax-based normalization. -/
theorem example_6_2_3_mailto :
    eqScheme mailtoRules (S "mailto:Joe@Example.COM") (S "mailto:Joe@example.com") ∧
    ¬ eqSyntax (S "mailto:Joe@Example.COM") (S "mailto:Joe@example.com") := by decide +kernel

/-- §6.2.4: "http://example.com/data" redirecting to "http://example.com/data/" is only an
observed (protocol) equivalence. -/
theorem example_6_2_4 :
    ¬ eqScheme httpRules (S "http://example.com/data") (S "http://example.com/data/") ∧
    eqProtocol httpRules (fun a b => a = S "http://example.com/data" ∧ b = S "http://example.com/data/")
      (S "http://example.com/data") (S "http://example.com/data/") := by
  refine ⟨by decide +kernel, Or.inr ⟨rfl, rfl⟩⟩

/-- §6.1: references are resolved before comparison; fragments ignored for retrieval. -/
theorem example_6_1 :
    eqRefs true base54 eqSimple (S "g") (S "./g") ∧
    eqForRetrieval eqSimple (S "http://a/b#x") (S "http://a/b#y") := by
  unfold eqRefs eqForRetrieval eqSimple; decide +kernel

/-! ## Appendix C: delimiting a URI in context -/

/-- Whitespace that "may have to be added to break a long URI across lines" (SP, HT, CR, LF). -/
def isWS (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Appendix C: "URIs are delimited in a variety of ways, but usually within double-quotes
"http://example.com/", angle brackets <http://example.com/>, or just by using whitespace";
"These wrappers do not form part of the URI"; "The whitespace should be ignored when the URI is
extracted."  Extracts the quoted and angle-bracketed URIs in order of appearance (the
hyphen-at-line-break heuristic is not modelled). -/
def extractDelimited : Nat → Str → List Str
  | 0, _ => []
  | fuel + 1, s =>
    match s with
    | [] => []
    | c :: r =>
      let close : Option Char := if c == '<' then some '>' else if c == '"' then some '"' else none
      match close with
      | some d =>
        let inner := r.takeWhile (· != d)
        let rest := (r.dropWhile (· != d)).drop 1
        inner.filter (fun x => !isWS x) :: extractDelimited fuel rest
      | none => extractDelimited fuel r

/-- Appendix C example: the text contains the three URI references listed. -/
theorem example_appendix_C :
    extractDelimited 400 (S ("Yes, Jim, I found it under \"http://www.w3.org/Addressing/\",\n" ++
      "      but you can probably pick it up from <ftp://foo.example.\n" ++
      "      com/rfc/>.  Note the warning in <http://www.ics.uci.edu/pub/\n" ++
      "      ietf/uri/historical.html#WARNING>.")) =
    [S "http://www.w3.org/Addressing/", S "ftp://foo.example.com/rfc/",
     S "http://www.ics.uci.edu/pub/ietf/uri/historical.html#WARNING"] := by decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
