import Owl2Verify.SemWeb.Full.IriLang.Abnf

/-!
  Owl2Verify.SemWeb.Full.IriLang.Uri

  RFC 3986 "Uniform Resource Identifier (URI): Generic Syntax" (STD 66, January 2005),
  sections 2 (Characters), 3 (Syntax Components), 4 (Usage) and Appendices A and B:

  * every production of the collected ABNF of Appendix A as a recogniser (names kept, written
    with French quotes so that the hyphens survive: `«hier-part»`);
  * the five-component parse of Appendix B (the regular expression, transcribed as a total
    function) and the recomposition of section 5.3, with `recompose (parse s) = s` proved;
  * the subcomponents of authority, and the "first-match-wins" rule for host (section 3.2.2);
  * percent-encoding and decoding (sections 2.1, 2.4, 2.5);
  * the classes of reference of section 4 (network-path / absolute-path / relative-path
    references, absolute-URI).
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## Section 2: characters -/

/-- §2.2 `gen-delims = ":" / "/" / "?" / "#" / "[" / "]" / "@"` -/
def isGenDelim (c : Char) : Bool := (S ":/?#[]@").contains c
/-- §2.2 `sub-delims = "!" / "$" / "&" / "'" / "(" / ")" / "*" / "+" / "," / ";" / "="` -/
def isSubDelim (c : Char) : Bool := (S "!$&'()*+,;=").contains c
/-- §2.2 `reserved = gen-delims / sub-delims` -/
def isReserved (c : Char) : Bool := isGenDelim c || isSubDelim c
/-- §2.3 `unreserved = ALPHA / DIGIT / "-" / "." / "_" / "~"` -/
def isUnreserved (c : Char) : Bool := isALPHA c || isDIGIT c || (S "-._~").contains c

/-- §2.2 `gen-delims` recogniser. -/
def «gen-delims» : Rec := pC isGenDelim
/-- §2.2 `sub-delims` recogniser. -/
def «sub-delims» : Rec := pC isSubDelim
/-- §2.2 `reserved = gen-delims / sub-delims` -/
def reserved : Rec := pAlt [«gen-delims», «sub-delims»]
/-- §2.3 `unreserved` recogniser. -/
def unreserved : Rec := pC isUnreserved
/-- §2.1 `pct-encoded = "%" HEXDIG HEXDIG` -/
def «pct-encoded» : Rec := pSeqL [pLit "%", HEXDIG, HEXDIG]

/-! ## Section 3.3 path, 3.4 query, 3.5 fragment -/

/-- §3.3 `pchar = unreserved / pct-encoded / sub-delims / ":" / "@"` -/
def pchar : Rec := pAlt [unreserved, «pct-encoded», «sub-delims», pLit ":", pLit "@"]
/-- §3.3 `segment = *pchar` -/
def segment : Rec := pStar pchar
/-- §3.3 `segment-nz = 1*pchar` -/
def «segment-nz» : Rec := pPlus pchar
/-- §3.3 `segment-nz-nc = 1*( unreserved / pct-encoded / sub-delims / "@" )` ("non-zero-length
segment without any colon") -/
def «segment-nz-nc» : Rec := pPlus (pAlt [unreserved, «pct-encoded», «sub-delims», pLit "@"])
/-- §3.3 `path-abempty = *( "/" segment )` -/
def «path-abempty» : Rec := pStar (pSeq (pLit "/") segment)
/-- §3.3 `path-absolute = "/" [ segment-nz *( "/" segment ) ]` -/
def «path-absolute» : Rec :=
  pSeq (pLit "/") (pOpt (pSeq «segment-nz» (pStar (pSeq (pLit "/") segment))))
/-- §3.3 `path-noscheme = segment-nz-nc *( "/" segment )` -/
def «path-noscheme» : Rec := pSeq «segment-nz-nc» (pStar (pSeq (pLit "/") segment))
/-- §3.3 `path-rootless = segment-nz *( "/" segment )` -/
def «path-rootless» : Rec := pSeq «segment-nz» (pStar (pSeq (pLit "/") segment))
/-- §3.3 `path-empty = 0<pchar>` (zero repetitions of pchar: the empty string; erratum 2033,
held for document update, proposes `path-empty = ""`, the same language). -/
def «path-empty» : Rec := pN 0 pchar
/-- §3.3 `path = path-abempty / path-absolute / path-noscheme / path-rootless / path-empty` -/
def path : Rec :=
  pAlt [«path-abempty», «path-absolute», «path-noscheme», «path-rootless», «path-empty»]
/-- §3.4 `query = *( pchar / "/" / "?" )` -/
def query : Rec := pStar (pAlt [pchar, pLit "/", pLit "?"])
/-- §3.5 `fragment = *( pchar / "/" / "?" )` -/
def fragment : Rec := pStar (pAlt [pchar, pLit "/", pLit "?"])

/-! ## Section 3.1 scheme, 3.2 authority -/

/-- §3.1 `scheme = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )` -/
def scheme : Rec := pSeq ALPHA (pStar (pAlt [ALPHA, DIGIT, pLit "+", pLit "-", pLit "."]))
/-- §3.2.1 `userinfo = *( unreserved / pct-encoded / sub-delims / ":" )` -/
def userinfo : Rec := pStar (pAlt [unreserved, «pct-encoded», «sub-delims», pLit ":"])
/-- §3.2.2 `dec-octet`, the five alternatives 0-9, 10-99, 100-199, 200-249, 250-255. -/
def «dec-octet» : Rec :=
  pAlt [DIGIT, pSeq (pR 0x31 0x39) DIGIT, pSeqL [pLit "1", DIGIT, DIGIT],
        pSeqL [pLit "2", pR 0x30 0x34, DIGIT], pSeq (pLit "25") (pR 0x30 0x35)]
/-- §3.2.2 `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet` -/
def IPv4address : Rec :=
  pSeqL [«dec-octet», pLit ".", «dec-octet», pLit ".", «dec-octet», pLit ".", «dec-octet»]
/-- §3.2.2 `h16 = 1*4HEXDIG` -/
def h16 : Rec := pRep 1 (some 4) HEXDIG
/-- §3.2.2 `ls32 = ( h16 ":" h16 ) / IPv4address` -/
def ls32 : Rec := pAlt [pSeqL [h16, pLit ":", h16], IPv4address]
/-- `h16 ":"` -/
def h16c : Rec := pSeq h16 (pLit ":")
/-- `[ *k( h16 ":" ) h16 ]` -/
def h16pre (k : Nat) : Rec := pOpt (pSeq (pRep 0 (some k) h16c) h16)
/-- §3.2.2 `IPv6address`, the nine alternatives. -/
def IPv6address : Rec :=
  pAlt [ pSeq (pN 6 h16c) ls32,
         pSeqL [pLit "::", pN 5 h16c, ls32],
         pSeqL [pOpt h16, pLit "::", pN 4 h16c, ls32],
         pSeqL [h16pre 1, pLit "::", pN 3 h16c, ls32],
         pSeqL [h16pre 2, pLit "::", pN 2 h16c, ls32],
         pSeqL [h16pre 3, pLit "::", h16, pLit ":", ls32],
         pSeqL [h16pre 4, pLit "::", ls32],
         pSeqL [h16pre 5, pLit "::", h16],
         pSeqL [h16pre 6, pLit "::"] ]
/-- §3.2.2 `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )` -/
def IPvFuture : Rec :=
  pSeqL [pLit "v", pPlus HEXDIG, pLit ".", pPlus (pAlt [unreserved, «sub-delims», pLit ":"])]
/-- §3.2.2 `IP-literal = "[" ( IPv6address / IPvFuture ) "]"` -/
def «IP-literal» : Rec := pSeqL [pLit "[", pAlt [IPv6address, IPvFuture], pLit "]"]
/-- §3.2.2 `reg-name = *( unreserved / pct-encoded / sub-delims )` -/
def «reg-name» : Rec := pStar (pAlt [unreserved, «pct-encoded», «sub-delims»])
/-- §3.2.2 `host = IP-literal / IPv4address / reg-name` -/
def host : Rec := pAlt [«IP-literal», IPv4address, «reg-name»]
/-- §3.2.3 `port = *DIGIT` -/
def port : Rec := pStar DIGIT
/-- §3.2 `authority = [ userinfo "@" ] host [ ":" port ]` -/
def authority : Rec :=
  pSeqL [pOpt (pSeq userinfo (pLit "@")), host, pOpt (pSeq (pLit ":") port)]

/-! ## Section 3, 4: URI, hier-part, URI-reference, relative-ref, absolute-URI -/

/-- §3 `hier-part = "//" authority path-abempty / path-absolute / path-rootless / path-empty` -/
def «hier-part» : Rec :=
  pAlt [pSeqL [pLit "//", authority, «path-abempty»], «path-absolute», «path-rootless»,
        «path-empty»]
/-- §3 `URI = scheme ":" hier-part [ "?" query ] [ "#" fragment ]` -/
def URI : Rec :=
  pSeqL [scheme, pLit ":", «hier-part», pOpt (pSeq (pLit "?") query),
         pOpt (pSeq (pLit "#") fragment)]
/-- §4.2 `relative-part = "//" authority path-abempty / path-absolute / path-noscheme /
path-empty` -/
def «relative-part» : Rec :=
  pAlt [pSeqL [pLit "//", authority, «path-abempty»], «path-absolute», «path-noscheme»,
        «path-empty»]
/-- §4.2 `relative-ref = relative-part [ "?" query ] [ "#" fragment ]` -/
def «relative-ref» : Rec :=
  pSeqL [«relative-part», pOpt (pSeq (pLit "?") query), pOpt (pSeq (pLit "#") fragment)]
/-- §4.1 `URI-reference = URI / relative-ref` -/
def «URI-reference» : Rec := pAlt [URI, «relative-ref»]
/-- §4.3 `absolute-URI = scheme ":" hier-part [ "?" query ]` -/
def «absolute-URI» : Rec := pSeqL [scheme, pLit ":", «hier-part», pOpt (pSeq (pLit "?") query)]

/-- Membership in the languages of the main productions. -/
def isURI (s : Str) : Bool := accepts URI s
def isURIReference (s : Str) : Bool := accepts «URI-reference» s
def isRelativeRef (s : Str) : Bool := accepts «relative-ref» s
def isAbsoluteURI (s : Str) : Bool := accepts «absolute-URI» s

/-! ## Appendix B: the five-component parse (non-validating) -/

/-- The five components of a URI reference (§3, §5.2.1: "A component is undefined if its
associated delimiter does not appear in the URI reference; the path component is never
undefined, though it may be empty"). -/
structure URIRef where
  scheme : Option Str
  authority : Option Str
  path : Str
  query : Option Str
  fragment : Option Str
deriving DecidableEq, Repr

/-- Appendix B regular expression `^(([^:/?#]+):)?(//([^/?#]*))?([^?#]*)(\?([^#]*))?(#(.*))?`,
step `(([^:/?#]+):)?`: a scheme is present iff the longest prefix without ":/?#" is non-empty
and is followed by ":". -/
def splitScheme (s : Str) : Option Str × Str :=
  let pre := s.takeWhile (fun c => !(S ":/?#").contains c)
  match s.dropWhile (fun c => !(S ":/?#").contains c) with
  | c :: r => if c == ':' && !pre.isEmpty then (some pre, r) else (none, s)
  | [] => (none, s)

/-- Appendix B step `(//([^/?#]*))?`. -/
def splitAuthority (s : Str) : Option Str × Str :=
  match s with
  | a :: b :: r =>
    if a == '/' && b == '/' then
      (some (r.takeWhile (fun c => !(S "/?#").contains c)),
       r.dropWhile (fun c => !(S "/?#").contains c))
    else (none, s)
  | _ => (none, s)

/-- An optional component introduced by the delimiter `d` and running up to the first
character satisfying `stop`. -/
def optPart (d : Char) (stop : Char → Bool) (s : Str) : Option Str × Str :=
  match s with
  | c :: t =>
    if c == d then (some (t.takeWhile (fun x => !stop x)), t.dropWhile (fun x => !stop x))
    else (none, s)
  | [] => (none, [])

/-- Appendix B steps `([^?#]*)(\?([^#]*))?(#(.*))?`. -/
def splitPQF (s : Str) : Str × Option Str × Option Str :=
  let p := s.takeWhile (fun c => !(S "?#").contains c)
  let r := s.dropWhile (fun c => !(S "?#").contains c)
  let q := optPart '?' (· == '#') r
  let f := optPart '#' (fun _ => false) q.2
  (p, q.1, f.1)

/-- Appendix B: "breaking-down a well-formed URI reference into its components"
(`scheme = $2, authority = $4, path = $5, query = $7, fragment = $9`).  Total on all strings
(erratum 8442, rejected, disputes "any given string"; the function is total either way). -/
def parse (s : Str) : URIRef :=
  let a := splitScheme s
  let b := splitAuthority a.2
  let c := splitPQF b.2
  { scheme := a.1, authority := b.1, path := c.1, query := c.2.1, fragment := c.2.2 }

/-- Show an optional component with its leading delimiter. -/
def showOpt (d : Char) : Option Str → Str
  | some x => d :: x
  | none => []

/-- Show an optional scheme with its trailing ":". -/
def showScheme : Option Str → Str
  | some x => x ++ [':']
  | none => []

/-- Show an optional authority with its leading "//". -/
def showAuth : Option Str → Str
  | some x => '/' :: '/' :: x
  | none => []

/-- §5.3 Component Recomposition (the pseudocode, literally: scheme and ":", "//" and
authority, path, "?" and query, "#" and fragment, each only if defined). -/
def recompose (u : URIRef) : Str :=
  showScheme u.scheme ++ showAuth u.authority ++ u.path ++ showOpt '?' u.query ++
    showOpt '#' u.fragment

/-! ### `recompose (parse s) = s` -/

theorem dropWhile_head_false {p : Char → Bool} :
    ∀ {s : Str} {c : Char} {t : Str}, s.dropWhile p = c :: t → p c = false
  | [], _, _, h => by simp at h
  | x :: xs, c, t, h => by
    simp only [List.dropWhile] at h
    split at h
    · exact dropWhile_head_false h
    · rename_i hx; cases h; simpa using hx

theorem takeWhile_true (u : Str) : u.takeWhile (fun _ => true) = u := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [List.takeWhile, ih]

theorem dropWhile_true (u : Str) : u.dropWhile (fun _ => true) = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih => simp [List.dropWhile, ih]

theorem splitScheme_spec (s : Str) : showScheme (splitScheme s).1 ++ (splitScheme s).2 = s := by
  unfold splitScheme
  have h := @List.takeWhile_append_dropWhile _ (fun c => !(S ":/?#").contains c) s
  revert h
  generalize s.takeWhile (fun c => !(S ":/?#").contains c) = pre
  generalize s.dropWhile (fun c => !(S ":/?#").contains c) = rest
  intro h
  cases rest with
  | nil => simp [showScheme]
  | cons c r =>
    simp only
    split
    · rename_i hc; simp at hc; obtain ⟨h1, _⟩ := hc; subst h1; simp [showScheme, ← h]
    · simp [showScheme]

theorem splitAuthority_spec (s : Str) :
    showAuth (splitAuthority s).1 ++ (splitAuthority s).2 = s := by
  unfold splitAuthority
  match s with
  | a :: b :: r =>
    simp only
    split
    · rename_i hab; simp at hab; obtain ⟨h1, h2⟩ := hab; subst h1; subst h2
      simp [showAuth]
    · simp [showAuth]
  | [] => simp [showAuth]
  | [_] => simp [showAuth]

theorem optPart_spec (d : Char) (stop : Char → Bool) (s : Str) :
    showOpt d (optPart d stop s).1 ++ (optPart d stop s).2 = s := by
  unfold optPart
  cases s with
  | nil => simp [showOpt]
  | cons c t =>
    simp only
    split
    · rename_i hc; simp at hc; subst hc; simp [showOpt]
    · simp [showOpt]

theorem splitPQF_spec (s : Str) :
    (splitPQF s).1 ++ showOpt '?' (splitPQF s).2.1 ++ showOpt '#' (splitPQF s).2.2 = s := by
  unfold splitPQF
  simp only
  have h := @List.takeWhile_append_dropWhile _ (fun c => !(S "?#").contains c) s
  have hd : ∀ c t, s.dropWhile (fun c => !(S "?#").contains c) = c :: t → (c = '?' ∨ c = '#') := by
    intro c t ht
    have := dropWhile_head_false ht
    simp [S] at this
    by_cases hq : c = '?'
    · exact Or.inl hq
    · exact Or.inr (this hq)
  revert h hd
  generalize s.takeWhile (fun c => !(S "?#").contains c) = p
  generalize s.dropWhile (fun c => !(S "?#").contains c) = r
  intro h hd
  rw [← h, List.append_assoc]
  congr 1
  -- the rest r is empty or starts with '?' or '#'
  cases r with
  | nil => simp [optPart, showOpt]
  | cons c t =>
    rcases hd c t rfl with hc | hc
    · subst hc
      have ht := @List.takeWhile_append_dropWhile _ (fun x => !(x == '#')) t
      have hd2 : ∀ c u, t.dropWhile (fun x => !(x == '#')) = c :: u → c = '#' := by
        intro c u hu; have := dropWhile_head_false hu; simpa using this
      simp only [optPart, showOpt]
      simp only [beq_self_eq_true, ↓reduceIte]
      revert ht hd2
      generalize t.takeWhile (fun x => !(x == '#')) = q
      generalize t.dropWhile (fun x => !(x == '#')) = r2
      intro ht hd2
      cases r2 with
      | nil => simp [← ht]
      | cons c2 u =>
        have := hd2 c2 u rfl; subst this
        simp [← ht, takeWhile_true]
    · subst hc
      simp [optPart, showOpt, takeWhile_true]

/-- Appendix B and §5.3: recomposing the five components found by the regular expression
gives back the input, for every string. -/
theorem recompose_parse (s : Str) : recompose (parse s) = s := by
  have h1 := splitScheme_spec s
  have h2 := splitAuthority_spec (splitScheme s).2
  have h3 := splitPQF_spec (splitAuthority (splitScheme s).2).2
  simp only [recompose, parse]
  conv => rhs; rw [← h1, ← h2, ← h3]
  simp [List.append_assoc]

/-! ## Section 3.2: subcomponents of authority -/

/-- The three subcomponents of authority (§3.2 `authority = [ userinfo "@" ] host [ ":" port ]`). -/
structure AuthorityParts where
  userinfo : Option Str
  host : Str
  port : Option Str
deriving DecidableEq, Repr

/-- Split an authority into userinfo, host and port.  §3.2.1: "The user information, if
present, is followed by a commercial at-sign ("@")"; userinfo and host cannot contain "@", so
the first "@" is the delimiter.  §3.2.2: an IP literal is enclosed in "[" and "]"; otherwise
the host runs to the first ":", which starts the port (§3.2.3). -/
def parseAuthority (a : Str) : AuthorityParts :=
  let ui : Option Str := if a.contains '@' then some (a.takeWhile (· != '@')) else none
  let r : Str := if a.contains '@' then (a.dropWhile (· != '@')).drop 1 else a
  let h : Str :=
    if r.head? == some '[' then
      r.takeWhile (· != ']') ++ (if (r.dropWhile (· != ']')).isEmpty then [] else [']'])
    else r.takeWhile (· != ':')
  let rest := r.drop h.length
  let pt : Option Str := match rest with
    | c :: p => if c == ':' then some p else none
    | [] => none
  { userinfo := ui, host := h, port := pt }

/-- Recompose an authority from its subcomponents. -/
def showAuthority (a : AuthorityParts) : Str :=
  (match a.userinfo with | some u => u ++ ['@'] | none => []) ++ a.host ++
    (match a.port with | some p => ':' :: p | none => [])

/-- The kind of a host (§3.2.2). -/
inductive HostKind | ipLiteral | ipv4 | regName | invalid
deriving DecidableEq, Repr

/-- §3.2.2: "The syntax rule for host is ambiguous because it does not completely distinguish
between an IPv4address and a reg-name.  In order to disambiguate the syntax, we apply the
"first-match-wins" algorithm: If host matches the rule for IPv4address, then it should be
considered an IPv4 address literal and not a reg-name." -/
def hostKind (h : Str) : HostKind :=
  if accepts «IP-literal» h then .ipLiteral
  else if accepts IPv4address h then .ipv4
  else if accepts «reg-name» h then .regName
  else .invalid

/-! ## Sections 2.4 and 2.5: producing percent-encoded data -/

/-- §2.5: "the data should first be encoded as octets according to the UTF-8 character
encoding [STD63]; then only those octets that do not correspond to characters in the
unreserved set should be percent-encoded." -/
def encodeText (s : Str) : Str :=
  s.flatMap (fun c => if isUnreserved c then [c] else pctEncodeChar c)

/-! ## Section 4: classes of reference -/

/-- §4.2 "A relative reference that begins with two slash characters is termed a
network-path reference ... begins with a single slash character is termed an absolute-path
reference ... does not begin with a slash character is termed a relative-path reference";
§4.1 "If the URI-reference's prefix does not match the syntax of a scheme followed by its
colon separator, then the URI-reference is a relative reference." -/
inductive RefKind | uri | networkPath | absolutePath | relativePath
deriving DecidableEq, Repr

/-- Classify a URI reference by its components (Appendix B parse). -/
def refKind (s : Str) : RefKind :=
  let u := parse s
  if u.scheme.isSome then .uri
  else if u.authority.isSome then .networkPath
  else if startsWith u.path (S "/") then .absolutePath
  else .relativePath

/-! ## Checks -/

/-- §1.1.2: the eight example URIs are URIs. -/
theorem examples_1_1_2 :
    [S "ftp://ftp.is.co.za/rfc/rfc1808.txt", S "http://www.ietf.org/rfc/rfc2396.txt",
     S "ldap://[2001:db8::7]/c=GB?objectClass?one", S "mailto:John.Doe@example.com",
     S "news:comp.infosystems.www.servers.unix", S "tel:+1-816-555-1212",
     S "telnet://192.0.2.16:80/", S "urn:oasis:names:specification:docbook:dtd:xml:4.1.2"
    ].all isURI = true := by decide +kernel

/-- §3: the components of the two example URIs. -/
theorem example_3_foo :
    parse (S "foo://example.com:8042/over/there?name=ferret#nose") =
      { scheme := some (S "foo"), authority := some (S "example.com:8042"),
        path := S "/over/there", query := some (S "name=ferret"), fragment := some (S "nose") } :=
  by decide +kernel
theorem example_3_urn :
    parse (S "urn:example:animal:ferret:nose") =
      { scheme := some (S "urn"), authority := none, path := S "example:animal:ferret:nose",
        query := none, fragment := none } := by decide +kernel
example : parseAuthority (S "example.com:8042") =
    { userinfo := none, host := S "example.com", port := some (S "8042") } := by decide +kernel
example : parseAuthority (S "user:pw@[2001:db8::7]:80") =
    { userinfo := some (S "user:pw"), host := S "[2001:db8::7]", port := some (S "80") } := by
  decide +kernel
example : showAuthority (parseAuthority (S "user:pw@[2001:db8::7]:80")) = S "user:pw@[2001:db8::7]:80" := by decide +kernel

/-- §3.3: "the URI <mailto:fred@example.com> has a path of "fred@example.com", whereas the URI
<foo://info.example.com?fred> has an empty path." -/
theorem example_3_3 :
    (parse (S "mailto:fred@example.com")).path = S "fred@example.com" ∧
    (parse (S "foo://info.example.com?fred")).path = [] := by decide +kernel

/-- Appendix B: the subexpression values for `http://www.ics.uci.edu/pub/ietf/uri/#Related`. -/
theorem example_appendix_B :
    parse (S "http://www.ics.uci.edu/pub/ietf/uri/#Related") =
      { scheme := some (S "http"), authority := some (S "www.ics.uci.edu"),
        path := S "/pub/ietf/uri/", query := none, fragment := some (S "Related") } := by decide +kernel

/-- §3.2.2 IPv6address: the elided forms; "1::" (the case of rejected erratum 4394) is in the
language, since ABNF alternatives are unordered. -/
theorem ipv6_examples :
    accepts IPv6address (S "2001:db8::7") = true ∧ accepts IPv6address (S "1::") = true ∧
    accepts IPv6address (S "::") = true ∧ accepts IPv6address (S "::ffff:192.0.2.16") = true ∧
    accepts IPv6address (S "1:2:3:4:5:6:7:8") = true ∧
    accepts IPv6address (S "1:2:3:4:5:6:7:8:9") = false ∧ accepts IPv6address (S ":::") = false ∧
    accepts IPv6address (S "1::2::3") = false ∧ accepts IPv6address (S "12345::") = false := by
  decide +kernel

/-- §3.2.2 dec-octet: "127" (rejected erratum 4393) is in the language; 256 is not. -/
theorem dec_octet_examples :
    accepts «dec-octet» (S "127") = true ∧ accepts «dec-octet» (S "255") = true ∧
    accepts «dec-octet» (S "256") = false ∧ accepts «dec-octet» (S "01") = false := by decide +kernel

/-- §3.2.2 IPvFuture; "v" is a quoted string and thus case-insensitive ("starts with "v"
(case-insensitive)"). -/
theorem ipvfuture_examples :
    accepts «IP-literal» (S "[v7.fe80::a+b]") = true ∧ accepts «IP-literal» (S "[V1.x]") = true ∧
    accepts «IP-literal» (S "[v.x]") = false := by decide +kernel

/-- §3.2.2 first-match-wins: "192.0.2.16" matches both IPv4address and reg-name and is an
IPv4 address; "256.1.1.1" is only a reg-name. -/
theorem host_first_match_wins :
    accepts «reg-name» (S "192.0.2.16") = true ∧ hostKind (S "192.0.2.16") = .ipv4 ∧
    hostKind (S "256.1.1.1") = .regName ∧ hostKind (S "[::1]") = .ipLiteral ∧
    hostKind (S "a b") = .invalid := by decide +kernel

/-- §2.5: "the character A would be represented as "A", the character LATIN CAPITAL LETTER A
WITH GRAVE would be represented as "%C3%80", and the character KATAKANA LETTER A would be
represented as "%E3%82%A2"." -/
theorem example_2_5 :
    encodeText [Char.ofNat 0x41] = S "A" ∧ encodeText [Char.ofNat 0xC0] = S "%C3%80" ∧
    encodeText [Char.ofNat 0x30A2] = S "%E3%82%A2" := by decide +kernel

/-- §2.4: "Implementations must not percent-encode or decode the same string more than once":
encoding twice is not encoding once ("%" gives "%25" and then "%2525"). -/
theorem encode_twice_differs :
    encodeText (S "%") = S "%25" ∧ encodeText (encodeText (S "%")) = S "%2525" := by decide +kernel

/-- §3: "When authority is not present, the path cannot begin with two slash characters";
with authority the path may ("a:////b" has an empty authority and path "//b"). -/
theorem no_double_slash_without_authority :
    accepts «path-absolute» (S "//x") = false ∧ isURI (S "a:////b") = true ∧
    parse (S "a:////b") = { scheme := some (S "a"), authority := some [], path := S "//b",
                            query := none, fragment := none } := by decide +kernel

/-- §4.2: "A path segment that contains a colon character (e.g., "this:that") cannot be used
as the first segment of a relative-path reference ... Such a segment must be preceded by a
dot-segment (e.g., "./this:that")". -/
theorem example_4_2_colon :
    accepts «path-noscheme» (S "this:that") = false ∧ isRelativeRef (S "./this:that") = true ∧
    refKind (S "this:that") = .uri ∧ refKind (S "./this:that") = .relativePath := by decide +kernel

/-- §4.2 the three kinds of relative reference; §4.5 a suffix reference has the syntax of a
relative-path reference. -/
theorem ref_kinds :
    refKind (S "//g") = .networkPath ∧ refKind (S "/g") = .absolutePath ∧
    refKind (S "g") = .relativePath ∧ refKind (S "www.w3.org/Addressing/") = .relativePath ∧
    isRelativeRef (S "www.w3.org/Addressing/") = true := by decide +kernel

/-- §4.3: an absolute-URI has no fragment. -/
theorem absolute_uri_examples :
    isAbsoluteURI (S "http://a/b/c/d;p?q") = true ∧ isAbsoluteURI (S "http://a/b#f") = false ∧
    isURI (S "http://a/b#f") = true := by decide +kernel

/-- Erratum 5428 (held for document update) says "As written, the ABNF excludes "/" being a
valid URI": "/" is a relative-ref through path-absolute. -/
theorem erratum_5428_slash : isRelativeRef (S "/") = true ∧ isURIReference (S "/") = true := by
  decide +kernel

/-- Erratum 9147 (reported): backslash is in no production of the collected ABNF. -/
theorem erratum_9147_backslash :
    isURIReference (S "a\\b") = false ∧ isUnreserved '\\' = false ∧ isReserved '\\' = false := by
  decide +kernel

/-- Erratum 3330 (rejected): "#" is not allowed inside a fragment. -/
theorem fragment_no_hash : isURIReference (S "a#b#c") = false := by decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
