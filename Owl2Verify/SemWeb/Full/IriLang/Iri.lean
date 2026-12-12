import Owl2Verify.SemWeb.Full.IriLang.Normalize

/-!
  Owl2Verify.SemWeb.Full.IriLang.Iri

  RFC 3987 "Internationalized Resource Identifiers (IRIs)" (January 2005), with its verified
  errata 631 (semicolon inside the quotes in XML-notation examples) and 629 (editorial):

  * §1.4 XML Notation, used to write the RFC's examples (`&#xHH;` decoded);
  * §2.2 the IRI ABNF: every rule that differs from RFC 3986, with the `ucschar` and
    `iprivate` ranges; the shared rules are those of RFC 3986 (module `Uri`);
  * §3.1 mapping of IRIs to URIs: step 1 (NFC as a parameter), step 2 (UTF-8 then %HH,
    implemented), the optional ToASCII conversion of ireg-name (IDNA as a parameter), the
    optional conversion of the ten printable US-ASCII characters not allowed in URIs; proved:
    identity on US-ASCII strings, idempotence;
  * §3.2 converting URIs to IRIs, steps 1-5, per component;
  * §4 Bidi IRIs: the ban on bidi formatting characters, the two component restrictions of
    §4.2 with the direction of a character as a parameter, and Examples 1-10 in Bidi Notation;
  * §5 normalization and comparison (simple, syntax-based with character normalization as a
    parameter, percent-encoding alignment through §3.1, path, scheme-based with IDN as a
    parameter);
  * §6.4 and §6.5 examples.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## §1.4 XML Notation -/

/-- Parse hexadecimal digits up to ";". -/
def hexNum (s : Str) : Nat := s.foldl (fun n c => n * 16 + hexVal c) 0

/-- §1.4: "XML Notation uses a leading '&#x', a trailing ';', and the hexadecimal number of the
character in the UCS in between" (with erratum 631: the ";" is part of the notation).  Decimal
references `&#NNN;` are also decoded (§5.2 uses "&#233;"). -/
def xmlNotation : Nat → Str → Str
  | 0, s => s
  | fuel + 1, s =>
    match s with
    | '&' :: '#' :: 'x' :: r =>
      let digits := r.takeWhile (· != ';')
      if (r.dropWhile (· != ';')).isEmpty then '&' :: xmlNotation fuel ('#' :: 'x' :: r)
      else Char.ofNat (hexNum digits) :: xmlNotation fuel ((r.dropWhile (· != ';')).drop 1)
    | '&' :: '#' :: r =>
      let digits := r.takeWhile (· != ';')
      if (r.dropWhile (· != ';')).isEmpty || !digits.all isDIGIT || digits.isEmpty then
        '&' :: xmlNotation fuel ('#' :: r)
      else Char.ofNat (digits.foldl (fun n c => n * 10 + (c.toNat - 0x30)) 0) ::
        xmlNotation fuel ((r.dropWhile (· != ';')).drop 1)
    | c :: r => c :: xmlNotation fuel r
    | [] => []

/-- An IRI written in XML Notation. -/
def X (s : String) : Str := xmlNotation (s.length + 1) s.toList

/-! ## §2.2 ABNF for IRI references and IRIs -/

/-- §2.2 `ucschar = %xA0-D7FF / %xF900-FDCF / %xFDF0-FFEF / %x10000-1FFFD / ... /
%xD0000-DFFFD / %xE1000-EFFFD` -/
def ucscharRanges : List (Nat × Nat) :=
  [(0xA0, 0xD7FF), (0xF900, 0xFDCF), (0xFDF0, 0xFFEF), (0x10000, 0x1FFFD), (0x20000, 0x2FFFD),
   (0x30000, 0x3FFFD), (0x40000, 0x4FFFD), (0x50000, 0x5FFFD), (0x60000, 0x6FFFD),
   (0x70000, 0x7FFFD), (0x80000, 0x8FFFD), (0x90000, 0x9FFFD), (0xA0000, 0xAFFFD),
   (0xB0000, 0xBFFFD), (0xC0000, 0xCFFFD), (0xD0000, 0xDFFFD), (0xE1000, 0xEFFFD)]

/-- §2.2 `iprivate = %xE000-F8FF / %xF0000-FFFFD / %x100000-10FFFD` -/
def iprivateRanges : List (Nat × Nat) := [(0xE000, 0xF8FF), (0xF0000, 0xFFFFD), (0x100000, 0x10FFFD)]

def inRanges (rs : List (Nat × Nat)) (n : Nat) : Bool := rs.any (fun (lo, hi) => lo ≤ n && n ≤ hi)
def isUcschar (c : Char) : Bool := inRanges ucscharRanges c.toNat
def isIprivate (c : Char) : Bool := inRanges iprivateRanges c.toNat

/-- §2.2 `ucschar` recogniser. -/
def ucschar : Rec := pC isUcschar
/-- §2.2 `iprivate` recogniser. -/
def iprivate : Rec := pC isIprivate
/-- §2.2 `iunreserved = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar` -/
def iunreserved : Rec := pAlt [unreserved, ucschar]
/-- §2.2 `ipchar = iunreserved / pct-encoded / sub-delims / ":" / "@"` -/
def ipchar : Rec := pAlt [iunreserved, «pct-encoded», «sub-delims», pLit ":", pLit "@"]
/-- §2.2 `isegment = *ipchar` -/
def isegment : Rec := pStar ipchar
/-- §2.2 `isegment-nz = 1*ipchar` -/
def «isegment-nz» : Rec := pPlus ipchar
/-- §2.2 `isegment-nz-nc = 1*( iunreserved / pct-encoded / sub-delims / "@" )` -/
def «isegment-nz-nc» : Rec := pPlus (pAlt [iunreserved, «pct-encoded», «sub-delims», pLit "@"])
/-- §2.2 `ipath-abempty = *( "/" isegment )` -/
def «ipath-abempty» : Rec := pStar (pSeq (pLit "/") isegment)
/-- §2.2 `ipath-absolute = "/" [ isegment-nz *( "/" isegment ) ]` -/
def «ipath-absolute» : Rec :=
  pSeq (pLit "/") (pOpt (pSeq «isegment-nz» (pStar (pSeq (pLit "/") isegment))))
/-- §2.2 `ipath-noscheme = isegment-nz-nc *( "/" isegment )` -/
def «ipath-noscheme» : Rec := pSeq «isegment-nz-nc» (pStar (pSeq (pLit "/") isegment))
/-- §2.2 `ipath-rootless = isegment-nz *( "/" isegment )` -/
def «ipath-rootless» : Rec := pSeq «isegment-nz» (pStar (pSeq (pLit "/") isegment))
/-- §2.2 `ipath-empty = 0<ipchar>` -/
def «ipath-empty» : Rec := pN 0 ipchar
/-- §2.2 `ipath = ipath-abempty / ipath-absolute / ipath-noscheme / ipath-rootless /
ipath-empty` -/
def ipath : Rec :=
  pAlt [«ipath-abempty», «ipath-absolute», «ipath-noscheme», «ipath-rootless», «ipath-empty»]
/-- §2.2 `iquery = *( ipchar / iprivate / "/" / "?" )` -/
def iquery : Rec := pStar (pAlt [ipchar, iprivate, pLit "/", pLit "?"])
/-- §2.2 `ifragment = *( ipchar / "/" / "?" )` -/
def ifragment : Rec := pStar (pAlt [ipchar, pLit "/", pLit "?"])
/-- §2.2 `iuserinfo = *( iunreserved / pct-encoded / sub-delims / ":" )` -/
def iuserinfo : Rec := pStar (pAlt [iunreserved, «pct-encoded», «sub-delims», pLit ":"])
/-- §2.2 `ireg-name = *( iunreserved / pct-encoded / sub-delims )` -/
def «ireg-name» : Rec := pStar (pAlt [iunreserved, «pct-encoded», «sub-delims»])
/-- §2.2 `ihost = IP-literal / IPv4address / ireg-name` -/
def ihost : Rec := pAlt [«IP-literal», IPv4address, «ireg-name»]
/-- §2.2 `iauthority = [ iuserinfo "@" ] ihost [ ":" port ]` -/
def iauthority : Rec := pSeqL [pOpt (pSeq iuserinfo (pLit "@")), ihost, pOpt (pSeq (pLit ":") port)]
/-- §2.2 `ihier-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless /
ipath-empty` -/
def «ihier-part» : Rec :=
  pAlt [pSeqL [pLit "//", iauthority, «ipath-abempty»], «ipath-absolute», «ipath-rootless»,
        «ipath-empty»]
/-- §2.2 `IRI = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]` -/
def IRI : Rec :=
  pSeqL [scheme, pLit ":", «ihier-part», pOpt (pSeq (pLit "?") iquery),
         pOpt (pSeq (pLit "#") ifragment)]
/-- §2.2 `irelative-part = "//" iauthority ipath-abempty / ipath-absolute / ipath-noscheme /
ipath-empty` -/
def «irelative-part» : Rec :=
  pAlt [pSeqL [pLit "//", iauthority, «ipath-abempty»], «ipath-absolute», «ipath-noscheme»,
        «ipath-empty»]
/-- §2.2 `irelative-ref = irelative-part [ "?" iquery ] [ "#" ifragment ]` -/
def «irelative-ref» : Rec :=
  pSeqL [«irelative-part», pOpt (pSeq (pLit "?") iquery), pOpt (pSeq (pLit "#") ifragment)]
/-- §2.2 `IRI-reference = IRI / irelative-ref` -/
def «IRI-reference» : Rec := pAlt [IRI, «irelative-ref»]
/-- §2.2 `absolute-IRI = scheme ":" ihier-part [ "?" iquery ]` -/
def «absolute-IRI» : Rec := pSeqL [scheme, pLit ":", «ihier-part», pOpt (pSeq (pLit "?") iquery)]

def isIRI (s : Str) : Bool := accepts IRI s
def isIRIReference (s : Str) : Bool := accepts «IRI-reference» s

/-! ## §3.1 Mapping of IRIs to URIs -/

/-- §3.1 Step 1: the form of the input.  "a. If the IRI is written on paper, read aloud, or
otherwise represented as a sequence of characters independent of any character encoding ...
b. ... in some known non-Unicode character encoding ... c. If the IRI is in a Unicode-based
character encoding (for example, UTF-8 or UTF-16), do not normalize". -/
inductive IriForm | charSeq | nonUnicode | unicodeEncoded
deriving DecidableEq, Repr

/-- §3.1 Step 1, with NFC (UTR 15) as a parameter: variants a and b normalize to NFC,
variant c does not.  (Transcoding from a non-Unicode encoding to characters happens before
this function; it is outside the model.) -/
def mapStep1 (nfc : Str → Str) : IriForm → Str → Str
  | .charSeq, s => nfc s
  | .nonUnicode, s => nfc s
  | .unicodeEncoded, s => s

/-- §3.1: "the printable characters in US-ASCII that are not allowed in URIs, namely "<", ">",
'"', space, "{", "}", "|", "\", "^", and "`"". -/
def isAsciiNotAllowed (c : Char) : Bool :=
  [0x3C, 0x3E, 0x22, 0x20, 0x7B, 0x7D, 0x7C, 0x5C, 0x5E, 0x60].contains c.toNat

/-- §3.1 Step 2: "For each character in 'ucschar' or 'iprivate', apply steps 2.1 through 2.3
below. 2.1. Convert the character to a sequence of one or more octets using UTF-8 [RFC3629].
2.2. Convert each octet to %HH ... the hexadecimal notation SHOULD use uppercase letters. 2.3.
Replace the original character with the resulting character sequence"; with `ascii = true`
the ten characters above are also converted ("Systems accepting IRIs MAY also deal with ...
in step 2 above"). -/
def mapChar (ascii : Bool) (c : Char) : Str :=
  if isUcschar c || isIprivate c || (ascii && isAsciiNotAllowed c) then pctEncodeChar c else [c]

/-- §3.1 Step 2 on a whole string ("Everything in this section also applies to IRI references
and URI references, as well as to components thereof"). -/
def mapStep2 (ascii : Bool) (s : Str) : Str := s.flatMap (mapChar ascii)

/-- The parameters of the full mapping of §3.1. -/
structure MapOptions where
  /-- NFC normalization (UTR 15). -/
  nfc : Str → Str
  /-- Convert the ten printable US-ASCII characters not allowed in URIs. -/
  convertAscii : Bool
  /-- Schemes "known to use domain names in ireg-name" whose definition does not allow
  percent-encoding there. -/
  domainScheme : Str → Bool
  /-- ToASCII of RFC 3490 applied label by label (`none`: the optional conversion is not
  used); its result `none` is a failure, "this would mean that the IRI cannot be
  resolved". -/
  toASCII : Option (Str → Option Str)

/-- §3.1: "Replace the ireg-name part of the IRI by the part converted using the ToASCII
operation ... on each dot-separated label, and by using U+002E (FULL STOP) as a label
separator" (done "before step 2"). -/
def convertRegName (o : MapOptions) (s : Str) : Option Str :=
  let u := parse s
  match o.toASCII, u.authority, u.scheme with
  | some ta, some a, some sc =>
    if o.domainScheme sc then
      let p := parseAuthority a
      match (splitOn '.' p.host).mapM ta with
      | some labels => some (recompose { u with authority := some (showAuthority { p with host := joinWith '.' labels }) })
      | none => none
    else some s
  | _, _, _ => some s

/-- §3.1 the whole mapping: step 1, optional ToASCII of ireg-name, step 2; "If these
characters are found but are not converted, then the conversion SHOULD fail." -/
def iriToUri (o : MapOptions) (form : IriForm) (s : Str) : Option Str :=
  let s1 := mapStep1 o.nfc form s
  match convertRegName o s1 with
  | none => none
  | some s2 =>
    if !o.convertAscii && s2.any isAsciiNotAllowed then none
    else some (mapStep2 o.convertAscii s2)

/-! ### Proved properties of step 2 -/

theorem hexDigitU_range (n : Nat) :
    (0x30 ≤ (hexDigitU n).toNat ∧ (hexDigitU n).toNat ≤ 0x39) ∨
    (0x41 ≤ (hexDigitU n).toNat ∧ (hexDigitU n).toNat ≤ 0x46) := by
  unfold hexDigitU
  have h : n % 16 < 16 := Nat.mod_lt _ (by decide +kernel)
  generalize n % 16 = m at h ⊢
  revert m; decide +kernel

/-- Characters "%", "0"-"9", "A"-"F". -/
def isPctChar (x : Char) : Prop :=
  x.toNat = 0x25 ∨ (0x30 ≤ x.toNat ∧ x.toNat ≤ 0x39) ∨ (0x41 ≤ x.toNat ∧ x.toNat ≤ 0x46)

/-- Every character produced by percent-encoding is "%" or an upper-case hexadecimal digit. -/
theorem pctEncodeOctet_chars (b : Nat) (x : Char) (hx : x ∈ pctEncodeOctet b) : isPctChar x := by
  unfold pctEncodeOctet at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h
  · subst h; left; decide +kernel
  · subst h; right; exact hexDigitU_range _
  · subst h; right; exact hexDigitU_range _

theorem pctEncodeChar_chars (c x : Char) (hx : x ∈ pctEncodeChar c) : isPctChar x := by
  unfold pctEncodeChar at hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨b, _, hb⟩ := hx
  exact pctEncodeOctet_chars b x hb

theorem inRanges_low (rs : List (Nat × Nat)) (n : Nat) (hr : ∀ p ∈ rs, n < p.1) :
    inRanges rs n = false := by
  unfold inRanges
  induction rs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff]
    refine ⟨?_, ih (fun q hq => hr q (List.mem_cons_of_mem _ hq))⟩
    have := hr p List.mem_cons_self
    simp; omega

theorem ucschar_low (n : Nat) (h : n < 0xA0) : inRanges ucscharRanges n = false :=
  inRanges_low _ _ (by intro p hp; simp [ucscharRanges] at hp; rcases hp with h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1|h1 <;> (subst h1; simp; omega))
theorem iprivate_low (n : Nat) (h : n < 0xE000) : inRanges iprivateRanges n = false :=
  inRanges_low _ _ (by intro p hp; simp [iprivateRanges] at hp; rcases hp with h1|h1|h1 <;> (subst h1; simp; omega))

theorem mapChar_pct (ascii : Bool) (x : Char) (hx : isPctChar x) : mapChar ascii x = [x] := by
  have hlow : x.toNat < 0x47 := by unfold isPctChar at hx; omega
  have h1 : isUcschar x = false := ucschar_low _ (by omega)
  have h2 : isIprivate x = false := iprivate_low _ (by omega)
  have h3 : isAsciiNotAllowed x = false := by
    unfold isAsciiNotAllowed; unfold isPctChar at hx
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    omega
  simp [mapChar, h1, h2, h3]

theorem flatMap_fixed (f : Char → Str) (l : Str) (h : ∀ x ∈ l, f x = [x]) : l.flatMap f = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rfl

theorem mapStep2_mapChar (ascii : Bool) (c : Char) :
    mapStep2 ascii (mapChar ascii c) = mapChar ascii c := by
  unfold mapStep2
  by_cases hc : (isUcschar c || isIprivate c || (ascii && isAsciiNotAllowed c)) = true
  · have e : mapChar ascii c = pctEncodeChar c := by simp [mapChar, hc]
    rw [e]
    exact flatMap_fixed _ _ (fun x hx => mapChar_pct ascii x (pctEncodeChar_chars c x hx))
  · have hf : (isUcschar c || isIprivate c || (ascii && isAsciiNotAllowed c)) = false := by
      cases h : (isUcschar c || isIprivate c || (ascii && isAsciiNotAllowed c)) <;> simp_all
    have e : mapChar ascii c = [c] := by unfold mapChar; rw [hf]; rfl
    rw [e]; simp [e]

/-- §3.1: "The mapping ... is idempotent; applying the mapping a second time will not change
anything." (Step 2, with or without the optional US-ASCII conversion.) -/
theorem mapStep2_idempotent (ascii : Bool) (s : Str) :
    mapStep2 ascii (mapStep2 ascii s) = mapStep2 ascii s := by
  induction s with
  | nil => rfl
  | cons c r ih =>
    have e : ∀ t : Str, mapStep2 ascii (c :: t) = mapChar ascii c ++ mapStep2 ascii t := by
      intro t; simp [mapStep2]
    rw [e]
    simp only [mapStep2, List.flatMap_append] at ih ⊢
    rw [ih]
    have := mapStep2_mapChar ascii c
    simp only [mapStep2] at this
    rw [this]

/-- §3.1: "The mapping is also an identity transformation for URIs": step 2 leaves every
string of US-ASCII characters unchanged (a URI consists of US-ASCII characters only; without
the optional conversion of the ten characters not allowed in URIs). -/
theorem mapStep2_ascii_id (s : Str) (h : ∀ c ∈ s, c.toNat < 0x80) : mapStep2 false s = s := by
  unfold mapStep2
  apply flatMap_fixed
  intro x hx
  have hl := h x hx
  have h1 : isUcschar x = false := ucschar_low _ (by omega)
  have h2 : isIprivate x = false := iprivate_low _ (by omega)
  simp [mapChar, h1, h2]

/-- Every character of a URI is US-ASCII (all terminals of Appendix A are below %x80), checked
on the 41 targets of §5.4. -/
theorem uri_targets_ascii :
    (normalExamples ++ abnormalExamples).all (fun (_, t) => (S t).all (fun c => c.toNat < 0x80))
      = true := by decide +kernel

/-! ### §3.1 examples -/

/-- Options with no optional conversion (NFC is not needed: the examples are written as
character sequences already in NFC, variant c). -/
def plainMap : MapOptions :=
  { nfc := id, convertAscii := false, domainScheme := fun _ => false, toASCII := none }

/-- §3.1: "http://www.example.org/red%09ros&#xE9;#red" "is converted to
"http://www.example.org/red%09ros%C3%A9#red"". -/
theorem example_3_1_red :
    iriToUri plainMap .unicodeEncoded (X "http://www.example.org/red%09ros&#xE9;#red") =
      some (S "http://www.example.org/red%09ros%C3%A9#red") := by decide +kernel

/-- §3.1 note (erratum 631 applied): "http://example.com/&#x10300;&#x10301;&#x10302;" ... "the
correct conversion to a URI is "http://example.com/%F0%90%8C%80%F0%90%8C%81%F0%90%8C%82"". -/
theorem example_3_1_old_italic :
    iriToUri plainMap .unicodeEncoded (X "http://example.com/&#x10300;&#x10301;&#x10302;") =
      some (S "http://example.com/%F0%90%8C%80%F0%90%8C%81%F0%90%8C%82") := by decide +kernel

/-- §3.1: "http://r&#xE9;sum&#xE9;.example.org" without ToASCII becomes
"http://r%C3%A9sum%C3%A9.example.org"; with a ToASCII parameter that maps the label
"r&#xE9;sum&#xE9;" to "xn--rsum-bpad" (the RFC's value; Punycode itself is not modelled) it
becomes "http://xn--rsum-bpad.example.org". -/
theorem example_3_1_resume :
    iriToUri plainMap .unicodeEncoded (X "http://r&#xE9;sum&#xE9;.example.org") =
      some (S "http://r%C3%A9sum%C3%A9.example.org") ∧
    iriToUri { plainMap with domainScheme := fun sc => sc == S "http",
                             toASCII := some (fun l => if l == X "r&#xE9;sum&#xE9;"
                                                then some (S "xn--rsum-bpad") else some l) }
      .unicodeEncoded (X "http://r&#xE9;sum&#xE9;.example.org") =
      some (S "http://xn--rsum-bpad.example.org") := by decide +kernel

/-- §3.1: the validator example "http://validator.w3.org/check?uri=http%3A%2F%2Fr&#xE9;sum&#xE9;.
example.org" "would convert to a URI of http://validator.w3.org/check?uri=http%3A%2F%2Fr%C3%A9sum
%C3%A9.example.org". -/
theorem example_3_1_validator :
    iriToUri plainMap .unicodeEncoded
        (X "http://validator.w3.org/check?uri=http%3A%2F%2Fr&#xE9;sum&#xE9;.example.org") =
      some (S "http://validator.w3.org/check?uri=http%3A%2F%2Fr%C3%A9sum%C3%A9.example.org") := by
  decide +kernel

/-- §3.1: the ten US-ASCII characters: converted with the option, failure without it; "the
number sign ("#"), the percent sign ("%"), and the square bracket characters ("[", "]") ... MUST
NOT be converted". -/
theorem example_3_1_ascii :
    iriToUri plainMap .unicodeEncoded (S "http://a/b c") = none ∧
    iriToUri { plainMap with convertAscii := true } .unicodeEncoded (S "http://a/b c{}") =
      some (S "http://a/b%20c%7B%7D") ∧
    mapStep2 true (S "#%[]") = S "#%[]" := by decide +kernel

/-- §3.1 step 1: variants a and b apply NFC, variant c does not (NFC is a parameter; here a
stand-in that composes "e" + U+0301 into U+00E9, enough for the RFC's §5.3.2.2 example). -/
def toyNFC : Str → Str
  | 'e' :: c :: r => if c.toNat == 0x301 then Char.ofNat 0xE9 :: toyNFC r else 'e' :: toyNFC (c :: r)
  | c :: r => c :: toyNFC r
  | [] => []

theorem example_step1_variants :
    mapStep1 toyNFC .charSeq (X "re&#x301;sume&#x301;") = X "r&#xE9;sum&#xE9;" ∧
    mapStep1 toyNFC .unicodeEncoded (X "re&#x301;sume&#x301;") = X "re&#x301;sume&#x301;" := by
  decide +kernel

/-! ## §3.2 Converting URIs to IRIs -/

/-- After step 2 of §3.2 a string is a sequence of characters and raw octets. -/
inductive Unit32 | ch (c : Char) | oct (b : Nat)
deriving DecidableEq, Repr

/-- §3.2 step 2: "Convert all percent-encodings ("%" followed by two hexadecimal digits) to the
corresponding octets, except those corresponding to "%", characters in "reserved", and
characters in US-ASCII not allowed in URIs."  The US-ASCII characters allowed in URIs are the
unreserved and reserved ones and "%", so an octet is converted iff it is at least %x80 or
corresponds to an unreserved character. -/
def uriStep2 : Str → List Unit32
  | '%' :: a :: b :: r =>
    if isHEXDIG a && isHEXDIG b then
      let o := hexVal a * 16 + hexVal b
      if decide (0x80 ≤ o) || isUnreserved (Char.ofNat o) then .oct o :: uriStep2 r
      else .ch '%' :: .ch a :: .ch b :: uriStep2 r
    else .ch '%' :: uriStep2 (a :: b :: r)
  | c :: r => .ch c :: uriStep2 r
  | [] => []

/-- Take the maximal run of octets at the front. -/
def octRun : List Unit32 → List Nat × List Unit32
  | .oct b :: r => let (bs, rest) := octRun r; (b :: bs, rest)
  | r => ([], r)

/-- §3.2 steps 3 and 4 on a run of octets: "3. Re-percent-encode any octet produced in step 2
that is not part of a strictly legal UTF-8 octet sequence. 4. Re-percent-encode all octets
produced in step 3 that in UTF-8 represent characters that are not appropriate according to
sections 2.2, 4.1, and 6.1."  Step 5 ("Interpret the resulting octet sequence as a sequence of
characters encoded in UTF-8") yields the decoded characters. -/
def decodeRun (appropriate : Char → Bool) : Nat → List Nat → Str
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, b :: bs =>
    match utf8DecodeOne (b :: bs) with
    | some (cp, k) =>
      let c := Char.ofNat cp
      (if appropriate c then [c] else ((b :: bs).take k).flatMap pctEncodeOctet) ++
        decodeRun appropriate fuel ((b :: bs).drop k)
    | none => pctEncodeOctet b ++ decodeRun appropriate fuel bs

/-- Steps 3-5 over a whole unit list. -/
def uriSteps345 (appropriate : Char → Bool) : Nat → List Unit32 → Str
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, .ch c :: r => c :: uriSteps345 appropriate fuel r
  | fuel + 1, .oct b :: r =>
    let (bs, rest) := octRun (.oct b :: r)
    decodeRun appropriate (bs.length + 1) bs ++ uriSteps345 appropriate fuel rest

/-- §4.1: "IRIs MUST NOT contain bidirectional formatting characters (LRM, RLM, LRE, RLE, LRO,
RLO, and PDF)" (U+200E, U+200F, U+202A-U+202E). -/
def isBidiFormatting (c : Char) : Bool :=
  [0x200E, 0x200F, 0x202A, 0x202B, 0x202C, 0x202D, 0x202E].contains c.toNat

/-- §3.2 step 4 appropriateness: §2.2 (the character is iunreserved, or iprivate inside a
query), §4.1 (no bidi formatting characters), §6.1 (the visual look-alikes to avoid: a
parameter `lookAlike`).  Decoded US-ASCII octets are unreserved by step 2. -/
def appropriateFor (lookAlike : Char → Bool) (inQuery : Bool) (c : Char) : Bool :=
  (isUnreserved c || isUcschar c || (inQuery && isIprivate c)) && !isBidiFormatting c &&
    !lookAlike c

/-- Convert one component (steps 1-5; step 1 "Represent the URI as a sequence of octets in
US-ASCII" is the identity on characters). -/
def uriToIriComponent (lookAlike : Char → Bool) (inQuery : Bool) (s : Str) : Str :=
  let us := uriStep2 s
  uriSteps345 (appropriateFor lookAlike inQuery) (us.length + 1) us

/-- §3.2 Converting URIs to IRIs, applied component by component (reserved characters are
never decoded, so the five components of the result are the converted components). -/
def uriToIri (lookAlike : Char → Bool) (s : Str) : Str :=
  let u := parse s
  recompose { scheme := u.scheme,
              authority := u.authority.map (uriToIriComponent lookAlike false),
              path := uriToIriComponent lookAlike false u.path,
              query := u.query.map (uriToIriComponent lookAlike true),
              fragment := u.fragment.map (uriToIriComponent lookAlike false) }

/-- §3.2.1 first example: "http://www.example.org/D%C3%BCrst" becomes
"http://www.example.org/D&#xFC;rst". -/
theorem example_3_2_1_a :
    uriToIri (fun _ => false) (S "http://www.example.org/D%C3%BCrst") =
      X "http://www.example.org/D&#xFC;rst" := by decide +kernel

/-- §3.2.1 second example: "%FC" "is not part of a strictly legal UTF-8 sequence, it is
re-percent-encoded in step 3". -/
theorem example_3_2_1_b :
    uriStep2 (S "D%FCrst") = [.ch 'D', .oct 0xFC, .ch 'r', .ch 's', .ch 't'] ∧
    uriToIri (fun _ => false) (S "http://www.example.org/D%FCrst") =
      S "http://www.example.org/D%FCrst" := by decide +kernel

/-- §3.2.1 third example: "%e2%80%ae" is U+202E RIGHT-TO-LEFT OVERRIDE, forbidden by §4.1, "re-
percent-encoded in step 4"; "the case ... of letters used in percent-encodings may not be
preserved"; the punycode label is not converted. -/
theorem example_3_2_1_c :
    uriToIri (fun _ => false) (S "http://xn--99zt52a.example.org/%e2%80%ae") =
      S "http://xn--99zt52a.example.org/%E2%80%AE" := by decide +kernel

/-- §3.2: "the URI "http://www.example.org/r%E9sum%E9.html" ... must not be converted to an IRI
containing these e-acute characters." -/
theorem example_3_2_latin1 :
    uriToIri (fun _ => false) (S "http://www.example.org/r%E9sum%E9.html") =
      S "http://www.example.org/r%E9sum%E9.html" := by decide +kernel

/-- §6.4: "http://www.example.org/r%E9sum%E9.xml#r%C3%A9sum%C3%A9" corresponds to the IRI
"http://www.example.org/r%E9sum%E9.xml#r&#xE9;sum&#xE9;" (erratum 631 applied). -/
theorem example_6_4 :
    uriToIri (fun _ => false) (S "http://www.example.org/r%E9sum%E9.xml#r%C3%A9sum%C3%A9") =
      X "http://www.example.org/r%E9sum%E9.xml#r&#xE9;sum&#xE9;" := by decide +kernel

/-- §3.2: "The conversion described in this section will always result in an IRI that maps
back to the URI used as an input for the conversion (except for potential case differences in
percent-encoding and for potential percent-encoded unreserved characters)": on the examples,
mapping back gives a URI equal to the input after syntax-based normalization. -/
theorem uri_iri_roundtrip_examples :
    [S "http://www.example.org/D%C3%BCrst", S "http://www.example.org/D%FCrst",
     S "http://xn--99zt52a.example.org/%e2%80%ae",
     S "http://www.example.org/r%E9sum%E9.xml#r%C3%A9sum%C3%A9", S "http://a/%7euser?%41"].all
      (fun u => syntaxNormalize (mapStep2 false (uriToIri (fun _ => false) u)) ==
                syntaxNormalize u) = true := by decide +kernel

/-- iprivate characters are decoded only inside a query (§2.2 "private UCS characters can occur
only in query parts"). -/
theorem iprivate_only_in_query :
    uriToIri (fun _ => false) (S "http://a/%EE%80%80?%EE%80%80") =
      S "http://a/%EE%80%80?" ++ [Char.ofNat 0xE000] := by decide +kernel

/-! ## §2.2 checks -/

/-- §2.2: IRIs, with ucschar in path and iprivate only in the query. -/
theorem iri_syntax_examples :
    isIRI (X "http://r&#xE9;sum&#xE9;.example.org/ros&#xE9;") = true ∧
    isIRI (X "http://a/&#xE000;") = false ∧ isIRI (X "http://a/?&#xE000;") = true ∧
    isIRI (X "http://a/&#xFFFE;") = false ∧ isIRI (X "http://a/&#xA0;") = true ∧
    isIRIReference (X "ros&#xE9;#&#x10300;") = true := by decide +kernel

/-- §3.1: "Every URI is by definition an IRI" (checked on the URIs of RFC 3986 §1.1.2). -/
theorem uris_are_iris :
    [S "ftp://ftp.is.co.za/rfc/rfc1808.txt", S "ldap://[2001:db8::7]/c=GB?objectClass?one",
     S "mailto:John.Doe@example.com", S "tel:+1-816-555-1212", S "telnet://192.0.2.16:80/",
     S "urn:oasis:names:specification:docbook:dtd:xml:4.1.2"].all isIRI = true := by decide +kernel

/-- §3.1: "The above mapping from IRIs to URIs produces URIs fully conforming to [RFC3986]"
(checked on the IRIs of the examples). -/
theorem mapped_are_uris :
    [X "http://www.example.org/red%09ros&#xE9;#red",
     X "http://example.com/&#x10300;&#x10301;&#x10302;", X "http://r&#xE9;sum&#xE9;.example.org",
     X "http://a/?&#xE000;"].all (fun i => isIRI i && isURI (mapStep2 false i)) = true := by
  decide +kernel

/-! ## §4 Bidirectional IRIs -/

/-- The writing direction of a character, as the Unicode Bidirectional Algorithm classifies it
(strong left-to-right, strong right-to-left, or neither).  The classification is a parameter. -/
inductive Dir | ltr | rtl | neutral
deriving DecidableEq, Repr

/-- §4.1: "IRIs MUST NOT contain bidirectional formatting characters". -/
def noBidiFormatting (s : Str) : Bool := !s.any isBidiFormatting

/-- §4.2: "1. A component SHOULD NOT use both right-to-left and left-to-right characters. 2. A
component using right-to-left characters SHOULD start and end with right-to-left
characters." -/
def componentOk (dir : Char → Dir) (comp : Str) : Bool :=
  let hasR := comp.any (fun c => dir c == .rtl)
  let hasL := comp.any (fun c => dir c == .ltr)
  !(hasR && hasL) &&
    (!hasR || (comp.head?.map dir == some .rtl && comp.getLast?.map dir == some .rtl))

/-- §4.2: "The following syntax rules from section 2.2 correspond to components for the purpose
of Bidi behavior: iuserinfo, ireg-name, isegment, isegment-nz, isegment-nz-nc, ireg-name,
iquery, and ifragment."  With `split = true` the finer components the section suggests are
used: "treating each label of a domain name as a component" and "the extensions in a resource
name can be treated as separate components" (dot-separated parts of ireg-name and of
segments). -/
def bidiComponents (split : Bool) (s : Str) : List Str :=
  let u := parse s
  let auth := u.authority.map parseAuthority
  let ui := (auth.bind (·.userinfo)).toList
  let host := (auth.map (·.host)).toList
  let segs := (splitOn '/' u.path).filter (fun x => !x.isEmpty)
  let parts := fun (x : Str) => if split then splitOn '.' x else [x]
  ui ++ host.flatMap parts ++ segs.flatMap parts ++ u.query.toList ++ u.fragment.toList

/-- §4.2 restrictions for all components, plus §4.1. -/
def bidiOk (dir : Char → Dir) (split : Bool) (s : Str) : Bool :=
  noBidiFormatting s && (bidiComponents split s).all (componentOk dir)

/-- §1.4: "Bidi Notation ... Lowercase letters stand for Latin letters or other letters that
are written left to right, whereas uppercase letters represent Arabic or Hebrew letters that are
written right to left." -/
def bidiNotation (c : Char) : Dir :=
  if 0x41 ≤ c.toNat && c.toNat ≤ 0x5A then .rtl
  else if 0x61 ≤ c.toNat && c.toNat ≤ 0x7A then .ltr
  else .neutral

/-- §4.4 Examples 1-7 and 10 (allowed) and 8-9 ("not allowed"), logical representations, with
labels and extensions as components. -/
theorem bidi_examples :
    [S "http://ab.CDEFGH.ij/kl/mn/op.html", S "http://ab.CDE.FGH/ij/kl/mn/op.html",
     S "http://AB.CD.EF/GH/IJ/KL?MN=OP;QR=ST#UV", S "http://AB.CD.ef/gh/IJ/KL.html",
     S "http://ab.cd.EF/GH/ij/kl.html", S "http://ab.CD.EF/GH/IJ/kl.html",
     S "http://ab.CDE123FGH.ij/kl/mn/op.html", S "http://ab.CDEFGH.123/kl/mn/op.html"].all
      (bidiOk bidiNotation true) = true ∧
    bidiOk bidiNotation true (S "http://ab.cd.ef/GH1/2IJ/KL.html") = false ∧
    bidiOk bidiNotation true (S "http://ab.cd.ef/GH%31/%32IJ/KL.html") = false := by
  decide +kernel

/-- Without dividing ireg-name into labels, Example 1 ("ab.CDEFGH.ij") mixes directions in
one component. -/
theorem bidi_example1_needs_labels :
    bidiOk bidiNotation false (S "http://ab.CDEFGH.ij/kl/mn/op.html") = false := by decide +kernel

/-- §3.2.1 third example and §4.1: U+202E may not occur in an IRI. -/
theorem no_rlo : noBidiFormatting [Char.ofNat 0x202E] = false := by decide +kernel

/-! ## §5 Normalization and Comparison -/

/-- §5.2: "Any kind of IRI comparison REQUIRES that all escapings or encodings in the protocol or
format that carries an IRI are resolved": "http://example.org/ros&#233;" and
"http://example.org/ros&#xE9;" (XML numeric character references; erratum 631 applied) resolve
to the same IRI.  Resolving the format's escapes is a parameter in general; `xmlNotation` covers
numeric character references. -/
theorem example_5_2 :
    X "http://example.org/ros&#233;" = X "http://example.org/ros&#xE9;" := by decide +kernel

/-- §5.3.1: comparison character by character; "the comparison function MUST NOT map IRIs to
URIs, because such a mapping would create additional spurious equivalences". -/
def iriEqSimple (a b : Str) : Bool := a == b

/-- The spurious equivalence: an IRI and its mapped URI are different IRIs. -/
theorem simple_no_mapping :
    iriEqSimple (X "http://example.org/ros&#xE9;") (S "http://example.org/ros%C3%A9") = false ∧
    mapStep2 false (X "http://example.org/ros&#xE9;") = S "http://example.org/ros%C3%A9" := by
  decide +kernel

/-- §5.3.2.1: "the scheme and US-ASCII only host are case insensitive and therefore should be
normalized to lowercase"; percent-encoding hex digits upper-case. -/
def iriCaseNormalize (u : URIRef) : URIRef :=
  { u with scheme := u.scheme.map lowerS,
           authority := u.authority.map (fun a =>
             let p := parseAuthority a
             showAuthority { p with host := if p.host.all isASCII then lowerS p.host else p.host }) }

/-- §5.3.2 syntax-based normalization of IRIs: case normalization (§5.3.2.1), character
normalization (§5.3.2.2: a parameter; "Equivalence of IRIs MUST rely on the assumption that IRIs
are appropriately pre-character-normalized rather than apply character normalization when
comparing two IRIs", so comparisons use the identity), percent-encoding normalization of the
octets of unreserved characters (§5.3.2.3), path segment normalization (§5.3.2.4). -/
def iriSyntaxNormalize (charNorm : Str → Str) (s : Str) : Str :=
  let s1 := upperPctHex (recompose (iriCaseNormalize (parse (charNorm s))))
  let s2 := decodeUnreservedPct s1
  let u := parse s2
  recompose { u with path := removeDotSegments u.path }

/-- §5.3.2.3: "If this kind of equivalence is to be tested, the percent-encoding of both IRIs to
be compared has to be aligned; for example, by converting both IRIs to URIs (see section 3.1),
eliminating escape differences in the resulting URIs, and making sure that the case of the
hexadecimal characters in the percent-encoding is always the same". -/
def iriEqAligned (a b : Str) : Bool :=
  syntaxNormalize (mapStep2 false a) == syntaxNormalize (mapStep2 false b)

/-- §5.3.2: "example://a/b/c/%7Bfoo%7D/ros&#xE9;" and
"eXAMPLE://a/./b/../b/%63/%7bfoo%7d/ros%C3%A9" are equivalent (with the percent-encodings
aligned through §3.1); without the alignment they differ ("ros&#xE9;" vs "ros%C3%A9"). -/
theorem example_5_3_2 :
    iriEqAligned (X "example://a/b/c/%7Bfoo%7D/ros&#xE9;")
      (S "eXAMPLE://a/./b/../b/%63/%7bfoo%7d/ros%C3%A9") = true ∧
    iriSyntaxNormalize id (X "example://a/b/c/%7Bfoo%7D/ros&#xE9;") ≠
      iriSyntaxNormalize id (S "eXAMPLE://a/./b/../b/%63/%7bfoo%7d/ros%C3%A9") := by
  decide +kernel

/-- §5.3.2.1: "HTTP://www.EXAMPLE.com/" is equivalent to "http://www.example.com/"; a non-ASCII
host is not case-folded by syntax-based normalization. -/
theorem example_5_3_2_1 :
    iriSyntaxNormalize id (S "HTTP://www.EXAMPLE.com/") = S "http://www.example.com/" ∧
    iriSyntaxNormalize id (X "http://R&#xE9;SUM&#xE9;.example/") = X "http://R&#xE9;SUM&#xE9;.example/" := by
  decide +kernel

/-- §5.3.2.2: "http://www.example.org/r&#xE9;sum&#xE9;.html" is in NFC, ".../re&#x301;sume&#x301;
.html" is not; they are equal only if character normalization (a parameter) is applied. -/
theorem example_5_3_2_2 :
    iriSyntaxNormalize id (X "http://www.example.org/r&#xE9;sum&#xE9;.html") ≠
      iriSyntaxNormalize id (X "http://www.example.org/re&#x301;sume&#x301;.html") ∧
    iriSyntaxNormalize toyNFC (X "http://www.example.org/r&#xE9;sum&#xE9;.html") =
      iriSyntaxNormalize toyNFC (X "http://www.example.org/re&#x301;sume&#x301;.html") := by
  decide +kernel

/-- §5.3.2.3: ""http://example.org/~user", "http://example.org/%7euser", and
"http://example.org/%7Euser", must resolve to the same resource". -/
theorem example_5_3_2_3 :
    iriEqAligned (S "http://example.org/~user") (S "http://example.org/%7euser") = true ∧
    iriEqAligned (S "http://example.org/~user") (S "http://example.org/%7Euser") = true := by
  decide +kernel

/-- §5.3.3 scheme-based normalization for IRIs: the URI rules (§6.2.3 of RFC 3986, a
parameter) plus IDN handling: "Scheme-based normalization may also consider IDN components and
their conversions to punycode as equivalent" — the IDN conversion of ireg-name is the ToASCII
parameter of §3.1. -/
def iriSchemeNormalize (R : SchemeRules) (o : MapOptions) (s : Str) : Option Str :=
  (convertRegName o s).map (fun t => schemeNormalize R (mapStep2 false t))

/-- §5.3.3: the four http IRIs are equivalent; "http://r&#xE9;sum&#xE9;.example.org" may be
considered equivalent to "http://xn--rsum-bpad.example.org" (with the ToASCII parameter of the
§3.1 example). -/
theorem example_5_3_3 :
    [S "http://example.com", S "http://example.com/", S "http://example.com:/",
     S "http://example.com:80/"].all
      (fun s => iriSchemeNormalize httpRules plainMap s == some (S "http://example.com/")) = true ∧
    iriSchemeNormalize httpRules
      { plainMap with domainScheme := fun sc => sc == S "http",
                      toASCII := some (fun l => if l == X "r&#xE9;sum&#xE9;"
                                         then some (S "xn--rsum-bpad") else some l) }
      (X "http://r&#xE9;sum&#xE9;.example.org") =
    some (S "http://xn--rsum-bpad.example.org/") := by decide +kernel

/-! ## §6.5 Relative IRI references -/

/-- §6.5: "the algorithms of [RFC3986] can be applied directly, treating the characters
additionally allowed in IRI references in the same way that unreserved characters are in URI
references." -/
theorem example_6_5 :
    resolve true (X "http://example.org/a/b&#xE9;/c") (X "../ros&#xE9;?q&#xE000;") =
      X "http://example.org/a/ros&#xE9;?q&#xE000;" := by decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
