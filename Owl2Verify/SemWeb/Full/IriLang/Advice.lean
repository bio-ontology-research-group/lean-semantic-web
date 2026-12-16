import Owl2Verify.SemWeb.Full.IriLang.Normalize
import Owl2Verify.SemWeb.Full.IriLang.Iri
import Owl2Verify.SemWeb.Full.IriLang.Matching
import Owl2Verify.SemWeb.Full.IriLang.RegistryChecks

/-!
  Owl2Verify.SemWeb.Full.IriLang.Advice

  Requirements and advice of the RFCs that are about how applications, producers and registry
  records behave, stated as predicates:

  * RFC 3986 §3.2.1: the deprecated "user:password" form of userinfo;
  * RFC 3986 §4.5: suffix references;
  * RFC 3986 Appendix C: delimiting a URI in running text;
  * RFC 3987 §4.1: bidirectional IRIs (the Unicode Bidirectional Algorithm is a parameter);
  * RFC 4647 §2.3: weighted language priority lists (the weight syntax of the protocol is a
    parameter);
  * RFC 5646 §3.1.10: the Macrolanguage field (ISO 639-3 is a parameter).
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## RFC 3986 §3.2.1: "user:password" -/

/-- Split at the first occurrence of `c`. -/
def splitFirst (c : Char) : Str → Option (Str × Str)
  | [] => none
  | x :: r => if x == c then some ([], r) else (splitFirst c r).map (fun p => (x :: p.1, p.2))

/-- §3.2.1: "any data after the first colon (":") character found within a userinfo
subcomponent unless the data after the colon is the empty string (indicating no password)":
the password data of a userinfo. -/
def passwordOf (u : Str) : Option Str :=
  (splitFirst ':' u).bind fun p => if p.2.isEmpty then none else some p.2

/-- §3.2.1: the userinfo uses the deprecated format "user:password". -/
def Deprecated.userPassword (u : Str) : Bool := (passwordOf u).isSome

/-- The userinfo of a URI reference. -/
def userinfoOf (s : Str) : Option Str :=
  ((parse s).authority.map parseAuthority).bind (·.userinfo)

/-- §3.2.1: "Applications should not render as clear text any data after the first colon":
a rendering function does not depend on the password data. -/
def PasswordBlind (render : Str → Str) : Prop :=
  ∀ user pw pw', ':' ∉ user → pw ≠ [] → pw' ≠ [] →
    render (user ++ ':' :: pw) = render (user ++ ':' :: pw')

/-- A rendering that hides the password data. -/
def maskPassword (u : Str) : Str :=
  match splitFirst ':' u with
  | some (user, pw) => if pw.isEmpty then u else user ++ [':', '*']
  | none => u

theorem splitFirst_append (user pw : Str) (h : ':' ∉ user) :
    splitFirst ':' (user ++ ':' :: pw) = some (user, pw) := by
  induction user with
  | nil => simp [splitFirst]
  | cons x r ih =>
    have hx : x ≠ ':' := fun e => h (by simp [e])
    have hr : ':' ∉ r := fun e => h (by simp [e])
    simp [splitFirst, hx, ih hr]

theorem maskPassword_blind : PasswordBlind maskPassword := by
  intro user pw pw' h hpw hpw'
  simp [maskPassword, splitFirst_append user _ h, List.isEmpty_iff, hpw, hpw']

/-- §3.2.1: "should reject the storage of such data in unencrypted form". -/
def StorageOk (encrypted : Bool) (u : Str) : Prop :=
  encrypted = true ∨ Deprecated.userPassword u = false

/-- §3.2.1: "URI producers should not provide a URI that contains a username or password that
is intended to be secret": the producer's URIs carry no password data in userinfo. -/
def ProducerOk (s : Str) : Prop := ((userinfoOf s).map Deprecated.userPassword) ≠ some true

theorem userPassword_examples :
    Deprecated.userPassword (S "user:secret") = true ∧
    Deprecated.userPassword (S "user:") = false ∧ Deprecated.userPassword (S "user") = false ∧
    maskPassword (S "user:secret") = S "user:*" ∧
    userinfoOf (S "ftp://joe:pw@host/x") = some (S "joe:pw") ∧
    userinfoOf (S "ftp://host/x") = none := by decide +kernel

/-! ## RFC 3986 §4.5: suffix references -/

/-- §4.5: a suffix reference "consist[s] of only the authority and path portions of the URI,
such as www.w3.org/Addressing/ or simply a DNS registered name on its own". -/
def IsSuffixReference (s : Str) : Bool :=
  accepts (pSeq authority «path-abempty») s && !isURI s

/-- §4.5: "As a URI suffix has the same syntax as a relative-path reference": every suffix
reference of the form with a non-colon first segment is a relative-path reference. -/
theorem suffix_examples :
    IsSuffixReference (S "www.w3.org/Addressing/") = true ∧
    IsSuffixReference (S "www.w3.org") = true ∧
    refKind (S "www.w3.org/Addressing/") = .relativePath ∧
    isRelativeRef (S "www.w3.org/Addressing/") = true ∧
    IsSuffixReference (S "http://www.w3.org/Addressing/") = false := by decide +kernel

/-- §4.5: "it should be avoided whenever possible and should never be used in situations where
long-term references are expected": in a long-term context only non-suffix references are
used. -/
def LongTermOk (s : Str) : Prop := IsSuffixReference s = false

/-! ## RFC 3986 Appendix C: delimiting a URI in context -/

/-- "No whitespace should be introduced after a hyphen ("-") character": a producer's text
has no hyphen directly followed by whitespace. -/
def noWsAfterHyphen : Str → Bool
  | '-' :: c :: r => !isWS c && noWsAfterHyphen (c :: r)
  | _ :: r => noWsAfterHyphen r
  | [] => true

/-- "the interpreter of a URI containing a line break immediately after a hyphen should ignore
all whitespace around the line break and should be aware that the hyphen may or may not
actually be part of the URI": the reading without the hyphens that precede whitespace. -/
def rmBreakHyphen : Str → Str
  | '-' :: c :: r => if isWS c then rmBreakHyphen (c :: r) else '-' :: rmBreakHyphen (c :: r)
  | x :: r => x :: rmBreakHyphen r
  | [] => []

/-- The readings of delimited text: whitespace ignored, and, when a hyphen precedes a break,
also the reading without that hyphen. -/
def readings (raw : Str) : List Str :=
  let a := raw.filter (fun x => !isWS x)
  let b := (rmBreakHyphen raw).filter (fun x => !isWS x)
  if a == b then [a] else [a, b]

/-- Text delimited by whitespace alone: "or just by using whitespace". -/
def wsSplit : Str → Str → List Str
  | cur, [] => [cur]
  | cur, x :: r => if isWS x then cur :: wsSplit [] r else wsSplit (cur ++ [x]) r

def whitespaceDelimited (s : Str) : List Str := (wsSplit [] s).filter (fun t => !t.isEmpty)

/-- "Using <> angle brackets around each URI is especially recommended as a delimiting style
for a reference that contains embedded whitespace." -/
inductive Wrapper | angle | quote | none
  deriving DecidableEq

def wrapperOk (w : Wrapper) (raw : Str) : Prop := raw.any isWS = true → w = .angle

/-- "The prefix "URL:" ... is no longer recommended": a producer's URI text does not start with
it. -/
def noUrlPrefix (s : Str) : Bool := !(startsWith s (S "URL:"))

/-- "software that accepts user-typed URI should attempt to recognize and strip both
delimiters and embedded whitespace": the references found in user-typed text, from the
delimited ones (`extractDelimited`), with the readings of each. -/
def userTyped (s : Str) : List (List Str) :=
  (extractDelimited (s.length + 1) s).map readings

theorem appendix_C_hyphen :
    readings (S "http://example.com/foo-\n   bar") =
      [S "http://example.com/foo-bar", S "http://example.com/foobar"] ∧
    readings (S "http://exa mple.com/") = [S "http://example.com/"] ∧
    noWsAfterHyphen (S "a-b c") = true ∧ noWsAfterHyphen (S "a- b") = false ∧
    whitespaceDelimited (S "see http://example.com/ now") =
      [S "see", S "http://example.com/", S "now"] ∧
    noUrlPrefix (S "URL:http://a/") = false ∧
    userTyped (S "<ftp://foo.example.\n com/rfc/>") = [[S "ftp://foo.example.com/rfc/"]] := by
  decide +kernel

/-! ## RFC 3987 §4.1: bidirectional IRIs -/

/-- §4.1: "IRIs MUST NOT contain bidirectional formatting characters (LRM, RLM, LRE, RLE, LRO,
RLO, and PDF)". -/
@[reducible] def NoBidiFormatting (s : Str) : Prop := s.any isBidiFormatting = false

/-- §4.1: "When stored or transmitted in digital representation, bidirectional IRIs MUST be in
full logical order and MUST conform to the IRI syntax rules". A character string is in logical
order by construction; the syntax rules and the ban on formatting characters are checked. -/
def BidiIriStored (s : Str) : Prop := isIRI s = true ∧ NoBidiFormatting s

/-- The embedding of §4.1: "preceded by U+202A, LEFT-TO-RIGHT EMBEDDING (LRE), and followed by
U+202C, POP DIRECTIONAL FORMATTING (PDF)". -/
def ltrEmbedded (s : Str) : Str := Char.ofNat 0x202A :: s ++ [Char.ofNat 0x202C]

/-- §4.1: "Bidirectional IRIs MUST be rendered by using the Unicode Bidirectional Algorithm
[UNIV4], [UNI9]" in "the same way as they would be if they were in a left-to-right
embedding". The algorithm `uba` (text to its visual order, a parameter) renders the IRI as
it renders the embedded IRI. -/
def RenderedLtr (uba : Str → Str) (s : Str) : Prop := uba s = uba (ltrEmbedded s)

/-- §4.1: "Such changes by higher-level protocols MUST NOT be used if they change the
rendering of IRIs": a higher-level protocol's override of the algorithm leaves every IRI's
rendering unchanged. -/
def ProtocolKeepsRendering (uba uba' : Str → Str) (iris : Str → Prop) : Prop :=
  ∀ s, iris s → uba' s = uba s

theorem bidi_formatting_examples :
    NoBidiFormatting (S "http://example.org/a") ∧
    ¬ NoBidiFormatting (ltrEmbedded (S "http://example.org/a")) := by
  decide +kernel

/-! ## RFC 4647 §2.3: weighted priority lists -/

/-- §2.3: "Other language priority lists provide "quality weights" for the language ranges in
order to specify the relative priority of the user's language preferences": range and weight.
The weight syntax ("q" values of [RFC2616] 14.4, [RFC3282]) is the protocol's: weights are
natural numbers (e.g. thousandths). -/
abbrev WeightedList := List (Str × Nat)

/-- Insert by descending weight, after entries of equal weight. -/
def insertByWeight (x : Str × Nat) : WeightedList → WeightedList
  | [] => [x]
  | y :: r => if y.2 ≥ x.2 then y :: insertByWeight x r else x :: y :: r

/-- The priority list denoted by a weighted list: descending weight, ties in the given order;
a simple list is "in descending order of priority" (all weights equal). -/
def PriorityList.ofWeighted (l : WeightedList) : PriorityList :=
  (l.foldl (fun acc x => insertByWeight x acc) []).map (·.1)

theorem priority_examples :
    PriorityList.ofWeighted [(S "en", 5), (S "fr", 9), (S "zh-Hant", 5)] =
      [S "fr", S "en", S "zh-Hant"] ∧
    PriorityList.ofWeighted [(S "br", 1), (S "fr", 1)] = [S "br", S "fr"] := by decide +kernel

/-! ## RFC 5646 §3.1.10: Macrolanguage field -/

/-- §3.1.10: "The field 'Macrolanguage' contains a primary language subtag (whose record
appears in the registry)"; "Only values assigned by ISO 639-3 will be considered for
inclusion" (`iso6393Macro`, a parameter: the macrolanguage codes of ISO 639-3); the field "can
only occur in records of type 'language' or 'extlang'". -/
def macrolanguageOk (R : Registry) (iso6393Macro : Str → Bool) : Bool :=
  R.records.all fun r =>
    match r.macrolanguage with
    | none => true
    | some m => (r.type == .language || r.type == .extlang) && hasSubtag R .language m &&
        iso6393Macro m

/-- On the sample registry (the RFC's records), with every language subtag taken as an ISO
639-3 macrolanguage. -/
theorem macrolanguage_sample : macrolanguageOk sample (fun _ => true) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
