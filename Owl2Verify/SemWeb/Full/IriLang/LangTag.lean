import Owl2Verify.SemWeb.Full.IriLang.Abnf

/-!
  Owl2Verify.SemWeb.Full.IriLang.LangTag

  BCP 47 = RFC 5646 "Tags for Identifying Languages" (September 2009), the parts that do not
  need the IANA Language Subtag Registry:

  * §2.1 Figure 1, the complete Language-Tag ABNF, as a recogniser (including the 26
    grandfathered tags, "regular" and "irregular"); Figure 2, the RFC 3066 syntax;
  * a structured parse into the subtag classes of §2.2 (primary language, extlang, script,
    region, variants, extensions, private use), checked against the recogniser;
  * §2.1.1 the registry-free case convention;
  * §2.2.1-§2.2.7 the private-use ranges and the per-class rules that are syntactic
    (duplicate variants, duplicate singletons);
  * §4.4.1 the 35-character minimum, §4.4.2 truncation;
  * §4.5 step 1 (ordering of extensions), which needs no registry.

  Registry-dependent validity and canonicalization are in `Registry`.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## §2.1 Figure 1: Language Tag ABNF -/

/-- `alphanum = (ALPHA / DIGIT) ; letters and numbers` -/
def alphanum : Rec := pC isAlphanum
/-- `extlang = 3ALPHA *2("-" 3ALPHA)` -/
def extlang : Rec := pSeq (pN 3 ALPHA) (pRep 0 (some 2) (pSeq (pLit "-") (pN 3 ALPHA)))
/-- `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA` -/
def language : Rec :=
  pAlt [pSeq (pRep 2 (some 3) ALPHA) (pOpt (pSeq (pLit "-") extlang)), pN 4 ALPHA,
        pRep 5 (some 8) ALPHA]
/-- `script = 4ALPHA ; ISO 15924 code` -/
def script : Rec := pN 4 ALPHA
/-- `region = 2ALPHA / 3DIGIT` -/
def region : Rec := pAlt [pN 2 ALPHA, pN 3 DIGIT]
/-- `variant = 5*8alphanum / (DIGIT 3alphanum)` -/
def variant : Rec := pAlt [pRep 5 (some 8) alphanum, pSeq DIGIT (pN 3 alphanum)]
/-- `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A` ("x" reserved for private
use) -/
def singleton : Rec := pAlt [DIGIT, pR 0x41 0x57, pR 0x59 0x5A, pR 0x61 0x77, pR 0x79 0x7A]
/-- `extension = singleton 1*("-" (2*8alphanum))` -/
def extension : Rec := pSeq singleton (pPlus (pSeq (pLit "-") (pRep 2 (some 8) alphanum)))
/-- `privateuse = "x" 1*("-" (1*8alphanum))` -/
def privateuse : Rec := pSeq (pLit "x") (pPlus (pSeq (pLit "-") (pRep 1 (some 8) alphanum)))

/-- The `irregular` alternatives: "irregular tags do not match the 'langtag' production". -/
def irregularTags : List String :=
  ["en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
   "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-BE-FR", "sgn-BE-NL",
   "sgn-CH-DE"]
/-- The `regular` alternatives: "these tags match the 'langtag' production, but their subtags
are not extended language or variant subtags". -/
def regularTags : List String :=
  ["art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka", "zh-min",
   "zh-min-nan", "zh-xiang"]
/-- `irregular = "en-GB-oed" / "i-ami" / ... / "sgn-CH-DE"` -/
def irregular : Rec := pAlt (irregularTags.map pLit)
/-- `regular = "art-lojban" / ... / "zh-xiang"` -/
def regular : Rec := pAlt (regularTags.map pLit)
/-- `grandfathered = irregular / regular` -/
def grandfathered : Rec := pAlt [irregular, regular]
/-- `langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
["-" privateuse]` -/
def langtag : Rec :=
  pSeqL [language, pOpt (pSeq (pLit "-") script), pOpt (pSeq (pLit "-") region),
         pStar (pSeq (pLit "-") variant), pStar (pSeq (pLit "-") extension),
         pOpt (pSeq (pLit "-") privateuse)]
/-- `Language-Tag = langtag / privateuse / grandfathered` -/
def «Language-Tag» : Rec := pAlt [langtag, privateuse, grandfathered]

/-- §2.2.9: "A tag is considered "well-formed" if it conforms to the ABNF (Section 2.1)."  The
ABNF is case-insensitive in quoted strings and covers both cases in `%x` ranges (§2.1.1: "The
ABNF syntax also does not distinguish between upper- and lowercase"). -/
def wellFormed (s : Str) : Bool := accepts «Language-Tag» s

/-- §2.2.9 Figure 2: the RFC 3066 syntax `obs-language-tag = primary-subtag *( "-" subtag )`,
`primary-subtag = 1*8ALPHA`, `subtag = 1*8(ALPHA / DIGIT)`. -/
def «obs-language-tag» : Rec :=
  pSeq (pRep 1 (some 8) ALPHA) (pStar (pSeq (pLit "-") (pRep 1 (some 8) alphanum)))

/-- The tag is one of the grandfathered tags (case-insensitively). -/
def isGrandfathered (s : Str) : Bool := (irregularTags ++ regularTags).any (fun g => eqCI s (S g))
def isIrregular (s : Str) : Bool := irregularTags.any (fun g => eqCI s (S g))

/-! ## The structure of a tag (§2.2) -/

/-- A tag matching `langtag`, split into the subtag classes of §2.2.1-§2.2.7. -/
structure LangTag where
  language : Str
  extlang : List Str
  script : Option Str
  region : Option Str
  variants : List Str
  extensions : List (Char × List Str)
  privateuse : List Str
deriving DecidableEq, Repr

/-- The three kinds of `Language-Tag`. -/
inductive Tag
  | normal (t : LangTag)
  | privateUse (subtags : List Str)
  | grandfathered (s : Str)
deriving DecidableEq, Repr

def allAlpha (s : Str) : Bool := s.all isALPHA
def allDigit (s : Str) : Bool := s.all isDIGIT
def allAlnum (s : Str) : Bool := s.all isAlphanum
def lenIn (lo hi : Nat) (s : Str) : Bool := decide (lo ≤ s.length) && decide (s.length ≤ hi)

/-- §2.2.1 a primary language subtag: `2*3ALPHA / 4ALPHA / 5*8ALPHA`. -/
def isLanguageSubtag (s : Str) : Bool := allAlpha s && lenIn 2 8 s
/-- §2.2.2 an extended language subtag: `3ALPHA`. -/
def isExtlangSubtag (s : Str) : Bool := allAlpha s && s.length == 3
/-- §2.2.3 a script subtag: `4ALPHA`. -/
def isScriptSubtag (s : Str) : Bool := allAlpha s && s.length == 4
/-- §2.2.4 a region subtag: `2ALPHA / 3DIGIT`. -/
def isRegionSubtag (s : Str) : Bool := (allAlpha s && s.length == 2) || (allDigit s && s.length == 3)
/-- §2.2.5 a variant subtag: `5*8alphanum / (DIGIT 3alphanum)` ("Variant subtags that begin
with a letter ... MUST be at least five characters long ... that begin with a digit ... at least
four characters long"). -/
def isVariantSubtag (s : Str) : Bool :=
  allAlnum s && (lenIn 5 8 s || (s.length == 4 && (s.head?.map isDIGIT == some true)))
/-- §2.2.6 a singleton: one letter or digit other than "x". -/
def isSingletonSubtag (s : Str) : Bool :=
  s.length == 1 && allAlnum s && !eqCI s (S "x")
/-- §2.2.6 rule 5: "Each extension subtag MUST be from two to eight characters long and consist
solely of letters or digits". -/
def isExtensionSubtag (s : Str) : Bool := allAlnum s && lenIn 2 8 s
/-- §2.2.7 rule 2: private use subtags "MUST consist solely of letters and digits and not exceed
eight characters in length". -/
def isPrivateSubtag (s : Str) : Bool := allAlnum s && lenIn 1 8 s

/-- Collect the extensions (§2.2.6: "All subtags following the singleton and before another
singleton are part of the extension"). -/
def parseExts : Nat → List Str → Option (List (Char × List Str) × List Str)
  | 0, _ => none
  | fuel + 1, s :: rest =>
    if isSingletonSubtag s then
      let subs := rest.takeWhile isExtensionSubtag
      if subs.isEmpty then none   -- rule 6: "Each singleton MUST be followed by at least one"
      else match parseExts fuel (rest.drop subs.length) with
        | some (es, r) => some ((s.headD ' ', subs) :: es, r)
        | none => none
    else some ([], s :: rest)
  | _ + 1, [] => some ([], [])

/-- Parse the private-use part `x-...`. -/
def parsePriv : List Str → Option (List Str)
  | [] => some []
  | x :: rest =>
    if eqCI x (S "x") && !rest.isEmpty && rest.all isPrivateSubtag then some rest else none

/-- Parse a `langtag` from its subtags; the subtag classes are recognised "solely by these
features" (length, position, content; §2.1). -/
def parseLangtag (subs : List Str) : Option LangTag :=
  match subs with
  | [] => none
  | l :: r0 =>
    if !isLanguageSubtag l then none else
    let exts := if l.length ≤ 3 then (r0.takeWhile isExtlangSubtag).take 3 else []
    let r1 := r0.drop exts.length
    let (sc, r2) := match r1 with
      | x :: r => if isScriptSubtag x then (some x, r) else (none, r1)
      | [] => (none, [])
    let (rg, r3) := match r2 with
      | x :: r => if isRegionSubtag x then (some x, r) else (none, r2)
      | [] => (none, [])
    let vs := r3.takeWhile isVariantSubtag
    let r4 := r3.drop vs.length
    match parseExts (r4.length + 1) r4 with
    | none => none
    | some (es, r5) =>
      match parsePriv r5 with
      | none => none
      | some pv =>
        some { language := l, extlang := exts, script := sc, region := rg, variants := vs,
               extensions := es, privateuse := pv }

/-- Parse a tag (§2.1): grandfathered tags first (their meaning "is defined by their
registration", even for the regular ones that also match `langtag`), then a private-use tag,
then `langtag`. -/
def parseTag (s : Str) : Option Tag :=
  if isGrandfathered s then some (.grandfathered s)
  else
    let subs := splitOn '-' s
    if subs.any (fun x => x.isEmpty || decide (8 < x.length) || !allAlnum x) then none
    else match subs with
      | x :: rest =>
        if eqCI x (S "x") then
          (if !rest.isEmpty && rest.all isPrivateSubtag then some (.privateUse rest) else none)
        else (parseLangtag subs).map .normal
      | [] => none

/-- Write a `langtag` back as a string. -/
def LangTag.subtags (t : LangTag) : List Str :=
  [t.language] ++ t.extlang ++ t.script.toList ++ t.region.toList ++ t.variants ++
    t.extensions.flatMap (fun (c, xs) => [c] :: xs) ++
    (if t.privateuse.isEmpty then [] else S "x" :: t.privateuse)

def Tag.render : Tag → Str
  | .normal t => joinWith '-' t.subtags
  | .privateUse xs => joinWith '-' (S "x" :: xs)
  | .grandfathered s => s

/-! ## §2.1.1 Formatting of language tags -/

/-- §2.1.1: "All subtags, including extension and private use subtags, use lowercase letters
with two exceptions: two-letter and four-letter subtags that neither appear at the start of the
tag nor occur after singletons.  Such two-letter subtags are all uppercase ... and four-letter
subtags are titlecase". -/
def formatSubtags : Bool → Bool → List Str → List Str
  | _, _, [] => []
  | first, afterSingleton, x :: rest =>
    let x' :=
      if first || afterSingleton then lowerS x
      else if x.length == 2 then upperS x
      else if x.length == 4 then (match lowerS x with | c :: r => upperC c :: r | [] => [])
      else lowerS x
    x' :: formatSubtags false (afterSingleton || x.length == 1) rest

def formatCase (s : Str) : Str := joinWith '-' (formatSubtags true false (splitOn '-' s))

/-! ## Rules of §2.2 that need no registry -/

/-- No two equal elements (case-insensitively). -/
def noDupCI : List Str → Bool
  | [] => true
  | x :: xs => !xs.any (eqCI x) && noDupCI xs

/-- §2.2.5 rule 5: "The same variant subtag MUST NOT be used more than once within a language
tag"; §2.2.6 rule 3: "Each singleton subtag MUST appear at most one time in each tag (other than
as a private use subtag)". -/
def noDuplicates : Tag → Bool
  | .normal t => noDupCI t.variants && noDupCI (t.extensions.map (fun (c, _) => [c]))
  | _ => true

/-- §2.2.1 rule 3: "The subtags in the range 'qaa' through 'qtz' are reserved for private
use". -/
def isPrivateLanguage (s : Str) : Bool :=
  match lowerS s with
  | ['q', b, c] => decide ('a'.toNat ≤ b.toNat) && decide (b.toNat ≤ 't'.toNat) && isALPHA c
  | _ => false
/-- §2.2.3 rule 3: "The script subtags 'Qaaa' through 'Qabx' are reserved for private use". -/
def isPrivateScript (s : Str) : Bool :=
  match lowerS s with
  | ['q', 'a', c, d] =>
    (c == 'a' && isALPHA d) || (c == 'b' && isALPHA d && decide (d.toNat ≤ 'x'.toNat))
  | _ => false
/-- §2.2.4 rule 3: "The region subtags 'AA', 'QM'-'QZ', 'XA'-'XZ', and 'ZZ' are reserved for
private use". -/
def isPrivateRegion (s : Str) : Bool :=
  match upperS s with
  | ['A', 'A'] => true
  | ['Z', 'Z'] => true
  | ['Q', c] => decide ('M'.toNat ≤ c.toNat) && decide (c.toNat ≤ 'Z'.toNat)
  | ['X', c] => decide ('A'.toNat ≤ c.toNat) && decide (c.toNat ≤ 'Z'.toNat)
  | _ => false

/-! ## §4.4 Length considerations -/

/-- §4.4.1 Figure 7: "language = 8 ... script = 5 ... region = 4 ... variant1 = 9 ... variant2
= 9 ... total = 35 characters"; "a registered primary language subtag of the maximum length of
8 characters is now longer than the longest language-extlang combination" (which "requires 7
characters": 3 + 1 + 3). -/
theorem figure_7 : 8 + 5 + 4 + 9 + 9 = 35 ∧ 3 + 1 + 3 < 8 := by decide

/-- §4.4.2: "progressively removing subtags along with their preceding "-" from the right side
of the language tag ... If the resulting tag ends with a single-character subtag, that subtag
and its preceding "-" MUST also be removed." One step. -/
def truncStep (s : Str) : Str :=
  let subs := (splitOn '-' s).dropLast
  let subs' := if subs.getLast?.map List.length == some 1 then subs.dropLast else subs
  joinWith '-' subs'

/-- §4.4.2: truncate "until the tag is short enough for the given buffer". -/
def truncateTo (limit : Nat) : Nat → Str → Str
  | 0, s => s
  | fuel + 1, s => if s.length ≤ limit then s else truncateTo limit fuel (truncStep s)

def truncate (limit : Nat) (s : Str) : Str := truncateTo limit (s.length + 1) s

/-- The successive truncations of Figure 8. -/
def truncChain : Nat → Str → List Str
  | 0, _ => []
  | fuel + 1, s => if (splitOn '-' s).length ≤ 1 then [] else truncStep s :: truncChain fuel (truncStep s)

/-- §4.4.2 Figure 8: "Tag to truncate: zh-Latn-CN-variant1-a-extend1-x-wadegile-private1 1.
zh-Latn-CN-variant1-a-extend1-x-wadegile 2. zh-Latn-CN-variant1-a-extend1 3. zh-Latn-CN-variant1
4. zh-Latn-CN 5. zh-Latn 6. zh". -/
theorem figure_8 :
    truncChain 20 (S "zh-Latn-CN-variant1-a-extend1-x-wadegile-private1") =
      [S "zh-Latn-CN-variant1-a-extend1-x-wadegile", S "zh-Latn-CN-variant1-a-extend1",
       S "zh-Latn-CN-variant1", S "zh-Latn-CN", S "zh-Latn", S "zh"] := by decide +kernel

/-- Truncation to a buffer: the longest prefix in the chain that fits. -/
theorem truncate_examples :
    truncate 35 (S "zh-Latn-CN-variant1-a-extend1-x-wadegile-private1") =
      S "zh-Latn-CN-variant1-a-extend1" ∧
    truncate 12 (S "zh-Latn-CN-variant1-a-extend1-x-wadegile-private1") = S "zh-Latn-CN" := by
  decide +kernel

/-! ## §4.5 step 1: ordering of extensions -/

/-- Insert by case-insensitive ASCII order of the singleton (stable). -/
def insertExt (e : Char × List Str) : List (Char × List Str) → List (Char × List Str)
  | [] => [e]
  | f :: fs => if decide ((lowerC f.1).toNat ≤ (lowerC e.1).toNat) then f :: insertExt e fs else e :: f :: fs

def sortExts : List (Char × List Str) → List (Char × List Str)
  | [] => []
  | e :: es => insertExt e (sortExts es)

/-- §4.5 step 1: "Extension sequences are ordered into case-insensitive ASCII order by singleton
subtag." -/
def orderExtensions : Tag → Tag
  | .normal t => .normal { t with extensions := sortExts t.extensions }
  | t => t

/-! ## Checks -/

/-- Appendix A: the well-formed examples (all listed tags except the three "invalid" ones). -/
def appendixAValid : List String :=
  ["de", "fr", "ja", "i-enochian", "zh-Hant", "zh-Hans", "sr-Cyrl", "sr-Latn", "zh-cmn-Hans-CN",
   "cmn-Hans-CN", "zh-yue-HK", "yue-HK", "zh-Hans-CN", "sr-Latn-RS", "sl-rozaj", "sl-rozaj-biske",
   "sl-nedis", "de-CH-1901", "sl-IT-nedis", "hy-Latn-IT-arevela", "de-DE", "en-US", "es-419",
   "de-CH-x-phonebk", "az-Arab-x-AZE-derbend", "x-whatever", "qaa-Qaaa-QM-x-southern", "de-Qaaa",
   "sr-Latn-QM", "sr-Qaaa-RS", "en-US-u-islamcal", "zh-CN-a-myext-x-private",
   "en-a-myext-b-another"]

theorem appendix_A_wellformed : appendixAValid.all (fun s => wellFormed (S s)) = true := by
  decide +kernel

/-- The structured parse succeeds exactly on the well-formed examples and renders them back. -/
theorem appendix_A_parse :
    appendixAValid.all (fun s => match parseTag (S s) with
      | some t => t.render == S s | none => false) = true := by decide +kernel

/-- Appendix A "Some Invalid Tags": "de-419-DE (two region tags)" and "a-DE (use of a
single-character subtag in primary position)" are not even well-formed; "ar-a-aaa-b-bbb-a-ccc
(two extensions with same single-letter prefix)" is well-formed but repeats a singleton. -/
theorem appendix_A_invalid :
    wellFormed (S "de-419-DE") = false ∧ wellFormed (S "a-DE") = false ∧
    wellFormed (S "ar-a-aaa-b-bbb-a-ccc") = true ∧
    ((parseTag (S "ar-a-aaa-b-bbb-a-ccc")).map noDuplicates) = some false ∧
    parseTag (S "de-419-DE") = none ∧ parseTag (S "a-DE") = none := by decide +kernel

/-- All 26 grandfathered tags are well-formed (case-insensitively: "the tag "I-AMI" is
considered equivalent to that value "i-ami" in the 'irregular' production"); the 9 regular ones
also match `langtag`, the 17 irregular ones do not. -/
theorem grandfathered_examples :
    (irregularTags ++ regularTags).all (fun g => wellFormed (S g)) = true ∧
    regularTags.all (fun g => accepts langtag (S g)) = true ∧
    irregularTags.all (fun g => !accepts langtag (S g)) = true ∧
    wellFormed (S "I-AMI") = true := by decide +kernel

/-- §2.2.6 examples: ""a-value" is not a well-formed language tag, while "de-a-value" is";
"en-a-bbb-a-ccc" repeats 'a'; "en-a-bbb-x-a-ccc" does not; "tlh-a-b-foo" is invalid (here: not
well-formed, 'a' is not followed by an extension subtag); the 'r' extension example. -/
theorem extension_examples :
    wellFormed (S "a-value") = false ∧ wellFormed (S "de-a-value") = true ∧
    (parseTag (S "en-a-bbb-a-ccc")).map noDuplicates = some false ∧
    (parseTag (S "en-a-bbb-x-a-ccc")).map noDuplicates = some true ∧
    wellFormed (S "tlh-a-b-foo") = false ∧
    wellFormed (S "en-Latn-GB-boont-r-extended-sequence-x-private") = true ∧
    wellFormed (S "x-a-value") = true := by decide +kernel

/-- The script subtag of a tag, if any. -/
def scriptOf : Tag → Option Str
  | .normal l => l.script
  | _ => none

/-- The extlang subtags of a tag. -/
def extlangOf : Tag → List Str
  | .normal l => l.extlang
  | _ => []

/-- The region subtag of a tag, if any. -/
def regionOf : Tag → Option Str
  | .normal l => l.region
  | _ => none

/-- §2.2.5: ""de-DE-1901-1901" is not valid" (well-formed, duplicate variant); variants
starting with a digit need four characters, with a letter five. -/
theorem variant_examples :
    wellFormed (S "de-DE-1901-1901") = true ∧
    (parseTag (S "de-DE-1901-1901")).map noDuplicates = some false ∧
    wellFormed (S "de-1901") = true ∧ wellFormed (S "de-abcd") = true ∧
    (parseTag (S "de-abcd")).map scriptOf = some (some (S "abcd")) ∧
    wellFormed (S "de-DE-abcd") = false := by decide +kernel

/-- §2.2.1, §2.2.7, §2.2.2 examples: "x-fr-CH", "enochian-AQ", "en-x-US", "zh-gan", and the
reserved second and third extlang positions are well-formed. -/
theorem subtag_examples :
    wellFormed (S "x-fr-CH") = true ∧ wellFormed (S "enochian-AQ") = true ∧
    wellFormed (S "en-x-US") = true ∧ wellFormed (S "zh-gan") = true ∧
    wellFormed (S "zh-gan-yue-cmn") = true ∧ wellFormed (S "zh-gan-yue-cmn-wuu") = false ∧
    (parseTag (S "zh-yue-HK")).map extlangOf = some [S "yue"] ∧
    (parseTag (S "zh-yue-HK")).map regionOf = some (some (S "HK")) := by decide +kernel

/-- §2.1.1: ""mn-Cyrl-MN" is not distinct from "MN-cYRL-mn" or "mN-cYrL-Mn""; the convention
gives "en-CA-x-ca", "sgn-BE-FR", "az-Latn-x-latn". -/
theorem case_examples :
    formatCase (S "MN-cYRL-mn") = S "mn-Cyrl-MN" ∧ formatCase (S "mN-cYrL-Mn") = S "mn-Cyrl-MN" ∧
    formatCase (S "EN-ca-X-CA") = S "en-CA-x-ca" ∧ formatCase (S "SGN-be-fr") = S "sgn-BE-FR" ∧
    formatCase (S "az-latn-x-LATN") = S "az-Latn-x-latn" := by decide +kernel

/-- §2.2.9: tags well-formed under RFC 3066 but not under this document ("only invalid or
illegal tags were well-formed under the earlier definition but no longer are"); every
Appendix A tag and every grandfathered tag matches the RFC 3066 syntax. -/
theorem rfc3066_examples :
    accepts «obs-language-tag» (S "en-a") = true ∧ wellFormed (S "en-a") = false ∧
    (appendixAValid ++ irregularTags ++ regularTags).all
      (fun s => accepts «obs-language-tag» (S s)) = true := by decide +kernel

/-- §2.2.1-§2.2.4, §4.6: private-use subtags. -/
theorem private_use_examples :
    isPrivateLanguage (S "qaa") = true ∧ isPrivateLanguage (S "qtz") = true ∧
    isPrivateLanguage (S "qua") = false ∧ isPrivateScript (S "Qaaa") = true ∧
    isPrivateScript (S "Qabx") = true ∧ isPrivateScript (S "Qaby") = false ∧
    isPrivateRegion (S "AA") = true ∧ isPrivateRegion (S "QM") = true ∧
    isPrivateRegion (S "XQ") = true ∧ isPrivateRegion (S "QL") = false ∧
    isPrivateRegion (S "ZZ") = true := by decide +kernel

/-- §4.5 Example: ""en-b-ccc-bbb-a-aaa-X-xyz" is well-formed ... but not in canonical form (the
extensions are not in alphabetical order)"; step 1 gives "en-a-aaa-b-ccc-bbb-x-xyz" ("The
language tag "en-a-aaa-b-ccc-bbb-x-xyz" is in canonical form"); the private-use singleton is
rendered in lower case, which carries no meaning (§2.1.1). -/
theorem example_4_5_extensions :
    ((parseTag (S "en-b-ccc-bbb-a-aaa-X-xyz")).map (fun t => (orderExtensions t).render)) =
      some (S "en-a-aaa-b-ccc-bbb-x-xyz") ∧
    ((parseTag (S "en-a-aaa-b-ccc-bbb-x-xyz")).map (fun t => (orderExtensions t).render)) =
      some (S "en-a-aaa-b-ccc-bbb-x-xyz") := by decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
