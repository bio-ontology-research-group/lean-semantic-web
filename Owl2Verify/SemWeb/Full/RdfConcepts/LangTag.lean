import Owl2Verify.SemWeb.Full.RdfConcepts.Abnf

/-!
  Owl2Verify.SemWeb.Full.RdfConcepts.LangTag

  RDF 1.1 Concepts section 3.3: "The language tag MUST be well-formed according to section
  2.2.9 of [BCP47]."  BCP 47 (RFC 5646, September 2009) section 2.2.9: "A tag is considered
  'well-formed' if it conforms to the ABNF (Section 2.1)."  This file transcribes every
  production of Figure 1 ("Language Tag ABNF") of RFC 5646 section 2.1 and checks it on the
  examples of Appendix A.  Validity (registry membership, duplicate variants or singletons)
  is not required by RDF and is not modelled.
-/

namespace Owl2Verify.SemWeb.Full.RdfConcepts.LangTag

open Abnf

/-- `alphanum = (ALPHA / DIGIT)` -/
def alphanum : Rx := .cls [(0x41, 0x5A), (0x61, 0x7A), (0x30, 0x39)]

/-- `extlang = 3ALPHA *2("-" 3ALPHA)` -/
def extlang : Rx := seqs [exactly 3 ALPHA, .rep 0 (some 2) (seqs [chr '-', exactly 3 ALPHA])]

/-- `language = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA` -/
def language : Rx :=
  alts [seqs [.rep 2 (some 3) ALPHA, opt (seqs [chr '-', extlang])],
        exactly 4 ALPHA,
        .rep 5 (some 8) ALPHA]

/-- `script = 4ALPHA` -/
def script : Rx := exactly 4 ALPHA

/-- `region = 2ALPHA / 3DIGIT` -/
def region : Rx := alts [exactly 2 ALPHA, exactly 3 DIGIT]

/-- `variant = 5*8alphanum / (DIGIT 3alphanum)` -/
def variant : Rx := alts [.rep 5 (some 8) alphanum, seqs [DIGIT, exactly 3 alphanum]]

/-- `singleton = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A` (every alphanumeric except
    "x"/"X") -/
def singleton : Rx := .cls [(0x30, 0x39), (0x41, 0x57), (0x59, 0x5A), (0x61, 0x77), (0x79, 0x7A)]

/-- `extension = singleton 1*("-" (2*8alphanum))` -/
def extension : Rx := seqs [singleton, plus (seqs [chr '-', .rep 2 (some 8) alphanum])]

/-- `privateuse = "x" 1*("-" (1*8alphanum))` -/
def privateuse : Rx := seqs [str "x", plus (seqs [chr '-', .rep 1 (some 8) alphanum])]

/-- `irregular`: the 17 irregular grandfathered tags. -/
def irregularTags : List String :=
  ["en-GB-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
   "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-BE-FR", "sgn-BE-NL",
   "sgn-CH-DE"]

/-- `regular`: the 9 regular grandfathered tags. -/
def regularTags : List String :=
  ["art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka", "zh-min",
   "zh-min-nan", "zh-xiang"]

def irregular : Rx := alts (irregularTags.map str)
def regular : Rx := alts (regularTags.map str)

/-- `grandfathered = irregular / regular` -/
def grandfathered : Rx := alts [irregular, regular]

/-- `langtag = language ["-" script] ["-" region] *("-" variant) *("-" extension)
    ["-" privateuse]` -/
def langtag : Rx :=
  seqs [language,
        opt (seqs [chr '-', script]),
        opt (seqs [chr '-', region]),
        star (seqs [chr '-', variant]),
        star (seqs [chr '-', extension]),
        opt (seqs [chr '-', privateuse])]

/-- `Language-Tag = langtag / privateuse / grandfathered` -/
def LanguageTag : Rx := alts [langtag, privateuse, grandfathered]

/-- BCP 47 section 2.2.9: "well-formed" = conforms to the ABNF of section 2.1. -/
def wellFormed (s : String) : Bool := accepts LanguageTag s

/-! ## Checks: RFC 5646 Appendix A -/

/-- The example tags of Appendix A outside "Some Invalid Tags". -/
def appendixAValid : List String :=
  ["de", "fr", "ja", "i-enochian", "zh-Hant", "zh-Hans", "sr-Cyrl", "sr-Latn",
   "zh-cmn-Hans-CN", "cmn-Hans-CN", "zh-yue-HK", "yue-HK", "zh-Hans-CN", "sr-Latn-RS",
   "sl-rozaj", "sl-rozaj-biske", "sl-nedis", "de-CH-1901", "sl-IT-nedis",
   "hy-Latn-IT-arevela", "de-DE", "en-US", "es-419", "de-CH-x-phonebk",
   "az-Arab-x-AZE-derbend", "x-whatever", "qaa-Qaaa-QM-x-southern", "de-Qaaa", "sr-Latn-QM",
   "sr-Qaaa-RS", "en-US-u-islamcal", "zh-CN-a-myext-x-private", "en-a-myext-b-another"]

/-- Every example tag of Appendix A outside "Some Invalid Tags" is well-formed (in groups of
    four, to keep each kernel check small). -/
theorem appendixA_wellFormed_1 :
    wellFormed "de" = true ∧
    wellFormed "fr" = true ∧
    wellFormed "ja" = true ∧
    wellFormed "i-enochian" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_2 :
    wellFormed "zh-Hant" = true ∧
    wellFormed "zh-Hans" = true ∧
    wellFormed "sr-Cyrl" = true ∧
    wellFormed "sr-Latn" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_3 :
    wellFormed "zh-cmn-Hans-CN" = true ∧
    wellFormed "cmn-Hans-CN" = true ∧
    wellFormed "zh-yue-HK" = true ∧
    wellFormed "yue-HK" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_4 :
    wellFormed "zh-Hans-CN" = true ∧
    wellFormed "sr-Latn-RS" = true ∧
    wellFormed "sl-rozaj" = true ∧
    wellFormed "sl-rozaj-biske" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_5 :
    wellFormed "sl-nedis" = true ∧
    wellFormed "de-CH-1901" = true ∧
    wellFormed "sl-IT-nedis" = true ∧
    wellFormed "hy-Latn-IT-arevela" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_6 :
    wellFormed "de-DE" = true ∧
    wellFormed "en-US" = true ∧
    wellFormed "es-419" = true ∧
    wellFormed "de-CH-x-phonebk" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_7 :
    wellFormed "az-Arab-x-AZE-derbend" = true ∧
    wellFormed "x-whatever" = true ∧
    wellFormed "qaa-Qaaa-QM-x-southern" = true ∧
    wellFormed "de-Qaaa" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_8 :
    wellFormed "sr-Latn-QM" = true ∧
    wellFormed "sr-Qaaa-RS" = true ∧
    wellFormed "en-US-u-islamcal" = true ∧
    wellFormed "zh-CN-a-myext-x-private" = true := by
  and_intros <;> decide +kernel

theorem appendixA_wellFormed_9 :
    wellFormed "en-a-myext-b-another" = true := by
  and_intros <;> decide +kernel

/-- Appendix A "Some Invalid Tags": `de-419-DE` (two region tags) and `a-DE` (single
    character primary subtag) are not even well-formed; `ar-a-aaa-b-bbb-a-ccc` (duplicate
    singleton) is well-formed but not valid (validity is not checked by RDF). -/
theorem appendixA_invalid :
    wellFormed "de-419-DE" = false ∧ wellFormed "a-DE" = false ∧
    wellFormed "ar-a-aaa-b-bbb-a-ccc" = true := by and_intros <;> decide +kernel

/-- RDF 1.1 Concepts 3.3: "a non-empty language tag": the empty string is not well-formed
    anyway; tags are case-insensitive in the grammar (`FR` like `fr`); whitespace and
    subtags longer than eight characters are not allowed (section 2.1). -/
theorem langTag_misc :
    wellFormed "" = false ∧ wellFormed "FR" = true ∧ wellFormed "EN-gb-OED" = true ∧
    wellFormed "en US" = false ∧ wellFormed "de-abcdefghi" = false ∧
    wellFormed "de-1901" = true ∧ wellFormed "de-19" = false := by and_intros <;> decide +kernel

end Owl2Verify.SemWeb.Full.RdfConcepts.LangTag
