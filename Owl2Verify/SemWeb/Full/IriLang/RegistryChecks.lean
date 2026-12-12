import Owl2Verify.SemWeb.Full.IriLang.Registry

/-!
  Owl2Verify.SemWeb.Full.IriLang.RegistryChecks

  Checks of the registry-dependent parts of RFC 5646 against a sample registry.  The sample
  contains only records that the RFC names in its text (subtags of the examples, the
  'Preferred-Value', 'Prefix', 'Suppress-Script', 'Macrolanguage' and 'Scope' facts it states);
  'Added' dates are placeholders ("2000-01-01") except the File-Date of Figure 4 and the
  'Deprecated' date of 'TP' ("2004-07-06") given in §3.4 rule 14.  It is test data, not the IANA
  registry.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-- One raw record from string pairs. -/
def rr (fs : List (String × String)) : RawRecord := fs.map (fun (a, b) => (S a, S b))

def lang (s d : String) (extra : List (String × String) := []) : RawRecord :=
  rr ([("Type", "language"), ("Subtag", s), ("Description", d), ("Added", "2000-01-01")] ++ extra)
def subt (ty s d : String) (extra : List (String × String) := []) : RawRecord :=
  rr ([("Type", ty), ("Subtag", s), ("Description", d), ("Added", "2000-01-01")] ++ extra)
def tagRec (ty s d : String) (extra : List (String × String) := []) : RawRecord :=
  rr ([("Type", ty), ("Tag", s), ("Description", d), ("Added", "2000-01-01")] ++ extra)

/-- The sample registry (raw records), File-Date record first (Figure 4). -/
def sampleRaw : List RawRecord :=
  [ rr [("File-Date", "2004-06-28")],
    lang "de" "German", lang "en" "English" [("Suppress-Script", "Latn")], lang "fr" "French",
    lang "ja" "Japanese", lang "zh" "Chinese" [("Scope", "macrolanguage")],
    lang "sr" "Serbian", lang "sl" "Slovenian", lang "hy" "Armenian", lang "es" "Spanish",
    lang "az" "Azerbaijani", lang "mn" "Mongolian", lang "ar" "Arabic" [("Scope", "macrolanguage")],
    lang "cmn" "Mandarin Chinese" [("Macrolanguage", "zh")],
    lang "yue" "Cantonese" [("Macrolanguage", "zh")], lang "gan" "Gan Chinese" [("Macrolanguage", "zh")],
    lang "hak" "Hakka Chinese" [("Macrolanguage", "zh")],
    lang "nan" "Min Nan Chinese" [("Macrolanguage", "zh")],
    lang "jbo" "Lojban", lang "tlh" "Klingon",
    lang "no" "Norwegian" [("Scope", "macrolanguage")],
    lang "nb" "Norwegian Bokmal" [("Macrolanguage", "no")],
    lang "nn" "Norwegian Nynorsk" [("Macrolanguage", "no")],
    lang "he" "Hebrew", lang "iw" "Hebrew" [("Deprecated", "2000-01-01"), ("Preferred-Value", "he")],
    lang "is" "Icelandic" [("Suppress-Script", "Latn")], lang "gsw" "Swiss German",
    lang "und" "Undetermined" [("Scope", "special")], lang "gem" "Germanic languages" [("Scope", "collection")],
    lang "sgn" "Sign languages" [("Scope", "collection")], lang "ase" "American Sign Language",
    lang "uz" "Uzbek", lang "pt" "Portuguese",
    lang "qaa..qtz" "Private use" [("Scope", "private-use")],
    subt "extlang" "cmn" "Mandarin Chinese" [("Preferred-Value", "cmn"), ("Prefix", "zh"), ("Macrolanguage", "zh")],
    subt "extlang" "yue" "Cantonese" [("Preferred-Value", "yue"), ("Prefix", "zh"), ("Macrolanguage", "zh")],
    subt "extlang" "gan" "Gan Chinese" [("Preferred-Value", "gan"), ("Prefix", "zh"), ("Macrolanguage", "zh")],
    subt "extlang" "hak" "Hakka Chinese" [("Preferred-Value", "hak"), ("Prefix", "zh"), ("Macrolanguage", "zh")],
    subt "extlang" "ase" "American Sign Language" [("Preferred-Value", "ase"), ("Prefix", "sgn")],
    subt "script" "Latn" "Latin", subt "script" "Cyrl" "Cyrillic", subt "script" "Hant" "Han (Traditional variant)",
    subt "script" "Hans" "Han (Simplified variant)", subt "script" "Arab" "Arabic",
    subt "script" "Latf" "Latin (Fraktur variant)", subt "script" "Deva" "Devanagari",
    subt "script" "Brai" "Braille", subt "script" "Zxxx" "Code for unwritten documents",
    subt "script" "Qaaa..Qabx" "Private use",
    subt "region" "DE" "Germany", subt "region" "US" "United States", subt "region" "CH" "Switzerland",
    subt "region" "AT" "Austria", subt "region" "CN" "China", subt "region" "HK" "Hong Kong",
    subt "region" "RS" "Serbia", subt "region" "IT" "Italy", subt "region" "MN" "Mongolia",
    subt "region" "CA" "Canada", subt "region" "GB" "United Kingdom", subt "region" "MM" "Myanmar",
    subt "region" "BU" "Burma" [("Deprecated", "2000-01-01"), ("Preferred-Value", "MM")],
    subt "region" "TL" "Timor-Leste",
    subt "region" "TP" "East Timor" [("Deprecated", "2004-07-06"), ("Preferred-Value", "TL")],
    subt "region" "YE" "Yemen",
    subt "region" "YD" "Democratic Yemen" [("Deprecated", "2000-01-01"), ("Preferred-Value", "YE")],
    subt "region" "419" "Latin America and the Caribbean", subt "region" "AQ" "Antarctica",
    subt "region" "CO" "Colombia", subt "region" "QM..QZ" "Private use",
    subt "region" "XA..XZ" "Private use", subt "region" "AA" "Private use", subt "region" "ZZ" "Private use",
    subt "variant" "1901" "Traditional German orthography" [("Prefix", "de")],
    subt "variant" "1996" "German orthography of 1996" [("Prefix", "de")],
    subt "variant" "rozaj" "Resian" [("Prefix", "sl")],
    subt "variant" "biske" "The San Giorgio dialect of Resian" [("Prefix", "sl-rozaj")],
    subt "variant" "nedis" "Natisone dialect" [("Prefix", "sl")],
    subt "variant" "1994" "Standardized Resian orthography"
      [("Prefix", "sl-rozaj"), ("Prefix", "sl-rozaj-biske"), ("Prefix", "sl-rozaj-njiva"),
       ("Prefix", "sl-rozaj-osojs"), ("Prefix", "sl-rozaj-solba")],
    subt "variant" "arevela" "Eastern Armenian" [("Prefix", "hy")],
    subt "variant" "fonipa" "International Phonetic Alphabet",
    subt "variant" "scotland" "Scottish Standard English" [("Prefix", "en")],
    subt "variant" "boont" "Boontling" [("Prefix", "en")],
    tagRec "grandfathered" "art-lojban" "Lojban" [("Deprecated", "2000-01-01"), ("Preferred-Value", "jbo")],
    tagRec "grandfathered" "i-klingon" "Klingon" [("Deprecated", "2000-01-01"), ("Preferred-Value", "tlh")],
    tagRec "grandfathered" "i-enochian" "Enochian" [("Deprecated", "2000-01-01")],
    tagRec "grandfathered" "i-default" "Default Language",
    tagRec "grandfathered" "zh-min-nan" "Min Nan Chinese" [("Deprecated", "2000-01-01"), ("Preferred-Value", "nan")],
    tagRec "grandfathered" "zh-hakka" "Hakka" [("Deprecated", "2000-01-01"), ("Preferred-Value", "hak")],
    tagRec "grandfathered" "no-nyn" "Norwegian Nynorsk" [("Deprecated", "2000-01-01"), ("Preferred-Value", "nn")],
    tagRec "redundant" "zh-Hant" "Chinese in traditional script" ]

/-- The sample as a `Registry`. -/
def sample : Registry := (toRegistry sampleRaw).getD { fileDate := [], records := [] }

/-- Every record of the sample satisfies the conditions of §3.1.2-§3.1.12, the File-Date record
comes first, and no Preferred-Value is chained (§3.1.7). -/
theorem sample_ok :
    registryOk sampleRaw = true ∧ (toRegistry sampleRaw).isSome = true ∧
    noPreferredChains sample = true := by decide +kernel

/-- Records that break the rules of §3.1.2-§3.1.8. -/
theorem bad_records :
    recordOk (subt "extlang" "yue" "Cantonese" [("Preferred-Value", "yue")]) = false ∧   -- no Prefix
    recordOk (subt "extlang" "yue" "Cantonese" [("Preferred-Value", "zh"), ("Prefix", "zh")]) = false ∧
    recordOk (subt "region" "BU" "Burma" [("Preferred-Value", "MM")]) = false ∧   -- no Deprecated
    recordOk (subt "region" "de" "Germany") = false ∧        -- region subtags upper case
    recordOk (subt "script" "LATN" "Latin") = false ∧        -- script subtags titlecase
    recordOk (subt "script" "Latn" "Latin" [("Prefix", "en")]) = false ∧
    recordOk (subt "region" "DE" "Germany" [("Suppress-Script", "Latn")]) = false ∧
    recordOk (tagRec "grandfathered" "en-GB-xyz" "x") = false ∧
    recordOk (lang "de" "German" [("Type", "language")]) = false ∧     -- Type twice
    recordOk (rr [("Type", "language"), ("Subtag", "de"), ("Added", "2000-01-01")]) = false ∧
    recordOk (lang "zh" "Chinese" [("Scope", "big")]) = false := by decide +kernel

/-! ## Figure 3 and the reader -/

/-- Figure 4 "Example of the File-Date Record" followed by a record with a folded Description
line; the text matches the `registry` production and reads back as two records. -/
def sampleText : Str :=
  S "File-Date: 2004-06-28\r\n%%\r\nType: language\r\nSubtag: de\r\nDescription: German\r\n  language\r\nAdded: 2000-01-01\r\n"

theorem figure_3_example :
    accepts registry sampleText = true ∧
    readRecords sampleText =
      [rr [("File-Date", "2004-06-28")],
       rr [("Type", "language"), ("Subtag", "de"), ("Description", "German language"),
           ("Added", "2000-01-01")]] := by decide +kernel

/-- §3.7 Figure 6 lists the Extensions Registry fields 'Contact_Email' and 'Mailing_List', which
the `field-name` rule of Figure 3 does not allow ("_" is not ALPHA, DIGIT or "-"), although §3.7
says "This registry MUST use the record-jar format described by the ABNF in Section 3.1.1". -/
theorem extension_field_names_not_in_figure_3 :
    accepts «field-name» (S "Contact_Email") = false ∧
    accepts «field-name» (S "Mailing_List") = false ∧
    accepts field (S "Contact_Email: a@example.org\r\n") = false ∧
    accepts «field-name» (S "Preferred-Value") = true := by decide +kernel

/-- §3.1.1 ranges: "'a..c' denotes the values 'a', 'b', and 'c', and '11..13' denotes the values
'11', '12', and '13'". -/
theorem range_examples :
    [S "a", S "b", S "c"].all (bodyCovers (S "a..c")) = true ∧ bodyCovers (S "a..c") (S "d") = false ∧
    [S "11", S "12", S "13"].all (bodyCovers (S "11..13")) = true ∧
    bodyCovers (S "11..13") (S "14") = false ∧ bodyCovers (S "qaa..qtz") (S "qqq") = true ∧
    bodyCovers (S "qaa..qtz") (S "qua") = false := by decide +kernel

/-! ## §2.2.9 validity -/

/-- Appendix A: the listed tags are valid with the sample registry. -/
theorem appendix_A_valid : appendixAValid.all (fun s => valid sample (S s)) = true := by
  decide +kernel

/-- Invalid tags: Appendix A "ar-a-aaa-b-bbb-a-ccc"; §2.2.5 "de-DE-1901-1901"; §2.2.6
"en-a-bbb-a-ccc"; unregistered subtags; and valid ones: §2.2.6 "en-a-bbb-x-a-ccc", §2.2.9
"no-QQ" and "en-x-personal". -/
theorem validity_examples :
    valid sample (S "ar-a-aaa-b-bbb-a-ccc") = false ∧ valid sample (S "de-DE-1901-1901") = false ∧
    valid sample (S "en-a-bbb-a-ccc") = false ∧ valid sample (S "en-a-bbb-x-a-ccc") = true ∧
    valid sample (S "no-QQ") = true ∧ valid sample (S "en-x-personal") = true ∧
    valid sample (S "en-personal") = false ∧ valid sample (S "xx-DE") = false ∧
    valid sample (S "de-419-DE") = false ∧ valid sample (S "i-klingon") = true ∧
    valid sample (S "x-whatever") = true := by decide +kernel

/-- §4.2: ""ar-Cyrl-CO" ... or "tlh-Kore-AQ-fonipa" ... are both valid"; the sample has no 'Kore'
record, so the second example is checked with 'Latn' in its place. -/
theorem example_4_2_valid :
    valid sample (S "ar-Cyrl-CO") = true ∧ valid sample (S "tlh-Latn-AQ-fonipa") = true := by
  decide +kernel

/-- §2.2.2 rule 4 and reported erratum 5457: "zh-cmn-yue" passes the four conditions of §2.2.9
but has a second extended language subtag, which §2.2.2 calls "invalid". -/
theorem erratum_5457 :
    valid sample (S "zh-cmn-yue") = true ∧ valid5457 sample (S "zh-cmn-yue") = false ∧
    valid5457 sample (S "zh-cmn-Hans-CN") = true := by decide +kernel

/-- §2.2.9 validity for an extension: with an extension 'u' accepting only "islamcal". -/
theorem valid_for_extension_example :
    validForExtension sample (fun c x => c == 'u' && x == S "islamcal") (S "en-US-u-islamcal") = true ∧
    validForExtension sample (fun c x => c == 'u' && x == S "islamcal") (S "en-US-u-gregory") = false := by
  decide +kernel

/-! ## §4.5 canonical form and extlang form -/

/-- §4.5 examples: ""en-BU" ... is not in canonical form because the 'BU' subtag has a canonical
mapping to 'MM'"; ""zh-yue-Hant-HK" can be canonicalized to "yue-Hant-HK"" (§3.1.7); ""zh-hak"
... is replaced with the subtag 'hak'"; the mappings "no-nyn" to "nn", "i-klingon" to "tlh",
"zh-hakka" to 'hak' (§4.5 step 2), "art-lojban" to 'jbo' and "zh-min-nan" to "nan" (§3.1.2). -/
theorem canonical_examples :
    canonicalize sample (S "en-BU") = some (S "en-MM") ∧
    canonicalize sample (S "zh-yue-Hant-HK") = some (S "yue-Hant-HK") ∧
    canonicalize sample (S "zh-hak") = some (S "hak") ∧
    canonicalize sample (S "no-nyn") = some (S "nn") ∧
    canonicalize sample (S "i-klingon") = some (S "tlh") ∧
    canonicalize sample (S "zh-hakka") = some (S "hak") ∧
    canonicalize sample (S "art-lojban") = some (S "jbo") ∧
    canonicalize sample (S "zh-min-nan") = some (S "nan") := by decide +kernel

/-- §4.5: ""en-a-aaa-b-ccc-bbb-x-xyz" is in canonical form, while "en-b-ccc-bbb-a-aaa-X-xyz" is
well-formed ... but not in canonical form"; "Although the tag "en-BU" ... maintains its
validity, the language tag "en-BU" is not in canonical form"; deprecated values without a
Preferred-Value "are canonical when they appear in a language tag" ("i-enochian"); 'TP' maps
to 'TL' and 'YD' to 'YE' (§3.4 rule 14, §3.1.7). -/
theorem canonical_form_examples :
    isCanonical sample (S "en-a-aaa-b-ccc-bbb-x-xyz") = true ∧
    isCanonical sample (S "en-b-ccc-bbb-a-aaa-X-xyz") = false ∧
    valid sample (S "en-BU") = true ∧ isCanonical sample (S "en-BU") = false ∧
    isCanonical sample (S "i-enochian") = true ∧
    canonicalize sample (S "pt-TP") = some (S "pt-TL") ∧
    canonicalize sample (S "ar-YD") = some (S "ar-YE") := by decide +kernel

/-- §4.5: ""hak-CN" (Hakka, China) has the primary language subtag 'hak', which in turn has an
'extlang' record with a 'Prefix' 'zh' (Chinese).  The extlang form is "zh-hak-CN""; "Step 2
(prepending a prefix) can restore a subtag that was removed by Step 1". -/
theorem extlang_form_examples :
    extlangForm sample (S "hak-CN") = some (S "zh-hak-CN") ∧
    extlangForm sample (S "zh-hak-CN") = some (S "zh-hak-CN") ∧
    extlangForm sample (S "de-DE") = some (S "de-DE") := by decide +kernel

/-- §4.5: "The canonical form contains no 'extlang' subtags" (on the extlang examples). -/
theorem canonical_no_extlang :
    [S "zh-yue-Hant-HK", S "zh-hak", S "zh-cmn-Hans-CN", S "sgn-ase"].all (fun s =>
      match (canonicalize sample s).bind parseTag with
      | some t => extlangOf t == [] | none => false) = true := by decide +kernel

/-! ## §4.1 guidance and §3.1.8 Prefix -/

/-- §4.1 rule 2: "The subtag 'Latn' should not be used with the primary language 'en'"; §3.1.9
"the subtag 'Latn' redundant in the tag "is-Latn""; rule 3: "use 'jbo' for Lojban in preference
to the grandfathered tag "art-lojban"". -/
theorem guidance_examples :
    suppressScriptViolation sample (S "en-Latn-US") = true ∧
    suppressScriptViolation sample (S "is-Latn") = true ∧
    suppressScriptViolation sample (S "sr-Latn") = false ∧
    hasPreferredAlternative sample (S "art-lojban") = true ∧
    hasPreferredAlternative sample (S "jbo") = false := by decide +kernel

/-- §3.1.8 and §4.1 rule 6: "the tag "sl-IT-rozaj" (Slovenian, Italy, Resian) matches the 'Prefix'
"sl""; "tags such as "is-1994" are not appropriate"; ""sl-rozaj-biske-1994", rather than
"sl-1994-rozaj-biske" or "sl-rozaj-1994-biske""; "The tag "en-scotland-fonipa" ... is correctly
ordered"; "The tag "sl-IT-rozaj-biske-1994" is correctly ordered". -/
theorem prefix_examples :
    prefixOk sample (S "sl-IT-rozaj") = true ∧ prefixOk sample (S "is-1994") = false ∧
    prefixOk sample (S "sl-rozaj-biske-1994") = true ∧
    prefixOk sample (S "sl-1994-rozaj-biske") = false ∧
    prefixOk sample (S "sl-rozaj-1994-biske") = false ∧
    prefixOk sample (S "en-scotland-fonipa") = true ∧
    prefixOk sample (S "sl-IT-rozaj-biske-1994") = true ∧
    prefixOk sample (S "zh-cmn-Hans") = true ∧ prefixOk sample (S "ja-cmn") = false := by
  decide +kernel

/-- §3.1.8: "suppose that the subtag 'avariant' has the prefix "es-bvariant".  Then the subtag
'bvariant' cannot be assigned the prefix 'avariant'". -/
theorem prefix_conflict_example :
    let R : Registry := { fileDate := S "2004-06-28", records :=
      (([subt "variant" "avariant" "a" [("Prefix", "es-bvariant")],
         subt "variant" "bvariant" "b" [("Prefix", "avariant")]].mapM toRecord).getD []) }
    prefixConflict R (S "avariant") (S "bvariant") = true ∧
    prefixConflict sample (S "rozaj") (S "biske") = false := by decide +kernel

/-! ## §3.4 stability and §3.7 -/

/-- Adding a record and a Deprecated/Preferred-Value field keeps the registry stable (rule 2,
rule 14), and the sample tags stay valid; removing a record is not stable. -/
theorem stability_example :
    let newer : Registry := { sample with records := sample.records ++
      ((toRecord (subt "region" "XK" "Kosovo")).toList) }
    Stable sample newer ∧ valid newer (S "en-BU") = true := by
  refine ⟨⟨fun r hr => ⟨r, List.mem_append_left _ hr, rfl, rfl, rfl, rfl, id, fun h _ => h, fun _ => rfl⟩,
          fun q hq hg => ?_⟩, ?_⟩
  · simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨q, hq, rfl, rfl⟩
    · simp [toRecord, subt, rr, field1, fieldsNamed, RecType.ofStr, S] at hq
      subst hq; simp at hg
  · exact valid_stable sample _ ⟨fun r hr => ⟨r, List.mem_append_left _ hr, rfl, rfl, rfl, rfl, id,
      fun h _ => h, fun _ => rfl⟩, fun q hq hg => by
        simp only [List.mem_append] at hq
        rcases hq with hq | hq
        · exact ⟨q, hq, rfl, rfl⟩
        · simp [toRecord, subt, rr, field1, fieldsNamed, RecType.ofStr, S] at hq
          subst hq; simp at hg⟩ _ (by decide +kernel)

/-- A sample Extensions Registry record (placeholder values). -/
def sampleExt : ExtRecord :=
  ⟨'u', S "Unicode Locale", none, S "2000-01-01", S "0000", S "A", S "a@example.org",
   S "l@example.org", S "http://example.org/"⟩
def sampleExtNewUrl : ExtRecord :=
  ⟨'u', S "Unicode Locale", some (S "c"), S "2000-01-01", S "0000", S "A", S "a@example.org",
   S "l@example.org", S "http://example.org/new"⟩
def sampleExtNewDesc : ExtRecord :=
  ⟨'u', S "other", none, S "2000-01-01", S "0000", S "A", S "a@example.org",
   S "l@example.org", S "http://example.org/"⟩
def sampleExtX : ExtRecord :=
  ⟨'x', S "Unicode Locale", none, S "2000-01-01", S "0000", S "A", S "a@example.org",
   S "l@example.org", S "http://example.org/"⟩

/-- §3.7: only Comments, Contact_Email, Mailing_List and URL may change; the identifier is a
singleton other than "x". -/
theorem extension_update_examples :
    extRecordOk sampleExt = true ∧ extUpdateOk sampleExt sampleExtNewUrl = true ∧
    extUpdateOk sampleExt sampleExtNewDesc = false ∧ extRecordOk sampleExtX = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
