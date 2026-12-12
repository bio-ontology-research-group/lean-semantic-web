import Owl2Verify.SemWeb.Full.IriLang.LangTag

/-!
  Owl2Verify.SemWeb.Full.IriLang.Matching

  BCP 47 = RFC 4647 "Matching of Language Tags" (September 2006), with verified erratum 8838
  (editorial: §2.2 refers to Extended Filtering as §3.3.2):

  * §2.1 basic and §2.2 extended language ranges (ABNF recognisers); §2.3 language priority
    lists (a list in descending priority; the syntax of a list is left to protocols);
  * §3.2 mapping an extended range to a basic range; the canonicalization rule;
  * §3.3.1 basic filtering, §3.3.2 extended filtering (the algorithm, step by step);
  * §3.4 lookup with the fallback pattern, the "*" rule, §3.4.1 default values (the default
    range and the final default are parameters), the policy for extended ranges in lookup (a
    parameter: map to basic ranges, or the ASCII-first matching tag);
  * every example of the document as a check.
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## §2 Language ranges -/

/-- §2.1 `language-range = (1*8ALPHA *("-" 1*8alphanum)) / "*"` -/
def «language-range» : Rec :=
  pAlt [pSeq (pRep 1 (some 8) ALPHA) (pStar (pSeq (pLit "-") (pRep 1 (some 8) alphanum))),
        pLit "*"]

/-- §2.2 `extended-language-range = (1*8ALPHA / "*") *("-" (1*8alphanum / "*"))` -/
def «extended-language-range» : Rec :=
  pSeq (pAlt [pRep 1 (some 8) ALPHA, pLit "*"])
       (pStar (pSeq (pLit "-") (pAlt [pRep 1 (some 8) alphanum, pLit "*"])))

def isBasicRange (s : Str) : Bool := accepts «language-range» s
def isExtendedRange (s : Str) : Bool := accepts «extended-language-range» s

/-- §2.3: "A "language priority list" is a prioritized or weighted list of language ranges";
"A simple list of ranges is considered to be in descending order of priority."  (Weighted lists
such as "q" values are protocol syntax and are assumed already sorted.) -/
abbrev PriorityList := List Str

/-! ## §3.3.1 Basic Filtering -/

/-- §3.3.1: "A language range matches a particular language tag if, in a case-insensitive
comparison, it exactly equals the tag, or if it exactly equals a prefix of the tag such that the
first character following the prefix is "-""; "The special range "*" in a language priority
list matches any tag." -/
def basicMatch (range tag : Str) : Bool :=
  range == S "*" || eqCI range tag || startsWith (lowerS tag) (lowerS range ++ ['-'])

/-- Keep the first occurrence of each tag. -/
def dedupStr (xs : List Str) : List Str :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- §3.3: filtering "produces zero or more matching language tags"; "Each ... range in the
language priority list is considered in turn, according to priority"; the result is ordered by
descending preference ("typically ordered", the order "MAY be unordered"). -/
def filterWith (m : Str → Str → Bool) (pl : PriorityList) (tags : List Str) : List Str :=
  dedupStr (pl.flatMap (fun r => tags.filter (m r)))

def basicFilter : PriorityList → List Str → List Str := filterWith basicMatch

/-! ## §3.3.2 Extended Filtering -/

/-- §3.3.2 step 1: "Two subtags match if either they are the same when compared
case-insensitively or the language range's subtag is the wildcard '*'." -/
def subtagMatch (r t : Str) : Bool := r == S "*" || eqCI r t

/-- §3.3.2 step 3: "While there are more subtags left in the language range's list: A. If the
subtag currently being examined in the range is the wildcard ('*'), move to the next subtag in
the range and continue with the loop. B. Else, if there are no more subtags in the language
tag's list, the match fails. C. Else, if the current subtag in the range's list matches the
current subtag in the language tag's list, move to the next subtag in both lists and continue
with the loop. D. Else, if the language tag's subtag is a "singleton" (a single letter or digit,
which includes the private-use subtag 'x') the match fails. E. Else, move to the next subtag in
the language tag's list and continue with the loop."  Step 4: "When the language range's list
has no more subtags, the match succeeds."  (`fuel`: each iteration consumes a range or a tag
subtag.) -/
def extLoop : Nat → List Str → List Str → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => true
  | fuel + 1, r :: rs, ts =>
    if r == S "*" then extLoop fuel rs ts
    else match ts with
      | [] => false
      | t :: ts' =>
        if subtagMatch r t then extLoop fuel rs ts'
        else if t.length == 1 then false
        else extLoop fuel (r :: rs) ts'

/-- §3.3.2 steps 1-2: "Split both the extended language range and the language tag being
compared into a list of subtags by dividing on the hyphen (%x2D) character ... If the first
subtag in the range does not match the first subtag in the tag, the overall match fails.
Otherwise, move to the next subtag in both the range and the tag." -/
def extendedMatch (range tag : Str) : Bool :=
  match splitOn '-' range, splitOn '-' tag with
  | r :: rs, t :: ts => subtagMatch r t && extLoop (rs.length + ts.length + 1) rs ts
  | _, _ => false

def extendedFilter : PriorityList → List Str → List Str := filterWith extendedMatch

/-! ## §3.2 Implementation considerations -/

/-- §3.2: "An extended language range is mapped to a basic language range as follows: if the
first subtag is a '*' then the entire range is treated as "*", otherwise each wildcard subtag is
removed." -/
def extendedToBasic (r : Str) : Str :=
  match splitOn '-' r with
  | f :: rest => if f == S "*" then S "*" else joinWith '-' (f :: rest.filter (· != S "*"))
  | [] => r

/-- §3.2: "Applications ... that canonicalize ranges MUST either perform matching operations
with both the canonical and original (unmodified) form of the range or MUST also canonicalize
each tag for the purposes of comparison."  The two conforming ways, for a canonicalization
function given as a parameter. -/
def matchBothForms (m : Str → Str → Bool) (canon : Str → Str) (range tag : Str) : Bool :=
  m range tag || m (canon range) tag
def matchCanonTags (m : Str → Str → Bool) (canon : Str → Str) (range tag : Str) : Bool :=
  m (canon range) (canon tag)

/-! ## §3.4 Lookup -/

/-- §3.4: "the language range is progressively truncated from the end until a matching language
tag is located.  Single letter or digit subtags (including both the letter 'x' ... and the
subtags that introduce extensions) are removed at the same time as their closest trailing
subtag."  The candidates tried for one range, most specific first. -/
def fallbackChain (range : Str) : List Str :=
  range :: truncChain ((splitOn '-' range).length + 1) range

/-- §3.4 "If the language range "*" is followed by other language ranges, it is skipped.  If
the language range "*" is the only one in the language priority list or if no other language
range follows, the default value is computed and returned."  §3.4.1: a default language range
"MUST be treated as if it were appended to the end of the language priority list as a whole".
The sequence of candidate tags searched. -/
def lookupSequence (pl : PriorityList) (defaultRange : Option Str) : List Str :=
  ((pl.filter (· != S "*")) ++ defaultRange.toList).flatMap fallbackChain

/-- The outcome of lookup: a tag, or the default "defined by each application, protocol, or
specification" (§3.4.1). -/
inductive LookupResult | tag (t : Str) | default
deriving DecidableEq, Repr

/-- §3.4: "The first matching tag found, according to the user's priority, is considered the
closest match and is the item returned ... If no language tag matches the request, the
"default" value is returned."  A candidate matches a tag when they are equal
case-insensitively. -/
def lookup (pl : PriorityList) (defaultRange : Option Str) (tags : List Str) : LookupResult :=
  match (lookupSequence pl defaultRange).findSome? (fun c => tags.find? (eqCI c)) with
  | some t => .tag t
  | none => .default

/-- §3.4: "Applications, protocols, or specifications that accept extended language ranges MUST
define which item is returned when more than one item matches the extended language range" —
the two possibilities named in the text. -/
inductive ExtLookupPolicy | mapToBasic | asciiFirst
deriving DecidableEq, Repr

/-- ASCII order of strings (code point by code point on lower-cased strings). -/
def asciiLE : Str → Str → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if (lowerC a).toNat < (lowerC b).toNat then true
    else if (lowerC a).toNat == (lowerC b).toNat then asciiLE as bs else false

def minAscii : List Str → Option Str
  | [] => none
  | x :: xs => match minAscii xs with
    | some y => if asciiLE x y then some x else some y
    | none => some x

/-- Lookup with extended ranges under a policy: "an implementation could map the extended
language ranges to basic ranges.  Another possibility would be for an implementation to return
the matching tag that is first in ASCII-order." -/
def lookupExt (policy : ExtLookupPolicy) (pl : PriorityList) (defaultRange : Option Str)
    (tags : List Str) : LookupResult :=
  match policy with
  | .mapToBasic => lookup (pl.map extendedToBasic) defaultRange tags
  | .asciiFirst =>
    let firstHit := pl.findSome? (fun r =>
      if (splitOn '-' r).any (· == S "*") then minAscii (tags.filter (extendedMatch r))
      else match lookup [r] none tags with | .tag t => some t | .default => none)
    match firstHit with
    | some t => .tag t
    | none => lookup [] defaultRange tags

/-! ## Proved properties -/

/-- §3.3: "Every non-wildcard subtag in the language range will appear in every one of the
matching language tags" — for basic filtering the range is a case-insensitive prefix of the
tag. -/
theorem basicMatch_prefix (r t : Str) (h : basicMatch r t = true) (hs : r ≠ S "*") :
    (lowerS t).take (lowerS r).length = lowerS r := by
  unfold basicMatch at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact absurd h hs
  · unfold eqCI at h; simp at h; rw [h]; simp
  · unfold startsWith at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨h1, _⟩ := h
    have := congrArg (List.take (lowerS r).length) h1
    rw [List.take_take] at this
    simp at this
    rw [this]

/-- Lookup is a function of the case-folded available tags only through `eqCI`: the "*" range
never yields a tag by itself. -/
theorem lookup_star_alone (tags : List Str) : lookup [S "*"] none tags = .default := by
  simp [lookup, lookupSequence]

/-! ## Checks -/

/-- §2.1, §2.2: range syntax; "the ABNF ... in [RFC2616] is incorrect, since it disallows the
use of digits" — digits are allowed after the first subtag. -/
theorem range_syntax :
    isBasicRange (S "de-CH-1996") = true ∧ isBasicRange (S "*") = true ∧
    isBasicRange (S "de-*") = false ∧ isExtendedRange (S "de-*-DE") = true ∧
    isExtendedRange (S "*-CH") = true ∧ isBasicRange (S "1de") = false := by decide +kernel

/-- §3.3.1: "the language-range "de-de" ... matches the language tag "de-DE-1996" ..., but not
the language tags "de-Deva" ... or "de-Latn-DE""; "*" matches any tag. -/
theorem basic_filtering_examples :
    basicMatch (S "de-de") (S "de-DE-1996") = true ∧ basicMatch (S "de-de") (S "de-Deva") = false ∧
    basicMatch (S "de-de") (S "de-Latn-DE") = false ∧ basicMatch (S "*") (S "x-anything") = true ∧
    basicMatch (S "de") (S "deu") = false := by decide +kernel

/-- §3.3: "if the language priority list consists of the range "de-CH" ... one might see tags
such as "de-CH-1996" ... but one will never see a tag such as "de"". -/
theorem filtering_example_3_3 :
    basicFilter [S "de-CH"] [S "de", S "de-CH-1996", S "de-CH"] = [S "de-CH-1996", S "de-CH"] := by
  decide +kernel

/-- §3.3.2: "the extended language range "de-*-DE" (or its synonym "de-DE") matches all of the
following tags: de-DE, de-de, de-Latn-DE, de-Latf-DE, de-DE-x-goethe, de-Latn-DE-1996,
de-Deva-DE"; "The same range does not match any of the following tags ...: de (missing 'DE'),
de-x-DE (singleton 'x' occurs before 'DE'), de-Deva ('Deva' not equal to 'DE')". -/
theorem extended_filtering_examples :
    [S "de-DE", S "de-de", S "de-Latn-DE", S "de-Latf-DE", S "de-DE-x-goethe",
     S "de-Latn-DE-1996", S "de-Deva-DE"].all
      (fun t => extendedMatch (S "de-*-DE") t && extendedMatch (S "de-DE") t) = true ∧
    [S "de", S "de-x-DE", S "de-Deva"].all
      (fun t => !extendedMatch (S "de-*-DE") t && !extendedMatch (S "de-DE") t) = true := by
  decide +kernel

/-- §3.3.2 note: "a wildcard in the extended language range is significant in the first
position": "*-CH" matches "de-CH", "fr-CH", "it-CH" and not "de-AT". -/
theorem extended_first_wildcard :
    [S "de-CH", S "fr-CH", S "it-CH"].all (extendedMatch (S "*-CH")) = true ∧
    extendedMatch (S "*-CH") (S "de-AT") = false := by decide +kernel

/-- §3.2: "the extended language range "en-*-US" maps to "en-US""; a leading "*" maps to
"*". -/
theorem extended_to_basic_examples :
    extendedToBasic (S "en-*-US") = S "en-US" ∧ extendedToBasic (S "*-CH") = S "*" := by
  decide +kernel

/-- §3.4 "Example of a Lookup Fallback Pattern": "Range to match:
zh-Hant-CN-x-private1-private2 1. zh-Hant-CN-x-private1-private2 2. zh-Hant-CN-x-private1 3.
zh-Hant-CN 4. zh-Hant 5. zh 6. (default)". -/
theorem lookup_fallback_example :
    fallbackChain (S "zh-Hant-CN-x-private1-private2") =
      [S "zh-Hant-CN-x-private1-private2", S "zh-Hant-CN-x-private1", S "zh-Hant-CN",
       S "zh-Hant", S "zh"] ∧
    lookup [S "zh-Hant-CN-x-private1-private2"] none [S "ja", S "en"] = .default := by
  decide +kernel

/-- §3.4: "if the language range is "de-ch", a lookup operation can produce content with the
tags "de" or "de-CH" but never content with the tag "de-CH-1996"". -/
theorem lookup_de_ch :
    lookup [S "de-ch"] none [S "de-CH-1996", S "de"] = .tag (S "de") ∧
    lookup [S "de-ch"] none [S "de-CH-1996", S "de-CH"] = .tag (S "de-CH") ∧
    lookup [S "de-ch"] none [S "de-CH-1996"] = .default := by decide +kernel

/-- §3.4.1: "if a particular user's language priority list is "fr-FR, zh-Hant" ... and the
program doing the matching had a default language range of "ja-JP" ..., then the program
searches as follows: 1. fr-FR 2. fr 3. zh-Hant 4. zh 5. ja-JP 6. ja 7. (implementation defined
default)". -/
theorem lookup_default_example :
    lookupSequence [S "fr-FR", S "zh-Hant"] (some (S "ja-JP")) =
      [S "fr-FR", S "fr", S "zh-Hant", S "zh", S "ja-JP", S "ja"] ∧
    lookup [S "fr-FR", S "zh-Hant"] (some (S "ja-JP")) [S "ja", S "en"] = .tag (S "ja") := by
  decide +kernel

/-- §3.4: "If the language range "*" is followed by other language ranges, it is skipped". -/
theorem lookup_star_skipped :
    lookup [S "*", S "fr"] none [S "fr", S "de"] = .tag (S "fr") ∧
    lookup [S "*"] none [S "fr"] = .default := by decide +kernel

/-- §3.4: "If the language range were "*-CH" ... and the set of tags included "de-CH" ...,
"fr-CH" ..., and "it-CH" ..., then the tag "de-CH" would be returned" (ASCII-first policy). -/
theorem lookup_ascii_first :
    lookupExt .asciiFirst [S "*-CH"] none [S "it-CH", S "fr-CH", S "de-CH"] = .tag (S "de-CH") ∧
    lookupExt .mapToBasic [S "*-CH"] none [S "it-CH", S "fr-CH", S "de-CH"] = .default := by
  decide +kernel

/-- §4.1: "the range "de-Latn-DE" returns content tagged "de" instead of content tagged
"de-DE""; "the user can create a language priority list "zh-Hans, zh" that delivers the best
possible results for both schemes". -/
theorem choosing_ranges_examples :
    lookup [S "de-Latn-DE"] none [S "de", S "de-DE"] = .tag (S "de") ∧
    lookup [S "zh-Hans", S "zh"] none [S "zh-Hant", S "zh", S "zh-Hans"] = .tag (S "zh-Hans") ∧
    basicFilter [S "zh-Hans", S "zh"] [S "zh-Hant", S "zh", S "zh-Hans"] =
      [S "zh-Hans", S "zh-Hant", S "zh"] := by decide +kernel

/-- §4.1: "the user might include both in a language priority list: "jbo, art-lojban""; §3.2:
"an implementation that canonicalizes the language range "art-lojban" ... to use the more
modern "jbo" ... cannot be used to select just the items with the older tag". -/
theorem canonicalized_range_example :
    let canon : Str → Str := fun r => if eqCI r (S "art-lojban") then S "jbo" else r
    basicFilter [S "jbo", S "art-lojban"] [S "art-lojban", S "jbo"] = [S "jbo", S "art-lojban"] ∧
    basicMatch (canon (S "art-lojban")) (S "art-lojban") = false ∧
    matchBothForms basicMatch canon (S "art-lojban") (S "art-lojban") = true ∧
    matchCanonTags basicMatch canon (S "art-lojban") (S "jbo") = true := by decide +kernel

end Owl2Verify.SemWeb.Full.IriLang
