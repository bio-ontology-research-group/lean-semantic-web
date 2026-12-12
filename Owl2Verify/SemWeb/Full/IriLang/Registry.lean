import Owl2Verify.SemWeb.Full.IriLang.Matching

/-!
  Owl2Verify.SemWeb.Full.IriLang.Registry

  RFC 5646 with the IANA Language Subtag Registry as a parameter:

  * §3.1.1 Figure 3, the record-jar ABNF of the registry file (recogniser), and a reader that
    unfolds folded lines and splits records and fields; the ".." range notation;
  * §3.1.2-§3.1.12 the record types and fields, and every per-record condition stated there
    (required fields, fields allowed per type, single occurrence, Type values, Scope values,
    casing of Subtag and Tag, the extlang Prefix/Preferred-Value rules, Preferred-Value implies
    Deprecated, full-date syntax);
  * §2.2.9 validity (and the variant with reported erratum 5457), validity for an extension
    (the extension's own test is a parameter);
  * §3.4 stability rules between two versions of the registry, as a relation, with the proved
    consequence that a valid tag stays valid (§4.1 "no valid language tag can become invalid");
  * §3.7 the Extensions Registry record and its update rule;
  * §4.1 guidance that can be checked (Preferred-Value, Suppress-Script, Prefix by Extended
    Filtering and order of variants);
  * §4.5 canonical form (steps 1-3) and extlang form, with the RFC's examples.

  The registry contents are a parameter.  The checks use a small sample registry built only from
  records the RFC itself names in its text (dates in it are placeholders "2000-01-01" except where
  the RFC gives one).
-/

namespace Owl2Verify.SemWeb.Full.IriLang

/-! ## §3.1.1 File format -/

/-- Figure 3 `CHARS = (%x21-10FFFF) ; Unicode code points` -/
def CHARS : Rec := pR 0x21 0x10FFFF
/-- Figure 3 `field-name = (ALPHA / DIGIT) [*(ALPHA / DIGIT / "-") (ALPHA / DIGIT)]` -/
def «field-name» : Rec :=
  pSeq (pAlt [ALPHA, DIGIT]) (pOpt (pSeq (pStar (pAlt [ALPHA, DIGIT, pLit "-"])) (pAlt [ALPHA, DIGIT])))
/-- Figure 3 `field-sep = *SP ":" *SP` -/
def «field-sep» : Rec := pSeqL [pStar SP, pLit ":", pStar SP]
/-- Figure 3 `field-body = *([[*SP CRLF] 1*SP] 1*CHARS)` -/
def «field-body» : Rec :=
  pStar (pSeq (pOpt (pSeq (pOpt (pSeq (pStar SP) CRLF)) (pPlus SP))) (pPlus CHARS))
/-- Figure 3 `field = ( field-name field-sep field-body CRLF )` -/
def field : Rec := pSeqL [«field-name», «field-sep», «field-body», CRLF]
/-- Figure 3 `record = 1*field` -/
def record : Rec := pPlus field
/-- Figure 3 `registry = record *("%%" CRLF record)` -/
def registry : Rec := pSeq record (pStar (pSeqL [pLit "%%", CRLF, record]))

/-- Split a text into lines at CRLF (a lone LF is also accepted). -/
def lines (s : Str) : List Str :=
  (splitOn '\n' s).map (fun l => if l.getLast? == some '\r' then l.dropLast else l)

/-- A raw record: the list of (field-name, field-body) pairs. -/
abbrev RawRecord := List (Str × Str)

/-- Trim spaces at both ends. -/
def trimSP (s : Str) : Str := ((s.dropWhile (· == ' ')).reverse.dropWhile (· == ' ')).reverse

/-- §3.1.1 reader: "Records are separated by lines containing only the sequence "%%""; a field
is "field-name", "field-separator" ("a COLON character (U+003A) plus any surrounding
whitespace"), "field-body"; "the field-body can be split into a multiple-line representation;
this is called "folding"" (a continuation line starts with a space; unfolding joins with one
space). -/
def readRecords (s : Str) : List RawRecord :=
  let step : List RawRecord × RawRecord → Str → List RawRecord × RawRecord :=
    fun (done, cur) l =>
      if l == S "%%" then (done ++ [cur], [])
      else if l.head? == some ' ' then
        match cur.getLast? with
        | some (n, b) => (done, cur.dropLast ++ [(n, b ++ ' ' :: trimSP l)])
        | none => (done, cur)
      else if l.isEmpty then (done, cur)
      else (done, cur ++ [(trimSP (l.takeWhile (· != ':')), trimSP ((l.dropWhile (· != ':')).drop 1))])
  let (done, cur) := (lines s).foldl step ([], [])
  if cur.isEmpty then done else done ++ [cur]

/-- §3.1.1: "The sequence '..' (U+002E U+002E) in a field-body denotes a range of values.  Such a
range represents all subtags of the same length that are in alphabetic or numeric order within
that range, including the values explicitly mentioned." -/
def bodyCovers (body sub : Str) : Bool :=
  let lo := body.takeWhile (· != '.')
  let rest := body.dropWhile (· != '.')
  if startsWith rest (S "..") then
    let hi := rest.drop 2
    lo.length == sub.length && hi.length == sub.length && asciiLE lo sub && asciiLE sub hi
  else eqCI body sub

/-- RFC 3339 `full-date = date-fullyear "-" date-month "-" date-mday` (4DIGIT, 01-12, 01-31;
the month-dependent day limit is not checked). -/
def isFullDate (s : Str) : Bool :=
  match s with
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    [y1, y2, y3, y4, m1, m2, d1, d2].all isDIGIT &&
    (let m := (m1.toNat - 48) * 10 + (m2.toNat - 48); decide (1 ≤ m) && decide (m ≤ 12)) &&
    (let d := (d1.toNat - 48) * 10 + (d2.toNat - 48); decide (1 ≤ d) && decide (d ≤ 31))
  | _ => false

/-! ## §3.1.2-§3.1.12 Records -/

/-- §3.1.3 "Values for the 'Type' field-body are: "language" ...; "extlang" ...; "script" ...;
"region" ...; "variant" ...; "grandfathered" or "redundant"". -/
inductive RecType | language | extlang | script | region | variant | grandfathered | redundant
deriving DecidableEq, Repr

def RecType.ofStr (s : Str) : Option RecType :=
  if s == S "language" then some .language else if s == S "extlang" then some .extlang
  else if s == S "script" then some .script else if s == S "region" then some .region
  else if s == S "variant" then some .variant
  else if s == S "grandfathered" then some .grandfathered
  else if s == S "redundant" then some .redundant else none

/-- §3.1.11 "The values permitted in this field are "macrolanguage", "collection", "special", and
"private-use"". -/
inductive Scope | macrolanguage | collection | special | privateUse
deriving DecidableEq, Repr

def Scope.ofStr (s : Str) : Option Scope :=
  if s == S "macrolanguage" then some .macrolanguage else if s == S "collection" then some .collection
  else if s == S "special" then some .special else if s == S "private-use" then some .privateUse
  else none

/-- A record of type "language" ... "redundant" (§3.1.2). -/
structure Record where
  type : RecType
  subtag : Option Str
  tag : Option Str
  descriptions : List Str
  added : Str
  deprecated : Option Str
  preferredValue : Option Str
  prefixes : List Str
  suppressScript : Option Str
  macrolanguage : Option Str
  scope : Option Scope
  comments : List Str
deriving DecidableEq, Repr

/-- The registry: the File-Date and the records. -/
structure Registry where
  fileDate : Str
  records : List Record

def fieldsNamed (r : RawRecord) (n : String) : List Str := (r.filter (fun f => f.1 == S n)).map (·.2)
def field1 (r : RawRecord) (n : String) : Option Str := (fieldsNamed r n).head?

/-- The record value of a raw record (unknown fields ignored: "implementations SHOULD ignore
fields found in the registry that are not defined in this document"). -/
def toRecord (r : RawRecord) : Option Record := do
  let ty ← (field1 r "Type").bind RecType.ofStr
  let ad ← field1 r "Added"
  pure { type := ty, subtag := field1 r "Subtag", tag := field1 r "Tag",
         descriptions := fieldsNamed r "Description", added := ad,
         deprecated := field1 r "Deprecated", preferredValue := field1 r "Preferred-Value",
         prefixes := fieldsNamed r "Prefix", suppressScript := field1 r "Suppress-Script",
         macrolanguage := field1 r "Macrolanguage",
         scope := (field1 r "Scope").bind Scope.ofStr, comments := fieldsNamed r "Comments" }

/-- §3.1.4 casing of the 'Subtag' field: "All subtags use lowercase letters in the field-body,
with two exceptions: Subtags whose 'Type' field is 'script' ... MUST use titlecase.  Subtags
whose 'Type' field is 'region' ... MUST use all uppercase." (A range "a..b" is checked on both
ends.) -/
def subtagCaseOk (ty : RecType) (s : Str) : Bool :=
  let ends := if startsWith (s.dropWhile (· != '.')) (S "..")
              then [s.takeWhile (· != '.'), (s.dropWhile (· != '.')).drop 2] else [s]
  ends.all (fun e => match ty with
    | .script => e == (match lowerS e with | c :: r => upperC c :: r | [] => [])
    | .region => e == upperS e
    | _ => e == lowerS e)

/-- §3.1.2-§3.1.12: every condition on a single record. -/
def recordOk (r : RawRecord) : Bool :=
  let names := r.map (·.1)
  let once := names.all (fun n => n == S "Description" || n == S "Comments" || n == S "Prefix" ||
                                   names.count n == 1)
  match (field1 r "Type").bind RecType.ofStr with
  | none => false   -- "Type's field-body MUST consist of one of the following strings"
  | some ty =>
    let isSub := ty != .grandfathered && ty != .redundant
    let langLike := ty == .language || ty == .extlang
    once &&
    -- "Either 'Subtag' or 'Tag'" as the type requires
    (if isSub then (field1 r "Subtag").isSome && (field1 r "Tag").isNone
     else (field1 r "Tag").isSome && (field1 r "Subtag").isNone) &&
    !(fieldsNamed r "Description").isEmpty &&
    ((field1 r "Added").map isFullDate == some true) &&
    ((field1 r "Deprecated").all isFullDate) &&
    -- 'Prefix' "MUST NOT appear in any other record type" than extlang/variant
    ((fieldsNamed r "Prefix").isEmpty || ty == .extlang || ty == .variant) &&
    -- §3.1.8 "The 'Prefix' field MUST appear exactly once in a record of type 'extlang'"
    (ty != .extlang || (fieldsNamed r "Prefix").length == 1) &&
    -- §2.2.2 rule 3: "Extended language subtag records MUST include a 'Preferred-Value'.  The
    -- 'Preferred-Value' and 'Subtag' fields MUST be identical."
    (ty != .extlang || ((field1 r "Preferred-Value").isSome &&
                        field1 r "Preferred-Value" == field1 r "Subtag")) &&
    -- §3.1.7 "Records other than those of type 'extlang' that contain a 'Preferred-Value'
    -- field MUST also have a 'Deprecated' field."
    (ty == .extlang || (field1 r "Preferred-Value").isNone || (field1 r "Deprecated").isSome) &&
    -- §3.1.9, §3.1.10, §3.1.11: only in 'language' or 'extlang' records
    (langLike || ((field1 r "Suppress-Script").isNone && (field1 r "Macrolanguage").isNone &&
                  (field1 r "Scope").isNone)) &&
    ((field1 r "Scope").all (fun s => (Scope.ofStr s).isSome)) &&
    -- §3.1.4 casing
    ((field1 r "Subtag").all (subtagCaseOk ty)) &&
    ((field1 r "Tag").all (fun t => t == formatCase t)) &&
    -- §3.1.2 "If the 'Type' is "grandfathered", then the 'Tag' field-body will be one of the
    -- tags listed in either the 'regular' or 'irregular' production"
    (ty != .grandfathered || (field1 r "Tag").all isGrandfathered)

/-- §3.1.2: "The first record in the registry is always the "File-Date" record.  This record
occurs only once in the file and contains a single field whose field-name is "File-Date"." -/
def registryOk (rs : List RawRecord) : Bool :=
  match rs with
  | [(n, d)] :: rest => n == S "File-Date" && isFullDate d && rest.all recordOk &&
                        !rest.any (fun r => (field1 r "File-Date").isSome)
  | _ => false

/-- Read a registry from raw records. -/
def toRegistry (rs : List RawRecord) : Option Registry :=
  match rs with
  | [(_, d)] :: rest => (rest.mapM toRecord).map (fun recs => { fileDate := d, records := recs })
  | _ => none

/-- §3.1.7: "Suppose that subtag 'XX' has a 'Preferred-Value' of 'YY'.  If 'YY' later changes to
have a 'Preferred-Value' of 'ZZ', then the 'Preferred-Value' for 'XX' MUST also change to be
'ZZ'" — no Preferred-Value of a subtag record names a subtag that itself has one. -/
def noPreferredChains (R : Registry) : Bool :=
  R.records.all (fun r => match r.preferredValue with
    | some pv => r.type == .extlang || r.type == .grandfathered || r.type == .redundant ||
        !R.records.any (fun q => q.type == r.type && q.subtag.any (eqCI pv) && q.preferredValue.isSome)
    | none => true)

/-! ## Lookups -/

/-- The record of a subtag of a given type (ranges included). -/
def findSubtag (R : Registry) (ty : RecType) (s : Str) : Option Record :=
  R.records.find? (fun r => r.type == ty && r.subtag.any (fun b => bodyCovers b s))

def hasSubtag (R : Registry) (ty : RecType) (s : Str) : Bool := (findSubtag R ty s).isSome

/-- The record of a whole tag (grandfathered or redundant). -/
def findTag (R : Registry) (s : Str) : Option Record :=
  R.records.find? (fun r => (r.type == .grandfathered || r.type == .redundant) && r.tag.any (eqCI s))

/-! ## §2.2.9 Classes of conformance -/

/-- §2.2.9 "valid": "The tag is well-formed.  Either the tag is in the list of grandfathered
tags or all of its primary language, extended language, script, region, and variant subtags
appear in the IANA Language Subtag Registry as of the particular registry date.  There are no
duplicate variant subtags.  There are no duplicate singleton (extension) subtags." -/
def valid (R : Registry) (s : Str) : Bool :=
  wellFormed s &&
  match parseTag s with
  | some (.grandfathered _) => true
  | some (.privateUse _) => true
  | some (.normal t) =>
    hasSubtag R .language t.language && t.extlang.all (hasSubtag R .extlang) &&
    t.script.all (hasSubtag R .script) && t.region.all (hasSubtag R .region) &&
    t.variants.all (hasSubtag R .variant) && noDuplicates (.normal t)
  | none => false

/-- Reported erratum 5457 adds "There is no more than one extended language subtag", the rule
of §2.2.2 rule 4 ("the second and third extended language subtag positions in a language tag
are permanently reserved and tags that include those subtags in that position are, and will
always remain, invalid"). -/
def valid5457 (R : Registry) (s : Str) : Bool :=
  valid R s && (match parseTag s with | some (.normal t) => decide (t.extlang.length ≤ 1) | _ => true)

/-- §2.2.9: "A tag is considered valid for a given extension ... if it meets the criteria for
"valid" above and also satisfies this condition: Each subtag used in the extension part of the
tag is valid according to the extension."  Each extension's test is a parameter. -/
def validForExtension (R : Registry) (extValid : Char → Str → Bool) (s : Str) : Bool :=
  valid R s &&
  match parseTag s with
  | some (.normal t) => t.extensions.all (fun (c, xs) => xs.all (extValid c))
  | _ => true

/-! ## §3.4 Stability -/

/-- §3.4 rules 1, 6, 7, 17 between two versions of the registry, read record by record (records
are identified by Type and Subtag/Tag): every old record has a new record with the same 'Type',
'Subtag', 'Tag' and 'Added' (rule 1: "Values in the fields 'Type', 'Subtag', 'Tag', and 'Added'
MUST NOT be changed"; rule 14: withdrawn codes "remain valid in language tags"); 'Prefix' is
never removed (rule 7) nor added to a variant without one (rule 4); extlang 'Prefix' unchanged
(rule 6); the grandfathered and redundant records are exactly the old ones (rule 17: "new
entries of either type MUST NOT be added and existing entries MUST NOT be removed"). -/
def Stable (old new : Registry) : Prop :=
  (∀ r ∈ old.records, ∃ q ∈ new.records,
      q.type = r.type ∧ q.subtag = r.subtag ∧ q.tag = r.tag ∧ q.added = r.added ∧
      (r.prefixes ≠ [] → q.prefixes ≠ []) ∧ (r.prefixes = [] → r.type = .variant → q.prefixes = []) ∧
      (r.type = .extlang → q.prefixes = r.prefixes)) ∧
  (∀ q ∈ new.records, (q.type = .grandfathered ∨ q.type = .redundant) →
      ∃ r ∈ old.records, r.type = q.type ∧ r.tag = q.tag)

theorem hasSubtag_stable (old new : Registry) (h : Stable old new) (ty : RecType) (s : Str)
    (hs : hasSubtag old ty s = true) : hasSubtag new ty s = true := by
  unfold hasSubtag findSubtag at *
  simp only [Option.isSome_iff_exists] at *
  obtain ⟨r, hr⟩ := hs
  have hmem := List.mem_of_find?_eq_some hr
  have hp := List.find?_some hr
  obtain ⟨q, hq, h1, h2, _⟩ := h.1 r hmem
  have : (fun r => r.type == ty && r.subtag.any (fun b => bodyCovers b s)) q = true := by
    simp only [h1, h2]; exact hp
  cases hf : new.records.find? (fun r => r.type == ty && r.subtag.any (fun b => bodyCovers b s)) with
  | some x => exact ⟨x, rfl⟩
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd this (by simpa using hf q hq)

/-- §4.1: "These provisions mean that no valid language tag can become invalid": under the
stability rules of §3.4 a tag valid for the older registry is valid for the newer one. -/
theorem valid_stable (old new : Registry) (h : Stable old new) (s : Str)
    (hv : valid old s = true) : valid new s = true := by
  unfold valid at *
  simp only [Bool.and_eq_true] at hv ⊢
  obtain ⟨hw, hrest⟩ := hv
  refine ⟨hw, ?_⟩
  revert hrest
  cases parseTag s with
  | none => simp
  | some t =>
    cases t with
    | grandfathered _ => simp
    | privateUse _ => simp
    | normal t =>
      simp only [Bool.and_eq_true, List.all_eq_true, Option.all_eq_true_iff_get]
      intro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨⟨⟨⟨⟨hasSubtag_stable old new h _ _ h1,
        fun x hx => hasSubtag_stable old new h _ _ (h2 x hx)⟩,
        fun hx => hasSubtag_stable old new h _ _ (h3 hx)⟩,
        fun hx => hasSubtag_stable old new h _ _ (h4 hx)⟩,
        fun x hx => hasSubtag_stable old new h _ _ (h5 x hx)⟩, h6⟩

/-! ## §3.7 Extensions Registry -/

/-- §3.7 Figure 6: "Identifier: Description: Comments: Added: RFC: Authority: Contact_Email:
Mailing_List: URL:". -/
structure ExtRecord where
  identifier : Char
  description : Str
  comments : Option Str
  added : Str
  rfc : Str
  authority : Str
  contactEmail : Str
  mailingList : Str
  url : Str
deriving DecidableEq, Repr

/-- §3.7: "Only the 'Comments', 'Contact_Email', 'Mailing_List', and 'URL' fields MAY be modified
in these updates." -/
def extUpdateOk (old new : ExtRecord) : Bool :=
  old.identifier == new.identifier && old.description == new.description &&
  old.added == new.added && old.rfc == new.rfc && old.authority == new.authority

/-- §3.7: "'Identifier' contains the single-character subtag (singleton) assigned to the
extension" (not "x"). -/
def extRecordOk (e : ExtRecord) : Bool := isSingletonSubtag [e.identifier] && isFullDate e.added

/-! ## §4.5 Canonicalization -/

/-- Subtags of an extended language range (a Preferred-Value of an extlang, grandfathered or
redundant record). -/
def rangeSubtags (s : Str) : List Str := splitOn '-' s

/-- §4.5 step 3: "Subtags are replaced by their 'Preferred-Value', if there is one.  For
extlangs, the original primary language subtag is also replaced if there is a primary language
subtag in the 'Preferred-Value'." -/
def replaceSubtags (R : Registry) (t : LangTag) : LangTag :=
  let pv (ty : RecType) (x : Str) : Str := ((findSubtag R ty x).bind (·.preferredValue)).getD x
  let (lang, exts) : Str × List Str :=
    match t.extlang with
    | e :: rest =>
      match (findSubtag R .extlang e).bind (·.preferredValue) with
      | some p => match rangeSubtags p with
        | l :: more => (l, more ++ rest)
        | [] => (t.language, t.extlang)
      | none => (pv .language t.language, t.extlang)
    | [] => (pv .language t.language, [])
  { t with language := lang, extlang := exts, script := t.script.map (pv .script),
           region := t.region.map (pv .region), variants := t.variants.map (pv .variant) }

/-- §4.5: canonical form, steps 1-3: "1. Extension sequences are ordered into case-insensitive
ASCII order by singleton subtag. 2. Redundant or grandfathered tags are replaced by their
'Preferred-Value', if there is one. 3. Subtags are replaced by their 'Preferred-Value', if there
is one."  Step 2 applies when the whole tag is a grandfathered or redundant tag; the
replacement is parsed again and step 3 applied to it. -/
def canonicalize (R : Registry) (s : Str) : Option Str := do
  let t ← parseTag s
  let t1 := orderExtensions t
  let t2 : Tag ← match t1 with
    | .grandfathered g =>
      match (findTag R g).bind (·.preferredValue) with
      | some p => parseTag p
      | none => pure (.grandfathered g)
    | .normal l =>
      match (findTag R (Tag.render (.normal l))).bind (·.preferredValue) with
      | some p => parseTag p
      | none => pure (.normal l)
    | other => pure other
  let t3 := match t2 with
    | .normal l => Tag.normal (replaceSubtags R l)
    | other => other
  pure t3.render

/-- A tag is in canonical form when canonicalization leaves it unchanged (up to case: "All
comparisons MUST be performed in a case-insensitive manner"). -/
def isCanonical (R : Registry) (s : Str) : Bool :=
  wellFormed s && (canonicalize R s).any (eqCI s)

/-- §4.5 extlang form: "1. The language tag is first transformed into canonical form ... 2. If
the language tag starts with a primary language subtag that is also an extlang subtag, then the
language tag is prepended with the extlang's 'Prefix'." -/
def extlangForm (R : Registry) (s : Str) : Option Str := do
  let c ← canonicalize R s
  match parseTag c with
  | some (.normal l) =>
    match findSubtag R .extlang l.language with
    | some r => match r.prefixes with
      | p :: _ => pure (p ++ '-' :: c)
      | [] => pure c
    | none => pure c
  | _ => pure c

/-! ## §4.1 Guidance that can be checked -/

/-- §4.1 rule 2: "The field 'Suppress-Script' in the primary or extended language record ...
defines when users SHOULD NOT include a script subtag with a particular primary language
subtag." -/
def suppressScriptViolation (R : Registry) (s : Str) : Bool :=
  match parseTag s with
  | some (.normal l) =>
    match l.script, (findSubtag R .language l.language).bind (·.suppressScript) with
    | some sc, some sup => eqCI sc sup
    | _, _ => false
  | _ => false

/-- §4.1 rule 3: "If a tag or subtag has a 'Preferred-Value' field in its registry entry, then
the value of that field SHOULD be used". -/
def hasPreferredAlternative (R : Registry) (s : Str) : Bool :=
  match canonicalize R s with
  | some c => !eqCI c s
  | none => false

/-- §3.1.8: "when including an extended language or a variant subtag that has at least one
'Prefix' in a language tag, the resulting tag SHOULD match at least one of the subtag's 'Prefix'
fields using the "Extended Filtering" algorithm (see [RFC4647]), and each of the subtags in that
'Prefix' SHOULD appear before the subtag itself"; for '1994' with prefixes "sl-rozaj",
"sl-rozaj-biske", ...: "it SHOULD appear following any of these variants in a tag".  So in
addition every subtag of the tag that occurs in any 'Prefix' of the subtag occurs before it. -/
def prefixOk (R : Registry) (s : Str) : Bool :=
  match parseTag s with
  | some (.normal l) =>
    let subs := splitOn '-' s
    let check (ty : RecType) (x : Str) : Bool :=
      match findSubtag R ty x with
      | some r =>
        r.prefixes.isEmpty ||
        r.prefixes.any (fun p => extendedMatch p s &&
          (let before := subs.takeWhile (fun y => !eqCI y x)
           (rangeSubtags p).all (fun ps => before.any (eqCI ps)))) &&
        (let before := subs.takeWhile (fun y => !eqCI y x)
         r.prefixes.all (fun p => (rangeSubtags p).all (fun ps =>
           !subs.any (eqCI ps) || before.any (eqCI ps))))
      | none => true
    l.extlang.all (check .extlang) && l.variants.all (check .variant)
  | _ => true

/-- §3.1.8: "Such a conflict would occur when no valid tag could be constructed that would
contain the prefix, such as when two subtags each have a 'Prefix' that contains the other
subtag" (the two-subtag case named in the text). -/
def prefixConflict (R : Registry) (a b : Str) : Bool :=
  let has (x y : Str) : Bool :=
    (findSubtag R .variant x).any (fun r => r.prefixes.any (fun p => (rangeSubtags p).any (eqCI y)))
  has a b && has b a

end Owl2Verify.SemWeb.Full.IriLang
