import Owl2Verify.SemWeb.Full.Rdf12.Concepts

/-!
  Owl2Verify.SemWeb.Full.Rdf12.Versions: RDF 1.2 Concepts, Sections 1.10 (version announcement),
  2 (conformance levels), 2.1 (version labels), 7 (symmetric and generalized datasets) and
  Appendix C (versions and HTTP content negotiation).  Completion pass, December 2026.  The
  earlier, simpler definitions (`VersionAnnouncement`, `Graph.ConformsTo`, `Graph.MeetsLevel`) stay
  in Concepts.lean under their names; this file adds the parts they left out.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

/-! ## 2.1 Version labels as strings -/

/-- Concepts 2.1: the version label strings, read back. -/
def VersionLabel.ofText : String → Option VersionLabel
  | "1.2" => some .v12
  | "1.2-basic" => some .v12basic
  | "1.1" => some .v11
  | _ => none

theorem VersionLabel.ofText_toText (v : VersionLabel) : VersionLabel.ofText v.toText = some v := by
  cases v <;> decide

/-- The order of the labels: "1.1" below "1.2-basic" below "1.2" (Concepts 2.1: data valid under a
lower label is valid under the higher ones). -/
def VersionLabel.rank : VersionLabel → Nat
  | .v11 => 0 | .v12basic => 1 | .v12 => 2

def VersionLabel.le (a b : VersionLabel) : Prop := a.rank ≤ b.rank

/-! ## 1.10 / Appendix C: the `version` parameter of a media type -/

/-- ASCII lower-casing of a character list. -/
def lowerChars (l : List Char) : List Char := l.map Char.toLower

/-- Drop leading and trailing spaces and tabs (HTTP "OWS"). -/
def trimOWS (l : List Char) : List Char :=
  ((l.dropWhile (fun c => c = ' ' || c = '\t')).reverse.dropWhile (fun c => c = ' ' || c = '\t')).reverse

/-- Split a character list at every `sep`. -/
def splitChars (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = sep then [] :: splitChars sep cs
    else match splitChars sep cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

/-- Remove one pair of surrounding double quotes (an HTTP quoted-string without escapes). -/
def unquote (l : List Char) : List Char :=
  match l with
  | '"' :: rest => if rest.getLast? = some '"' then rest.dropLast else l
  | _ => l

/-- RFC 9110 5.6.2 `tchar`: "!" / "#" / "$" / "%" / "&" / "'" / "*" / "+" / "-" / "." / "^" / "_"
/ "`" / "|" / "~" / DIGIT / ALPHA. -/
def isTchar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') ||
  "!#$%&'*+-.^_`|~".toList.contains c

/-- RFC 9110 5.6.4 `qdtext`: HTAB / SP / %x21 / %x23-5B / %x5D-7E / obs-text (%x80-FF). -/
def isQdtext (c : Char) : Bool :=
  c = '\t' || c = ' ' || c.toNat = 0x21 || (0x23 ≤ c.toNat && c.toNat ≤ 0x5B) ||
  (0x5D ≤ c.toNat && c.toNat ≤ 0x7E) || (0x80 ≤ c.toNat && c.toNat ≤ 0xFF)

/-- RFC 9110 5.6.4 `quoted-pair = "\" ( HTAB / SP / VCHAR / obs-text )`: the escaped character. -/
def isQuotedPairChar (c : Char) : Bool :=
  c = '\t' || c = ' ' || (0x21 ≤ c.toNat && c.toNat ≤ 0x7E) || (0x80 ≤ c.toNat && c.toNat ≤ 0xFF)

/-- `OWS = *( SP / HTAB )` skipped. -/
def skipOWS (l : List Char) : List Char := l.dropWhile (fun c => c = ' ' || c = '\t')

/-- RFC 9110 5.6.4 `quoted-string = DQUOTE *( qdtext / quoted-pair ) DQUOTE`, after the opening
quote: the unescaped content and the rest after the closing quote. -/
def parseQuoted : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: r => some ([], r)
  | '\\' :: c :: r =>
    if isQuotedPairChar c then (parseQuoted r).map (fun p => (c :: p.1, p.2)) else none
  | c :: r => if isQdtext c then (parseQuoted r).map (fun p => (c :: p.1, p.2)) else none

/-- RFC 9110 5.6.6 `parameter-value = ( token / quoted-string )`: the value and the rest. -/
def parseParamValue : List Char → Option (List Char × List Char)
  | '"' :: r => parseQuoted r
  | l => let v := l.takeWhile isTchar
         if v.isEmpty then none else some (v, l.dropWhile isTchar)

/-- RFC 9110 8.3.1 `parameters = *( OWS ";" OWS [ parameter ] )`, `parameter = parameter-name "="
parameter-value`, `parameter-name = token`: the list of (name, unescaped value); `none` when the
text is not in the grammar.  Fuel: each step consumes at least one character. -/
def parseParams : Nat → List Char → Option (List (List Char × List Char))
  | 0, l => if (skipOWS l).isEmpty then some [] else none
  | n + 1, l =>
    match skipOWS l with
    | [] => some []
    | ';' :: r =>
      let r := skipOWS r
      match r with
      | [] => some []
      | ';' :: _ => parseParams n r
      | _ =>
        let name := r.takeWhile isTchar
        match r.dropWhile isTchar with
        | '=' :: r2 =>
          if name.isEmpty then none else
          match parseParamValue r2 with
          | some (v, rest) => (parseParams n rest).map (fun ps => (name, v) :: ps)
          | none => none
        | _ => none
    | _ => none

/-- RFC 9110 8.3.1 `media-type = type "/" subtype parameters`, `type = token`, `subtype = token`:
type, subtype and the parameters. -/
def parseMediaType (mt : String) : Option (List Char × List Char × List (List Char × List Char)) :=
  let l := mt.toList
  let ty := l.takeWhile isTchar
  match l.dropWhile isTchar with
  | '/' :: r =>
    let sub := r.takeWhile isTchar
    if ty.isEmpty || sub.isEmpty then none
    else (parseParams (r.length + 1) (r.dropWhile isTchar)).map (fun ps => (ty, sub, ps))
  | _ => none

/-- The value of the `version` parameter of a media type such as `text/turtle; version=1.2`
(Concepts 1.10 and Appendix C).  The media-type grammar of RFC 9110 8.3.1 (token characters,
OWS, quoted-strings with backslash escapes) is transcribed; parameter names are matched ASCII
case-insensitively; the first `version` parameter is taken. -/
def mediaTypeVersion (mt : String) : Option String :=
  (parseMediaType mt).bind fun (_, _, ps) =>
    (ps.find? fun p => lowerChars p.1 = "version".toList).map (fun p => String.ofList p.2)

/-- Concepts 1.10 example: `Content-Type: text/turtle; version=1.2`. -/
example : mediaTypeVersion "text/turtle; version=1.2" = some "1.2" := by decide +kernel
example : mediaTypeVersion "text/turtle;VERSION=\"1.2-basic\"" = some "1.2-basic" := by decide +kernel
/-- Appendix C: `Accept: text/turtle` carries no version. -/
example : mediaTypeVersion "text/turtle" = none := by decide +kernel
/-- Quoted-pair escapes and an ill-formed media type (no subtype, unterminated quote). -/
example : mediaTypeVersion "text/turtle; version=\"1\\.2\"" = some "1.2" := by decide +kernel
example : mediaTypeVersion "text/turtle; charset=utf-8; version=1.2;" = some "1.2" := by decide +kernel
example : mediaTypeVersion "text; version=1.2" = none := by decide +kernel
example : mediaTypeVersion "text/turtle; version=\"1.2" = none := by decide +kernel

/-! ## 1.10 Version announcement in a document -/

/-- A serialized document, abstractly: a sequence of in-line version announcements and triples
(the order in which a serializer writes them).  The concrete syntax is that of the RDF 1.2
serialization formats (Turtle `VERSION "1.2"` etc.), not of this document. -/
inductive DocItem where
  | version (label : String)
  | triple (t : Triple)

/-- The in-line announcement of a document: its first version directive. -/
def inlineVersion : List DocItem → Option String
  | [] => none
  | .version l :: _ => some l
  | .triple _ :: rest => inlineVersion rest

/-- The triples of a document, as a graph. -/
def docGraph (d : List DocItem) : Graph := fun t => DocItem.triple t ∈ d

/-- Concepts 2.1 table, "Syntax" column: the syntax features a triple needs, as the least
version label whose syntax allows it.  "1.2": triple terms; "1.2-basic": directional
language-tagged strings or `rdf:dirLangString` (RDF 1.1 has neither); otherwise "1.1". -/
def Triple.NeedsV12 (t : Triple) : Prop := ¬ t.OnlyBasic
def Triple.NeedsV12Basic (t : Triple) : Prop := ¬ t.NoDirection

/-- A triple "depends on" a version announced by `l` when the label is above "1.1" and the triple
uses a feature beyond "1.1". -/
def Triple.DependsOnVersion (t : Triple) : Prop := t.NeedsV12 ∨ t.NeedsV12Basic

/-- Concepts 2.1: "For serializations supporting in-line version announcement, the version
announcement SHOULD be made early in the document and certainly before serializing any feature
depending on that version." -/
def AnnouncedBeforeFeatures (d : List DocItem) : Prop :=
  ∀ (j : Nat) (t : Triple), d[j]? = some (DocItem.triple t) → t.DependsOnVersion →
    ∃ (k : Nat) (l : String), k < j ∧ d[k]? = some (DocItem.version l)

/-- Concepts 1.10: a full announcement: optional media-type parameter (the `version` parameter of
the Content-Type) and the document. -/
structure Announced where
  contentType : Option String
  doc : List DocItem

/-- Concepts 1.10: "When the version is indicated both in a media type parameter and in syntax,
they are expected to be the same.  Otherwise, parsers might signal an error or a warning about the
mismatch." -/
def Announced.Mismatch (a : Announced) : Prop :=
  ∃ mt v w, a.contentType = some mt ∧ mediaTypeVersion mt = some v ∧ inlineVersion a.doc = some w ∧ v ≠ w

/-- Concepts 1.10: "only RDF documents that make use of RDF 1.2-specific functionality are
encouraged to announce their version (i.e., for RDF documents that do not make use of RDF
1.2-specific functionality ... it is discouraged to announce a version)." -/
def Announced.FollowsAdvice (a : Announced) : Prop :=
  ((∃ mt v, a.contentType = some mt ∧ mediaTypeVersion mt = some v) ∨ (inlineVersion a.doc).isSome) ↔
    Graph.UsesRdf12Features (docGraph a.doc)

/-- Example (Concepts 1.10): `Content-Type: text/turtle; version=1.2` and an in-line `VERSION "1.2"`
agree. -/
example : ¬ Announced.Mismatch ⟨some "text/turtle; version=1.2", [.version "1.2"]⟩ := by
  rintro ⟨mt, v, w, h1, h2, h3, hne⟩
  cases h1
  have e1 : v = "1.2" := by
    have : mediaTypeVersion "text/turtle; version=1.2" = some "1.2" := by decide +kernel
    rw [this] at h2; exact (Option.some.inj h2).symm
  have e2 : w = "1.2" := by simp [inlineVersion] at h3; exact h3.symm
  exact hne (e1.trans e2.symm)

/-- ... whereas `version=1.2` against `VERSION "1.1"` is a mismatch. -/
example : Announced.Mismatch ⟨some "text/turtle; version=1.2", [.version "1.1"]⟩ :=
  ⟨_, "1.2", "1.1", rfl, by decide +kernel, rfl, by decide⟩

/-- Figure 3 written with the announcement first meets the "before any feature" rule. -/
example : AnnouncedBeforeFeatures [.version "1.2", .triple figure3] := by
  intro j t hj _
  match j, hj with
  | 1, _ => exact ⟨0, "1.2", by decide, rfl⟩
  | 0, h => cases h

/-- ... and with the announcement after the triple term it does not. -/
example : ¬ AnnouncedBeforeFeatures [.triple figure3, .version "1.2"] := by
  intro h
  obtain ⟨k, l, hk, hl⟩ := h 0 figure3 rfl (Or.inl fun hb => by
    have := hb figure3.o Triple.Appears.obj
    simp [figure3, Term.IsBasic] at this)
  omega

/-! ## 2.1 Version labels with literal well-formedness -/

/-- RDF 1.1 Concepts 3.3 (the 1.1 rule, for the "1.1" label): a language tag is present if and
only if the datatype IRI is rdf:langString, and no literal has a base direction (1.1 has none). -/
def Literal.WellFormed11 (B : LangSyntax) (l : Literal) : Prop :=
  (l.dt = rdfLangString → ∃ t, l.lang = some t ∧ t ≠ "" ∧ B.wellFormed t) ∧
  (l.dt ≠ rdfLangString → l.lang = none) ∧ l.dir = none

/-- Every literal appearing in the triple satisfies `P`. -/
def Triple.LitsSatisfy (P : Literal → Prop) (t : Triple) : Prop := ∀ l, t.Appears (.lit l) → P l

/-- Concepts 2.1 table with the literal rules of each version: "1.2": RDF 1.2 syntax; "1.2-basic":
RDF 1.2 syntax without triple terms; "1.1": RDF 1.1 syntax (version directive aside). -/
def Graph.ValidAs (B : LangSyntax) (G : Graph) : VersionLabel → Prop
  | .v12 => G.IsRdf ∧ ∀ t, G t → t.LitsSatisfy (Literal.WellFormed B)
  | .v12basic => G.IsRdf ∧ ∀ t, G t → t.OnlyBasic ∧ t.LitsSatisfy (Literal.WellFormed B)
  | .v11 => G.IsRdf ∧ ∀ t, G t → t.OnlyBasic ∧ t.LitsSatisfy (Literal.WellFormed11 B)

/-- Concepts 2.1: "data conforming to version "1.2-basic" is valid as data with version "1.2"". -/
theorem Graph.validAs_v12basic_v12 {B : LangSyntax} {G : Graph} (h : G.ValidAs B .v12basic) :
    G.ValidAs B .v12 :=
  ⟨h.1, fun t ht => (h.2 t ht).2⟩

/-- An RDF 1.1 literal that is not `rdf:dirLangString`-typed is an RDF 1.2 well-formed literal. -/
theorem Literal.wellFormed_of_wellFormed11 {B : LangSyntax} {l : Literal} (h : l.WellFormed11 B)
    (hd : l.dt ≠ rdfDirLangString) : l.WellFormed B := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, fun e => absurd e hd, fun _ => h3⟩
  · rintro (e | e)
    · exact h1 e
    · exact absurd e hd
  · intro hn; exact h2 (fun e => hn (Or.inl e))

/-- Concepts 2.1: "Data conforming to version "1.1" is valid as data with version "1.2-basic"",
proved for data in which `rdf:dirLangString` is not used as a datatype IRI. -/
theorem Graph.validAs_v11_v12basic {B : LangSyntax} {G : Graph} (h : G.ValidAs B .v11)
    (hd : ∀ t, G t → t.LitsSatisfy (fun l => l.dt ≠ rdfDirLangString)) : G.ValidAs B .v12basic :=
  ⟨h.1, fun t ht => ⟨(h.2 t ht).1, fun l hl =>
    Literal.wellFormed_of_wellFormed11 ((h.2 t ht).2 l hl) (hd t ht l hl)⟩⟩

/-- The terms appearing in a triple whose object is basic are its three components. -/
theorem Triple.appears_of_basicObj {x : Term} {t : Triple} (h : t.Appears x)
    (ho : t.o.IsBasic = true) : x = t.s ∨ x = t.p ∨ x = t.o := by
  cases h with
  | subj => exact .inl rfl
  | pred => exact .inr (.inl rfl)
  | obj => exact .inr (.inr rfl)
  | nested _ => simp [Term.IsBasic] at ho

/-- The RDF 1.1 graph `ex:s ex:p "x"^^rdf:dirLangString` (legal in RDF 1.1, where
`rdf:dirLangString` is an ordinary IRI and the literal has an unknown datatype). -/
def gDirLang11 : Graph := fun t =>
  t = ⟨exI "s", .iri ⟨"http://example.org/p"⟩, .lit ⟨"x", rdfDirLangString, none, none⟩⟩

/-- Observation 14: without that side condition the sentence fails: `ex:s ex:p
"x"^^rdf:dirLangString` is valid "1.1" data but is not valid "1.2-basic" data (RDF 1.2 Concepts 3.4
requires a language tag and a base direction for that datatype IRI). -/
theorem v11_not_v12basic : gDirLang11.ValidAs ⟨fun _ => True⟩ .v11 ∧
    ¬ gDirLang11.ValidAs ⟨fun _ => True⟩ .v12basic := by
  have hrdf : gDirLang11.IsRdf := by
    intro t ht; cases ht; exact Triple.IsRdf.basic rfl rfl rfl
  have hne : rdfDirLangString ≠ rdfLangString := by decide +kernel
  refine ⟨⟨hrdf, fun t ht => ?_⟩, fun h => ?_⟩
  · cases ht
    refine ⟨fun x hx => ?_, fun l hl => ?_⟩
    · cases hx <;> rfl
    · rcases Triple.appears_of_basicObj hl rfl with e | e | e
      · simp [exI] at e
      · simp at e
      · simp only [Term.lit.injEq] at e; subst e
        exact ⟨fun e => absurd e hne, fun _ => rfl, rfl⟩
  · obtain ⟨_, _, hdir, _⟩ := (h.2 _ rfl).2 ⟨"x", rdfDirLangString, none, none⟩
      (Triple.Appears.obj (t := ⟨exI "s", .iri ⟨"http://example.org/p"⟩,
        .lit ⟨"x", rdfDirLangString, none, none⟩⟩))
    obtain ⟨d, hd⟩ := hdir rfl
    cases hd

/-! ## 2 Conformance levels for datasets -/

/-- Concepts 2: "Full conformance supports graphs and datasets with triples that contain triple
terms.  Basic conformance only supports graphs and/or datasets with triples that only contain basic
RDF terms". -/
def Dataset.MeetsLevel (D : Dataset) : ConformanceLevel → Prop
  | .full => D.IsRdf
  | .basic => D.IsRdf ∧ (∀ t, D.default t → t.OnlyBasic) ∧
      ∀ n g, D.named n = some g → ∀ t, g t → t.OnlyBasic

theorem Dataset.basic_to_full {D : Dataset} (h : D.MeetsLevel .basic) : D.MeetsLevel .full := h.1

/-- A dataset at a level has all its graphs at that level. -/
theorem Dataset.meetsLevel_default {D : Dataset} {c : ConformanceLevel} (h : D.MeetsLevel c) :
    D.default.MeetsLevel c := by
  cases c
  · exact h.1
  · exact ⟨h.1.1, h.2.1⟩

/-! ## 7.1 / 7.2 Symmetric and generalized graphs and datasets -/

/-- Concepts 7.1: "A symmetric RDF graph is a set of symmetric RDF triples." -/
def Graph.IsSymmetric (G : Graph) : Prop := ∀ t, G t → t.IsSymmetric

/-- Concepts 7.1: "A symmetric RDF dataset comprises a distinguished symmetric RDF graph, and zero
or more pairs that each associate an IRI or a blank node with a symmetric RDF graph." -/
def Dataset.IsSymmetric (D : Dataset) : Prop :=
  D.default.IsSymmetric ∧ ∀ n g, D.named n = some g → n.isIriOrBnode = true ∧ g.IsSymmetric

/-- Concepts 7.2: "A generalized RDF dataset comprises a distinguished generalized RDF graph, and
zero or more pairs each associating an IRI, a blank node, a literal, or a triple term ... to a
generalized RDF graph."  Every `Dataset` value is one (names are arbitrary `Term`s). -/
theorem Dataset.isGeneralized (D : Dataset) : D.IsGeneralized := trivial

/-- Every RDF triple is a symmetric RDF triple (7.1: symmetric triples differ "only by allowing"
more terms in subject position). -/
theorem Triple.IsRdf.isSymmetric {t : Triple} (h : t.IsRdf) : t.IsSymmetric := by
  induction h with
  | basic hs hp ho =>
    rename_i s _ _
    exact .basic (Term.isBasic_of_iriOrBnode hs) hp ho
  | nested hs hp _ ih =>
    rename_i s _ _ _ _
    exact .nestedO (Term.isBasic_of_iriOrBnode hs) hp ih

theorem Dataset.IsRdf.isSymmetric {D : Dataset} (h : D.IsRdf) : D.IsSymmetric :=
  ⟨fun t ht => (h.1 t ht).isSymmetric,
   fun n g hg => ⟨(h.2 n g hg).1, fun t ht => ((h.2 n g hg).2 t ht).isSymmetric⟩⟩

/-- Concepts 7.1: a literal subject is allowed in a symmetric triple. -/
example : Triple.IsSymmetric ⟨.lit (Literal.simple "x"), .iri ⟨"http://example.org/p"⟩, exI "o"⟩ :=
  .basic rfl rfl rfl

/-- ... but a literal predicate is not. -/
example : ¬ Triple.IsSymmetric ⟨exI "s", .lit (Literal.simple "x"), exI "o"⟩ := by
  intro h; cases h <;> simp_all [Term.isIri]

/-! ## Appendix C.1 Server considerations: downgrading data -/

/-- C.1: "Drop any triple that contains a triple term (downgrading from version "1.2" to
"1.2-basic")." -/
def Graph.dropTripleTerms (G : Graph) : Graph := fun t => G t ∧ t.OnlyBasic

theorem Graph.dropTripleTerms_basic {G : Graph} (h : G.IsRdf) : G.dropTripleTerms.MeetsLevel .basic :=
  ⟨fun t ht => h t ht.1, fun _ ht => ht.2⟩

/-- Apply a literal transformation to every literal of a term. -/
def Term.mapLit (f : Literal → Literal) : Term → Term
  | .lit l => .lit (f l)
  | .tt s p o => .tt (s.mapLit f) (p.mapLit f) (o.mapLit f)
  | t => t

def Triple.mapLit (f : Literal → Literal) (t : Triple) : Triple :=
  ⟨t.s.mapLit f, t.p.mapLit f, t.o.mapLit f⟩

/-- C.1: "Turn directional language-tagged strings into language-tagged string by dropping their
base direction (downgrading from version "1.2" or "1.2-basic" to "1.1")." -/
def Literal.dropDir (l : Literal) : Literal :=
  if l.dt = rdfDirLangString then { l with dt := rdfLangString, dir := none } else l

/-- C.1: "Replace directional language-tagged strings with typed literals having a datatype IRI in
the i18n namespace, as defined in [JSON-LD11]".  The construction of the i18n datatype IRI from the
language tag and the direction is JSON-LD 1.1's: PARAMETER `i18n`. -/
def Literal.toI18n (i18n : RdfString → BaseDir → Iri) (l : Literal) : Literal :=
  match l.lang, l.dir with
  | some t, some d => if l.dt = rdfDirLangString then ⟨l.lex, i18n t d, none, none⟩ else l
  | _, _ => l

def Graph.mapLit (f : Literal → Literal) (G : Graph) : Graph :=
  fun t' => ∃ t, G t ∧ Triple.mapLit f t = t'

theorem Term.mapLit_isIriOrBnode (f : Literal → Literal) (t : Term) :
    (t.mapLit f).isIriOrBnode = t.isIriOrBnode := by cases t <;> rfl
theorem Term.mapLit_isIri (f : Literal → Literal) (t : Term) : (t.mapLit f).isIri = t.isIri := by
  cases t <;> rfl
theorem Term.mapLit_isBasic (f : Literal → Literal) (t : Term) : (t.mapLit f).IsBasic = t.IsBasic := by
  cases t <;> rfl

/-- Literal rewriting keeps RDF triples RDF triples. -/
theorem Triple.IsRdf.mapLit (f : Literal → Literal) {t : Triple} (h : t.IsRdf) :
    (t.mapLit f).IsRdf := by
  induction h with
  | basic hs hp ho =>
    exact .basic (by rw [Term.mapLit_isIriOrBnode]; exact hs) (by rw [Term.mapLit_isIri]; exact hp)
      (by rw [Term.mapLit_isBasic]; exact ho)
  | nested hs hp _ ih =>
    exact .nested (by rw [Term.mapLit_isIriOrBnode]; exact hs) (by rw [Term.mapLit_isIri]; exact hp) ih

/-- Terms appearing in a rewritten triple are rewritten terms. -/
theorem Triple.appears_mapLit {f : Literal → Literal} {x : Term} {t : Triple}
    (h : (t.mapLit f).Appears x) : ∃ y, t.Appears y ∧ x = y.mapLit f := by
  obtain ⟨s, p, o⟩ := t
  generalize e : Triple.mapLit f ⟨s, p, o⟩ = u at h
  induction h generalizing s p o with
  | subj => cases e; exact ⟨s, Triple.Appears.subj (t := ⟨s, p, o⟩), rfl⟩
  | pred => cases e; exact ⟨p, Triple.Appears.pred (t := ⟨s, p, o⟩), rfl⟩
  | obj => cases e; exact ⟨o, Triple.Appears.obj (t := ⟨s, p, o⟩), rfl⟩
  | nested _ ih =>
    rename_i a b c _ _
    simp only [Triple.mapLit, Triple.mk.injEq] at e
    obtain ⟨_, _, eo⟩ := e
    cases o with
    | tt a' b' c' =>
      simp only [Term.mapLit, Term.tt.injEq] at eo
      obtain ⟨rfl, rfl, rfl⟩ := eo
      obtain ⟨y, hy, rfl⟩ := ih a' b' c' rfl
      exact ⟨y, .nested hy, rfl⟩
    | iri _ => simp [Term.mapLit] at eo
    | bnode _ => simp [Term.mapLit] at eo
    | lit _ => simp [Term.mapLit] at eo

/-- C.1: dropping base directions removes every directional literal. -/
theorem Graph.mapLit_dropDir_noDirection {G : Graph} (hG : ∀ t, G t → t.LitsSatisfy
    (fun l => l.dir.isSome → l.dt = rdfDirLangString)) :
    ∀ t, G.mapLit Literal.dropDir t → t.NoDirection := by
  rintro _ ⟨t, ht, rfl⟩ x hx l rfl
  obtain ⟨y, hy, hxy⟩ := Triple.appears_mapLit hx
  cases y with
  | lit l0 =>
    simp only [Term.mapLit, Term.lit.injEq] at hxy
    subst hxy
    unfold Literal.dropDir
    by_cases hd : l0.dt = rdfDirLangString
    · simp only [hd, ite_true]
      exact ⟨trivial, by decide +kernel⟩
    · simp only [hd, ite_false]
      refine ⟨?_, hd⟩
      cases h : l0.dir with
      | none => rfl
      | some _ => exact absurd (hG t ht l0 hy (by simp [h])) hd
  | iri _ => simp [Term.mapLit] at hxy
  | bnode _ => simp [Term.mapLit] at hxy
  | tt _ _ _ => simp [Term.mapLit] at hxy

/-- C.1 example: `"x"@ar--rtl` becomes `"x"@ar`. -/
example : Literal.dropDir (Literal.dirLangStr "x" "ar" .rtl) = Literal.langStr "x" "ar" := by
  decide +kernel

/-! ## Appendix C.2 Client considerations -/

/-- C.2: "If a document has no stated version (either by HTTP header or internal), clients should
assume the maximum version that they support." -/
def assumedVersion (maxSupported : VersionLabel) (a : Announced) : Option VersionLabel :=
  match a.contentType.bind mediaTypeVersion, inlineVersion a.doc with
  | some v, _ => VersionLabel.ofText v
  | none, some w => VersionLabel.ofText w
  | none, none => some maxSupported

example : assumedVersion .v12 ⟨none, []⟩ = some .v12 := rfl

/-! ## 2.1 Note: the minimum version (Postel's law) -/

open Classical in
/-- 2.1 Note: "Implementations that produce data should announce the minimum version of RDF this
data complies with". -/
noncomputable def minimumVersion (B : LangSyntax) (G : Graph) : VersionLabel :=
  if G.ValidAs B .v11 then .v11 else if G.ValidAs B .v12basic then .v12basic else .v12

/-- The minimum version is minimal among the labels the data is valid as. -/
theorem minimumVersion_le {B : LangSyntax} {G : Graph} {v : VersionLabel} (h : G.ValidAs B v) :
    (minimumVersion B G).le v := by
  unfold minimumVersion VersionLabel.le
  cases v with
  | v11 => simp [h, VersionLabel.rank]
  | v12basic =>
    by_cases h1 : G.ValidAs B .v11
    · simp [h1, VersionLabel.rank]
    · simp [h1, h, VersionLabel.rank]
  | v12 =>
    by_cases h1 : G.ValidAs B .v11
    · simp [h1, VersionLabel.rank]
    · by_cases h2 : G.ValidAs B .v12basic
      · simp [h1, h2, VersionLabel.rank]
      · simp [h1, h2, VersionLabel.rank]

/-- ... and the data is valid as its minimum version whenever it is valid as some version. -/
theorem minimumVersion_valid {B : LangSyntax} {G : Graph} {v : VersionLabel} (h : G.ValidAs B v) :
    G.ValidAs B (minimumVersion B G) := by
  unfold minimumVersion
  by_cases h1 : G.ValidAs B .v11
  · simp [h1]
  · by_cases h2 : G.ValidAs B .v12basic
    · simp [h1, h2]
    · simp only [h1, h2, ite_false]
      cases v with
      | v12 => exact h
      | v12basic => exact absurd h h2
      | v11 => exact absurd h h1

end Owl2Verify.SemWeb.Full.Rdf12
