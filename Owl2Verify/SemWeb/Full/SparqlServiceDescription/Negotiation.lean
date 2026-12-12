import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Core

/-!
# Section 2: "SHOULD use content negotiation [CONNEG] if available in other RDF representations"

[CONNEG] is HTTP/1.1 (RFC 2616) Section 12; the client's preferences are the `Accept` header of
RFC 2616 Section 14.1.  This file transcribes the parts of 14.1 that decide which media types a
client accepts and how much: media ranges with `*` wildcards, quality values `q`, "the most
specific reference has precedence", and "If no Accept header field is present, then it is assumed
that the client accepts all media types".  Modelling notes: the header is already split at commas
(one list element per media range, as in `HttpRequest.accept`); media-type parameters other than
`q` (for example `level=1`) and `accept-extension`s are ignored; q-values are kept in thousandths.
-/

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-- RFC 2616 14.1 `media-range [ accept-params ]`: type, subtype (either may be `*`) and the
quality value in thousandths (`q=0.5` is 500; default 1000). -/
structure MediaRange where
  type : String
  subtype : String
  q : Nat
  deriving DecidableEq, Repr

/-- Split a character list at every occurrence of `c`. -/
def splitChars (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: xs =>
    match splitChars c xs with
    | [] => [[x]]
    | p :: ps => if x == c then [] :: p :: ps else (x :: p) :: ps

/-- Drop leading and trailing spaces and tabs. -/
def trimChars (l : List Char) : List Char :=
  ((l.dropWhile (fun c => c == ' ' || c == '\t')).reverse.dropWhile (fun c => c == ' ' || c == '\t')).reverse

/-- Value of a decimal digit. -/
def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- RFC 2616 3.9 `qvalue = ( "0" [ "." 0*3DIGIT ] ) | ( "1" [ "." 0*3("0") ] )`, in thousandths.
A value that does not match the grammar is read as 1000 (the parameter is ignored). -/
def parseQ : List Char → Nat
  | ['0'] => 0
  | '0' :: '.' :: ds =>
      if ds.length ≤ 3 && ds.all Char.isDigit then
        let d := ds ++ List.replicate (3 - ds.length) '0'
        d.foldl (fun acc c => acc * 10 + digitVal c) 0
      else 1000
  | _ => 1000

/-- Parse one media range with its parameters, e.g. `text/turtle;q=0.9`. -/
def parseMediaRange (s : String) : MediaRange :=
  match splitChars ';' s.toList with
  | [] => ⟨"", "", 1000⟩
  | mt :: params =>
    let (ty, st) := match splitChars '/' (trimChars mt) with
      | [a, b] => (String.ofList (trimChars a), String.ofList (trimChars b))
      | _ => (String.ofList (trimChars mt), "")
    let qs := params.filterMap (fun p => match trimChars p with
      | 'q' :: '=' :: v => some (parseQ (trimChars v))
      | _ => none)
    ⟨ty, st, qs.headD 1000⟩

/-- The `type/subtype` of a media type, ignoring parameters. -/
def mediaTypeParts (m : String) : String × String :=
  match splitChars ';' m.toList with
  | [] => ("", "")
  | mt :: _ => match splitChars '/' (trimChars mt) with
    | [a, b] => (String.ofList (trimChars a), String.ofList (trimChars b))
    | _ => (String.ofList (trimChars mt), "")

/-- How specifically a media range matches a media type: 2 exact, 1 `type/*`, 0 `*/*`. -/
def matchLevel (r : MediaRange) (m : String) : Option Nat :=
  let (t, s) := mediaTypeParts m
  if r.type == t && r.subtype == s then some 2
  else if r.type == t && r.subtype == "*" then some 1
  else if r.type == "*" && r.subtype == "*" then some 0
  else none

/-- RFC 2616 14.1: the quality the client gives media type `m`: with no `Accept` header 1000
("accepts all media types"); otherwise the `q` of the most specific matching range ("the most
specific reference has precedence"; the first one if several are equally specific), and 0 if no
range matches. -/
def qualityOf (items : List MediaRange) (m : String) : Nat :=
  if items.isEmpty then 1000 else
  (items.foldl (fun (best : Option (Nat × Nat)) r =>
      match matchLevel r m, best with
      | some l, none => some (l, r.q)
      | some l, some (bl, bq) => if l > bl then some (l, r.q) else some (bl, bq)
      | none, b => b) none).elim 0 (·.2)

/-- The parsed `Accept` header of a request. -/
def acceptItems (r : HttpRequest) : List MediaRange := r.accept.map parseMediaRange

/-- Section 2 "SHOULD use content negotiation", with RFC 2616 14.1 preferences: whenever the
client accepts (q > 0) at least one of the RDF media types the service can produce (`offered`),
the description is returned in an offered media type that the client prefers at least as much as
every other offered one. -/
def NegotiatesContentQ (svc : SparqlService) (offered : List String) : Prop :=
  ∀ r, IsDescriptionRequest svc.endpoint r →
    (∃ m ∈ offered, qualityOf (acceptItems r) m > 0) →
    (svc.serve r).mediaType ∈ offered ∧
    ∀ m ∈ offered, qualityOf (acceptItems r) m ≤ qualityOf (acceptItems r) (svc.serve r).mediaType

/-- Server-side choice: the first offered media type of maximal quality, if it has quality > 0. -/
def bestOf (q : String → Nat) : List String → Option String
  | [] => none
  | m :: ms =>
    match bestOf q ms with
    | none => if q m > 0 then some m else none
    | some b => if q m ≥ q b then some m else some b

/-- If `bestOf` finds nothing, every element has quality 0. -/
theorem bestOf_none_zero (q : String → Nat) : ∀ (l : List String), bestOf q l = none →
    ∀ m ∈ l, 0 < q m → False := by
  intro l
  induction l with
  | nil => intro _ m hm; cases hm
  | cons x xs ih =>
    intro h m hm hq
    simp only [bestOf] at h
    cases hb : bestOf q xs with
    | none =>
      rw [hb] at h
      by_cases hx : q x > 0
      · simp [hx] at h
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hx hq
        · exact ih hb m hm hq
    | some c =>
      rw [hb] at h
      by_cases hx : q x ≥ q c <;> simp [hx] at h

/-- `bestOf` returns an element of the list, of positive and maximal quality. -/
theorem bestOf_spec (q : String → Nat) : ∀ (l : List String) (b : String), bestOf q l = some b →
    b ∈ l ∧ 0 < q b ∧ ∀ m ∈ l, q m ≤ q b := by
  intro l
  induction l with
  | nil => intro b h; cases h
  | cons x xs ih =>
    intro b h
    simp only [bestOf] at h
    cases hb : bestOf q xs with
    | none =>
      rw [hb] at h
      by_cases hx : q x > 0
      · simp only [hx, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self .., hx, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_refl _
        · have : q m = 0 := Classical.byContradiction fun hne =>
            bestOf_none_zero q xs hb m hm (Nat.pos_of_ne_zero hne)
          rw [this]; exact Nat.zero_le _
      · simp [hx] at h
    | some c =>
      rw [hb] at h
      obtain ⟨hc, hqc, hall⟩ := ih c hb
      by_cases hge : q x ≥ q c
      · simp only [hge, ite_true, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self .., by omega, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Nat.le_refl _
        · exact Nat.le_trans (hall m hm) hge
      · simp only [hge, ite_false, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem _ hc, hqc, ?_⟩
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · exact hall m hm

/-- If some offered type has positive quality, `bestOf` finds one. -/
theorem bestOf_isSome (q : String → Nat) (l : List String) (h : ∃ m ∈ l, 0 < q m) :
    (bestOf q l).isSome = true := by
  cases hb : bestOf q l with
  | some _ => rfl
  | none =>
    obtain ⟨m, hm, hq⟩ := h
    exact (bestOf_none_zero q l hb m hm hq).elim

/-- A service that negotiates: it answers description requests with the client's preferred
offered media type, and, when the client accepts none of them, still with the first offered one
(RFC 2616 10.4.7 allows a server to return a response that is not acceptable to the client; the
conformance clause of Section 5 requires RDF content in any case). -/
def negotiatingService (ep : String) (offered : List String) (dflt : String)
    (body : String → String) : SparqlService where
  endpoint := ep
  serve r :=
    match bestOf (qualityOf (acceptItems r)) offered with
    | some m => ⟨200, m, body m⟩
    | none => ⟨200, dflt, body dflt⟩

/-- Every negotiating service satisfies the content-negotiation SHOULD of Section 2. -/
theorem negotiatingService_negotiatesQ (ep : String) (offered : List String) (dflt : String)
    (body : String → String) :
    NegotiatesContentQ (negotiatingService ep offered dflt body) offered := by
  intro r _ hex
  have hs := bestOf_isSome (qualityOf (acceptItems r)) offered hex
  simp only [negotiatingService]
  cases hb : bestOf (qualityOf (acceptItems r)) offered with
  | none => rw [hb] at hs; cases hs
  | some m =>
    obtain ⟨hm, _, hall⟩ := bestOf_spec _ offered m hb
    exact ⟨hm, hall⟩

/-! Checks of the Accept-header reading against RFC 2616 14.1 and its examples. -/

/-- RFC 2616 14.1 example "audio/*; q=0.2, audio/basic": `audio/basic` is preferred (1000) and
other audio types get 200. -/
theorem rfc2616_audio_example :
    qualityOf (["audio/*; q=0.2", "audio/basic"].map parseMediaRange) "audio/basic" = 1000 ∧
    qualityOf (["audio/*; q=0.2", "audio/basic"].map parseMediaRange) "audio/x-wav" = 200 ∧
    qualityOf (["audio/*; q=0.2", "audio/basic"].map parseMediaRange) "text/plain" = 0 := by
  decide

/-- RFC 2616 14.1 example "text/plain; q=0.5, text/html, text/x-dvi; q=0.8, text/x-c":
`text/html` and `text/x-c` 1000, `text/x-dvi` 800, `text/plain` 500. -/
theorem rfc2616_text_example :
    let a := ["text/plain; q=0.5", "text/html", "text/x-dvi; q=0.8", "text/x-c"].map parseMediaRange
    qualityOf a "text/html" = 1000 ∧ qualityOf a "text/x-c" = 1000 ∧
    qualityOf a "text/x-dvi" = 800 ∧ qualityOf a "text/plain" = 500 := by
  decide

/-- RFC 2616 14.1 precedence example "text/*;q=0.3, text/html;q=0.7, text/html;level=1,
text/html;level=2;q=0.4, */*;q=0.5": with parameters other than q ignored (modelling note),
`text/html` gets the first exact range, 700; `text/plain` 300; `image/jpeg` 500. -/
theorem rfc2616_precedence_example :
    let a := ["text/*;q=0.3", "text/html;q=0.7", "text/html;level=1",
              "text/html;level=2;q=0.4", "*/*;q=0.5"].map parseMediaRange
    qualityOf a "text/html" = 700 ∧ qualityOf a "text/plain" = 300 ∧
    qualityOf a "image/jpeg" = 500 := by
  decide

/-- No Accept header: every media type is acceptable with quality 1000. -/
theorem no_accept_accepts_all : qualityOf [] "application/rdf+xml" = 1000 := by decide

/-- `q=0` means "not acceptable". -/
theorem q_zero_not_acceptable :
    qualityOf (["text/turtle;q=0"].map parseMediaRange) "text/turtle" = 0 := by
  decide

end Owl2Verify.SemWeb.Full.SparqlServiceDescription
