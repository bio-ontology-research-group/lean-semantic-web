import Owl2Verify.SemWeb.Full.Ldn.Protocol
/-!
  Owl2Verify.SemWeb.Full.Ldn.Receiver

  One executable LDN receiver (Section 3.3) with one Inbox, and proofs that it satisfies every
  MUST clause of `ReceiverConforms` and every SHOULD clause of `ReceiverShould`, for every
  environment `E` meeting `Env.WF` and every configuration meeting `RConfig.WF`.

  The receiver: GET / HEAD on the Inbox list the readable notifications with `ldp:contains`
  (plus any additional description of the Inbox, 3.3.2); OPTIONS answers `Allow` and
  `Accept-Post`; POST checks write access, media type, RDF syntax and constraints, then either
  creates the notification (201 + Location) or queues it (202 + status body); GET / HEAD on a
  notification return its graph in a negotiated RDF syntax.
-/

namespace Owl2Verify.SemWeb.Full.Ldn

/-- The receiver's state. -/
structure RState where
  /-- The Inbox URL. -/
  inbox : String
  /-- Stored notifications, newest first (a later entry with the same URL is shadowed). -/
  notes : List (String × Graph) := []
  /-- Notifications accepted for asynchronous processing. -/
  queue : List Graph := []
  /-- Counter used to mint notification URLs. -/
  counter : Nat := 0
  /-- "Any additional description about the Inbox itself" (3.3.2), e.g. `ldp:constrainedBy`. -/
  descr : Graph := []
  deriving Repr

/-- The receiver's policy (all of it is left to the receiver by the document). -/
structure RConfig where
  /-- RDF media types accepted on POST besides JSON-LD (3.3.1 MAY). -/
  inTypes : List String := []
  /-- RDF media types offered on GET besides JSON-LD. -/
  outTypes : List String := []
  /-- Read access ("subject to the requester's access"). -/
  canRead : Request → String → Bool := fun _ _ => true
  /-- Write access / sender verification (3.3.3, 3.3.4). -/
  canWrite : Request → Bool := fun _ => true
  /-- Constraints on notifications (3.3.1, 5.1). -/
  constraintsOk : Graph → Bool := fun _ => true
  /-- Process this notification asynchronously (3.3.1). -/
  async : Graph → Bool := fun _ => false
  /-- Mint the URL of a new notification from the Inbox URL and the counter. -/
  mint : String → Nat → String

/-- What the configuration must satisfy. -/
structure RConfig.WF (E : Env) (c : RConfig) : Prop where
  /-- A minted notification URL is never the Inbox URL. -/
  mint_ne : ∀ i k, c.mint i k ≠ i
  /-- The `Accept-Post` value the receiver writes reads back as its list of types. -/
  acceptPost : E.acceptPostTypes [("Accept-Post", joinWith ", " (jsonLd :: c.inTypes))] =
    jsonLd :: c.inTypes
  /-- `Content-Type: application/ld+json` reads as the JSON-LD media type. -/
  jsonLdType : E.parseMediaType jsonLd = some (.plain jsonLd)

/-- The graph stored under a URL (first entry wins). -/
def lookupNote (notes : List (String × Graph)) (u : String) : Option Graph :=
  (notes.find? (fun p => p.1 = u)).map (·.2)

/-- The notifications of the Inbox as consumers see them: entries that are not shadowed and
not the Inbox URL. -/
def RState.visible (st : RState) : List (String × Graph) :=
  st.notes.filter (fun p => decide (p.1 ≠ st.inbox) && decide (lookupNote st.notes p.1 = some p.2))

/-- 3.3.2: the Inbox listing graph for a requester. -/
def listingGraph (c : RConfig) (st : RState) (req : Request) : Graph :=
  ((st.visible.filter (fun p => c.canRead req p.1)).map (fun p => tri st.inbox ldpContains p.1))
    ++ st.descr.filter (fun t => t.p ≠ ldpContains)

/-- Answer with a graph in a negotiated RDF syntax (RFC 7231 3.4; the base is the request
URL). -/
def represent (E : Env) (offer : List String) (req : Request) (g : Graph) : Response :=
  match E.negotiate (req.headers.get? "Accept") offer with
  | none => { status := 406 }
  | some m =>
    match E.parseMediaType m with
    | none => { status := 500 }
    | some mt =>
      match E.serialize mt req.url g with
      | none => { status := 500 }
      | some b => { status := 200, headers := [("Content-Type", m)], body := some b }

/-- A HEAD response: the GET response without body. -/
def Response.noBody (r : Response) : Response := { r with body := none }

/-- The OPTIONS response on the Inbox (3.3.1 Receiver example 1). -/
def optionsResp (c : RConfig) : Response :=
  { status := 200,
    headers := [("Allow", "GET, HEAD, OPTIONS, POST"),
                ("Accept-Post", joinWith ", " (jsonLd :: c.inTypes))] }

/-- 3.3.1: handling a POST on the Inbox. -/
def handlePost (E : Env) (c : RConfig) (st : RState) (req : Request) :
    Response × RState × Outcome :=
  if c.canWrite req = false then ({ status := 403 }, st, .rejected) else
  match E.contentType req.headers with
  | none => ({ status := 415 }, st, .rejected)
  | some m =>
    if !(decide (m.essence = jsonLd) || decide (m.essence ∈ c.inTypes)) then
      ({ status := 415 }, st, .rejected)
    else
      match E.bodyGraph (c.mint st.inbox st.counter) req.headers req.body with
      | none => ({ status := 400 }, st, .rejected)
      | some g =>
        if c.constraintsOk g = false then ({ status := 422 }, st, .rejected)
        else if c.async g then
          ({ status := 202, body := some "Notification queued for processing." },
           { st with queue := g :: st.queue, counter := st.counter + 1 }, .queued)
        else
          ({ status := 201, headers := [("Location", c.mint st.inbox st.counter)] },
           { st with notes := (c.mint st.inbox st.counter, g) :: st.notes,
                     counter := st.counter + 1 }, .created (c.mint st.inbox st.counter))

/-- The receiver's transition function. -/
def serve (E : Env) (c : RConfig) (st : RState) (req : Request) : Response × RState × Outcome :=
  if req.url = st.inbox then
    match req.method with
    | .GET =>
      (if c.canRead req st.inbox then represent E (jsonLd :: c.outTypes) req (listingGraph c st req)
       else { status := 403 }, st, .other)
    | .HEAD =>
      ((if c.canRead req st.inbox then represent E (jsonLd :: c.outTypes) req (listingGraph c st req)
        else { status := 403 }).noBody, st, .other)
    | .OPTIONS => (optionsResp c, st, .other)
    | .POST => handlePost E c st req
    | _ => ({ status := 405, headers := [("Allow", "GET, HEAD, OPTIONS, POST")] }, st, .other)
  else
    match lookupNote st.notes req.url with
    | none => ({ status := 404 }, st, .other)
    | some g =>
      match req.method with
      | .GET =>
        (if c.canRead req req.url then represent E (jsonLd :: c.outTypes) req g
         else { status := 403 }, st, .other)
      | .HEAD =>
        ((if c.canRead req req.url then represent E (jsonLd :: c.outTypes) req g
          else { status := 403 }).noBody, st, .other)
      | .OPTIONS => ({ status := 200, headers := [("Allow", "GET, HEAD, OPTIONS")] }, st, .other)
      | _ => ({ status := 405, headers := [("Allow", "GET, HEAD, OPTIONS")] }, st, .other)

/-- The reference receiver as a `ReceiverSys`. -/
def refReceiver (E : Env) (c : RConfig) : ReceiverSys RState where
  inboxes st := [st.inbox]
  notifications st i := if i = st.inbox then st.visible else []
  canRead _ req u := c.canRead req u
  canWrite _ req := c.canWrite req
  constraintsOk _ _ g := c.constraintsOk g
  postBase st _ := c.mint st.inbox st.counter
  step := serve E c

/-! ## Lemmas -/

theorem get_contentType (m : String) :
    Headers.get? [("Content-Type", m)] "Content-Type" = some m := by
  simp [Headers.get?, Headers.getAll]

theorem represent_status (E : Env) (o : List String) (req : Request) (g : Graph) :
    (represent E o req g).status = 200 ∨ (represent E o req g).status = 406 ∨
    (represent E o req g).status = 500 := by
  unfold represent; split
  · simp
  · split
    · simp
    · split <;> simp

theorem represent_graph (E : Env) (hE : E.WF) (o : List String) (req : Request) (g : Graph)
    (h : (represent E o req g).status = 200) :
    E.bodyGraph req.url (represent E o req g).headers (represent E o req g).body = some g := by
  unfold represent at h ⊢
  split at h
  · simp at h
  · rename_i m hm
    split at h
    · simp at h
    · rename_i mt hmt
      split at h
      · simp at h
      · rename_i b hb
        simp only [hm, hmt, hb, Env.bodyGraph, Env.contentType, get_contentType, Option.bind_some]
        exact hE.roundTrip _ _ _ _ hb

theorem represent_jsonLd (E : Env) (hE : E.WF) (c : RConfig) (hc : RConfig.WF E c)
    (req : Request) (g : Graph) (ha : req.headers.get? "Accept" = some jsonLd)
    (h : (represent E (jsonLd :: c.outTypes) req g).status = 200) :
    (E.contentType (represent E (jsonLd :: c.outTypes) req g).headers).map (·.essence)
      = some jsonLd := by
  have hn : E.negotiate (req.headers.get? "Accept") (jsonLd :: c.outTypes) = some jsonLd := by
    rw [ha]; exact hE.negotiate_jsonLd _ (List.mem_cons_self ..)
  unfold represent at h ⊢
  rw [hn] at h ⊢
  simp only [hc.jsonLdType] at h ⊢
  split at h
  · simp at h
  · rename_i b hb
    simp [hb, Env.contentType, get_contentType, hc.jsonLdType, MediaType.plain]

theorem lookupNote_cons_self (u : String) (g : Graph) (l : List (String × Graph)) :
    lookupNote ((u, g) :: l) u = some g := by
  simp [lookupNote]

theorem mem_visible {st : RState} {n : String} {g : Graph} :
    (n, g) ∈ st.visible ↔ (n, g) ∈ st.notes ∧ n ≠ st.inbox ∧ lookupNote st.notes n = some g := by
  simp [RState.visible, List.mem_filter, and_assoc]

theorem lookupNote_mem {l : List (String × Graph)} {u : String} {g : Graph}
    (h : lookupNote l u = some g) : (u, g) ∈ l := by
  unfold lookupNote at h
  cases hf : l.find? (fun p => decide (p.1 = u)) with
  | none => rw [hf] at h; simp at h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [decide_eq_true_eq] at hp
    subst h; subst hp
    exact hm

theorem noBody_status (r : Response) : r.noBody.status = r.status := rfl

/-! ## The reference receiver satisfies the receiver clauses -/

section
variable (E : Env) (c : RConfig)

/-- The media type is one the receiver accepts on POST. -/
def RConfig.typeOk (c : RConfig) (m : MediaType) : Prop := m.essence = jsonLd ∨ m.essence ∈ c.inTypes

/-- Inversion of `handlePost`: the five ways a POST can end. -/
theorem handlePost_cases (st : RState) (req : Request) :
    (c.canWrite req = false ∧ handlePost E c st req = ({ status := 403 }, st, .rejected)) ∨
    (c.canWrite req = true ∧ (∀ m, E.contentType req.headers = some m → ¬ c.typeOk m) ∧
      handlePost E c st req = ({ status := 415 }, st, .rejected)) ∨
    (c.canWrite req = true ∧ (∃ m, E.contentType req.headers = some m ∧ c.typeOk m) ∧
      E.bodyGraph (c.mint st.inbox st.counter) req.headers req.body = none ∧
      handlePost E c st req = ({ status := 400 }, st, .rejected)) ∨
    (c.canWrite req = true ∧ (∃ m, E.contentType req.headers = some m ∧ c.typeOk m) ∧
      (∃ g, E.bodyGraph (c.mint st.inbox st.counter) req.headers req.body = some g ∧
        c.constraintsOk g = false) ∧
      handlePost E c st req = ({ status := 422 }, st, .rejected)) ∨
    (∃ m g, c.canWrite req = true ∧ E.contentType req.headers = some m ∧ c.typeOk m ∧
      E.bodyGraph (c.mint st.inbox st.counter) req.headers req.body = some g ∧
      c.constraintsOk g = true ∧
      ((c.async g = true ∧ handlePost E c st req =
          ({ status := 202, body := some "Notification queued for processing." },
           { st with queue := g :: st.queue, counter := st.counter + 1 }, .queued)) ∨
       (c.async g = false ∧ handlePost E c st req =
          ({ status := 201, headers := [("Location", c.mint st.inbox st.counter)] },
           { st with notes := (c.mint st.inbox st.counter, g) :: st.notes,
                     counter := st.counter + 1 }, .created (c.mint st.inbox st.counter))))) := by
  cases hw : c.canWrite req
  · left; refine ⟨rfl, ?_⟩; unfold handlePost; rw [hw]; rfl
  · right
    cases hct : E.contentType req.headers with
    | none =>
      left; refine ⟨rfl, (fun m h => by cases h), ?_⟩
      unfold handlePost; rw [hw, hct]; rfl
    | some m =>
      by_cases hok : c.typeOk m
      · have hty : (!(decide (m.essence = jsonLd) || decide (m.essence ∈ c.inTypes))) = false := by
          cases hok with
          | inl h => simp [h]
          | inr h => simp [h]
        right
        cases hbg : E.bodyGraph (c.mint st.inbox st.counter) req.headers req.body with
        | none =>
          left; refine ⟨rfl, ⟨m, rfl, hok⟩, rfl, ?_⟩
          unfold handlePost; simp only [hw, hct, hty, hbg, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
        | some g =>
          right
          cases hco : c.constraintsOk g
          · left; refine ⟨rfl, ⟨m, rfl, hok⟩, ⟨g, rfl, hco⟩, ?_⟩
            unfold handlePost; simp only [hw, hct, hty, hbg, hco, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
          · right
            refine ⟨m, g, rfl, rfl, hok, rfl, hco, ?_⟩
            cases has : c.async g
            · right; refine ⟨rfl, ?_⟩
              unfold handlePost; simp only [hw, hct, hty, hbg, hco, has, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
            · left; refine ⟨rfl, ?_⟩
              unfold handlePost; simp only [hw, hct, hty, hbg, hco, has, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
      · have hty : (!(decide (m.essence = jsonLd) || decide (m.essence ∈ c.inTypes))) = true := by
          simpa [RConfig.typeOk, not_or] using hok
        left
        refine ⟨rfl, (fun m' h => by cases h; exact hok), ?_⟩
        unfold handlePost; simp only [hw, hct, hty, Bool.true_eq_false, ↓reduceIte]

theorem handlePost_status (st : RState) (req : Request) :
    (handlePost E c st req).1.status ∈ [403, 415, 400, 422, 202, 201] := by
  rcases handlePost_cases E c st req with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨m, g, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> rw [h] <;> simp

theorem ref_supportsGetPost : R_SupportsGetPost (refReceiver E c) := by
  intro st req hin hm
  simp only [refReceiver, List.mem_singleton] at hin
  simp only [refReceiver, serve, hin, ↓reduceIte]
  rcases hm with hm | hm <;> rw [hm]
  · by_cases hr : c.canRead req st.inbox = true
    · simp only [hr, ↓reduceIte]
      rcases represent_status E (jsonLd :: c.outTypes) req (listingGraph c st req) with h | h | h <;>
        simp [h]
    · simp [hr]
  · have := handlePost_status E c st req
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h <;> simp [h]

theorem handlePost_created (st : RState) (req : Request) (u : String)
    (h : (handlePost E c st req).2.2 = .created u) :
    (handlePost E c st req).1.status = 201 ∧
    (handlePost E c st req).1.headers.get? "Location" = some u ∧
    u = c.mint st.inbox st.counter ∧
    ∃ g, E.bodyGraph (c.mint st.inbox st.counter) req.headers req.body = some g ∧
      c.constraintsOk g = true ∧
      (handlePost E c st req).2.1 = { st with notes := (u, g) :: st.notes, counter := st.counter + 1 } := by
  rcases handlePost_cases E c st req with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ |
    ⟨m, g, _, _, _, hg, hco, ⟨_, he⟩ | ⟨_, he⟩⟩ <;> rw [he] at h ⊢ <;> try (simp at h; done)
  simp only [Outcome.created.injEq] at h
  subst h
  exact ⟨rfl, by simp [Headers.get?, Headers.getAll], rfl, g, hg, hco, rfl⟩

theorem serve_post (st : RState) (req : Request) (h : (serve E c st req).2.2 ≠ .other) :
    req.url = st.inbox ∧ req.method = .POST ∧ serve E c st req = handlePost E c st req := by
  unfold serve at h ⊢
  by_cases hu : req.url = st.inbox
  · simp only [hu, ↓reduceIte] at h ⊢
    cases hmth : req.method <;> rw [hmth] at h <;> (try simp at h) <;> simp
  · simp only [hu, ↓reduceIte] at h
    split at h
    · simp at h
    · split at h <;> simp at h

theorem ref_created (hc : RConfig.WF E c) : R_Created (refReceiver E c) := by
  intro st req u h
  simp only [refReceiver] at h ⊢
  obtain ⟨hu, hmth, he⟩ := serve_post E c st req (by rw [h]; simp)
  rw [he] at h ⊢
  obtain ⟨h1, h2, h3, g, _, _, h6⟩ := handlePost_created E c st req u h
  refine ⟨⟨hmth, by simp [hu]⟩, h1, h2, g, ?_⟩
  rw [h6, hu]
  simp only [↓reduceIte]
  rw [mem_visible]
  refine ⟨by simp, ?_, by simp [lookupNote]⟩
  rw [h3]; exact hc.mint_ne _ _

theorem handlePost_queued (st : RState) (req : Request)
    (h : (handlePost E c st req).2.2 = .queued) :
    (handlePost E c st req).1.status = 202 ∧
    ∃ b, (handlePost E c st req).1.body = some b ∧ b ≠ "" := by
  rcases handlePost_cases E c st req with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩ |
    ⟨m, g, _, _, _, hg, hco, ⟨_, he⟩ | ⟨_, he⟩⟩ <;> rw [he] at h ⊢ <;> try (simp at h; done)
  exact ⟨rfl, _, rfl, by decide⟩

theorem ref_queued : R_Queued (refReceiver E c) := by
  intro st req h
  simp only [refReceiver] at h ⊢
  obtain ⟨hu, hmth, he⟩ := serve_post E c st req (by rw [h]; simp)
  rw [he] at h ⊢
  exact ⟨⟨hmth, by simp [hu]⟩, handlePost_queued E c st req h⟩

theorem serve_inboxPost (st : RState) (req : Request) (hp : (refReceiver E c).isInboxPost st req) :
    req.url = st.inbox ∧ serve E c st req = handlePost E c st req := by
  obtain ⟨hmth, hin⟩ := hp
  simp only [refReceiver, List.mem_singleton] at hin
  refine ⟨hin, ?_⟩
  simp only [serve, hin, ↓reduceIte, hmth]

theorem ref_acceptsJsonLd : R_AcceptsJsonLd E (refReceiver E c) := by
  intro st req m hp hct hj
  obtain ⟨_, he⟩ := serve_inboxPost E c st req hp
  simp only [refReceiver]
  rw [he]
  rcases handlePost_cases E c st req with ⟨_, h⟩ | ⟨_, hno, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨m, g, _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · rw [h]; simp
  · exact absurd (Or.inl hj) (hno m hct)
  all_goals (rw [h]; simp)

theorem ref_acceptsJsonLdStrong : R_AcceptsJsonLdStrong E (refReceiver E c) := by
  intro st req m g hp hw hct hj hg hco
  obtain ⟨_, he⟩ := serve_inboxPost E c st req hp
  simp only [refReceiver] at hw hg hco ⊢
  rw [he]
  rcases handlePost_cases E c st req with ⟨hw', _⟩ | ⟨_, hno, _⟩ | ⟨_, _, hn, _⟩ |
    ⟨_, _, ⟨g', hg', hco'⟩, _⟩ | ⟨m', g', _, _, _, _, _, ⟨_, h⟩ | ⟨_, h⟩⟩
  · rw [hw] at hw'; cases hw'
  · exact absurd (Or.inl hj) (hno m hct)
  · rw [hg] at hn; cases hn
  · rw [hg] at hg'; cases hg'; rw [hco] at hco'; cases hco'
  · right; rw [h]
  · left; rw [h]; exact ⟨_, rfl⟩

theorem ref_constraintsReject : R_ConstraintsReject E (refReceiver E c) := by
  intro st req g hp hw hg hco
  obtain ⟨_, he⟩ := serve_inboxPost E c st req hp
  simp only [refReceiver] at hw hg hco ⊢
  rw [he]
  have hct : ∃ m, E.contentType req.headers = some m := by
    unfold Env.bodyGraph at hg
    split at hg
    · exact ⟨_, by assumption⟩
    · simp at hg
  rcases handlePost_cases E c st req with ⟨hw', _⟩ | ⟨_, _, h⟩ | ⟨_, _, hn, _⟩ |
    ⟨_, _, _, h⟩ | ⟨m', g', _, _, _, hg', hco', _⟩
  · rw [hw] at hw'; cases hw'
  · rw [h]; simp [is4xx]
  · rw [hg] at hn; cases hn
  · rw [h]; simp [is4xx]
  · rw [hg] at hg'; cases hg'; rw [hco] at hco'; cases hco'

theorem ref_createdMeetsConstraints : R_CreatedMeetsConstraints E (refReceiver E c) := by
  intro st req u h
  simp only [refReceiver] at h ⊢
  obtain ⟨_, _, he⟩ := serve_post E c st req (by rw [h]; simp)
  rw [he] at h
  obtain ⟨_, _, _, g, hg, hco, _⟩ := handlePost_created E c st req u h
  exact ⟨g, hg, hco⟩

theorem handlePost_writes (st : RState) (req : Request)
    (h : (∃ u, (handlePost E c st req).2.2 = .created u) ∨ (handlePost E c st req).2.2 = .queued) :
    c.canWrite req = true := by
  rcases handlePost_cases E c st req with ⟨_, he⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ |
    ⟨_, _, hw, _⟩
  · rw [he] at h; simp at h
  all_goals exact hw

theorem ref_verifiesSender : R_VerifiesSender (refReceiver E c) := by
  intro st req h
  simp only [refReceiver] at h ⊢
  have hne : (serve E c st req).2.2 ≠ .other := by
    rcases h with ⟨u, h⟩ | h <;> rw [h] <;> simp
  obtain ⟨_, _, he⟩ := serve_post E c st req hne
  rw [he] at h
  exact handlePost_writes E c st req h

theorem listing_sound (st : RState) (req : Request) (n : String)
    (h : tri st.inbox ldpContains n ∈ listingGraph c st req) :
    ∃ gn, (n, gn) ∈ st.visible := by
  simp only [listingGraph, List.mem_append, List.mem_map, List.mem_filter] at h
  rcases h with ⟨p, ⟨hp, _⟩, he⟩ | ⟨_, hne⟩
  · simp only [tri, Triple.mk.injEq, Term.iri.injEq, true_and] at he
    exact ⟨p.2, by rw [← he]; exact hp⟩
  · simp [tri] at hne

theorem listing_complete (st : RState) (req : Request) (n : String) (gn : Graph)
    (h : (n, gn) ∈ st.visible) (hr : c.canRead req n = true) :
    tri st.inbox ldpContains n ∈ listingGraph c st req := by
  simp only [listingGraph, List.mem_append, List.mem_map, List.mem_filter]
  exact Or.inl ⟨(n, gn), ⟨h, hr⟩, rfl⟩

theorem ref_inboxListing (hE : E.WF) : R_InboxListing E (refReceiver E c) := by
  intro st req hmth hin h2
  simp only [refReceiver, List.mem_singleton] at hin h2 ⊢
  simp only [serve, hin, ↓reduceIte, hmth] at h2 ⊢
  split at h2
  · rename_i hr
    simp only [hr, ↓reduceIte]
    rcases represent_status E (jsonLd :: c.outTypes) req (listingGraph c st req) with h | h | h
    · refine ⟨h, listingGraph c st req, ?_, ?_, ?_⟩
      · rw [← hin]; exact represent_graph E hE _ _ _ h
      · intro n gn hn hrn
        exact listing_complete c st req n gn hn hrn
      · intro n hn
        exact listing_sound c st req n hn
    · rw [h] at h2; simp [is2xx] at h2
    · rw [h] at h2; simp [is2xx] at h2
  · simp [is2xx] at h2

theorem ref_inboxDenied : R_InboxDenied (refReceiver E c) := by
  intro st req hmth hin hr
  simp only [refReceiver, List.mem_singleton] at hin hr ⊢
  simp only [serve, hin, ↓reduceIte, hmth]
  rw [hin] at hr
  simp [hr, is4xx]

theorem visible_ne (st : RState) (n : String) (g : Graph) (h : (n, g) ∈ st.visible) :
    n ≠ st.inbox ∧ lookupNote st.notes n = some g := by
  rw [mem_visible] at h; exact h.2

theorem ref_notificationGet : R_NotificationGet (refReceiver E c) := by
  intro st req i n g hmth hu hn
  simp only [refReceiver] at hn ⊢
  split at hn
  · obtain ⟨hne, hl⟩ := visible_ne st n g hn
    subst hu
    simp only [serve, hne, ↓reduceIte, hl, hmth]
    constructor
    · intro h2
      split at h2
      · rename_i hr; simp only [hr, ↓reduceIte]
        rcases represent_status E (jsonLd :: c.outTypes) req g with h | h | h
        · exact h
        · rw [h] at h2; simp [is2xx] at h2
        · rw [h] at h2; simp [is2xx] at h2
      · simp [is2xx] at h2
    · intro hr; simp [hr, is4xx]
  · simp at hn

theorem ref_notificationFaithful (hE : E.WF) : R_NotificationFaithful E (refReceiver E c) := by
  intro st req i n g hmth hu hn h2
  simp only [refReceiver] at hn h2 ⊢
  split at hn
  · obtain ⟨hne, hl⟩ := visible_ne st n g hn
    subst hu
    simp only [serve, hne, ↓reduceIte, hl, hmth] at h2 ⊢
    split at h2
    · rename_i hr; simp only [hr, ↓reduceIte] at h2 ⊢
      exact ⟨g, represent_graph E hE _ _ _ h2, Graph.Eqv.refl g⟩
    · simp at h2
  · simp at hn

theorem ref_jsonLdAvailable (hE : E.WF) (hc : RConfig.WF E c) : R_JsonLdAvailable E (refReceiver E c) := by
  intro st req hmth ha hwhere h2
  simp only [refReceiver, List.mem_singleton] at hwhere h2 ⊢
  by_cases hu : req.url = st.inbox
  · simp only [serve, hu, ↓reduceIte, hmth] at h2 ⊢
    split at h2
    · rename_i hr; simp only [hr, ↓reduceIte] at h2 ⊢
      exact represent_jsonLd E hE c hc req _ ha h2
    · simp at h2
  · rcases hwhere with h | ⟨i, g, hn⟩
    · exact absurd h hu
    · split at hn
      · obtain ⟨_, hl⟩ := visible_ne st req.url g hn
        simp only [serve, hu, ↓reduceIte, hl, hmth] at h2 ⊢
        split at h2
        · rename_i hr; simp only [hr, ↓reduceIte] at h2 ⊢
          exact represent_jsonLd E hE c hc req _ ha h2
        · simp at h2
      · simp at hn

theorem ref_advertisesAcceptPost (hc : RConfig.WF E c) : R_AdvertisesAcceptPost E (refReceiver E c) := by
  intro st req m hp hm hok
  obtain ⟨hmth, hin⟩ := hp
  simp only [refReceiver, List.mem_singleton] at hin hok ⊢
  have hopt : serve E c st (optionsReq req.url) = (optionsResp c, st, .other) := by
    simp [serve, optionsReq, hin]
  rw [hopt]
  have hga : Headers.getAll (optionsResp c).headers "Accept-Post" =
      [joinWith ", " (jsonLd :: c.inTypes)] := by
    unfold Headers.getAll optionsResp
    simp only [List.filterMap_cons, List.filterMap_nil]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; simp
  have hgb : Headers.getAll [("Accept-Post", joinWith ", " (jsonLd :: c.inTypes))] "Accept-Post" =
      [joinWith ", " (jsonLd :: c.inTypes)] := by
    unfold Headers.getAll
    simp
  have hacc : E.acceptPostTypes (optionsResp c).headers = jsonLd :: c.inTypes := by
    rw [← hc.acceptPost]
    unfold Env.acceptPostTypes
    rw [hga, hgb]
  rw [hacc]
  have he : serve E c st req = handlePost E c st req := by simp only [serve, hin, ↓reduceIte, hmth]
  rw [he] at hok
  rcases handlePost_cases E c st req with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ |
    ⟨m', g, _, hm', hok', _⟩
  · rw [h] at hok; simp at hok
  · rw [h] at hok; simp at hok
  · rw [h] at hok; simp at hok
  · rw [h] at hok; simp at hok
  · rw [hm] at hm'; cases hm'
    rcases hok' with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ h

/-- The reference receiver meets every MUST clause of 3.3. -/
theorem ref_conforms (hE : E.WF) (hc : RConfig.WF E c) : ReceiverConforms E (refReceiver E c) :=
  ⟨ref_supportsGetPost E c, ref_created E c hc, ref_queued E c, ref_acceptsJsonLd E c,
   ref_inboxListing E c hE, ref_inboxDenied E c, ref_notificationGet E c,
   ref_jsonLdAvailable E c hE hc⟩

/-- The reference receiver meets every checkable SHOULD clause of 3.3. -/
theorem ref_should (hE : E.WF) (hc : RConfig.WF E c) : ReceiverShould E (refReceiver E c) :=
  ⟨ref_constraintsReject E c, ref_acceptsJsonLdStrong E c, ref_advertisesAcceptPost E c hc,
   ref_notificationFaithful E c hE, ref_createdMeetsConstraints E c, ref_verifiesSender E c⟩

/-- 3.4: the consumer's reading of the Inbox listing is exactly the set of readable
notifications (and so every notification URL is "discoverable through ldp:contains"). -/
theorem ref_consumer_listing (hE : E.WF) (st : RState) (req : Request) (hmth : req.method = .GET)
    (hu : req.url = st.inbox) (h2 : (serve E c st req).1.status = 200) (n : String) :
    n ∈ consumerListing E req.url (serve E c st req).1 ↔
      ∃ gn, (n, gn) ∈ st.visible ∧ c.canRead req n = true := by
  simp only [serve, hu, ↓reduceIte, hmth] at h2 ⊢
  split at h2
  · rename_i hr
    simp only [hr, ↓reduceIte] at h2 ⊢
    have hg := represent_graph E hE _ _ _ h2
    rw [hu] at hg
    simp only [consumerListing, hu, hg, mem_objIris]
    constructor
    · intro h
      obtain ⟨gn, hv⟩ := listing_sound c st req n h
      refine ⟨gn, hv, ?_⟩
      simp only [listingGraph, List.mem_append, List.mem_map, List.mem_filter] at h
      rcases h with ⟨p, ⟨_, hpr⟩, he⟩ | ⟨_, hne⟩
      · simp only [tri, Triple.mk.injEq, Term.iri.injEq, true_and] at he
        rw [← he]; exact hpr
      · simp [tri] at hne
    · rintro ⟨gn, hv, hr'⟩
      exact listing_complete c st req n gn hv hr'
  · simp at h2

end

end Owl2Verify.SemWeb.Full.Ldn
