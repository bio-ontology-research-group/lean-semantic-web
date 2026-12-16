import Owl2Verify.SemWeb.Full.Ldn.WebSubCore
/-!
  Owl2Verify.SemWeb.Full.Ldn.WebSubHub

  WebSub Sections 3.1.1, 5.1 to 5.3, 6, 7 and 8 as behaviour: an executable hub (subscription
  handling, validation and verification of intent, lease enforcement, content distribution
  with signatures, failure handling) and an executable subscriber callback (intent
  verification answers, signature checking), the MUST clauses as `Prop`s, and proofs that the
  two reference implementations satisfy them.

  Modelling notes.
  * Time is a natural number of seconds (`HubState.now`); leases are finite by type, and a
    subscription is active while `now < expires`.
  * The hub's choices ("Any hub MAY implement its own policies") are `HubPolicy` fields: which
    requests it accepts, validation with the publisher, the lease it grants, the challenge
    strings (a parameter: the document asks for a random string), the hubs it advertises, the
    signature algorithm.
  * Retrying failed deliveries ("Hubs SHOULD retry ... up to self-imposed limits") is left to
    the caller: `distribute` reports the failures and keeps the subscriptions.
-/

namespace Owl2Verify.SemWeb.Full.Ldn
namespace WebSub

/-! ## The hub -/

/-- The hub's policies. -/
structure HubPolicy where
  /-- "Hubs MAY decide to reject some callback URLs or topic URLs based on their own policies";
  `false` = reject. -/
  accept : SubRequest → Bool := fun _ => true
  /-- 5.2: validation (possibly with the publisher); `some reason` = denied. -/
  validate : SubRequest → Option (Option String) := fun _ => none
  /-- 5.3.1: the lease granted, from the one requested. -/
  leaseFor : Option Nat → Nat := fun l => l.getD 864000
  /-- 5.3: the challenge strings (one per verification). -/
  challenge : Nat → String
  /-- The hub URLs advertised in content distribution (7). -/
  hubs : List String
  /-- The signature algorithm (7.1). -/
  alg : Alg := .sha256

/-- The hub's state. -/
structure HubState where
  now : Nat := 0
  subs : List Subscription := []
  /-- Accepted requests awaiting validation and verification. -/
  pending : List SubRequest := []
  /-- Number of challenges issued. -/
  nonce : Nat := 0
  deriving DecidableEq, Repr

variable (W : WEnv) (P : HubPolicy)

/-- A plain-text error answer (5.1.2 "hubs SHOULD return a description of the error in the
response body as plain text"). -/
def errorResp (code : Nat) (msg : String) : Response :=
  { status := code, headers := [("Content-Type", "text/plain")], body := some msg }

/-- 5.1, 5.1.2: the hub's answer to a subscription request.  It never contacts the callback:
"the HTTP response MUST NOT depend on the process or outcome of verification or
validation". -/
def handleSub (st : HubState) (req : Request) : Response × HubState :=
  if req.method ≠ .POST then (errorResp 405 "POST required", st) else
  match req.body with
  | none => (errorResp 400 "missing body", st)
  | some b =>
    match parseSubRequest (W.formDecode b) with
    | .error _ => (errorResp 400 "bad subscription request", st)
    | .ok r =>
      if P.accept r then ({ status := 202 }, { st with pending := st.pending ++ [r] })
      else (errorResp 403 "refused by hub policy", st)

/-- 5.1: "Each subsequent request to a hub to subscribe or unsubscribe MUST override the
previous subscription state for a specific topic URL and callback URL combination". -/
def applyVerified (st : HubState) (r : SubRequest) (lease : Nat) : List Subscription :=
  let rest := st.subs.filter (fun s => s.key ≠ (r.topic, r.callback))
  match r.mode with
  | .subscribe => rest ++ [⟨r.topic, r.callback, st.now + lease, r.secret⟩]
  | .unsubscribe => rest

/-- 5.2 and 5.3: process one pending request with the callback network `fetch`; returns the
request sent to the callback and the new state.  Unsubscriptions are not validated ("the Hub
will not validate unsubscription requests with the publisher"). -/
def processOne (fetch : Fetch) (st : HubState) (r : SubRequest) : Request × HubState :=
  match (if r.mode = .subscribe then P.validate r else none) with
  | some reason => (denialRequest W r reason, st)
  | none =>
    let ch := P.challenge st.nonce
    let lease := P.leaseFor r.leaseSeconds
    let vreq := verificationRequest W r ch lease
    let st' := { st with nonce := st.nonce + 1 }
    if verified ch (fetch vreq) then (vreq, { st' with subs := applyVerified st r lease })
    else (vreq, st')

/-- Process all pending requests in order. -/
def processAll (fetch : Fetch) : HubState → List SubRequest → List Request × HubState
  | st, [] => ([], st)
  | st, r :: rs =>
    let (q, st1) := processOne W P fetch st r
    let (qs, st2) := processAll fetch st1 rs
    (q :: qs, st2)

/-- 5.2, 5.3: the hub's asynchronous step. -/
def processPending (fetch : Fetch) (st : HubState) : List Request × HubState :=
  processAll W P fetch { st with pending := [] } st.pending

/-- 5.3.1: "Hubs MUST enforce lease expirations": advancing the clock drops expired
subscriptions. -/
def tick (st : HubState) (dt : Nat) : HubState :=
  let now := st.now + dt
  { st with now := now, subs := st.subs.filter (fun s => s.active now) }

/-- 7: deliver one content update of `topic` to every active subscription; returns the
requests and responses, and the new state.  A 410 answer ends the subscription ("the hub MAY
terminate the subscription if it receives that code"); any other failure keeps it ("The hub
MUST keep the subscription active until the end of the lease duration"). -/
def distribute (fetch : Fetch) (st : HubState) (topic : Topic) (c : Content) :
    List (Request × Response) × HubState :=
  let targets := st.subs.filter (fun s => s.topic = topic && s.active st.now)
  let sent := targets.map (fun s =>
    let q := distributionRequest W P.alg P.hubs s topic c
    (s, q, fetch q))
  let gone := (sent.filter (fun x => x.2.2.status = 410)).map (·.1)
  (sent.map (·.2), { st with subs := st.subs.filter (fun s => s ∉ gone) })

/-! ## Hub clauses, proved for the reference hub -/

/-- 3.1.1.3 MUST: "accept a subscription request with the parameters hub.callback, hub.mode
and hub.topic" and "accept a subscription request with a hub.secret parameter"; 5.1.2: "it
MUST respond to a subscription request with an HTTP 202 "Accepted" response".  (Given that the
hub's own policy does not refuse it.) -/
theorem hub_accepts (st : HubState) (req : Request) (b : String) (r : SubRequest)
    (hm : req.method = .POST) (hb : req.body = some b)
    (hp : parseSubRequest (W.formDecode b) = .ok r) (ha : P.accept r = true) :
    (handleSub W P st req).1.status = 202 ∧ (handleSub W P st req).2.pending = st.pending ++ [r] := by
  simp [handleSub, hm, hb, hp, ha]

/-- 5.1.2 MUST: "If a hub finds any errors in the subscription request, an appropriate HTTP
error response code (4xx or 5xx) MUST be returned." -/
theorem hub_errors (st : HubState) (req : Request) (b : String) (e : SubError)
    (hb : req.body = some b) (hp : parseSubRequest (W.formDecode b) = .error e) :
    is4xx (handleSub W P st req).1.status = true := by
  unfold handleSub
  by_cases hm : req.method = .POST
  · simp [hm, hb, hp, errorResp, is4xx]
  · simp [hm, errorResp, is4xx]

/-- 5.1.2 MUST NOT: "the HTTP response MUST NOT depend on the process or outcome of
verification or validation".  Stated for any hub whose request handling may consult the
network: the answer is the same whatever the callback does.  The reference hub's
`handleSub` does not take the network at all, so the property is immediate for it. -/
def ResponseIndependent (handle : HubState → Fetch → Request → Response × HubState) : Prop :=
  ∀ st req f1 f2, (handle st f1 req).1 = (handle st f2 req).1

theorem hub_independent : ResponseIndependent (fun st _ req => handleSub W P st req) :=
  fun _ _ _ _ => rfl

/-- 5.1.2: "If the hub URL is not able to handle subscription or unsubscription requests, it
MAY redirect to another hub ... by yielding an HTTP 307 (temporary redirect) or 308 (permanent
redirect) response.  It MUST also include at least a HTTP Location Header". -/
def RedirectHasLocation (resp : Response) : Prop :=
  (resp.status = 307 ∨ resp.status = 308) → resp.headers.has "Location" = true

/-- The reference hub never redirects, so it meets the redirect clause. -/
theorem hub_redirect (st : HubState) (req : Request) :
    RedirectHasLocation (handleSub W P st req).1 := by
  intro h
  exfalso
  unfold handleSub at h
  split at h
  · simp [errorResp] at h
  · split at h
    · simp [errorResp] at h
    · split at h
      · simp [errorResp] at h
      · split at h <;> simp [errorResp] at h

/-- 5.1 MUST: "If verification fails, the subscription state MUST be left unchanged." -/
theorem processOne_failed (fetch : Fetch) (st : HubState) (r : SubRequest)
    (hv : verified (P.challenge st.nonce)
      (fetch (verificationRequest W r (P.challenge st.nonce) (P.leaseFor r.leaseSeconds))) = false) :
    (processOne W P fetch st r).2.subs = st.subs := by
  unfold processOne
  split
  · rfl
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- 5.1 MUST: the request overrides the previous state for its key, once verified. -/
theorem processOne_verified (fetch : Fetch) (st : HubState) (r : SubRequest)
    (hval : (if r.mode = .subscribe then P.validate r else none) = none)
    (hv : verified (P.challenge st.nonce)
      (fetch (verificationRequest W r (P.challenge st.nonce) (P.leaseFor r.leaseSeconds))) = true) :
    (processOne W P fetch st r).2.subs = applyVerified st r (P.leaseFor r.leaseSeconds) := by
  unfold processOne
  rw [hval]
  simp only [hv, ↓reduceIte]

/-- 5.1 "MUST allow subscribers to re-request subscriptions that are already activated": after
a verified re-subscription there is exactly one subscription for the key, with the new lease
and secret. -/
theorem applyVerified_resubscribe (st : HubState) (r : SubRequest) (lease : Nat)
    (hm : r.mode = .subscribe) :
    (applyVerified st r lease).filter (fun s => s.key = (r.topic, r.callback)) =
      [⟨r.topic, r.callback, st.now + lease, r.secret⟩] := by
  unfold applyVerified
  rw [hm]
  simp only [List.filter_append]
  have h1 : (st.subs.filter (fun s => decide (s.key ≠ (r.topic, r.callback)))).filter
      (fun s => decide (s.key = (r.topic, r.callback))) = [] := by
    rw [List.filter_filter]
    apply List.filter_eq_nil_iff.mpr
    intro a _
    simp
  rw [h1]
  simp [Subscription.key]

/-- 5.1: after a verified unsubscription no subscription for the key remains. -/
theorem applyVerified_unsubscribe (st : HubState) (r : SubRequest) (lease : Nat)
    (hm : r.mode = .unsubscribe) :
    (applyVerified st r lease).filter (fun s => s.key = (r.topic, r.callback)) = [] := by
  unfold applyVerified
  rw [hm]
  simp only
  rw [List.filter_filter]
  apply List.filter_eq_nil_iff.mpr
  intro a _
  simp

/-- Other keys are untouched by a verified request. -/
theorem applyVerified_other (st : HubState) (r : SubRequest) (lease : Nat) (s : Subscription)
    (hk : s.key ≠ (r.topic, r.callback)) (hs : s ∈ st.subs) : s ∈ applyVerified st r lease := by
  unfold applyVerified
  cases r.mode <;> simp [hs, hk]

/-- 5.3 MUST: the verification request is a GET on the callback (query preserved) carrying
`hub.mode`, `hub.topic`, `hub.challenge`, and `hub.lease_seconds` when subscribing. -/
theorem verification_shape (r : SubRequest) (ch : String) (lease : Nat) (hW : W.WF) :
    (verificationRequest W r ch lease).method = .GET ∧
    startsWith (verificationRequest W r ch lease).url r.callback = true ∧
    param? (verificationParams r ch lease) "hub.mode" = some r.mode.str ∧
    param? (verificationParams r ch lease) "hub.topic" = some r.topic ∧
    param? (verificationParams r ch lease) "hub.challenge" = some ch ∧
    (r.mode = .subscribe →
      param? (verificationParams r ch lease) "hub.lease_seconds" = some (natStr lease)) := by
  have _ := hW
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [verificationRequest, appendQuery, startsWith, String.toList_append]
    generalize r.callback.toList = l
    generalize (if l.contains '?' = true then "&" else "?").toList = a
    induction l with
    | nil => simp [startsWithL]
    | cons x xs ih => simpa [startsWithL] using ih
  · simp [param?, verificationParams]
  · simp [param?, verificationParams]
  · simp [param?, verificationParams]
  · intro hm; simp [param?, verificationParams, hm]

/-- 5.3.1 (hub): verification succeeds exactly on a 2xx answer whose body is the challenge. -/
theorem verified_iff (ch : String) (resp : Response) :
    verified ch resp = true ↔ is2xx resp.status = true ∧ resp.body = some ch := by
  simp [verified]

/-- 5.3.1 MUST: "Hubs MUST enforce lease expirations": after `tick` every subscription is
active. -/
theorem tick_enforces (st : HubState) (dt : Nat) :
    ∀ s ∈ (tick st dt).subs, s.active (tick st dt).now = true := by
  intro s hs
  simp only [tick, List.mem_filter] at hs
  exact hs.2

/-- 5.3.1 MUST NOT: "Hubs ... MUST NOT issue perpetual lease durations": a subscription
created at time `now` with the granted lease expires `lease` seconds later. -/
theorem lease_finite (st : HubState) (r : SubRequest) (lease : Nat) (s : Subscription)
    (hs : s ∈ applyVerified st r lease) (hn : s ∉ st.subs) : s.expires = st.now + lease := by
  unfold applyVerified at hs
  cases hm : r.mode <;> rw [hm] at hs <;> simp at hs
  · rcases hs with ⟨h, _⟩ | h
    · exact absurd h hn
    · rw [h]
  · exact absurd hs.1 hn

/-- 7 MUST: every content distribution request is a POST to the exact callback, with the
topic's Content-Type, the full content as body, `Link` with `rel="hub"` and `rel="self"`,
and an `X-Hub-Signature` exactly when the subscription has a secret (7.1, 8.3 "The Hub MUST use
the exact callback used by the subscriber"). -/
theorem distribution_shape (fetch : Fetch) (st : HubState) (topic : Topic) (c : Content)
    (q : Request) (rsp : Response) (h : (q, rsp) ∈ (distribute W P fetch st topic c).1) :
    ∃ s ∈ st.subs, s.topic = topic ∧ s.active st.now = true ∧
      q.method = .POST ∧ q.url = s.callback ∧ q.body = some c.body ∧
      q.headers.get? "Content-Type" = some c.contentType ∧
      q.headers.get? "Link" = some (distributionLink P.hubs topic) ∧
      (∀ k, s.secret = some k →
        q.headers.get? "X-Hub-Signature" = some (signatureValue W P.alg k c.body)) ∧
      (s.secret = none → q.headers.has "X-Hub-Signature" = false) := by
  simp only [distribute, List.map_map, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Function.comp] at h
  obtain ⟨s, ⟨hs, ht, ha⟩, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, _⟩ := he
  have h1 : ¬ lower "Content-Type" = lower "Link" := by decide
  have h2 : ¬ lower "Content-Type" = lower "X-Hub-Signature" := by decide
  have h3 : ¬ lower "Link" = lower "X-Hub-Signature" := by decide
  refine ⟨s, hs, ht, ha, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [distributionRequest, Headers.get?, Headers.getAll]
  · simp [distributionRequest, Headers.get?, Headers.getAll, h1]
  · intro k hk
    simp [distributionRequest, Headers.get?, Headers.getAll, hk, h2, h3]
  · intro hk
    simp [distributionRequest, Headers.has, Headers.getAll, hk, h2, h3]

/-- 7 MUST: "The hub MUST keep the subscription active until the end of the lease duration":
a delivery failure other than 410 does not remove the subscription. -/
theorem distribute_keeps (fetch : Fetch) (st : HubState) (topic : Topic) (c : Content)
    (s : Subscription) (hs : s ∈ st.subs)
    (h410 : (fetch (distributionRequest W P.alg P.hubs s topic c)).status ≠ 410) :
    s ∈ (distribute W P fetch st topic c).2.subs := by
  simp only [distribute]
  rw [List.mem_filter]
  refine ⟨hs, ?_⟩
  simp only [decide_eq_true_eq]
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨x, hx, hxs⟩ := hmem
  rw [List.mem_filter] at hx
  obtain ⟨hx1, hx2⟩ := hx
  rw [List.mem_map] at hx1
  obtain ⟨y, _, rfl⟩ := hx1
  simp only at hxs hx2
  subst hxs
  exact h410 (by simpa using hx2)

/-- 7: only subscriptions of the topic that are active receive the content (lease enforcement
at delivery time). -/
theorem distribute_active (fetch : Fetch) (st : HubState) (topic : Topic) (c : Content)
    (s : Subscription) :
    ∀ x ∈ (distribute W P fetch st topic c).1, x.1.url = s.callback →
      ∃ s' ∈ st.subs, s'.callback = s.callback ∧ s'.active st.now = true := by
  intro x hx hu
  obtain ⟨s', hs', _, ha, _, hurl, _⟩ := distribution_shape W P fetch st topic c x.1 x.2 hx
  exact ⟨s', hs', by rw [← hurl, hu], ha⟩

/-! ## The subscriber -/

/-- The subscriber's state: requests it made and is waiting to confirm, and its active
subscriptions by callback. -/
structure SubscriberState where
  /-- Pending (un)subscriptions: callback, topic, mode. -/
  pending : List (Callback × Topic × Mode) := []
  /-- Subscriptions: callback, topic, secret. -/
  subs : List (Callback × Topic × Option String) := []
  /-- Content accepted (callback, body). -/
  accepted : List (Callback × String) := []
  deriving Repr

/-- The query part of a URL (after the first `?`, fragment not expected). -/
def queryOf (u : String) : String :=
  match splitFirst '?' u.toList with
  | (_, some q) => String.ofList q
  | _ => ""

/-- The URL without its query. -/
def withoutQuery (u : String) : String := String.ofList (splitFirst '?' u.toList).1

/-- 5.3.1 and 8.2: the answer that confirms intent: 2xx, body = challenge, a safe media type
("such as application/octet-stream") and `X-Content-Type-Options: nosniff`. -/
def confirmResp (ch : String) : Response :=
  { status := 200,
    headers := [("Content-Type", "application/octet-stream"), ("X-Content-Type-Options", "nosniff")],
    body := some ch }

/-- The subscriber's callback endpoint.  Verification and denial requests are GETs;
content distribution requests are POSTs (Note in 5.3.1).  The callback URL identifies the
subscription: the `Link` headers of a distribution request are not used ("The subscriber MUST
NOT use these Link headers to identify the subscription").  Signature check of 7.1.2: a
message with a missing or wrong signature on a subscription with a secret is ignored, and
still acknowledged with 2xx (7.1.2 "MAY still acknowledge"). -/
def subscriberHandle (st : SubscriberState) (req : Request) : Response × SubscriberState :=
  match req.method with
  | .GET =>
    let ps := W.formDecode (queryOf req.url)
    let cb := req.url
    match param? ps "hub.mode", param? ps "hub.topic" with
    | some "denied", some t =>
      ({ status := 200 }, { st with pending := st.pending.filter (fun p => p.2.1 ≠ t) })
    | some m, some t =>
      let mode? : Option Mode :=
        if m = "subscribe" then some .subscribe else if m = "unsubscribe" then some .unsubscribe
        else none
      match mode?, param? ps "hub.challenge" with
      | some md, some ch =>
        if st.pending.any (fun p => startsWith cb p.1 && p.2.1 = t && p.2.2 = md) then
          (confirmResp ch, st)
        else ({ status := 404 }, st)
      | _, _ => ({ status := 404 }, st)
    | _, _ => ({ status := 404 }, st)
  | .POST =>
    match st.subs.find? (fun s => s.1 = req.url) with
    | none => ({ status := 410 }, st)
    | some (_, _, secret) =>
      let body := req.body.getD ""
      let ok : Bool :=
        match secret with
        | none => true
        | some k =>
          match (req.headers.get? "X-Hub-Signature").bind parseSignature with
          | some (a, sig) => W.hmac a k body = sig
          | none => false
      if ok then ({ status := 200 }, { st with accepted := st.accepted ++ [(req.url, body)] })
      else ({ status := 200 }, st)
  | _ => ({ status := 405 }, st)

/-- 3.1.1.2 MUST: "acknowledge a content distribution request with an HTTP 2xx status code"
(for a callback with a subscription). -/
theorem subscriber_acks (st : SubscriberState) (req : Request) (hm : req.method = .POST)
    (hs : (st.subs.find? (fun s => s.1 = req.url)).isSome) :
    is2xx (subscriberHandle W st req).1.status = true := by
  unfold subscriberHandle
  rw [hm]
  simp only
  cases h : st.subs.find? (fun s => s.1 = req.url) with
  | none => rw [h] at hs; cases hs
  | some x =>
    simp only
    (repeat' split) <;> rfl

/-- 7.1.2 MUST: "If the signature does not match, subscribers MUST locally ignore the message
as invalid"; exit criteria 3.2.6: "rejects the distribution request when no signature is
present if the subscription was made with a secret". -/
theorem subscriber_ignores_bad_signature (st : SubscriberState) (req : Request) (cb t k : String)
    (hm : req.method = .POST) (hs : st.subs.find? (fun s => s.1 = req.url) = some (cb, t, some k))
    (hbad : ∀ a sig, (req.headers.get? "X-Hub-Signature").bind parseSignature = some (a, sig) →
      W.hmac a k (req.body.getD "") ≠ sig) :
    (subscriberHandle W st req).2.accepted = st.accepted := by
  unfold subscriberHandle
  rw [hm]
  simp only [hs]
  cases hsig : (req.headers.get? "X-Hub-Signature").bind parseSignature with
  | none => simp
  | some p =>
    obtain ⟨a, sig⟩ := p
    have := hbad a sig hsig
    simp [this]

/-- 7.1 / 7.1.2: a request signed by the reference hub with the subscription's secret is
accepted by the reference subscriber. -/
theorem signed_accepted (st : SubscriberState) (a : Alg) (hubs : List String) (s : Subscription)
    (selfUrl : Topic) (c : Content) (k t : String) (hsec : s.secret = some k)
    (hs : st.subs.find? (fun x => x.1 = s.callback) = some (s.callback, t, some k)) :
    (subscriberHandle W st (distributionRequest W a hubs s selfUrl c)).2.accepted =
      st.accepted ++ [(s.callback, c.body)] := by
  have h2 : ¬ lower "Content-Type" = lower "X-Hub-Signature" := by decide
  have h3 : ¬ lower "Link" = lower "X-Hub-Signature" := by decide
  have hget : Headers.get? ([("Content-Type", c.contentType), ("Link", distributionLink hubs selfUrl)] ++
      [("X-Hub-Signature", signatureValue W a k c.body)]) "X-Hub-Signature" =
      some (signatureValue W a k c.body) := by
    simp [Headers.get?, Headers.getAll, h2, h3]
  have hparse : parseSignature (signatureValue W a k c.body) = some (a, W.hmac a k c.body) := by
    unfold parseSignature signatureValue
    simp only [String.toList_append]
    have hn : ∀ x : Alg, ('=' ∉ x.name.toList) := by intro x; cases x <;> decide
    have key : ∀ (l r : List Char), '=' ∉ l → splitFirst '=' (l ++ '=' :: r) = (l, some r) := by
      intro l r hl
      induction l with
      | nil => simp [splitFirst]
      | cons x xs ih =>
        have hx : x ≠ '=' := fun e => hl (e ▸ List.mem_cons_self ..)
        have hxs : '=' ∉ xs := fun e => hl (List.mem_cons_of_mem _ e)
        simp [splitFirst, hx, ih hxs]
    have : "=".toList = ['='] := rfl
    rw [List.append_assoc, this, List.singleton_append, key _ _ (hn a)]
    simp [Alg.ofName_name]
  unfold subscriberHandle
  simp only [distributionRequest, hs, hsec]
  rw [hget]
  simp [hparse]

theorem startsWithL_append_self : ∀ l r : List Char, startsWithL (l ++ r) l = true
  | [], _ => by cases ‹List Char› <;> rfl
  | x :: xs, r => by simp [startsWithL, startsWithL_append_self xs r]

/-- 5.3.1 MUST (subscriber): "If so, the subscriber MUST respond with an HTTP success (2xx)
code with a response body equal to the hub.challenge parameter", using a safe media type and
`nosniff` (8.2). -/
theorem subscriber_confirms (st : SubscriberState) (r : SubRequest) (ch : String) (lease : Nat)
    (hW : W.WF) (hcq : r.callback.toList.contains '?' = false)
    (hp : (r.callback, r.topic, r.mode) ∈ st.pending) :
    subscriberHandle W st (verificationRequest W r ch lease) = (confirmResp ch, st) := by
  have hq : queryOf (verificationRequest W r ch lease).url = W.formEncode (verificationParams r ch lease) := by
    simp only [verificationRequest, appendQuery, hcq, Bool.false_eq_true, ↓reduceIte, queryOf,
      String.toList_append]
    have key : ∀ (l r : List Char), '?' ∉ l → splitFirst '?' (l ++ '?' :: r) = (l, some r) := by
      intro l r hl
      induction l with
      | nil => simp [splitFirst]
      | cons x xs ih =>
        have hx : x ≠ '?' := fun e => hl (e ▸ List.mem_cons_self ..)
        have hxs : '?' ∉ xs := fun e => hl (List.mem_cons_of_mem _ e)
        simp [splitFirst, hx, ih hxs]
    have hn : '?' ∉ r.callback.toList := by simpa using hcq
    have : "?".toList = ['?'] := rfl
    rw [List.append_assoc, this, List.singleton_append, key _ _ hn]
    simp
  have hmode : param? (verificationParams r ch lease) "hub.mode" = some r.mode.str := by
    simp [param?, verificationParams]
  have htopic : param? (verificationParams r ch lease) "hub.topic" = some r.topic := by
    simp [param?, verificationParams]
  have hch : param? (verificationParams r ch lease) "hub.challenge" = some ch := by
    simp [param?, verificationParams]
  have hany : st.pending.any (fun p => startsWith (verificationRequest W r ch lease).url p.1 &&
      decide (p.2.1 = r.topic) && decide (p.2.2 = r.mode)) = true := by
    rw [List.any_eq_true]
    refine ⟨_, hp, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
    simp only [verificationRequest, appendQuery, startsWith, String.toList_append, List.append_assoc]
    exact startsWithL_append_self _ _
  unfold subscriberHandle
  simp only [verificationRequest] at hq hany ⊢
  rw [hq, hW.form_roundTrip, hmode, htopic, hch]
  cases hm : r.mode
  · simp only [Mode.str]
    rw [hm] at hany
    simp [hany]
  · simp only [Mode.str]
    rw [hm] at hany
    simp [hany]

/-- 5.3.1 MUST (subscriber): "If the subscriber does not agree with the action, the subscriber
MUST respond with a 404 "Not Found" response." -/
theorem subscriber_404 (st : SubscriberState) (req : Request) (hm : req.method = .GET)
    (m t ch : String) (md : Mode)
    (hmode : param? (W.formDecode (queryOf req.url)) "hub.mode" = some m) (hmd : m = md.str)
    (htop : param? (W.formDecode (queryOf req.url)) "hub.topic" = some t)
    (hch : param? (W.formDecode (queryOf req.url)) "hub.challenge" = some ch)
    (hnp : st.pending.any (fun p => startsWith req.url p.1 && decide (p.2.1 = t) && decide (p.2.2 = md))
      = false) :
    (subscriberHandle W st req).1.status = 404 := by
  unfold subscriberHandle
  rw [hm]
  simp only [hmode, htop, hch]
  subst hmd
  cases md <;> simp [Mode.str, hnp]

/-! ## Conformance classes (3.1.1) -/

/-- 3.1.1.2: the MUST items of a conforming subscriber, for one subscription exchange:
discovery in the specified order (`discover` is the only procedure offered), the subscription
request, the topic is the self URL, secret length, verification and acknowledgement as above. -/
structure SubscriberExchangeConforms (W : WEnv) (d : Discovered) (hub : String) (r : SubRequest)
    (req : Request) : Prop where
  hubAdvertised : hub ∈ d.hubs
  request : SubscriptionRequestWF W hub req
  topicSelf : TopicIsSelf d r
  secretShort : SecretShort r

/-- A subscriber built with `subscriptionHttpRequest` from a discovered hub and self URL sends a
conforming request when the parameters parse back (the form round trip). -/
theorem subscription_request_conforms (W : WEnv) (hW : W.WF) (d : Discovered) (hub : String)
    (r : SubRequest) (hh : hub ∈ d.hubs) (ht : r.topic = d.self) (hs : SecretShort r)
    (hpar : parseSubRequest r.toParams = .ok r)
    (hct : W.parseMediaType formUrlencoded = some (.plain formUrlencoded)) :
    SubscriberExchangeConforms W d hub r (subscriptionHttpRequest W hub r) := by
  refine ⟨hh, ⟨rfl, rfl, ⟨.plain formUrlencoded, ?_, rfl, ?_⟩, _, r, rfl, ?_⟩, ht, hs⟩
  · simp [Env.contentType, subscriptionHttpRequest, Headers.get?, Headers.getAll, hct]
  · left; rfl
  · rw [hW.form_roundTrip]; exact hpar

/-! ## Security considerations that carry SHOULD (5.1.1, 8.2, 8.3) -/

/-- 8.3: "a minimum of SHA-256 should be used" when the callback is not HTTPS: the hub's
algorithm is not SHA-1 for such a subscription request. -/
def AlgStrongEnough (r : SubRequest) : Prop :=
  W.isHttps r.callback = false → P.alg ≠ .sha1

/-- The default algorithm of a hub policy is SHA-256, so every callback gets at least SHA-256. -/
theorem default_alg_strong (r : SubRequest) (hp : P.alg = .sha256) : AlgStrongEnough W P r := by
  intro _; rw [hp]; intro h; cases h

/-- 8.2: "the hub SHOULD use a random, single-use hub.challenge": single-use is that no two
verification requests get the same challenge (`challenge` is injective); randomness is the
caller's choice of `HubPolicy.challenge`. -/
def SingleUseChallenges : Prop := Function.Injective P.challenge

/-- 8.2: "10 days is a good default" for `hub.lease_seconds`: with no requested lease the hub
grants 864000 seconds. -/
def DefaultLeaseTenDays : Prop := P.leaseFor none = 864000

theorem default_lease_ten_days (hl : P.leaseFor = fun l => l.getD 864000) :
    DefaultLeaseTenDays P := by
  unfold DefaultLeaseTenDays; rw [hl]; rfl

/-- 5.1.1: "The callback URL SHOULD be an unguessable unique URL and SHOULD use HTTPS", "SHOULD
be unique (not re-used for multiple hubs) and changed when subscriptions are renewed".  Over the
history of the requests a subscriber sent (hub, request): every callback is HTTPS, unguessable
(the predicate `unguessable` is an argument: it is a property of how the URL was generated), and
no callback occurs twice, so none is re-used for another hub or for a renewal. -/
def CallbacksGood (W : WEnv) (unguessable : String → Prop) (hist : List (String × SubRequest)) :
    Prop :=
  (∀ h ∈ hist, W.isHttps h.2.callback = true ∧ unguessable h.2.callback) ∧
  hist.Pairwise (fun a b => a.2.callback ≠ b.2.callback)

/-- 8.2: "Subscribers SHOULD impose restrictions on the hub.challenge parameter such as limiting
its length and rejecting binary data": the challenge has at most `maxLen` characters, all in the
`hub.challenge` alphabet (so no binary data). -/
def ChallengeAcceptable (maxLen : Nat) (ch : String) : Bool :=
  decide (ch.length ≤ maxLen) && validChallenge ch

/-- The challenge of a verification request, if the request is a GET carrying one. -/
def challengeOfRequest (req : Request) : Option String :=
  match req.method with
  | .GET => param? (W.formDecode (queryOf req.url)) "hub.challenge"
  | _ => none

/-- The subscriber's callback endpoint with the 8.2 restriction: a verification request whose
challenge is too long or contains characters outside the alphabet is answered 404 and changes
nothing; every other request is handled as by `subscriberHandle`. -/
def subscriberHandleR (maxLen : Nat) (st : SubscriberState) (req : Request) :
    Response × SubscriberState :=
  match challengeOfRequest W req with
  | some ch =>
    if ChallengeAcceptable maxLen ch then subscriberHandle W st req
    else ({ status := 404 }, st)
  | none => subscriberHandle W st req

theorem subscriberHandleR_rejects (maxLen : Nat) (st : SubscriberState) (req : Request) (ch : String)
    (hc : challengeOfRequest W req = some ch) (hb : ChallengeAcceptable maxLen ch = false) :
    subscriberHandleR W maxLen st req = ({ status := 404 }, st) := by
  simp [subscriberHandleR, hc, hb]

theorem subscriberHandleR_accepts (maxLen : Nat) (st : SubscriberState) (req : Request) (ch : String)
    (hc : challengeOfRequest W req = some ch) (hb : ChallengeAcceptable maxLen ch = true) :
    subscriberHandleR W maxLen st req = subscriberHandle W st req := by
  simp [subscriberHandleR, hc, hb]

/-- A challenge longer than `maxLen` is rejected. -/
theorem challenge_length_rejected (maxLen : Nat) (ch : String) (h : maxLen < ch.length) :
    ChallengeAcceptable maxLen ch = false := by
  simp [ChallengeAcceptable]; omega

/-- A challenge with a character outside the alphabet is rejected. -/
theorem challenge_binary_rejected (maxLen : Nat) (ch : String) (c : Char) (hc : c ∈ ch.toList)
    (hb : challengeChar c = false) : ChallengeAcceptable maxLen ch = false := by
  have : validChallenge ch = false := by
    unfold validChallenge
    cases h : ch.toList.all challengeChar with
    | false => rfl
    | true => have := List.all_eq_true.mp h c hc; simp_all
  simp [ChallengeAcceptable, this]

end WebSub
end Owl2Verify.SemWeb.Full.Ldn
