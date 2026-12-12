import Owl2Verify.SemWeb.Full.Ldn.WebSubExamples
/-!
  Owl2Verify.SemWeb.Full.Ldn.WebSubRun

  A complete WebSub run between the reference hub and the reference subscriber (5.1 to 5.3, 7,
  7.1), checked with `decide +kernel` in the example environment of `WebSubExamples`.
-/

namespace Owl2Verify.SemWeb.Full.Ldn
namespace WebSub
namespace WEx

/-! ## A complete run -/

def policy : HubPolicy :=
  { challenge := fun n => "ch" ++ natStr n, hubs := ["https://hub.example.com/"] }

def hub0 : HubState := { now := 1000 }

def subReq : Request := subscriptionHttpRequest wexEnv "https://hub.example.com/" sr

/-- The hub after accepting the request. -/
def hub1 : HubState := { now := 1000, pending := [sr] }

/-- 5.1.2: 202 Accepted, the request is pending. -/
theorem run_accept :
    (handleSub wexEnv policy hub0 subReq).1.status = 202 ∧
    (handleSub wexEnv policy hub0 subReq).2 = hub1 := by
  decide +kernel

/-- The subscriber waits for its own request. -/
def sub0 : SubscriberState :=
  { pending := [("https://sub.example.org/cb?id=7", "http://example.com/feed", .subscribe)] }

def subFetch (st : SubscriberState) : Fetch := fun q => (subscriberHandle wexEnv st q).1

/-- 5.3: the verification request keeps the callback's query and appends the parameters. -/
theorem run_verification_url :
    ((processPending wexEnv policy (subFetch sub0) hub1).1.map (·.url)) =
      ["https://sub.example.org/cb?id=7&hub.mode=subscribe&hub.topic=http://example.com/feed&hub.challenge=ch0&hub.lease_seconds=3600"] := by
  decide +kernel

/-- The hub after verification: one subscription, lease 3600 s from time 1000. -/
def hub2 : HubState :=
  { now := 1000, nonce := 1,
    subs := [⟨"http://example.com/feed", "https://sub.example.org/cb?id=7", 4600, some "s3cr3t"⟩] }

/-- 5.3.1: the subscriber echoes the challenge, the hub activates the subscription with lease
3600 measured from now. -/
theorem run_verified :
    (processPending wexEnv policy (subFetch sub0) hub1).2 = hub2 := by
  decide +kernel

/-- A subscriber that did not ask answers 404; verification fails; nothing changes (5.1). -/
theorem run_not_verified :
    (processPending wexEnv policy (subFetch {}) hub1).2.subs = [] := by
  decide +kernel

/-- 5.2: a denied subscription: GET to the callback with `hub.mode=denied`. -/
theorem run_denied :
    ((processPending wexEnv { policy with validate := fun _ => some (some "spam") } (subFetch sub0) hub1).1.map
      (·.url)) =
      ["https://sub.example.org/cb?id=7&hub.mode=denied&hub.topic=http://example.com/feed&hub.reason=spam"] := by
  decide +kernel


/-- The subscriber after confirming. -/
def sub1 : SubscriberState :=
  { sub0 with subs := [("https://sub.example.org/cb?id=7", "http://example.com/feed", some "s3cr3t")] }

def content : Content := ⟨"application/atom+xml", "<feed>...</feed>"⟩

/-- 7, 7.1: the distribution request carries the topic's content type, the content, the
`Link` header and `X-Hub-Signature: sha256=...`. -/
theorem run_distribution :
    ((distribute wexEnv policy (subFetch sub1) hub2 "http://example.com/feed" content).1.map
      (fun x => (x.1.url, x.1.headers, x.2.status))) =
      [("https://sub.example.org/cb?id=7",
        [("Content-Type", "application/atom+xml"),
         ("Link", "<https://hub.example.com/>; rel=\"hub\", <http://example.com/feed>; rel=\"self\""),
         ("X-Hub-Signature", "sha256=sha256-s3cr3t-16")], 200)] := by
  decide +kernel

/-- 7.1.2: the subscriber accepts the correctly signed content. -/
theorem run_signature_ok :
    (subscriberHandle wexEnv sub1
      (distributionRequest wexEnv .sha256 ["https://hub.example.com/"]
        ⟨"http://example.com/feed", "https://sub.example.org/cb?id=7", 4600, some "s3cr3t"⟩
        "http://example.com/feed" content)).2.accepted =
      [("https://sub.example.org/cb?id=7", "<feed>...</feed>")] := by
  decide +kernel

/-- A distribution request with a forged signature. -/
def forgedReq : Request :=
  { method := .POST, url := "https://sub.example.org/cb?id=7",
    headers := [("Content-Type", "application/atom+xml"), ("X-Hub-Signature", "sha256=forged")],
    body := some "<feed>evil</feed>" }

/-- 7.1.2: a forged signature is ignored, though acknowledged with 200. -/
theorem run_signature_bad :
    (subscriberHandle wexEnv sub1 forgedReq).1.status = 200 ∧
    (subscriberHandle wexEnv sub1 forgedReq).2.accepted = [] := by
  decide +kernel

/-- 7: a 500 answer keeps the subscription; a 410 answer ends it. -/
theorem run_failures :
    (distribute wexEnv policy (fun _ => { status := 500 }) hub2 "http://example.com/feed" content).2.subs
      = hub2.subs ∧
    (distribute wexEnv policy (fun _ => { status := 410 }) hub2 "http://example.com/feed" content).2.subs
      = [] := by
  decide +kernel

/-- 5.3.1: after the lease (3600 s) the subscription is gone and receives nothing. -/
theorem run_expiry :
    (tick hub2 3600).subs = [] ∧ (tick hub2 3599).subs = hub2.subs ∧
    (distribute wexEnv policy (subFetch sub1) (tick hub2 3600) "http://example.com/feed" content).1 = [] := by
  decide +kernel

/-- At time 4000 the subscriber renews. -/
def hub3 : HubState := { hub2 with now := 4000, pending := [sr] }

/-- The renewal request is accepted like the first one. -/
theorem run_renew_accept : (handleSub wexEnv policy { hub2 with now := 4000 } subReq).2 = hub3 := by
  decide +kernel

/-- 5.1: a verified re-subscription replaces the lease (renewal). -/
theorem run_renew :
    (processPending wexEnv policy (subFetch sub0) hub3).2.subs =
      [⟨"http://example.com/feed", "https://sub.example.org/cb?id=7", 7600, some "s3cr3t"⟩] := by
  decide +kernel

end WEx
end WebSub
end Owl2Verify.SemWeb.Full.Ldn
