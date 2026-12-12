import Owl2Verify.SemWeb.Full.Ldn.Http
/-!
  Owl2Verify.SemWeb.Full.Ldn.Discovery

  LDN Section 3.1 (Discovery): the two discovery mechanisms, the order rule ("if the first
  fails to result in an Inbox the second MUST be tried"), the fragment-identifier rule, the
  "only one Inbox" rule, as predicates over a recorded discovery run, and an executable
  discovery procedure over a parameter network (`Fetch`) that is proved to satisfy them.
-/

namespace Owl2Verify.SemWeb.Full.Ldn

/-- The network, as a parameter: the response a server gives to a request. -/
abbrev Fetch := Request → Response

/-- 3.1: the two ways "Senders and consumers do the following to discover the Inbox URL". -/
inductive Mechanism where
  /-- "make an HTTP HEAD or GET request on the target URL, and use the Link header with a rel
  value of http://www.w3.org/ns/ldp#inbox." -/
  | linkHeader
  /-- "make an HTTP GET request on the target URL to retrieve an RDF representation ... whose
  encoded RDF graph contains a relation of type http://www.w3.org/ns/ldp#inbox." -/
  | rdfBody
  deriving DecidableEq, Repr

/-- The other mechanism. -/
def Mechanism.other : Mechanism → Mechanism
  | .linkHeader => .rdfBody
  | .rdfBody => .linkHeader

/-- 3.1 item 1.  The Inbox URLs a response's `Link` header advertises: link-values with
`rel` `ldp:inbox`, resolved against the request URL.  Modelling choice (the text is silent):
only a 2xx response counts.  Note in 3.1: the request URL has no fragment, so "any Inbox found
in the Link header will be for the resolved URL, without the fragment". -/
def inboxFromLinks (E : Env) (reqUrl : String) (resp : Response) : List String :=
  if is2xx resp.status then E.linkTargets reqUrl resp.headers ldpInbox else []

/-- 3.1 item 2.  The Inbox URLs an RDF body advertises: "The subject of that relation is
target and the object is the Inbox."  The body is parsed with its `Content-Type` against the
request URL as base; the subject must be the target itself (fragment included). -/
def inboxFromBody (E : Env) (target : String) (resp : Response) : List String :=
  if is2xx resp.status then
    match E.bodyGraph (E.stripFragment target) resp.headers resp.body with
    | some g => objIris g target ldpInbox
    | none => []
  else []

/-- One recorded discovery step: the mechanism, the request sent, the response received and
the Inbox URLs it yielded. -/
structure Attempt where
  mech : Mechanism
  req : Request
  resp : Response
  found : List String
  deriving Repr

/-- The free choices of a sender or consumer during discovery. -/
structure Strategy where
  /-- "These may be carried out in either order". -/
  first : Mechanism := .linkHeader
  /-- "make an HTTP HEAD or GET request" for the Link header mechanism. -/
  linkMethod : Method := .HEAD
  /-- The `Accept` header to send, if any. -/
  accept : Option String := some jsonLd
  /-- Follow the SHOULD "omit the Link header discovery when specifically targeting URIs
  with fragment identifiers". -/
  omitLinkForFragment : Bool := true
  deriving Repr

/-- The request headers of a discovery request. -/
def acceptHeaders : Option String → Headers
  | some a => [("Accept", a)]
  | none => []

/-- Carry out one mechanism on the target. -/
def runMech (E : Env) (fetch : Fetch) (s : Strategy) (target : String) : Mechanism → Attempt
  | .linkHeader =>
    let req : Request := { method := s.linkMethod, url := E.stripFragment target,
                           headers := acceptHeaders s.accept }
    let resp := fetch req
    ⟨.linkHeader, req, resp, inboxFromLinks E req.url resp⟩
  | .rdfBody =>
    let req : Request := { method := .GET, url := E.stripFragment target,
                           headers := acceptHeaders s.accept }
    let resp := fetch req
    ⟨.rdfBody, req, resp, inboxFromBody E target resp⟩

/-- The mechanisms a strategy uses on a target, in order. -/
def Strategy.plan (E : Env) (s : Strategy) (target : String) : List Mechanism :=
  if s.omitLinkForFragment && E.hasFragment target then [.rdfBody]
  else [s.first, s.first.other]

/-- Run the plan, stopping at the first mechanism that yields an Inbox. -/
def runPlan (E : Env) (fetch : Fetch) (s : Strategy) (target : String) :
    List Mechanism → List Attempt
  | [] => []
  | m :: ms =>
    let a := runMech E fetch s target m
    if a.found.isEmpty then a :: runPlan E fetch s target ms else [a]

/-- 3.1: the discovery procedure.  Returns the attempts made and the Inbox (the first URL
found by the last attempt, if any). -/
def discover (E : Env) (fetch : Fetch) (s : Strategy) (target : String) :
    List Attempt × Option String :=
  let run := runPlan E fetch s target (s.plan E target)
  (run, (run.getLast?.map (·.found)).bind List.head?)

/-! ### The clauses of 3.1, over any recorded run -/

/-- 3.1: the request of each attempt: HEAD or GET on the target URL for the Link header,
GET for the RDF body.  The target URL requested is the target without fragment (Note in 3.1:
"the fragment is not part of the request to the server"). -/
def RequestsWellFormed (E : Env) (target : String) (run : List Attempt) : Prop :=
  ∀ a ∈ run, a.req.url = E.stripFragment target ∧
    (a.mech = .linkHeader → a.req.method = .HEAD ∨ a.req.method = .GET) ∧
    (a.mech = .rdfBody → a.req.method = .GET)

/-- 3.1 MUST: "These may be carried out in either order, but if the first fails to result in
an Inbox the second MUST be tried."  Translated with the exception the SHOULD of the next
sentence creates: when the target has a fragment and the first attempt was the body, the Link
header mechanism need not follow (Observation 1). -/
def SecondTriedIfFirstFails (E : Env) (target : String) (run : List Attempt) : Prop :=
  ∀ a, run.head? = some a → a.found = [] →
    (∃ b ∈ run, b.mech = a.mech.other) ∨ (E.hasFragment target = true ∧ a.mech = .rdfBody)

/-- 3.1 SHOULD: "Senders and consumers SHOULD omit the Link header discovery when
specifically targeting URIs with fragment identifiers." -/
def OmitsLinkForFragment (E : Env) (target : String) (run : List Attempt) : Prop :=
  E.hasFragment target = true → ∀ a ∈ run, a.mech ≠ .linkHeader

/-- 3.1 MUST (on the resource): "A resource MUST advertise only one Inbox."  Over every
response the resource's server gives (each recorded as an attempt), all advertised Inbox URLs
are the same URL. -/
def AdvertisesOnlyOneInbox (advertised : List Attempt) : Prop :=
  ∀ a ∈ advertised, ∀ b ∈ advertised, ∀ x ∈ a.found, ∀ y ∈ b.found, x = y

/-- 3.1: the result of discovery is an Inbox found by an attempt. -/
def ResultFound (run : List Attempt) (r : Option String) : Prop :=
  ∀ u, r = some u → ∃ a ∈ run, u ∈ a.found

/-! ### The procedure satisfies the clauses -/

theorem runMech_mech (E : Env) (f : Fetch) (s : Strategy) (t : String) (m : Mechanism) :
    (runMech E f s t m).mech = m := by
  cases m <;> rfl

theorem runPlan_sub (E : Env) (f : Fetch) (s : Strategy) (t : String) :
    ∀ ms, ∀ a ∈ runPlan E f s t ms, ∃ m ∈ ms, a = runMech E f s t m
  | [] => by simp [runPlan]
  | m :: ms => by
    intro a ha
    simp only [runPlan] at ha
    split at ha
    · simp only [List.mem_cons] at ha
      rcases ha with h | h
      · exact ⟨m, by simp, h⟩
      · obtain ⟨m', hm', e⟩ := runPlan_sub E f s t ms a h
        exact ⟨m', by simp [hm'], e⟩
    · simp only [List.mem_singleton] at ha
      exact ⟨m, by simp, ha⟩

/-- The procedure's requests are well formed, for every network and strategy whose Link
method is HEAD or GET. -/
theorem discover_requests (E : Env) (f : Fetch) (s : Strategy) (t : String)
    (hm : s.linkMethod = .HEAD ∨ s.linkMethod = .GET) :
    RequestsWellFormed E t (discover E f s t).1 := by
  intro a ha
  obtain ⟨m, _, rfl⟩ := runPlan_sub E f s t _ a ha
  cases m with
  | linkHeader => exact ⟨rfl, fun _ => hm, fun h => by cases h⟩
  | rdfBody => exact ⟨rfl, (fun h => by cases h), fun _ => rfl⟩

/-- The procedure tries the second mechanism when the first fails. -/
theorem discover_second (E : Env) (f : Fetch) (s : Strategy) (t : String) :
    SecondTriedIfFirstFails E t (discover E f s t).1 := by
  intro a ha hf
  by_cases hc : (s.omitLinkForFragment && E.hasFragment t) = true
  · simp only [discover, Strategy.plan, hc, ↓reduceIte, runPlan] at ha
    right
    simp only [Bool.and_eq_true] at hc
    split at ha <;> simp only [List.head?_cons, Option.some.injEq] at ha <;>
      (subst ha; exact ⟨hc.2, rfl⟩)
  · simp only [discover, Strategy.plan, hc, Bool.false_eq_true, ↓reduceIte] at ha ⊢
    by_cases hmf : (runMech E f s t s.first).found.isEmpty = true
    · simp only [runPlan, hmf, ↓reduceIte, List.head?_cons, Option.some.injEq] at ha
      subst ha
      left
      refine ⟨runMech E f s t s.first.other, ?_, ?_⟩
      · simp only [runPlan, hmf, ↓reduceIte]
        split <;> simp
      · rw [runMech_mech, runMech_mech]
    · simp only [runPlan, hmf, Bool.false_eq_true, ↓reduceIte, List.head?_cons,
        Option.some.injEq] at ha
      subst ha; simp [hf] at hmf

/-- The procedure follows the fragment SHOULD when the strategy says so. -/
theorem discover_fragment (E : Env) (f : Fetch) (s : Strategy) (t : String)
    (ho : s.omitLinkForFragment = true) : OmitsLinkForFragment E t (discover E f s t).1 := by
  intro hfr a ha
  obtain ⟨m, hm, rfl⟩ := runPlan_sub E f s t _ a ha
  simp only [Strategy.plan, ho, hfr, Bool.and_self, ↓reduceIte, List.mem_singleton] at hm
  subst hm; simp [runMech_mech]

/-- The procedure's result was advertised by one of its attempts. -/
theorem discover_result (E : Env) (f : Fetch) (s : Strategy) (t : String) :
    ResultFound (discover E f s t).1 (discover E f s t).2 := by
  intro u hu
  simp only [discover] at hu ⊢
  generalize runPlan E f s t (s.plan E t) = run at hu ⊢
  cases h : run.getLast? with
  | none => rw [h] at hu; simp at hu
  | some a =>
    rw [h] at hu
    simp only [Option.map_some, Option.bind_some] at hu
    refine ⟨a, List.mem_of_getLast? h, ?_⟩
    cases hf : a.found with
    | nil => rw [hf] at hu; simp at hu
    | cons x xs => rw [hf] at hu; simp only [List.head?_cons, Option.some.injEq] at hu; simp [hu]

end Owl2Verify.SemWeb.Full.Ldn
