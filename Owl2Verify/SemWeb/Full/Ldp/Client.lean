import Owl2Verify.SemWeb.Full.Ldp.Misc
/-!
  Owl2Verify.SemWeb.Full.Ldp.Client

  Completion pass (December 2026).  Section 2 "Client" and "Server" as data: a client is the
  sequence of requests it sends, a server a transition function on states, and running a
  server on a client gives the exchange log (request, response).  The client clauses of
  Sections 4 and 5 that can be stated on such a log: 4.2.4.5 (clients SHOULD use If-Match with
  the entity tag last retrieved), 4.3.1.11 (MUST preserve unchanged triples on PUT), 5.2.3.1
  (SHOULD create by POST of an entity to a known LDPC); and Section 3's conforming server as a
  property of a transition function.

  Not stated (epistemic obligations with no observable content on a log): 4.3.1.7, 4.3.1.8
  ("MUST assume"), 4.3.1.9 ("SHOULD always assume"), 4.3.1.13 ("MUST be capable of
  processing").
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-- Section 2, "Client": "A program that establishes connections for the purpose of sending
one or more HTTP requests": here, the requests it sends, in order (connections are below the
level of the model, RFC 7230 is a parameter). -/
abbrev Client := List Req

/-- An exchange log: the requests with the responses they received, in order. -/
abbrev Log := List (Req × Resp)

/-- Section 2, "Server": "A program that accepts connections in order to service HTTP requests
by sending HTTP responses": a transition function from a state and a request to a response and
the next state. -/
abbrev ServerProgram := Server → Req → Resp × Server

/-- Serving a client's requests one after the other: the log and the final state. -/
def runLog (step : ServerProgram) : Server → Client → Log × Server
  | σ, [] => ([], σ)
  | σ, rq :: rqs =>
    let o := step σ rq
    let r := runLog step o.2 rqs
    ((rq, o.1) :: r.1, r.2)

/-- Section 3: "A conforming LDP server is a conforming HTTP server [RFC7230] that follows the
rules defined by LDP in section 4 ... when it is serving LDPRs, and also section 5 ... when it
is serving LDPCs": every transition satisfies every server clause (HTTP conformance is the
parameter outside the model). -/
def ConformingServer (P : Policy) (step : ServerProgram) : Prop :=
  ∀ σ rq, ServerClauses P σ rq (step σ rq).1 (step σ rq).2

/-- The reference server is a conforming LDP server. -/
theorem serve_conforming (P : Policy) : ConformingServer P (serve P) :=
  fun σ rq => serve_conforms P σ rq

/-- Every step of a run of a conforming server satisfies the clauses (so the clauses hold
along every client's log). -/
theorem runLog_conforms (P : Policy) (step : ServerProgram) (h : ConformingServer P step) :
    ∀ (σ : Server) (c : Client), ∀ e ∈ (runLog step σ c).1, ∃ τ, (step τ e.1).1 = e.2 ∧
      ServerClauses P τ e.1 e.2 (step τ e.1).2 := by
  intro σ c
  induction c generalizing σ with
  | nil => intro e he; simp [runLog] at he
  | cons rq rqs ih =>
    intro e he
    simp only [runLog, List.mem_cons] at he
    rcases he with he | he
    · subst he
      exact ⟨σ, rfl, h σ rq⟩
    · exact ih (step σ rq).2 e he

/-! ## Client clauses over a log -/

/-- The entity tag of the most recent successful response to `u` in the log that carried one
(4.2.1.3: representations and successful HEAD, PUT, PATCH responses carry it). -/
def lastEtag (log : Log) (u : String) : Option Nat :=
  log.foldl (fun acc e =>
    if e.1.uri = u ∧ 200 ≤ e.2.status ∧ e.2.status < 300 ∧ e.2.etag.isSome then e.2.etag
    else acc) none

/-- The graph of the most recent successful GET of `u` in the log. -/
def lastGraph (log : Log) (u : String) : Option Graph :=
  log.foldl (fun acc e =>
    if e.1.uri = u ∧ e.1.method = .GET ∧ e.2.status = 200 ∧ e.2.graph.isSome then e.2.graph
    else acc) none

/-- Check of every exchange against the exchanges before it. -/
def everyAfter (ok : Log → Req × Resp → Bool) : Log → Log → Bool
  | _, [] => true
  | seen, e :: rest => ok seen e && everyAfter ok (seen ++ [e]) rest

/-- 4.2.4.5, first sentence: "LDP clients SHOULD use the HTTP If-Match header and HTTP ETags
to ensure it isn't modifying a resource that has changed since the client last retrieved its
representation": every PUT and PATCH carries `If-Match` with the entity tag the client last
received for that URI. -/
def clientUsesIfMatch (log : Log) : Bool :=
  everyAfter (fun seen e =>
    if e.1.method = .PUT ∨ e.1.method = .PATCH then
      (lastEtag seen e.1.uri).isSome && decide (e.1.ifMatch = lastEtag seen e.1.uri)
    else true) [] log

/-- 4.3.1.11: "A LDP client MUST preserve all triples retrieved from a LDP-RS using HTTP GET
that it doesn't change whether it understands the predicates or not, when its intent is to
perform an update using HTTP PUT": every PUT with an RDF entity to a URI the client has
retrieved contains (after resolution against the request URI) every triple of the last
retrieved representation except those the client deliberately changes (`changed`, its
intent). -/
def clientPreserves (P : Policy) (changed : Graph) (log : Log) : Bool :=
  everyAfter (fun seen e =>
    match e.1.method, e.1.body, lastGraph seen e.1.uri with
    | .PUT, .rdf g, some got =>
      got.all (fun t => decide (t ∈ changed) || decide (t ∈ g.map (resolveTriple P e.1.uri)))
    | _, _, _ => true) [] log

/-- The log shows `u` to be an LDPC: a response to `u` advertised a container type
(5.2.1.4). -/
def knownLdpc (log : Log) (u : String) : Bool :=
  log.any (fun e => decide (e.1.uri = u) && e.2.links.any (fun l => decide (l.rel = "type" ∧
    (l.target = V.BasicContainer ∨ l.target = V.DirectContainer ∨ l.target = V.IndirectContainer))))

/-- 5.2.3.1, first sentence: "LDP clients SHOULD create member resources by submitting a
representation as the entity body of the HTTP POST to a known LDPC": every POST has an entity
and goes to a URI the client already knows to be an LDPC. -/
def clientPostsToKnownLdpc (log : Log) : Bool :=
  everyAfter (fun seen e =>
    if e.1.method = .POST then decide (e.1.body ≠ .none) && knownLdpc seen e.1.uri else true) [] log

/-- Section 3, conforming LDP client, as far as its rules have content on a log: the MUST of
4.3.1.11 (the epistemic MUSTs 4.3.1.7, 4.3.1.8, 4.3.1.13 are not observable). -/
def ConformingClientLog (P : Policy) (changed : Graph) (log : Log) : Prop :=
  clientPreserves P changed log = true

end Owl2Verify.SemWeb.Full.Ldp
