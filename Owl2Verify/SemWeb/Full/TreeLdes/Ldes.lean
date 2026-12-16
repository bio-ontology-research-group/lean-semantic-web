import Owl2Verify.SemWeb.Full.TreeLdes.Tree
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.Ldes

  Linked Data Event Streams (SEMIC, release 1.0.0 of 9 May 2026), the consumer-side
  specification: terminology (2), client modes and run finalization (3), the initialization run
  (3.1), state management (3.2), HTTP handling (3.3), member extraction and emission (3.4),
  unordered and ordered traversal (3.5), context information (4), chronological order (4.1),
  shapes (4.2), versions and transactions (4.3) and retention policies (4.4).

  Time values (`xsd:dateTime`) and durations (`xsd:duration`) are read by parameter functions
  into integer seconds; the comparison of XSD literals for `ldes:sequencePath`
  ([xpath-functions-31]) is a parameter too.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.Ldes
open Owl2Verify.SemWeb.Full.TreeLdes
open Owl2Verify.SemWeb.Full.TreeLdes.Tree

/-! ## 2 Overview and terminology -/

/-- 2: "A Linked Data Event Stream (LDES) (ldes:EventStream) is a collection of members that
cannot be updated or removed once they are published ... an append-only log".  Over a history of
published member lists (each a snapshot, oldest first): every snapshot is a prefix of the next,
and the quads of a published member do not change. -/
def AppendOnly (hist : List (List (Term × List Quad))) : Prop :=
  ∀ i j (hi : i < hist.length) (hj : j < hist.length), i ≤ j → hist[i] <+: hist[j]

/-- 2 Note: "In an ldes:EventStream, the object of the tree:member triple can only be an IRI". -/
def memberObjectsAreIris (d : Dataset) (es : Term) : Bool :=
  (objs d es (tree "member")).all Term.isIri

/-- 2: "A tree:Node is considered immutable when re-fetching it does not result in new members."
`fetchAt t` is the page at the `t`-th fetch; members are read for collection `es`. -/
def ImmutableNode (fetchAt : Nat → Response) (es : Term) : Prop :=
  ∀ t, ∀ m ∈ memberFocus (fetchAt t).data es, m ∈ memberFocus (fetchAt 0).data es

/-! ## 3 Synchronization algorithm: modes -/

/-- 3: client modes ("The client MUST have an unordered mode and/or an ordered ascending mode. It
MAY also have any other mode"). -/
inductive Mode where
  | unordered
  | orderedAscending
  | other (name : String)
  deriving DecidableEq, Repr

def ModesOk (modes : List Mode) : Prop := Mode.unordered ∈ modes ∨ Mode.orderedAscending ∈ modes

instance (modes : List Mode) : Decidable (ModesOk modes) := by unfold ModesOk; infer_instance

/-- 3: "A client MUST support HTTP responses in at least [n-quads], [n-triples], [trig],
[turtle], and [json-ld]" (3.3), as media types. -/
def requiredFormats : List String :=
  ["application/n-quads", "application/n-triples", "application/trig", "text/turtle",
   "application/ld+json"]

def FormatsOk (supported : List String) : Prop := ∀ f ∈ requiredFormats, f ∈ supported

/-- 3: what a client emits to the pipeline: members, the end-of-run flag ("A client MUST have a
way to indicate to further processors in a consumption pipeline that a synchronization run has
been finalized"), and context information with statistics (3.2, 4). -/
inductive Event where
  | member (m : Term) (quads : List Quad)
  | runFinalized
  | context (es : Term) (root : String) (emittedCount : Nat)
  deriving Repr

/-- 3: "a consumer pipeline SHOULD wait for this finalization flag before committing those
members at once": the batches a consumer commits (members between two flags; members after the
last flag are not committed yet). -/
def commitBatches : List Event → List Term → List (List Term)
  | [], _ => []
  | .member m _ :: es, acc => commitBatches es (acc ++ [m])
  | .runFinalized :: es, acc => acc :: commitBatches es []
  | .context .. :: es, acc => commitBatches es acc

/-! ## 4 Context information (read first: the initialization run stores it) -/

/-- 4.1, 4.3, 4.4, 3: the context information of an event stream, as found in the root node. -/
structure Context where
  es : Term
  root : String
  timestampPath : Option Path
  sequencePath : Option Path
  pollingInterval : Option Int
  shapes : List Term
  versionOfPath : Option Path
  versionTimestampPath : Option Path
  versionSequencePath : Option Path
  versionCreatePath : Path
  versionUpdatePath : Path
  versionDeletePath : Path
  versionCreateObject : Option Term
  versionUpdateObject : Option Term
  versionDeleteObject : Option Term
  transactionPath : Option Path
  transactionFinalizedPath : Option Path
  transactionFinalizedObject : Term
  retentionPolicies : List Term
  viewDescriptions : List Term

def pathProp (d : Dataset) (es : Term) (p : String) : Option Path :=
  (objs d es (ldes p)).head?.bind (readPath d (d.length + 1))

/-- 4: "The client MUST extract context about the LDES, as well as about the service that is
publishing the LDES. The former is attached to the LDES entity; the latter through the current
page (<>) or from the entities linked using tree:viewDescription."  4.3 defaults:
`ldes:versionDeletePath` / `CreatePath` / `UpdatePath` "defaults to rdf:type";
`ldes:transactionFinalizedObject` "Defaults to "true"^^xsd:boolean".  4.4: "When the client is
processing the root node, it MUST look for a retention policy in both ways." -/
def extractContext (d : Dataset) (es : Term) (root : String) : Context :=
  let r := Term.iri root
  let vds := dedup (objs d r (tree "viewDescription"))
  { es, root
    timestampPath := pathProp d es "timestampPath"
    sequencePath := pathProp d es "sequencePath"
    pollingInterval := ((objs d es (ldes "pollingInterval")).filterMap intOf).head?
    shapes := dedup (objs d es (tree "shape"))
    versionOfPath := pathProp d es "versionOfPath"
    versionTimestampPath := pathProp d es "versionTimestampPath"
    versionSequencePath := pathProp d es "versionSequencePath"
    versionCreatePath := (pathProp d es "versionCreatePath").getD (.pred rdfType)
    versionUpdatePath := (pathProp d es "versionUpdatePath").getD (.pred rdfType)
    versionDeletePath := (pathProp d es "versionDeletePath").getD (.pred rdfType)
    versionCreateObject := (objs d es (ldes "versionCreateObject")).head?
    versionUpdateObject := (objs d es (ldes "versionUpdateObject")).head?
    versionDeleteObject := (objs d es (ldes "versionDeleteObject")).head?
    transactionPath := pathProp d es "transactionPath"
    transactionFinalizedPath := pathProp d es "transactionFinalizedPath"
    transactionFinalizedObject := ((objs d es (ldes "transactionFinalizedObject")).head?).getD
      (boolLit true)
    retentionPolicies := dedup (objs d r (ldes "retentionPolicy") ++
      vds.flatMap fun v => objs d v (ldes "retentionPolicy"))
    viewDescriptions := vds }

/-- 3: "Ordered modes are only possible with ldes:EventStreams that have a ldes:timestampPath
and/or ldes:sequencePath." -/
def orderedPossible (c : Context) : Bool := c.timestampPath.isSome || c.sequencePath.isSome

/-- 3: "A client SHOULD check whether an ldes:pollingInterval was set ... the client SHOULD use
this amount of seconds (xsd:integer) to set the time to keep between synchronization runs." -/
def runInterval (c : Context) (dflt : Int) : Int := c.pollingInterval.getD dflt

/-! ## 3.1 Initialization run -/

inductive LdesError where
  | ambiguousView
  | noView
  | orderedWithoutOrderPath
  | httpAbort (status : Nat)
  | outOfFuel
  deriving DecidableEq, Repr

/-- 3.1: "The client MUST dereference I ... MUST look for the patterns `?s tree:view <>` with <>
the base IRI (after redirect). If this pattern was matched exactly once, <> is to be considered
the root node, and ?s is to be considered the ldes:EventStream IRI. In case it was matched
multiple times, an error MUST be returned. If this pattern is not found, then it MUST look for
the pattern `I tree:view ?o` instead. If this pattern matches exactly once, then I is to be
considered the ldes:EventStream IRI and ?o the root node. In this case, the IRI bound to ?o MUST
be dereferenced. In case multiple or no matches were found, an error SHOULD be returned."
3.5.2: "The client in ordered mode MUST check, during the initialization phase, whether
ldes:timestampPath and/or ldes:sequencePath is set. If not, it MUST return an error".
Returns the event stream, the root page and the context ("After processing the root node, the
client MUST initiate a state object ... with the context information"). -/
def initRun (deref : Deref) (mode : Mode) (I : String) :
    Except LdesError (Term × Response × Context) :=
  let r := deref I
  let found : Except LdesError (Term × Response) :=
    match dedup (subjs r.data (tree "view") (.iri r.finalIri)) with
    | [s] => .ok (s, r)
    | _ :: _ :: _ => .error .ambiguousView
    | [] =>
      match dedup (objs r.data (.iri I) (tree "view")) with
      | [.iri o] => .ok (.iri I, deref o)
      | _ => .error .noView
  match found with
  | .error e => .error e
  | .ok (es, rootResp) =>
    let ctx := extractContext rootResp.data es rootResp.finalIri
    if mode = .orderedAscending ∧ orderedPossible ctx = false then .error .orderedWithoutOrderPath
    else .ok (es, rootResp, ctx)

/-- 3.1: when `?s tree:view <>` matches more than once, initialization fails. -/
theorem initRun_ambiguous (deref : Deref) (mode : Mode) (I : String) (a b : Term) (rest : List Term)
    (h : dedup (subjs (deref I).data (tree "view") (.iri (deref I).finalIri)) = a :: b :: rest) :
    initRun deref mode I = .error .ambiguousView := by
  simp only [initRun, h]

/-- 3.5.2: in ordered mode, a successful initialization has an ordering path. -/
theorem initRun_ordered (deref : Deref) (I : String) (es : Term) (r : Response) (c : Context)
    (h : initRun deref .orderedAscending I = .ok (es, r, c)) : orderedPossible c = true := by
  simp only [initRun] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hc; cases h; simpa using hc

/-! ## 3.3 HTTP requests and responses -/

/-- 3.3: the client's action for a status code. -/
inductive Action where
  | process | notModified | retry | authorize | gone | abort
  deriving DecidableEq, Repr

/-- 3.3: "For the following status codes, the client MUST implement a retry mechanism with a
back-off strategy: 408, 425, 429, 500, 502, 503, 504". -/
def retryCodes : List Nat := [408, 425, 429, 500, 502, 503, 504]

/-- 3.3 as a table.  2xx: process.  304: "process the 304 Not Modified response accordingly"
(SHOULD support If-None-Match).  Retry codes: retry.  401: authorization routine if the client
implements one ("MAY"), else abort.  410: "process 410 Gone as a page with an empty set of
relations and an empty set of members".  "A client MUST abort and throw an error on any other
4xx or 5xx status codes."  Redirects are followed inside `Deref` ("A client MUST follow
redirects"); other codes (1xx, unfollowed 3xx) are not mentioned and are read as abort. -/
def classify (authSupported : Bool) (s : Nat) : Action :=
  if 200 ≤ s ∧ s < 300 then .process
  else if s = 304 then .notModified
  else if s ∈ retryCodes then .retry
  else if s = 410 then .gone
  else if s = 401 ∧ authSupported then .authorize
  else .abort

/-- 3.3: every 4xx/5xx code outside the retry list, 410 and (if supported) 401 aborts. -/
theorem classify_abort (auth : Bool) (s : Nat) (h4 : 400 ≤ s) (h5 : s < 600)
    (hr : s ∉ retryCodes) (hg : s ≠ 410) (ha : ¬ (s = 401 ∧ auth = true)) :
    classify auth s = .abort := by
  unfold classify
  have h1 : ¬ (200 ≤ s ∧ s < 300) := by omega
  have h2 : s ≠ 304 := by omega
  simp only [h1, h2, hr, hg, ha, ite_false]

/-- 3.3: the page a client processes for a response: a 410 is an empty page. -/
def effectiveData (r : Response) : Dataset := if r.status = 410 then [] else r.data

/-- A request: "An Accept request header MUST be set"; If-None-Match carries a stored ETag. -/
structure Request where
  iri : String
  accept : Option String
  ifNoneMatch : Option String
  deriving Repr

def RequestOk (q : Request) : Prop := q.accept.isSome

/-- 3.3 retry "with a back-off strategy": waiting times that never decrease and are positive. -/
def BackoffOk (wait : Nat → Nat) : Prop := ∀ i, 0 < wait i ∧ wait i ≤ wait (i + 1)

/-- Retry loop: `fetchAt i` is the `i`-th attempt; give up after `k` attempts (the document sets
no limit; the bound is a modelling choice). -/
def fetchWithRetry (auth : Bool) (fetchAt : Nat → Response) : Nat → Nat → Response
  | 0, i => fetchAt i
  | k + 1, i => if classify auth (fetchAt i).status = .retry then fetchWithRetry auth fetchAt k (i + 1)
                else fetchAt i

/-! ## 3.2 State management -/

/-- Comma-separated directive list of a header value, trimmed. -/
def splitCommaL : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = ',' then [] :: splitCommaL cs
    else match splitCommaL cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws

def dropSp : List Char → List Char
  | ' ' :: cs => dropSp cs
  | '\t' :: cs => dropSp cs
  | cs => cs

def directives (v : String) : List String :=
  (splitCommaL v.toList).map fun w => String.ofList (dropSp (dropSp w).reverse).reverse

/-- 3.2: "For every tree:Node, a client SHOULD check whether it is immutable by first checking
whether 1. the triple `<> ldes:immutable true .` is set; then whether 2. the Cache-Control HTTP
response header is set to immutable; and finally 3. a client MAY check whether the tree:Relation
with a tree:path equal to the ldes:timestampPath that pointed us to the tree:Node had an upper
bound that is earlier than the time of the latest processed member."  Item 3 is passed in as
`upperBoundPassed`. -/
def isImmutable (r : Response) (upperBoundPassed : Bool) : Bool :=
  r.data.contains ⟨.iri r.finalIri, ldes "immutable", boolLit true, none⟩ ||
  (match r.header "cache-control" with
   | some v => (directives v).contains "immutable"
   | none => false) ||
  upperBoundPassed

/-- 3.2: the state object. -/
structure State where
  ctx : Context
  /-- "A client MUST ensure a member is only emitted once." -/
  emitted : List Term
  /-- "A client SHOULD ensure an immutable tree:Node is not fetched more than once." -/
  immutableSeen : List String
  /-- "It SHOULD do so by keeping a frontier of pages that are not (yet) immutable." -/
  frontier : List String
  /-- "When a tree:Node is not immutable, the ETag SHOULD be kept if this is set". -/
  etags : List (String × String)
  /-- "In ordered mode, it MAY also use the timestamp and/or sequence path of the last member as
  a bookmark." -/
  bookmark : Option Int
  /-- "A client SHOULD keep statistics such as the number of members emitted and the date-time
  of the last run." -/
  emittedCount : Nat
  lastRun : Option String

/-- 3.1: "After processing the root node, the client MUST initiate a state object". -/
def State.init (c : Context) : State :=
  ⟨c, [], [], [c.root], [], none, 0, none⟩

/-- 3.2: "A client MUST have a mechanism to communicate this context information and statistics
to other processors in the pipeline." -/
def State.contextEvent (s : State) : Event := .context s.ctx.es s.ctx.root s.emittedCount

/-! ## 3.4 Emitting members -/

/-- 3.4: "a client MUST make a list of all member IRIs matching `<ES> tree:member ?m` ... For each
focus node, a client MUST look up the subject-based star pattern (<m> ?p ?o) in the default
graph, and all quads in the named graph m (?s ?p ?o <m>). For each match where o is a blank
node, the algorithm is to be repeated recursively with o being the new focus node. A client MUST
ensure a blank node is not processed twice."  This is the round structure of TREE 4
(`Tree.cbdFuel`), whose visited list ensures the last sentence. -/
def memberQuads (d : Dataset) (m : Term) : List Quad := dedup (cbdFuel d (d.length + 1) [] [m])

def members (d : Dataset) (es : Term) : List (Term × List Quad) :=
  (memberFocus d es).map fun m => (m, memberQuads d m)

theorem memberQuads_sub (d : Dataset) (m : Term) : ∀ q ∈ memberQuads d m, q ∈ d := by
  intro q h; rw [memberQuads, mem_dedup] at h; exact cbdFuel_sub d _ _ _ q h

/-- 3.2 + 3.4 (unordered): process one page: emit the members not yet emitted, in page order
("In unordered mode, the client SHOULD emit a member as soon as it is extracted"), and record
them. -/
def emitNew (s : State) (d : Dataset) : List Event × State :=
  let fresh := dedup ((members d s.ctx.es).filter fun (m, _) => m ∉ s.emitted)
  (fresh.map fun (m, qs) => .member m qs,
   { s with emitted := s.emitted ++ fresh.map Prod.fst
            emittedCount := s.emittedCount + fresh.length })

/-- 3.2: members emitted by `emitNew` were not emitted before, and are distinct. -/
theorem emitNew_fresh (s : State) (d : Dataset) :
    ∀ e ∈ (emitNew s d).1, ∀ m qs, e = .member m qs → m ∉ s.emitted := by
  intro e he m qs hm
  simp only [emitNew, List.mem_map] at he
  obtain ⟨⟨m', qs'⟩, hin, heq⟩ := he
  rw [mem_dedup, List.mem_filter] at hin
  subst hm; cases heq
  simpa using hin.2

/-! ## 3.5 Traversing the search tree and the synchronization run (unordered) -/

/-- 3.5.1: "The relations R MUST be discovered using this pattern: `<> tree:relation ?r` ... For
each r in R the pattern `?r tree:node ?n` MUST be matched. Each distinct n MUST be further
dereferenced and processed."  The unordered run: breadth-first over the frontier, skipping
immutable pages already seen (3.2 SHOULD), emitting fresh members (3.4), keeping ETags of
mutable pages and the frontier of mutable pages for the next run (3.2), aborting on error codes
(3.3), ending with the finalization flag (3).  Fuel bounds the pages fetched. -/
def unorderedRun (deref : Deref) (auth : Bool) :
    Nat → State → List String → List String → Except LdesError (List Event × State)
  | 0, s, _, _ => .ok ([.runFinalized], s)
  | _ + 1, s, _, [] => .ok ([.runFinalized], s)
  | n + 1, s, seen, u :: rest =>
    if u ∈ seen ∨ u ∈ s.immutableSeen then unorderedRun deref auth n s seen rest
    else
      let r := deref u
      match classify auth r.status with
      | .abort => .error (.httpAbort r.status)
      | .retry => .error (.httpAbort r.status)
      | .authorize => .error (.httpAbort r.status)
      | act =>
        let d := if act = .gone ∨ act = .notModified then [] else effectiveData r
        let (evs, s1) := emitNew s d
        let imm := isImmutable r false
        let s2 := { s1 with
          immutableSeen := if imm then s1.immutableSeen ++ [u] else s1.immutableSeen
          frontier := if imm then s1.frontier.erase u else
            (if u ∈ s1.frontier then s1.frontier else s1.frontier ++ [u])
          etags := match r.header "etag", imm with
            | some t, false => (u, t) :: s1.etags.filter (·.1 ≠ u)
            | _, _ => s1.etags }
        let next := dedup ((relationsOf { r with data := d }).flatMap (·.nodes))
        match unorderedRun deref auth n s2 (u :: seen) (rest ++ next) with
        | .ok (evs', s3) => .ok (evs ++ evs', s3)
        | .error e => .error e

/-- 3.1 + 3.5: a full first run from IRI `I`. -/
def firstRun (deref : Deref) (auth : Bool) (fuel : Nat) (I : String) :
    Except LdesError (List Event × State) :=
  match initRun deref .unordered I with
  | .error e => .error e
  | .ok (_, rootResp, ctx) =>
    let s := State.init ctx
    unorderedRun deref auth fuel s [] [rootResp.finalIri]

/-- 3.1: "For every subsequent run, a client MUST consult the state and continue from there":
start from the stored frontier. -/
def nextRun (deref : Deref) (auth : Bool) (fuel : Nat) (s : State) :
    Except LdesError (List Event × State) :=
  unorderedRun deref auth fuel s [] s.frontier

/-- Emitted members of an event list. -/
def emittedOf (evs : List Event) : List Term :=
  evs.filterMap fun e => match e with | .member m _ => some m | _ => none

/-! ## 3.5.2 Ordered traversal -/

/-- Time of a term (an `xsd:dateTime` literal read as seconds), a parameter. -/
abbrev TimeOf := Term → Option Int

/-- 3.5.2: "A client MUST check whether the tree:path matches the ldes:timestampPath and/or
ldes:sequencePath. Only relations whose tree:path matches one of these ordering paths can be
used for ordering."  The lower time bound a group of relations to one node gives (logical AND:
the largest bound), from `GreaterThanRelation` ("later in time") and
`GreaterThanOrEqualToRelation` ("later in or at the same time"). -/
def relLower (timeOf : TimeOf) (tsPath : Path) (r : Rel) : Option Int :=
  if r.path = some tsPath ∧ (r.kind = some .gt ∨ r.kind = some .gte) then
    (r.values.filterMap timeOf).head?
  else none

def maxOpt : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

def lowerBound (timeOf : TimeOf) (tsPath : Path) (rels : List Rel) : Option Int :=
  rels.foldl (fun acc r => maxOpt acc (relLower timeOf tsPath r)) none

/-- What a sound relation guarantees on a member's timestamp `t` (single-valued timestamp, so
the two readings of TREE 6 agree). -/
def RelGuarantee (timeOf : TimeOf) (tsPath : Path) (r : Rel) (t : Int) : Prop :=
  ∀ lo, relLower timeOf tsPath r = some lo → lo ≤ t

theorem maxOpt_le (a b : Option Int) (t : Int) (ha : ∀ x, a = some x → x ≤ t)
    (hb : ∀ x, b = some x → x ≤ t) : ∀ x, maxOpt a b = some x → x ≤ t := by
  intro x hx
  cases a with
  | none => exact hb x (by simpa [maxOpt] using hx)
  | some a' =>
    cases b with
    | none => exact ha x (by simpa [maxOpt] using hx)
    | some b' =>
      simp only [maxOpt, Option.some.injEq] at hx
      subst hx
      have := ha a' rfl; have := hb b' rfl; omega

theorem foldl_lower (timeOf : TimeOf) (tsPath : Path) (t : Int) :
    ∀ (rels : List Rel) (acc : Option Int), (∀ x, acc = some x → x ≤ t) →
      (∀ r ∈ rels, RelGuarantee timeOf tsPath r t) →
      ∀ x, rels.foldl (fun acc r => maxOpt acc (relLower timeOf tsPath r)) acc = some x → x ≤ t
  | [], acc, hacc, _ => by simpa using hacc
  | r :: rs, acc, hacc, hr => by
    simp only [List.foldl_cons]
    apply foldl_lower timeOf tsPath t rs
    · exact maxOpt_le _ _ t hacc (hr r List.mem_cons_self)
    · intro r' h'; exact hr r' (List.mem_cons_of_mem _ h')

/-- 3.5.2 (AND of relations): if every relation to a node holds for a member with timestamp `t`,
the combined lower bound is at most `t`. -/
theorem lowerBound_sound (timeOf : TimeOf) (tsPath : Path) (rels : List Rel) (t : Int)
    (h : ∀ r ∈ rels, RelGuarantee timeOf tsPath r t) :
    ∀ lo, lowerBound timeOf tsPath rels = some lo → lo ≤ t :=
  foldl_lower timeOf tsPath t rels none (by simp) h

/-- 3.4: "In ordered mode, the client MUST ensure no other member can still be discovered that
could precede the member that is to be emitted."  A member with timestamp `t` may be emitted
when every queued node has a known lower bound not below `t` (3.5.2 Note: a node with only
unsupported relations has no bound and must be "prioritized right away", so it blocks emission
until fetched). -/
def canEmit (t : Int) (queue : List (String × Option Int)) : Bool :=
  queue.all fun (_, b) => match b with | some lo => decide (t ≤ lo) | none => false

/-- 3.4 safety: if `canEmit t queue` and the bound of every queued node is sound for the members
reachable through it, then no such member has a timestamp before `t`. -/
theorem canEmit_safe (t : Int) (queue : List (String × Option Int))
    (reachTs : String → List Int)
    (hsound : ∀ e ∈ queue, ∀ lo, e.2 = some lo → ∀ t' ∈ reachTs e.1, lo ≤ t')
    (h : canEmit t queue = true) :
    ∀ e ∈ queue, ∀ t' ∈ reachTs e.1, t ≤ t' := by
  intro e he t' ht'
  simp only [canEmit, List.all_eq_true] at h
  have := h e he
  obtain ⟨n, b⟩ := e
  cases b with
  | none => simp at this
  | some lo =>
    simp at this
    have := hsound (n, some lo) he lo rfl t' ht'
    omega

/-- Sort key of a member in ordered ascending mode: timestamp, then sequence value, then
"the member that finalizes the transaction is emitted as the last member when there are multiple
members with the same ldes:timestampPath and/or ldes:sequencePath" (3.5.2). -/
structure Key where
  ts : Int
  seq : Int
  finalizes : Bool
  deriving DecidableEq, Repr

def Key.le (a b : Key) : Bool :=
  a.ts < b.ts || (a.ts = b.ts && (a.seq < b.seq || (a.seq = b.seq && (!a.finalizes || b.finalizes))))

/-- Insertion sort (stable). -/
def insertBy {α} (k : α → Key) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if Key.le (k x) (k y) then x :: y :: ys else y :: insertBy k x ys

def sortBy {α} (k : α → Key) : List α → List α
  | [] => []
  | x :: xs => insertBy k x (sortBy k xs)

theorem length_insertBy {α} (k : α → Key) (x : α) : ∀ l, (insertBy k x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    simp only [insertBy]; split
    · simp
    · simp [length_insertBy k x ys]

theorem length_sortBy {α} (k : α → Key) : ∀ l : List α, (sortBy k l).length = l.length
  | [] => rfl
  | x :: xs => by simp [sortBy, length_insertBy, length_sortBy k xs]

/-- Parameters of ordered mode: reading times, sequence values ([xpath-functions-31] comparison,
reduced to an integer key), the transaction-finalizing test. -/
structure OrderEnv where
  timeOf : TimeOf
  seqOf : Term → Option Int

/-- Key of a member from its quads and the context (4.1 timestamp and sequence; 4.3
transactions). -/
def memberKey (E : OrderEnv) (c : Context) (m : Term) (qs : List Quad) : Key :=
  let ev (p : Option Path) : List Term := match p with
    | some x => evalPathD qs x m
    | none => []
  { ts := ((ev c.timestampPath).filterMap E.timeOf).head?.getD 0
    seq := ((ev c.sequencePath).filterMap E.seqOf).head?.getD 0
    finalizes := (ev c.transactionFinalizedPath).contains c.transactionFinalizedObject }

/-- 3.5.2: "A client SHOULD implement a priority queue of next links to follow": take the queued
node with the smallest bound, unbounded nodes first. -/
def pickMin : List (String × Option Int) → Option ((String × Option Int) × List (String × Option Int))
  | [] => none
  | e :: rest =>
    match pickMin rest with
    | none => some (e, [])
    | some (m, others) =>
      let better := match e.2, m.2 with
        | none, _ => true
        | some _, none => false
        | some a, some b => decide (a ≤ b)
      if better then some (e, rest) else some (m, e :: others)

/-- 3.4, 3.5.2: the ordered ascending run.  Fetch the node with the smallest bound; add its new
members to a buffer; enqueue its children with the AND-combined lower bound of their relations
on the timestamp path; then emit, in key order, every buffered member that `canEmit` allows.  At
the end, emit the rest of the buffer and the finalization flag.  Fuel bounds the pages. -/
def orderedRun (deref : Deref) (E : OrderEnv) (c : Context) (tsPath : Path) :
    Nat → List String → List Term → List (String × Option Int) → List (Term × List Quad) →
      List Event
  | 0, _, _, _, buf => (sortBy (fun (m, qs) => memberKey E c m qs) buf).map
      (fun (m, qs) => .member m qs) ++ [.runFinalized]
  | n + 1, seen, emitted, queue, buf =>
    match pickMin queue with
    | none => (sortBy (fun (m, qs) => memberKey E c m qs) buf).map
        (fun (m, qs) => .member m qs) ++ [.runFinalized]
    | some ((u, _), rest) =>
      if u ∈ seen then orderedRun deref E c tsPath n seen emitted rest buf
      else
        let r := deref u
        let d := effectiveData r
        let known := emitted ++ buf.map Prod.fst
        let fresh := (members d c.es).filter fun (m, _) => m ∉ known
        let buf' := buf ++ fresh
        let rels := relationsOf { r with data := d }
        let kids := dedup (rels.flatMap (·.nodes))
        let queue' := rest ++ kids.map fun k =>
          (k, lowerBound E.timeOf tsPath (rels.filter fun x => k ∈ x.nodes))
        let sorted := sortBy (fun (m, qs) => memberKey E c m qs) buf'
        let ready := sorted.filter fun (m, qs) => canEmit (memberKey E c m qs).ts queue'
        let wait := sorted.filter fun (m, qs) => !canEmit (memberKey E c m qs).ts queue'
        ready.map (fun (m, qs) => .member m qs) ++
          orderedRun deref E c tsPath n (u :: seen) (emitted ++ ready.map Prod.fst) queue' wait

/-! ## 4.1 Chronological order -/

/-- 4.1: "When ldes:timestampPath is set, no member can be added to the LDES with a timestamp
earlier than the latest published member."  Over the log in publication order with each
member's timestamp. -/
def chronoOk : List Int → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a ≤ b) && chronoOk (b :: rest)

def ChronoOk (l : List Int) : Prop := chronoOk l = true

/-- 4.1 `ldes:sequencePath`: "this property defines, based on the [xpath-functions-31] comparison
operator, which XSD literals define the order of processing" within equal timestamps, or for the
whole log when no timestamp path is set: the log in publication order is ordered by the key
(timestamp, sequence). -/
def SequenceOk (keys : List (Int × Int)) : Prop :=
  ∀ i j (hi : i < keys.length) (hj : j < keys.length), i < j →
    keys[i].1 < keys[j].1 ∨ (keys[i].1 = keys[j].1 ∧ keys[i].2 ≤ keys[j].2)

/-! ## 4.2 The member's SHACL shape -/

/-- 4.2: "the processor MUST pass each tree:member object as the target for the given
sh:NodeShape to the SHACL validator" and "Providing multiple tree:shape statements MUST be
interpreted as a sh:and logical constraint component".  The SHACL validator is a parameter. -/
def conformsShapes (validate : Term → Term → List Quad → Bool) (c : Context) (m : Term)
    (qs : List Quad) : Bool :=
  c.shapes.all fun sh => validate sh m qs

theorem conformsShapes_and (validate : Term → Term → List Quad → Bool) (c : Context) (m : Term)
    (qs : List Quad) :
    conformsShapes validate c m qs = true ↔ ∀ sh ∈ c.shapes, validate sh m qs = true := by
  simp [conformsShapes]

/-! ## 4.3 Versions and transactions -/

inductive VersionAction where
  | create | update | delete | unknown
  deriving DecidableEq, Repr

/-- 4.3: classify a member by `ldes:versionCreatePath`/`Object` etc. (paths default to
`rdf:type`).  Delete is tested first, then create, then update. -/
def versionAction (c : Context) (m : Term) (qs : List Quad) : VersionAction :=
  let has (p : Path) (o : Option Term) : Bool := match o with
    | some x => (evalPathD qs p m).contains x
    | none => false
  if has c.versionDeletePath c.versionDeleteObject then .delete
  else if has c.versionCreatePath c.versionCreateObject then .create
  else if has c.versionUpdatePath c.versionUpdateObject then .update
  else .unknown

/-- 4.3: the entity a member is a version of (`ldes:versionOfPath`). -/
def versionOf (c : Context) (m : Term) (qs : List Quad) : Option Term :=
  c.versionOfPath.bind fun p => (evalPathD qs p m).head?

/-- 4.3: "A consumer that needs to interpret versions and select the latest MUST use these
properties: ldes:versionTimestampPath ... ldes:versionSequencePath": the version key of a member
(falling back to the timestamp path when no version timestamp path is set). -/
def versionKey (E : OrderEnv) (c : Context) (m : Term) (qs : List Quad) : Int × Int :=
  let ev (p : Option Path) : List Term := match p with
    | some x => evalPathD qs x m
    | none => []
  let tsP := if c.versionTimestampPath.isSome then c.versionTimestampPath else c.timestampPath
  (((ev tsP).filterMap E.timeOf).head?.getD 0,
   ((ev c.versionSequencePath).filterMap E.seqOf).head?.getD 0)

def keyLe (a b : Int × Int) : Bool := a.1 < b.1 || (a.1 = b.1 && a.2 ≤ b.2)

/-- 4.3: the latest version among members of the same entity. -/
def latestVersion (E : OrderEnv) (c : Context) (entity : Term) (ms : List (Term × List Quad)) :
    Option Term :=
  let cands := ms.filter fun (m, qs) => versionOf c m qs = some entity
  (cands.foldl (fun acc (m, qs) => match acc with
    | none => some (m, versionKey E c m qs)
    | some (m0, k0) => if keyLe k0 (versionKey E c m qs) then some (m, versionKey E c m qs)
                       else some (m0, k0)) none).map Prod.fst

/-- 4.3: "ldes:transactionFinalizedObject: the value that the object must have in order to be
considered finalized. Defaults to "true"^^xsd:boolean." -/
def finalizesTransaction (c : Context) (m : Term) (qs : List Quad) : Bool :=
  match c.transactionFinalizedPath with
  | some p => (evalPathD qs p m).contains c.transactionFinalizedObject
  | none => false

/-- 4.3: the transaction identifier ("The result of evaluating the path can be a literal or an
IRI"). -/
def transactionId (c : Context) (m : Term) (qs : List Quad) : Option Term :=
  c.transactionPath.bind fun p => (evalPathD qs p m).head?

/-- 3 / 4.3: "In ordered ascending mode, a consumer can fully process each member as it comes in,
except for when the member is part of a transaction": the members of a transaction are committed
when its finalizing member arrives. -/
def txCommitPoints (c : Context) (ms : List (Term × List Quad)) : List (Term × List Term) :=
  (ms.filter fun (m, qs) => finalizesTransaction c m qs).filterMap fun (m, qs) =>
    (transactionId c m qs).map fun tx =>
      (tx, (ms.filter fun (m', qs') => transactionId c m' qs' = some tx).map Prod.fst)

/-- 4.3: "When the IRI in the object of the tree:member triple is also used as a named graph, an
LDES consumer MAY assume the payload of the upsert is in the named graph." -/
def namedGraphPayload (d : Dataset) (m : Term) : List Quad := d.filter (·.g = some m)

/-- 4.3: "A consumer MUST implement a way to find this group of triples again in case an update or
deletion comes in": the group is found again, exactly, by the member's IRI. -/
theorem namedGraphPayload_find (d : Dataset) (m : Term) (q : Quad) :
    q ∈ namedGraphPayload d m ↔ q ∈ d ∧ q.g = some m := by
  simp [namedGraphPayload, List.mem_filter]

/-! ## 4.4 Retention policies -/

/-- 4.4: a retention policy of the current design, or one of the legacy types ("MUST remain
supported").  Times and durations in seconds (read by parameters); `ldes:amount` "By default,
this value is set to 1". -/
inductive Policy where
  | design (startingFrom fullLogDuration : Option Int) (versionAmount : Option Nat)
      (versionDuration versionDeleteDuration : Option Int)
  | durationAgo (d : Int)
  | latestVersionSubset (amount : Nat)
  | pointInTime (t : Int)
  deriving DecidableEq, Repr

/-- What the retention semantics needs to know of a member. -/
structure MemberInfo where
  /-- timestamp (`ldes:timestampPath`) -/
  ts : Int
  /-- version timestamp (`ldes:versionTimestampPath`, else the timestamp) -/
  vts : Int
  /-- 0 for the latest version of its entity, 1 for the one before, ... -/
  rank : Nat
  isDelete : Bool
  deriving DecidableEq, Repr

/-- 4.4: is a member retained under one policy, at time `now`, with a safe clock buffer `buf`
("When using the current time in calculations, the consumer MUST take into account a safe buffer
to mitigate clock inaccuracies"; read as shrinking every window by `buf`, Observation 14).
Design policy:
* "When the ldes:retentionPolicy would refer to an entity without further statements in the
  current page, the client MUST assume this view keeps no members at all."
* `ldes:startingFrom`: "only enforces the period before the timestamp for which the view will not
  retain any member".
* `ldes:fullLogDuration`: "the duration, from the current time, for which all members are
  retained".
* `ldes:versionAmount` with `ldes:versionDuration` ("Defaults to the duration of the full event
  stream"): the latest `versionAmount` versions within the window, on `vts`.
* `ldes:versionDeleteDuration`: "Before this period, deletions are not retained, regardless of
  ldes:versionAmount or ldes:versionDuration."
The combination (start AND (full log OR versions) AND delete window) is the reading chosen
(Observation 13). -/
def retainedBy (now buf : Int) (m : MemberInfo) : Policy → Bool
  | .design sf full va vd vdd =>
    if sf.isNone ∧ full.isNone ∧ va.isNone ∧ vd.isNone ∧ vdd.isNone then false
    else
      let startOk := match sf with | some s => decide (s ≤ m.ts) | none => true
      let inFull := match full with | some d => decide (now - d + buf ≤ m.ts) | none => false
      let inVer := match va with
        | some k => decide (m.rank < k) &&
            (match vd with | some d => decide (now - d + buf ≤ m.vts) | none => true)
        | none => false
      let keep := if full.isNone ∧ va.isNone then true else inFull || inVer
      let delOk := !m.isDelete ||
        (match vdd with | some d => decide (now - d + buf ≤ m.vts) | none => true)
      startOk && keep && delOk
  | .durationAgo d => decide (now - d + buf ≤ m.ts)
  | .latestVersionSubset k => decide (m.rank < k)
  | .pointInTime t => decide (t ≤ m.ts)

/-- 4.4: "When no retention policy is provided in the root node, the consumer MUST assume that
all members that have been added to the ldes:EventStream are still available from this root
node. When a retention policy is provided, however, a consumer MUST assume it will not be able to
find members outside of the retention policy."  Several policies: a member must be inside all
of them (Observation 13). -/
def available (now buf : Int) (ps : List Policy) (m : MemberInfo) : Bool :=
  ps.all (retainedBy now buf m)

theorem available_nil (now buf : Int) (m : MemberInfo) : available now buf [] m = true := rfl

theorem empty_policy_keeps_nothing (now buf : Int) (m : MemberInfo) :
    retainedBy now buf m (.design none none none none none) = false := by
  simp [retainedBy]

/-- Read a policy node from the root page (`durOf`, `timeOf` parameters for `xsd:duration` and
`xsd:dateTime`). -/
def readPolicy (d : Dataset) (durOf timeOf : Term → Option Int) (p : Term) : Option Policy :=
  let one (l : String) := (objs d p (ldes l)).head?
  let types := objs d p rdfType
  if types.contains (ldes "DurationAgoPolicy") then
    (one "value" |>.bind durOf).map .durationAgo
  else if types.contains (ldes "LatestVersionSubset") then
    some (.latestVersionSubset ((one "amount" |>.bind intOf |>.map Int.toNat).getD 1))
  else if types.contains (ldes "PointInTimePolicy") then
    (one "pointInTime" |>.bind timeOf).map .pointInTime
  else
    some (.design (one "startingFrom" |>.bind timeOf) (one "fullLogDuration" |>.bind durOf)
      (one "versionAmount" |>.bind intOf |>.map Int.toNat) (one "versionDuration" |>.bind durOf)
      (one "versionDeleteDuration" |>.bind durOf))

/-! ### 3.3 conditional requests from the state -/

/-- 3.3: "A client SHOULD support the If-None-Match request header, using the ETags stored in the
state": the request for `u` carries the ETag the state holds for `u`, if any. -/
def RequestUsesEtag (s : State) (q : Request) : Prop := q.ifNoneMatch = s.etags.lookup q.iri

/-- The request a client with state `s` sends for `u` (Accept set, stored ETag as If-None-Match). -/
def requestFor (s : State) (u accept : String) : Request := ⟨u, some accept, s.etags.lookup u⟩

theorem requestFor_ok (s : State) (u a : String) :
    RequestOk (requestFor s u a) ∧ RequestUsesEtag s (requestFor s u a) := ⟨by simp [RequestOk, requestFor], rfl⟩

/-- 3.3: "process the 304 Not Modified response accordingly": it is classified as not modified
and contributes no page data in a run (`unorderedRun` takes the empty dataset). -/
theorem notModified_classified : classify false 304 = .notModified ∧ classify true 304 = .notModified := by
  decide

end Owl2Verify.SemWeb.Full.TreeLdes.Ldes
