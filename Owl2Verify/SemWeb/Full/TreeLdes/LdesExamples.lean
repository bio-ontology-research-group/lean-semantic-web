import Owl2Verify.SemWeb.Full.TreeLdes.Ldes
/-!
  Owl2Verify.SemWeb.Full.TreeLdes.LdesExamples

  The LDES document's examples, written by hand as quad lists from its Turtle/TriG, checked
  against the translation.  Times are read by a small table of the examples' lexical forms
  (seconds since 2026-01-01T00:00:00Z); `P1Y` is read as 365 days.
-/

namespace Owl2Verify.SemWeb.Full.TreeLdes.LdesExamples
open Owl2Verify.SemWeb.Full.TreeLdes
open Owl2Verify.SemWeb.Full.TreeLdes.Tree
open Owl2Verify.SemWeb.Full.TreeLdes.Ldes

def exNs : String := "https://example.org/"
def ex (l : String) : Term := .iri (exNs ++ l)
def q (s p o : Term) : Quad := ⟨s, p, o, none⟩
def qg (s p o g : Term) : Quad := ⟨s, p, o, some g⟩
def dct (l : String) : Term := .iri ("http://purl.org/dc/terms/" ++ l)
def sosa (l : String) : Term := .iri ("http://www.w3.org/ns/sosa/" ++ l)
def as_ (l : String) : Term := .iri ("https://www.w3.org/ns/activitystreams#" ++ l)

def timeTable : TimeOf
  | .lit "2026-01-01T00:00:00Z" _ _ => some 0
  | .lit "2026-01-01T01:00:00Z" _ _ => some 3600
  | .lit "2027-01-01T00:00:00Z" _ _ => some 31536000
  | _ => none

def durTable : Term → Option Int
  | .lit "P1Y" _ _ => some 31536000
  | _ => none

def E : OrderEnv := ⟨timeTable, intOf⟩

/-! ## 2 The first example root node (sensor observations) -/

def rootIri : String := exNs ++ "root"

def obsPage : Dataset :=
  [ q (ex "Observations") rdfType (ldes "EventStream"),
    q (ex "Observations") (ldes "timestampPath") (sosa "resultTime"),
    q (ex "Observations") (ldes "pollingInterval") (intLit 60),
    q (ex "Observations") (tree "shape") (ex "shape1.shacl"),
    q (ex "Observations") (tree "view") (.iri rootIri),
    q (ex "Observations") (tree "member") (ex "Observation1"),
    q (ex "Observation1") rdfType (sosa "Observation"),
    q (ex "Observation1") (sosa "resultTime") (dtLit "2026-01-01T00:00:00Z"),
    q (ex "Observation1") (sosa "hasSimpleResult") (strLit "...") ]

def obsServer : Deref := fun u =>
  if u = rootIri then ⟨rootIri, 200, [], obsPage⟩
  else if u = exNs ++ "Observations" then ⟨rootIri, 200, [], obsPage⟩  -- redirect to the root
  else ⟨u, 404, [], []⟩

/-- 3.1: from the root node itself, `?s tree:view <>` matches once: `ex:Observations` is the
event stream; ordered mode is allowed (timestamp path set); polling interval 60 s. -/
theorem obs_init :
    (match initRun obsServer .orderedAscending rootIri with
     | .ok (es, r, c) => some (es, r.finalIri, orderedPossible c, runInterval c 0, c.shapes)
     | .error _ => none) =
      some (ex "Observations", rootIri, true, 60, [ex "shape1.shacl"]) := by decide +kernel

/-- 3.1: from the event stream IRI, redirected to the root. -/
theorem obs_init_redirect :
    (match initRun obsServer .unordered (exNs ++ "Observations") with
     | .ok (es, r, _) => some (es, r.finalIri) | .error _ => none) =
      some (ex "Observations", rootIri) := by decide +kernel

/-- 3 + 3.4: the first run emits `ex:Observation1` once and then the finalization flag; a second
run (the root is not immutable, so it stays in the frontier) emits nothing new. -/
theorem obs_first_run :
    (match firstRun obsServer false 5 rootIri with
     | .ok (evs, s) => some (emittedOf evs, evs.length, s.frontier, s.emittedCount)
     | .error _ => none) = some ([ex "Observation1"], 2, [rootIri], 1) := by decide +kernel

theorem obs_second_run :
    (match firstRun obsServer false 5 rootIri with
     | .ok (_, s) => (match nextRun obsServer false 5 s with
        | .ok (evs, _) => some (emittedOf evs) | .error _ => none)
     | .error _ => none) = some [] := by decide +kernel

/-- 2 Note: the member objects are IRIs. -/
theorem obs_member_iris : memberObjectsAreIris obsPage (ex "Observations") = true := by
  decide +kernel

/-! ## 2 The second example (address records, TriG) -/

def addrPage : Dataset :=
  [ q (ex "AddressRecords") rdfType (ldes "EventStream"),
    q (ex "AddressRecords") (ldes "pollingInterval") (intLit 86400),
    q (ex "AddressRecords") (ldes "timestampPath") (dct "created"),
    q (ex "AddressRecords") (ldes "versionOfPath") (dct "isVersionOf"),
    q (ex "AddressRecords") (tree "shape") (ex "shape2.shacl"),
    q (ex "AddressRecords") (tree "view") (.iri rootIri),
    q (ex "AddressRecords") (tree "member") (ex "AddressRecord1-activity1"),
    q (ex "AddressRecord1-activity1") (dct "created") (dtLit "2026-01-01T00:00:00Z"),
    q (ex "AddressRecord1-activity1") (.iri "http://www.w3.org/ns/adms#versionNotes")
      (strLit "First version of this address"),
    q (ex "AddressRecord1-activity1") (dct "isVersionOf") (ex "AddressRecord1"),
    qg (ex "AddressRecord1") (dct "title") (strLit "Streetname X, ZIP Municipality, Country")
      (ex "AddressRecord1-activity1") ]

/-- The member includes its named graph (3.4) and is a version of `ex:AddressRecord1` (4.3);
polling interval one day. -/
theorem addr_member :
    let c := extractContext addrPage (ex "AddressRecords") rootIri
    (memberQuads addrPage (ex "AddressRecord1-activity1")).length = 4 ∧
    versionOf c (ex "AddressRecord1-activity1") (memberQuads addrPage (ex "AddressRecord1-activity1"))
      = some (ex "AddressRecord1") ∧
    runInterval c 0 = 86400 ∧
    namedGraphPayload addrPage (ex "AddressRecord1-activity1") =
      [qg (ex "AddressRecord1") (dct "title") (strLit "Streetname X, ZIP Municipality, Country")
        (ex "AddressRecord1-activity1")] := by
  decide +kernel

/-! ## 3.4 The member extraction example -/

def m1Page : Dataset :=
  [ q (ex "EventStream") rdfType (ldes "EventStream"),
    q (ex "EventStream") (ldes "timestampPath") (dct "created"),
    q (ex "EventStream") (tree "member") (ex "Member1"),
    q (ex "Member1") rdfType (ex "Record"),
    q (ex "Member1") (dct "created") (dtLit "2027-01-01T00:00:00Z"),
    q (ex "Member1") (ex "hasDetail") (.bnode "bDetail"),
    q (ex "Member1") (ex "hasSignature") (.bnode "bSignature"),
    qg (.bnode "bDetail") (ex "detailValue") (strLit "Some detail") (ex "Member1"),
    qg (ex "Sig1") (ex "signatureValue") (strLit "MEUCIQDh...") (.bnode "bSignature"),
    qg (ex "Sig1") (ex "signsNamedGraph") (ex "Member1") (.bnode "bSignature"),
    qg (ex "Sig1") (ex "signatureAlgorithm") (strLit "RS256") (.bnode "bSignature") ]

/-- 3.4: "An example member that will be fully extracted thanks to the algorithm": the four
default-graph quads of `ex:Member1`, the quad in graph `ex:Member1`, and (through the blank node
`_:bSignature` as new focus node) the three quads of graph `_:bSignature` — all quads of the
example except those about the event stream. -/
theorem m1_extracted :
    memberFocus m1Page (ex "EventStream") = [ex "Member1"] ∧
    (memberQuads m1Page (ex "Member1")).length = 8 ∧
    (∀ x ∈ m1Page.drop 3, x ∈ memberQuads m1Page (ex "Member1")) := by
  decide +kernel

/-! ## 3.1 Initialization: errors and the overview page -/

def twoViews : Dataset :=
  [ q (ex "A") (tree "view") (.iri rootIri), q (ex "B") (tree "view") (.iri rootIri) ]

def overviewIri : String := exNs ++ "overview"

/-- An overview page with exactly one `tree:view` triple, about a stream other than the page. -/
def overviewPage : Dataset := [ q (ex "ES") (tree "view") (.iri rootIri) ]

def errServer : Deref := fun u =>
  if u = rootIri then ⟨rootIri, 200, [], twoViews⟩
  else if u = overviewIri then ⟨overviewIri, 200, [], overviewPage⟩
  else ⟨u, 200, [], []⟩

theorem init_two_views :
    (match initRun errServer .unordered rootIri with
     | .ok _ => none | .error e => some e) = some .ambiguousView := by decide +kernel

/-- Observation 11: "I can denote ... an overview page with exactly one tree:view property in the
page", but neither pattern of 3.1 matches such a page unless its subject is `I` or its object is
the page itself: initialization returns the "no match" error. -/
theorem init_overview :
    (match initRun errServer .unordered overviewIri with
     | .ok _ => none | .error e => some e) = some .noView := by decide +kernel

/-- 3.5.2: ordered mode on a stream without timestamp or sequence path fails at initialization. -/
def noOrderPage : Dataset := [ q (ex "S") (tree "view") (.iri rootIri) ]

theorem init_ordered_needs_path :
    (match initRun (fun u => ⟨u, 200, [], noOrderPage⟩) .orderedAscending rootIri with
     | .ok _ => none | .error e => some e) = some .orderedWithoutOrderPath := by decide +kernel

/-! ## 3.3 HTTP status table -/

theorem classify_table :
    (retryCodes.map (classify false)).all (· == .retry) = true ∧
    classify false 200 = .process ∧ classify false 304 = .notModified ∧
    classify false 410 = .gone ∧ classify false 401 = .abort ∧ classify true 401 = .authorize ∧
    classify false 404 = .abort ∧ classify false 501 = .abort := by decide

/-- 3.3: a 410 page has no members and no relations. -/
theorem gone_empty (u : String) (h : List (String × String)) (d : Dataset) :
    effectiveData ⟨u, 410, h, d⟩ = [] := rfl

/-- Retry: two 503 answers then a 200. -/
theorem retry_example :
    (fetchWithRetry false (fun i => ⟨"x", if i < 2 then 503 else 200, [], []⟩) 5 0).status = 200 := by
  decide

/-! ## 4 Context information example -/

def ctxPage : Dataset :=
  [ q (ex "ES") rdfType (ldes "EventStream"),
    q (ex "ES") (ldes "timestampPath") (dct "created"),
    q (ex "ES") (tree "view") (.iri rootIri),
    q (.iri rootIri) (tree "viewDescription") (.iri (rootIri ++ "#LatestView")),
    q (.iri (rootIri ++ "#LatestView")) (ldes "retentionPolicy") (.bnode "rp"),
    q (.iri rootIri) (ldes "immutable") (boolLit true) ]

/-- 4, 4.4: the retention policy is found through `tree:viewDescription`; 3.2: the page is
immutable by the `ldes:immutable true` triple; an empty policy entity keeps nothing. -/
theorem ctx_example :
    let c := extractContext ctxPage (ex "ES") rootIri
    c.retentionPolicies = [.bnode "rp"] ∧ c.viewDescriptions = [.iri (rootIri ++ "#LatestView")] ∧
    isImmutable ⟨rootIri, 200, [], ctxPage⟩ false = true ∧
    readPolicy ctxPage durTable timeTable (.bnode "rp") = some (.design none none none none none) := by
  decide +kernel

/-! ## 3.5.2 The ordered-traversal example: a node for 2026 -/

def yearPage : Dataset :=
  [ q (.iri rootIri) (tree "relation") (.bnode "b0"),
    q (.iri rootIri) (tree "relation") (.bnode "b1"),
    q (.bnode "b0") rdfType (tree "GreaterThanOrEqualToRelation"),
    q (.bnode "b0") (tree "node") (ex "2026"),
    q (.bnode "b0") (tree "path") (sosa "resultTime"),
    q (.bnode "b0") (tree "value") (dtLit "2026-01-01T00:00:00Z"),
    q (.bnode "b1") rdfType (tree "LessThanRelation"),
    q (.bnode "b1") (tree "node") (ex "2026"),
    q (.bnode "b1") (tree "path") (sosa "resultTime"),
    q (.bnode "b1") (tree "value") (dtLit "2027-01-01T00:00:00Z") ]

def yearRels : List Rel := relationsOf ⟨rootIri, 200, [], yearPage⟩

/-- The lower bound of the node for 2026 is 2026-01-01 (from the `≥` relation; the `<` relation
gives an upper bound and is ignored for the lower bound); a relation on another path is not
used; a member of 2026-01-01T00:00 may be emitted, while an unbounded queued node blocks. -/
theorem year_bound :
    lowerBound timeTable (.pred (sosa "resultTime")) yearRels = some 0 ∧
    lowerBound timeTable (.pred (dct "created")) yearRels = none ∧
    canEmit 0 [(exNs ++ "2026", some 0)] = true ∧
    canEmit 3600 [(exNs ++ "2026", some 0)] = false ∧
    canEmit 0 [(exNs ++ "geo", none)] = false := by
  decide +kernel

/-! ## 4.3 Versions and transactions examples -/

def verPage : Dataset :=
  [ q (ex "AddressRecords") rdfType (ldes "EventStream"),
    q (ex "AddressRecords") (ldes "timestampPath") (dct "created"),
    q (ex "AddressRecords") (ldes "versionOfPath") (dct "isVersionOf"),
    q (ex "AddressRecords") (ldes "versionCreatePath") rdfType,
    q (ex "AddressRecords") (ldes "versionCreateObject") (as_ "Create"),
    q (ex "AddressRecords") (ldes "versionUpdatePath") rdfType,
    q (ex "AddressRecords") (ldes "versionUpdateObject") (as_ "Update"),
    q (ex "AddressRecords") (ldes "versionDeletePath") rdfType,
    q (ex "AddressRecords") (ldes "versionDeleteObject") (as_ "Delete"),
    q (ex "v1") rdfType (as_ "Create"), q (ex "v1") (dct "isVersionOf") (ex "A"),
    q (ex "v1") (dct "created") (dtLit "2026-01-01T00:00:00Z"),
    q (ex "v2") rdfType (as_ "Update"), q (ex "v2") (dct "isVersionOf") (ex "A"),
    q (ex "v2") (dct "created") (dtLit "2026-01-01T01:00:00Z"),
    q (ex "v3") rdfType (as_ "Delete"), q (ex "v3") (dct "isVersionOf") (ex "B") ]

def verCtx : Context := extractContext verPage (ex "AddressRecords") rootIri

def verMembers : List (Term × List Quad) :=
  [ex "v1", ex "v2", ex "v3"].map fun m => (m, memberQuads verPage m)

theorem versions_example :
    verMembers.map (fun (m, qs) => versionAction verCtx m qs) = [.create, .update, .delete] ∧
    latestVersion E verCtx (ex "A") verMembers = some (ex "v2") := by
  decide +kernel

def txPage : Dataset :=
  [ q (ex "LDES") rdfType (ldes "EventStream"),
    q (ex "LDES") (ldes "timestampPath") (as_ "updated"),
    q (ex "LDES") (ldes "transactionPath") (ex "transactionId"),
    q (ex "LDES") (ldes "transactionFinalizedPath") (ex "transactionEnded"),
    q (ex "LDES") (ldes "transactionFinalizedObject") (boolLit true),
    q (ex "LDES") (tree "view") (.iri rootIri),
    q (ex "Observation1") rdfType (sosa "Observation"),
    q (ex "Observation1") (as_ "updated") (dtLit "2026-01-01T00:00:00Z"),
    q (ex "Observation1") (ex "transactionId") (strLit "txn-123"),
    q (ex "Observation1") (ex "transactionEnded") (boolLit false),
    q (ex "Observation2") rdfType (sosa "Observation"),
    q (ex "Observation2") (as_ "updated") (dtLit "2026-01-01T01:00:00Z"),
    q (ex "Observation2") (ex "transactionId") (strLit "txn-123"),
    q (ex "Observation2") (ex "transactionEnded") (boolLit true) ]

def txCtx : Context := extractContext txPage (ex "LDES") rootIri
def txMembers : List (Term × List Quad) :=
  [ex "Observation1", ex "Observation2"].map fun m => (m, memberQuads txPage m)

/-- 4.3: Observation2 finalizes transaction "txn-123", which then commits both members; in key
order the finalizing member comes last. -/
theorem transactions_example :
    txMembers.map (fun (m, qs) => finalizesTransaction txCtx m qs) = [false, true] ∧
    txCommitPoints txCtx txMembers = [(strLit "txn-123", [ex "Observation1", ex "Observation2"])] ∧
    (sortBy (fun (m, qs) => memberKey E txCtx m qs) txMembers.reverse).map Prod.fst =
      [ex "Observation1", ex "Observation2"] := by
  decide +kernel

/-- Equal timestamps: the finalizing member is sorted last (3.5.2). -/
theorem finalizer_last :
    (sortBy id [⟨5, 0, true⟩, ⟨5, 0, false⟩, ⟨4, 0, true⟩]) =
      [⟨4, 0, true⟩, ⟨5, 0, false⟩, ⟨5, 0, true⟩] := by decide

/-! ## 4.4 The retention example -/

def retPage : Dataset :=
  [ q (.iri rootIri) rdfType (ldes "EventSource"),
    q (.iri rootIri) (ldes "retentionPolicy") (.bnode "p"),
    q (.bnode "p") (ldes "fullLogDuration") (.lit "P1Y" (xsd "duration") none),
    q (.bnode "p") (ldes "versionAmount") (intLit 1),
    q (.bnode "p") (ldes "versionDeleteDuration") (.lit "P1Y" (xsd "duration") none) ]

def retPolicy : Option Policy := readPolicy retPage durTable timeTable (.bnode "p")

/-- "ldes:fullLogDuration "P1Y" ; ldes:versionAmount 1 ; ldes:versionDeleteDuration "P1Y"": at
time 2 years, with a one-hour buffer: a member of last month is kept; an old member that is the
latest version of its entity is kept; an old non-latest version is not; an old deletion is not
kept even though it is the latest version. -/
theorem retention_example :
    retPolicy = some (.design none (some 31536000) (some 1) none (some 31536000)) ∧
    (let now := 63072000; let p := Policy.design none (some 31536000) (some 1) none (some 31536000)
     [ retainedBy now 3600 ⟨now - 2592000, now - 2592000, 3, false⟩ p,
       retainedBy now 3600 ⟨0, 0, 0, false⟩ p,
       retainedBy now 3600 ⟨0, 0, 1, false⟩ p,
       retainedBy now 3600 ⟨0, 0, 0, true⟩ p ]) = [true, true, false, false] := by
  decide +kernel

/-- Legacy policies: `ldes:LatestVersionSubset` without `ldes:amount` keeps 1 version;
`ldes:PointInTimePolicy` keeps members "on or after" the point in time. -/
def legacyPage : Dataset :=
  [ q (ex "lv") rdfType (ldes "LatestVersionSubset"),
    q (ex "pt") rdfType (ldes "PointInTimePolicy"),
    q (ex "pt") (ldes "pointInTime") (dtLit "2026-01-01T01:00:00Z") ]

theorem legacy_policies :
    readPolicy legacyPage durTable timeTable (ex "lv") = some (.latestVersionSubset 1) ∧
    readPolicy legacyPage durTable timeTable (ex "pt") = some (.pointInTime 3600) ∧
    retainedBy 0 0 ⟨3600, 3600, 5, false⟩ (.pointInTime 3600) = true ∧
    retainedBy 0 0 ⟨3599, 3599, 0, false⟩ (.pointInTime 3600) = false := by
  decide +kernel

/-! ## 3 Modes, 4.1 order, run finalization -/

theorem modes_examples :
    ModesOk [.unordered] ∧ ModesOk [.orderedAscending, .other "x"] ∧ ¬ ModesOk [.other "x"] := by
  decide

theorem chrono_examples : ChronoOk [0, 0, 3600] ∧ ¬ ChronoOk [3600, 0] := by
  unfold ChronoOk; decide

theorem commit_batches :
    commitBatches [.member (ex "a") [], .member (ex "b") [], .runFinalized, .member (ex "c") []] [] =
      [[ex "a", ex "b"]] := by decide +kernel


/-! ## 3.4 / 3.5.2 An ordered run (constructed example, not from the document) -/

def ordRoot : Dataset :=
  [ q (ex "S") (ldes "timestampPath") (dct "created"),
    q (ex "S") (tree "view") (.iri rootIri),
    q (ex "S") (tree "member") (ex "late"),
    q (ex "late") (dct "created") (dtLit "2026-01-01T01:00:00Z"),
    q (.iri rootIri) (tree "relation") (.bnode "r"),
    q (.bnode "r") rdfType (tree "GreaterThanOrEqualToRelation"),
    q (.bnode "r") (tree "node") (ex "older"),
    q (.bnode "r") (tree "path") (dct "created"),
    q (.bnode "r") (tree "value") (dtLit "2026-01-01T00:00:00Z") ]

def ordOlder : Dataset :=
  [ q (ex "S") (tree "member") (ex "early"),
    q (ex "early") (dct "created") (dtLit "2026-01-01T00:00:00Z") ]

def ordServer : Deref := fun u =>
  if u = rootIri then ⟨rootIri, 200, [], ordRoot⟩
  else if u = exNs ++ "older" then ⟨u, 200, [], ordOlder⟩ else ⟨u, 404, [], []⟩

/-- The member on the root (01:00) is held back while the linked node (bound 00:00) is queued;
the ordered run emits 00:00 before 01:00, the unordered run in discovery order. -/
theorem ordered_run_example :
    let c := extractContext ordRoot (ex "S") rootIri
    emittedOf (orderedRun ordServer E c (.pred (dct "created")) 10 [] [] [(rootIri, none)] []) =
      [ex "early", ex "late"] ∧
    (match firstRun ordServer false 10 rootIri with
     | .ok (evs, _) => some (emittedOf evs) | .error _ => none) = some [ex "late", ex "early"] := by
  decide +kernel

/-- 3.2 item 2: `Cache-Control: immutable` among other directives. -/
theorem cache_control_immutable :
    isImmutable ⟨rootIri, 200, [("cache-control", "public, max-age=604800, immutable")], []⟩ false
      = true ∧
    isImmutable ⟨rootIri, 200, [("cache-control", "max-age=60")], []⟩ false = false := by
  decide +kernel

/-- 3.3: a state holding the ETag of a page sends it as If-None-Match; a page without a stored ETag
sends none. -/
theorem etag_request :
    let s := { State.init verCtx with etags := [("http://example.org/p", "\"v1\"")] }
    (requestFor s "http://example.org/p" "text/turtle").ifNoneMatch = some "\"v1\"" ∧
    (requestFor s "http://example.org/q" "text/turtle").ifNoneMatch = none := by
  intros; exact ⟨rfl, rfl⟩

end Owl2Verify.SemWeb.Full.TreeLdes.LdesExamples
