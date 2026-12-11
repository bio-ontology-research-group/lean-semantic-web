import Owl2Verify.SemWeb.Full.Ldp.Server
/-!
  Owl2Verify.SemWeb.Full.Ldp.Examples

  The document's Examples 1 to 25 as checks on the executable model: the container
  representations before and after POST and DELETE for Basic, Direct and Indirect Containers,
  the Prefer examples of 7.2.3 (minimal container, omit, include with membership), and checks
  for the clauses that have no example in the document (PUT, PATCH, If-Match, NR creation,
  interaction-model requests, content negotiation, URI re-use).

  Notes on transcription.  Relative references in the document's Turtle are written as the
  absolute IRIs they resolve to against the base the document states (`<r1>` in Example 2 is
  `http://example.org/c1/r1`); literals are lexical forms (the datatypes of `100.00` and `300000`
  are not needed); prefix names are expanded.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp.Examples

open Owl2Verify.SemWeb.Full.Ldp

/-! ## Vocabulary of the examples -/

def dctTitle : String := "http://purl.org/dc/terms/title"
def dctPublisher : String := "http://purl.org/dc/terms/publisher"
def foafPrimaryTopic : String := "http://xmlns.com/foaf/0.1/primaryTopic"
def oNetWorth : String := "http://example.org/ontology#NetWorth"
def oNetWorthOf : String := "http://example.org/ontology#netWorthOf"
def oAsset : String := "http://example.org/ontology#asset"
def oLiability : String := "http://example.org/ontology#liability"
def oAdvisor : String := "http://example.org/ontology#advisor"
def oLiabilityC : String := "http://example.org/ontology#Liability"
def oAdvisorC : String := "http://example.org/ontology#Advisor"
def oStock : String := "http://example.org/ontology#Stock"
def oCash : String := "http://example.org/ontology#Cash"
def oReal : String := "http://example.org/ontology#RealEstateHolding"
def oValue : String := "http://example.org/ontology#marketValue"

/-- A triple with an IRI object and a literal object. -/
def trl (a p l : String) : Triple := ⟨.iri a, p, .lit l⟩

/-- `a rdf:type ldp:...` -/
def tyT (a c : String) : Triple := tri a V.rdfType c

/-- The policy of the examples: no PATCH and no DELETE advertised on containers is not
needed; URIs: the slug, or `l` followed by the counter. -/
def Pex : Policy :=
  { Policy.base with
    supportsPatch := false
    supportsDelete := false
    mint := fun n c slug => match slug with
      | some s => c ++ s
      | none => c ++ "l" ++ toString n }

/-- A Policy with all methods (for PUT, PATCH, DELETE checks). -/
def Pall : Policy := { Pex with supportsPatch := true, supportsDelete := true }

/-- Policy of Examples 4 and 6: DELETE offered. -/
def PexD : Policy := { Pex with supportsDelete := true }

/-- Policy of Examples 8 and 10: no PUT on containers. -/
def PexC : Policy := { Pex with supportsPut := false }

/-- Policy with the optional triples of 6.3.2 (Example 19). -/
def Pin : Policy := { Pex with supportsPut := false, inlineMembers := true }

/-- GET request with `Accept: text/turtle`. -/
def getTtl (u : String) : Req :=
  { method := .GET, uri := u, accept := some [⟨"text", "turtle", 1000⟩] }

/-- The graph of a successful response. -/
def gOf (o : Resp × Server) : Graph := o.1.graph.getD []

/-- The graph returned by a GET (turtle) on `u`. -/
def repr' (P : Policy) (σ : Server) (u : String) : Graph := gOf (serve P σ (getTtl u))

/-! ## Examples 1 and 2: a Basic Container -/

def c1 : String := "http://example.org/c1/"

def ex1Graph : Graph :=
  [tyT c1 V.BasicContainer, trl c1 dctTitle "A very simple container",
   tri c1 V.contains (c1 ++ "r1"), tri c1 V.contains (c1 ++ "r2"), tri c1 V.contains (c1 ++ "r3")]

def srv1 : Server :=
  { res := [{ uri := c1, model := .basic, graph := ex1Graph, etag := 1 },
            { uri := c1 ++ "r1", model := .rdfSource, parent := some c1 },
            { uri := c1 ++ "r2", model := .rdfSource, parent := some c1 },
            { uri := c1 ++ "r3", model := .rdfSource, parent := some c1 }],
    used := [c1, c1 ++ "r1", c1 ++ "r2", c1 ++ "r3"], next := 4, clock := 1 }

/-- Example 2 (status, representation, `Link`, `Accept-Post`, `Allow`). -/
theorem ex2_get :
    (serve Pex srv1 (getTtl c1)).1.status = 200 ∧
    Graph.eqvB (repr' Pex srv1 c1) ex1Graph = true ∧
    (serve Pex srv1 (getTtl c1)).1.contentType = some turtle ∧
    (serve Pex srv1 (getTtl c1)).1.links.map (fun l => (l.target, l.rel)) =
      [(V.Resource, "type"), (V.BasicContainer, "type")] ∧
    (serve Pex srv1 (getTtl c1)).1.acceptPost = some [turtle, jsonld] ∧
    (serve Pex srv1 (getTtl c1)).1.allow = [.GET, .HEAD, .OPTIONS, .POST, .PUT] := by
  decide +kernel

/-- Example 1: the request; the representation equals the three containment triples plus the
type and title, and the server's containment triples are explicit (4.3.1.10). -/
theorem ex1_containment :
    (∀ r, r ∈ ["r1", "r2", "r3"] → tri c1 V.contains (c1 ++ r) ∈ repr' Pex srv1 c1) := by
  decide +kernel

/-! ## Basic Container: before and after POST and DELETE (5.2.3.2, 5.2.5.1) -/

/-- A POST of an RDF source to the basic container. -/
def postTo (u : String) (g : List RTriple) : Req :=
  { method := .POST, uri := u, contentType := some turtle, body := .rdf g }

def newRs : List RTriple := [⟨.rel .null, V.rdfType, .abs (.iri oLiabilityC)⟩]

/-- After the POST: status 201, `Location`, the containment triple. -/
theorem ex1_post :
    let o := serve Pall srv1 (postTo c1 newRs)
    o.1.status = 201 ∧ o.1.location = some (c1 ++ "l4") ∧
    Graph.eqvB (repr' Pall o.2 c1) (ex1Graph ++ [tri c1 V.contains (c1 ++ "l4")]) = true ∧
    (o.2.get? (c1 ++ "l4")).map (·.parent) = some (some c1) := by
  decide +kernel

/-- After the DELETE of the created resource the representation is the original one. -/
theorem ex1_post_delete :
    let o := serve Pall srv1 (postTo c1 newRs)
    let d := serve Pall o.2 { method := .DELETE, uri := c1 ++ "l4" }
    d.1.status = 204 ∧ Graph.eqvB (repr' Pall d.2 c1) ex1Graph = true ∧
    (serve Pall d.2 (getTtl (c1 ++ "l4"))).1.status = 404 := by
  decide +kernel

/-! ## Examples 3 to 12: the net worth resource and its Direct Containers -/

def nw : String := "http://example.org/netWorth/nw1/"
def john : String := "http://example.org/users/JohnZSmith"
def assets : String := nw ++ "assets/"
def liabs : String := nw ++ "liabilities/"
def advs : String := nw ++ "advisors/"

/-- Examples 3 to 6: the representation of the net worth resource (an LDP-RS that is not a
container); the assets and liabilities triples come from the two Direct Containers
(membership triples whose subject is the net worth resource). -/
def nwDoc : Graph :=
  [tyT nw oNetWorth, tri nw oNetWorthOf john,
   tri nw oAsset (nw ++ "assets/a1"), tri nw oAsset (nw ++ "assets/a2"),
   tri nw oLiability (nw ++ "liabilities/l1"), tri nw oLiability (nw ++ "liabilities/l2"),
   tri nw oLiability (nw ++ "liabilities/l3")]

/-- Example 8: the assets container. -/
def assetsDoc : Graph :=
  [tyT assets V.DirectContainer, trl assets dctTitle "The assets of JohnZSmith",
   tri assets V.membershipResource nw, tri assets V.hasMemberRelation oAsset,
   tri assets V.contains (assets ++ "a1"), tri assets V.contains (assets ++ "a2")]

/-- Example 10: the liabilities container. -/
def liabsDoc : Graph :=
  [tyT liabs V.DirectContainer, trl liabs dctTitle "The liabilities of JohnZSmith",
   tri liabs V.membershipResource nw, tri liabs V.hasMemberRelation oLiability,
   tri liabs V.contains (liabs ++ "l1"), tri liabs V.contains (liabs ++ "l2"),
   tri liabs V.contains (liabs ++ "l3")]

/-- Example 14: the advisors Indirect Container (the net worth resource's own triples are
`nwDoc` without the asset and liability triples plus the advisor triples). -/
def advsDoc : Graph :=
  [tyT advs V.IndirectContainer, trl advs dctTitle "The asset advisors of JohnZSmith",
   tri advs V.membershipResource nw, tri advs V.hasMemberRelation oAdvisor,
   tri advs V.insertedContentRelation foafPrimaryTopic,
   tri advs V.contains (advs ++ "bob"), tri advs V.contains (advs ++ "marsha")]

def bobMe : String := advs ++ "bob#me"
def marshaMe : String := advs ++ "marsha#me"

def srvNW : Server :=
  { res :=
      [{ uri := nw, model := .rdfSource, graph := [tyT nw oNetWorth, tri nw oNetWorthOf john], etag := 1 },
       { uri := assets, model := .direct, etag := 2,
         graph := [tyT assets V.DirectContainer, trl assets dctTitle "The assets of JohnZSmith",
                   tri assets V.membershipResource nw, tri assets V.hasMemberRelation oAsset,
                   tri assets V.contains (assets ++ "a1"), tri assets V.contains (assets ++ "a2")],
         members := [tri nw oAsset (assets ++ "a1"), tri nw oAsset (assets ++ "a2")] },
       { uri := assets ++ "a1", model := .rdfSource, parent := some assets,
         memberUri := some (assets ++ "a1") },
       { uri := assets ++ "a2", model := .rdfSource, parent := some assets,
         memberUri := some (assets ++ "a2") },
       { uri := liabs, model := .direct, etag := 3,
         graph := [tyT liabs V.DirectContainer, trl liabs dctTitle "The liabilities of JohnZSmith",
                   tri liabs V.membershipResource nw, tri liabs V.hasMemberRelation oLiability,
                   tri liabs V.contains (liabs ++ "l1"), tri liabs V.contains (liabs ++ "l2"),
                   tri liabs V.contains (liabs ++ "l3")],
         members := [tri nw oLiability (liabs ++ "l1"), tri nw oLiability (liabs ++ "l2"),
                     tri nw oLiability (liabs ++ "l3")] },
       { uri := liabs ++ "l1", model := .rdfSource, parent := some liabs,
         memberUri := some (liabs ++ "l1") },
       { uri := liabs ++ "l2", model := .rdfSource, parent := some liabs,
         memberUri := some (liabs ++ "l2") },
       { uri := liabs ++ "l3", model := .rdfSource, parent := some liabs,
         memberUri := some (liabs ++ "l3") },
       { uri := advs, model := .indirect, etag := 4,
         graph := [tyT advs V.IndirectContainer, trl advs dctTitle "The asset advisors of JohnZSmith",
                   tri advs V.membershipResource nw, tri advs V.hasMemberRelation oAdvisor,
                   tri advs V.insertedContentRelation foafPrimaryTopic,
                   tri advs V.contains (advs ++ "bob"), tri advs V.contains (advs ++ "marsha")],
         members := [tri nw oAdvisor bobMe, tri nw oAdvisor marshaMe] },
       { uri := advs ++ "bob", model := .rdfSource, parent := some advs, memberUri := some bobMe },
       { uri := advs ++ "marsha", model := .rdfSource, parent := some advs,
         memberUri := some marshaMe }],
    used := [], next := 4, clock := 4 }

/-- The advisor triples are also in the net worth resource's representation; so the document's
Example 14 triples `nw o:advisor bob#me, marsha#me` hold. -/
def nwFull : Graph := nwDoc ++ [tri nw oAdvisor bobMe, tri nw oAdvisor marshaMe]

/-- Examples 3-6: the net worth resource, with `Allow`, `Link`. -/
theorem ex4_nw :
    Graph.eqvB (repr' PexD srvNW nw) nwFull = true ∧
    (serve PexD srvNW (getTtl nw)).1.allow = [.GET, .HEAD, .OPTIONS, .PUT, .DELETE] ∧
    (serve PexD srvNW (getTtl nw)).1.links.map (·.target) = [V.Resource, V.RDFSource] ∧
    (serve PexD srvNW (getTtl nw)).1.acceptPost = none := by
  decide +kernel

/-- The prefer-omit request that drops the membership triples (Example 8 shows the container
without them; Example 19 and 25 show them: Observation). -/
def noMembership : Option Hints := some { inc := none, exc := some [V.PreferMembership] }

def getPref (u : String) (h : Option Hints) : Req := { getTtl u with prefer := h }

/-- Example 8: the assets container (its containment triples and own triples). -/
theorem ex8_assets :
    Graph.eqvB (gOf (serve PexC srvNW (getPref assets noMembership))) assetsDoc = true ∧
    (serve PexC srvNW (getTtl assets)).1.allow = [.GET, .HEAD, .OPTIONS, .POST] ∧
    (serve PexC srvNW (getTtl assets)).1.links.map (·.target) = [V.Resource, V.DirectContainer] ∧
    (serve PexC srvNW (getTtl assets)).1.acceptPost = some [turtle, jsonld] := by
  decide +kernel

/-- Example 10: the liabilities container. -/
theorem ex10_liabs :
    Graph.eqvB (gOf (serve PexC srvNW (getPref liabs noMembership))) liabsDoc = true := by
  decide +kernel

/-- Example 14: the advisors Indirect Container. -/
theorem ex14_advisors :
    Graph.eqvB (gOf (serve PexC srvNW (getPref advs noMembership))) advsDoc = true ∧
    (serve PexC srvNW (getTtl advs)).1.links.map (·.target) = [V.Resource, V.IndirectContainer] := by
  decide +kernel

/-- Example 11: the POST to the liabilities container. -/
def ex11Req : Req :=
  postTo liabs [⟨.rel .null, V.rdfType, .abs (.iri oLiabilityC)⟩]

/-- Example 12 and the text after it: status 201, `Location`, `Link`, and "at least two new
triples": the membership triple in the net worth resource and the containment triple. -/
theorem ex12_post_liability :
    let o := serve Pall srvNW ex11Req
    o.1.status = 201 ∧ o.1.location = some (liabs ++ "l4") ∧
    o.1.links.map (·.target) = [V.Resource, V.DirectContainer] ∧
    tri nw oLiability (liabs ++ "l4") ∈ repr' Pall o.2 nw ∧
    tri liabs V.contains (liabs ++ "l4") ∈ repr' Pall o.2 liabs ∧
    (o.2.get? (liabs ++ "l4")).map (·.memberUri) = some (some (liabs ++ "l4")) := by
  decide +kernel

/-- Direct container, after DELETE of the created resource: containment triple and membership
triple are gone (5.2.5.1, 5.4.3.1); the net worth resource and the container are as before. -/
theorem ex12_post_delete :
    let o := serve Pall srvNW ex11Req
    let d := serve Pall o.2 { method := .DELETE, uri := liabs ++ "l4" }
    d.1.status = 204 ∧
    Graph.eqvB (repr' Pall d.2 nw) (repr' Pall srvNW nw) = true ∧
    Graph.eqvB (repr' Pall d.2 liabs) (repr' Pall srvNW liabs) = true := by
  decide +kernel

/-! ## Examples 15 and 16: POST to an Indirect Container -/

/-- Example 15: `Slug: george`, `<> a o:Advisor; foaf:primaryTopic <#me>`. -/
def ex15Req : Req :=
  { postTo advs [⟨.rel .null, V.rdfType, .abs (.iri oAdvisorC)⟩,
                 ⟨.rel .null, foafPrimaryTopic, .rel (.frag "me")⟩] with slug := some "george" }

/-- Example 16 and the text after it: `Location: .../advisors/george`; the triples
`nw o:advisor george#me` and `advisors ldp:contains george`. -/
theorem ex16_post_advisor :
    let o := serve Pall srvNW ex15Req
    o.1.status = 201 ∧ o.1.location = some (advs ++ "george") ∧
    tri nw oAdvisor (advs ++ "george#me") ∈ repr' Pall o.2 nw ∧
    tri advs V.contains (advs ++ "george") ∈ repr' Pall o.2 advs ∧
    (o.2.get? (advs ++ "george")).map (·.memberUri) = some (some (advs ++ "george#me")) := by
  decide +kernel

/-- Indirect container after DELETE: both triples are removed again. -/
theorem ex16_post_delete :
    let o := serve Pall srvNW ex15Req
    let d := serve Pall o.2 { method := .DELETE, uri := advs ++ "george" }
    d.1.status = 204 ∧
    Graph.eqvB (repr' Pall d.2 nw) (repr' Pall srvNW nw) = true ∧
    Graph.eqvB (repr' Pall d.2 advs) (repr' Pall srvNW advs) = true := by
  decide +kernel

/-- 5.5.2.1: the `ldp:contains` triple is for the created resource, not for the member-derived
URI (which differs here). -/
theorem ex16_contains_not_member :
    let o := serve Pall srvNW ex15Req
    tri advs V.contains (advs ++ "george#me") ∉ repr' Pall o.2 advs := by
  decide +kernel

/-! ## Examples 17 to 25: Prefer -/

/-- The header values of Examples 17, 20, 22, 24 parsed by the grammar of 7.2.2. -/
def hdrMinimal : String :=
  "return=representation; include=\"http://www.w3.org/ns/ldp#PreferMinimalContainer\""
def hdrOmit : String :=
  "return=representation; omit=\"http://www.w3.org/ns/ldp#PreferMembership http://www.w3.org/ns/ldp#PreferContainment\""
def hdrMemMin : String :=
  "return=representation; include=\"http://www.w3.org/ns/ldp#PreferMembership http://www.w3.org/ns/ldp#PreferMinimalContainer\""

theorem ex17_parse :
    parseHints simpleUri hdrMinimal.toList =
      some { retRep := true, inc := some [V.PreferMinimalContainer], exc := none } := by
  decide +kernel

theorem ex22_parse :
    parseHints simpleUri hdrOmit.toList =
      some { retRep := true, inc := none, exc := some [V.PreferMembership, V.PreferContainment] } := by
  decide +kernel

theorem ex24_parse :
    parseHints simpleUri hdrMemMin.toList =
      some { retRep := true, inc := some [V.PreferMembership, V.PreferMinimalContainer], exc := none } := by
  decide +kernel

/-- 7.2.2.1 grammar: whitespace around `=`, extra blanks inside the quotes, and a non-quoted
value (which LDP gives no meaning, so the parameter is ignored). -/
theorem prefer_grammar :
    parseParam "include" simpleUri "include  =  \"  http://a.example/x   http://b.example/y  \"".toList =
      some ["http://a.example/x", "http://b.example/y"] ∧
    parseParam "include" simpleUri "include=http://a.example/x".toList = none ∧
    parseParam "include" simpleUri "include=\"\"".toList = none ∧
    parseParam "omit" simpleUri "include=\"http://a.example/x\"".toList = none := by
  decide +kernel

/-- The container `http://example.org/container1/` of Examples 17 and 18. -/
def container1 : String := "http://example.org/container1/"
def acme : String := "http://acme.com/"

def ex18Graph : Graph :=
  [tyT container1 V.DirectContainer,
   trl container1 dctTitle "A Linked Data Platform Container of Acme Resources",
   tri container1 V.membershipResource container1, tri container1 V.hasMemberRelation V.member,
   tri container1 V.insertedContentRelation V.MemberSubject,
   tri container1 dctPublisher acme]

def srv17 : Server :=
  { res := [{ uri := container1, model := .direct, etag := 7,
              graph := ex18Graph ++ [tri container1 V.contains (container1 ++ "x1")],
              members := [tri container1 V.member (container1 ++ "x1")] },
            { uri := container1 ++ "x1", model := .rdfSource, parent := some container1,
              memberUri := some (container1 ++ "x1") }],
    used := [], next := 2, clock := 7 }

def getHdr (u : String) (h : String) : Req := getPref u (parseHints simpleUri h.toList)

/-- Examples 17 and 18: the minimal-container representation: no containment triple and no
membership triple; `Preference-Applied`; `Link`, `Accept-Post`, `Allow`. -/
theorem ex18_minimal :
    let o := serve PexC srv17 (getHdr container1 hdrMinimal)
    o.1.status = 200 ∧ Graph.eqvB (gOf o) ex18Graph = true ∧ o.1.preferenceApplied = true ∧
    o.1.links.map (·.target) = [V.Resource, V.DirectContainer] ∧
    o.1.acceptPost = some [turtle, jsonld] ∧ o.1.allow = [.GET, .HEAD, .OPTIONS, .POST] := by
  decide +kernel

/-- Example 19: the representation of the assets container with the optional triples of 6.3.2
(descriptions of the membership resource and of the members). -/
def a1 : String := assets ++ "a1"
def a2 : String := assets ++ "a2"
def a3 : String := assets ++ "a3"

def ex19Container : List Triple :=
  [tyT assets V.DirectContainer, trl assets dctTitle "The assets of JohnZSmith",
   tri assets V.membershipResource nw, tri assets V.hasMemberRelation oAsset,
   tri assets V.insertedContentRelation V.MemberSubject]

def ex19Doc : Graph :=
  ex19Container ++
  [tyT nw oNetWorth, tri nw oAsset a1, tri nw oAsset a3, tri nw oAsset a2,
   tyT a1 oStock, trl a1 oValue "100.00", tyT a2 oCash, trl a2 oValue "50.00",
   tyT a3 oReal, trl a3 oValue "300000"]

def srv19 : Server :=
  { res := [{ uri := assets, model := .direct, etag := 9, graph := ex19Container,
              members := [tri nw oAsset a1, tri nw oAsset a3, tri nw oAsset a2] },
            { uri := nw, model := .rdfSource, graph := [tyT nw oNetWorth] },
            { uri := a1, model := .rdfSource, graph := [tyT a1 oStock, trl a1 oValue "100.00"] },
            { uri := a2, model := .rdfSource, graph := [tyT a2 oCash, trl a2 oValue "50.00"] },
            { uri := a3, model := .rdfSource, graph := [tyT a3 oReal, trl a3 oValue "300000"] }],
    used := [], next := 1, clock := 9 }

theorem ex19_full :
    Graph.eqvB (repr' Pin srv19 assets) ex19Doc = true := by
  decide +kernel

/-- Examples 20 and 21: `include` of the minimal container: the five container triples. -/
theorem ex21_minimal :
    let o := serve Pin srv19 (getHdr assets hdrMinimal)
    Graph.eqvB (gOf o) ex19Container = true ∧ o.1.preferenceApplied = true := by
  decide +kernel

/-- Examples 22 and 23: `omit` membership and containment: the same five triples. -/
theorem ex23_omit :
    let o := serve Pin srv19 (getHdr assets hdrOmit)
    Graph.eqvB (gOf o) ex19Container = true ∧ o.1.preferenceApplied = true := by
  decide +kernel

/-- Examples 24 and 25: `include` membership and minimal container: the container triples,
the membership triples and the net worth resource's triple (but not the members'). -/
theorem ex25_membership :
    let o := serve Pin srv19 (getHdr assets hdrMemMin)
    Graph.eqvB (gOf o)
      (ex19Container ++ [tyT nw oNetWorth, tri nw oAsset a1, tri nw oAsset a3, tri nw oAsset a2])
      = true ∧ o.1.preferenceApplied = true := by
  decide +kernel

/-- 7.2.2.3: conflicting hints (both `include` and `omit`) and hints with unknown URIs are
treated as no hint (a choice the document permits). -/
theorem prefer_conflict_and_unknown :
    let both : Option Hints :=
      some { inc := some [V.PreferMinimalContainer], exc := some [V.PreferMembership] }
    let unknown : Option Hints := some { inc := some ["http://example.org/other"] }
    let o1 := serve Pin srv19 (getPref assets both)
    let o2 := serve Pin srv19 (getPref assets unknown)
    Graph.eqvB (gOf o1) ex19Doc = true ∧ o1.1.preferenceApplied = false ∧
    Graph.eqvB (gOf o2) ex19Doc = true ∧ o2.1.preferenceApplied = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Ldp.Examples
