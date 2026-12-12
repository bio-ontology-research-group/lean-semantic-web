import Owl2Verify.SemWeb.Full.Ldp.Examples2
import Owl2Verify.SemWeb.Full.Ldp.Client
import Owl2Verify.SemWeb.Full.Ldp.Headers
/-!
  Owl2Verify.SemWeb.Full.Ldp.Examples3

  Completion pass (December 2026): checks for the items translated in that pass.
  * Examples 8 and 10 reproduced literally (unhinted GET) under a server that does not count
    membership triples as part of a container's state (`Policy.membersInContainer`, review
    NDW-5); Examples 19 and 25 keep the other choice.
  * Creation by PUT (4.2.4.6), no URI re-use (5.2.4.2), base URI (4.2.1.5).
  * The 409 response body (4.2.4.3, 4.2.4.4), If-Match required on PATCH (4.2.4.5).
  * Every non-conflicting hint (5.2.1.5), HEAD support (4.2.6.1), non-RDF creation in an
    Indirect Container (5.5.1.2).
  * Section 2 "Link", the client clauses on an exchange log, the `Accept-Post` value the
    server writes (7.1.1).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Owl2Verify.SemWeb.Full.Ldp.Examples

open Owl2Verify.SemWeb.Full.Ldp

/-! ## Examples 8 and 10 literally -/

/-- The policy of Examples 8 and 10 with the container's membership triples not part of its
state. -/
def PexM : Policy := { PexC with membersInContainer := false }

/-- Example 8, unhinted GET: exactly the container's own triples and its containment
triples. -/
theorem ex8_literal :
    Graph.eqvB (repr' PexM srvNW assets) assetsDoc = true ∧
    (serve PexM srvNW (getTtl assets)).1.preferenceApplied = false := by
  decide +kernel

/-- Example 10, unhinted GET. -/
theorem ex10_literal : Graph.eqvB (repr' PexM srvNW liabs) liabsDoc = true := by
  decide +kernel

/-- Examples 3 to 6 are the same under this policy (the `o:asset` and `o:liability` triples
are explicit in the net worth resource, 4.3.1.10). -/
theorem ex4_nw_membersOutside : Graph.eqvB (repr' PexM srvNW nw) nwFull = true := by
  decide +kernel

/-- Example 25 (`include` of the membership portion) still shows the membership triples
under this policy. -/
theorem ex25_membersOutside :
    tri nw oAsset (assets ++ "a1") ∈
      gOf (serve PexM srvNW (getPref assets (some { inc := some [V.PreferMembership] }))) := by
  decide +kernel

/-! ## Creation by PUT (4.2.4.6, 5.2.4.2, 4.2.1.5) -/

/-- A server that creates by PUT. -/
def Pcr : Policy := { Pall with createByPut := true }

def newU : String := "http://example.org/new"

/-- 4.2.4.6: a PUT to an unknown URI creates an LDP-RS there (201, `Location`, base URI,
type links, entity tag); with `Link: <ldp#BasicContainer>; rel="type"` a Basic Container;
5.2.4.2: after a DELETE the URI is not re-used (409). -/
theorem put_create :
    let o := serve Pcr srv1 (put newU [⟨.rel .null, dctTitle, .abs (.lit "new")⟩])
    o.1.status = 201 ∧ o.1.location = some newU ∧ o.1.baseUri = some newU ∧
    o.1.links.map (·.target) = [V.Resource, V.RDFSource] ∧ o.1.etag.isSome = true ∧
    (o.2.get? newU).map (·.model) = some .rdfSource ∧
    trl newU dctTitle "new" ∈ repr' Pcr o.2 newU ∧
    let d := serve Pcr o.2 { method := .DELETE, uri := newU }
    d.1.status = 204 ∧
    (serve Pcr d.2 (put newU [])).1.status = 409 ∧
    (serve Pcr d.2 (put newU [])).2 = d.2 ∧
    ((serve Pcr srv1 { put newU [] with links := [lnk .basic] }).2.get? newU).map (·.model) =
      some .basic := by
  decide +kernel

/-! ## Response bodies (4.2.4.3, 4.2.4.4) and If-Match (4.2.4.5) -/

/-- 4.2.4.3: the 409 answer to a PUT that drops a containment triple names it; 4.2.4.4: the
answer to content the server does not accept names the content. -/
theorem put_problem_body :
    let drop := ex1Graph.filter (fun t => t ≠ tri c1 V.contains (c1 ++ "r3"))
    let o := serve Pall srv1 (put c1 (asBody drop))
    o.1.status = 409 ∧ o.1.problem = [tri c1 V.contains (c1 ++ "r3")] ∧
    (serve Pall srv1 (getTtl c1)).1.problem = [] ∧
    let Pno : Policy := { Pall with acceptable := fun g => !g.any (fun t => t.p == "http://example.org/forbidden") }
    let bad : Triple := ⟨.iri c1, "http://example.org/forbidden", .lit "x"⟩
    let o2 := serve Pno srv1 (put c1 (asBody (ex1Graph ++ [bad])))
    o2.1.status = 409 ∧ bad ∈ o2.1.problem := by
  decide +kernel

/-- 4.2.4.5: a server that requires If-Match refuses a PATCH without it (428). -/
theorem patch_requires_ifmatch :
    let Preq : Policy := { Pall with requireIfMatch := true }
    let upd := fun (g : Graph) => some (g.filter (fun t => t.p ≠ dctTitle) ++ [trl c1 dctTitle "P"])
    (serve Preq srv1 (patchReq c1 upd)).1.status = 428 ∧
    (serve Preq srv1 (patchReq c1 upd)).2 = srv1 ∧
    (serve Preq srv1 { patchReq c1 upd with ifMatch := some 1 }).1.status = 204 := by
  decide +kernel

/-! ## Hints (5.2.1.5), HEAD (4.2.6.1), 5.5.1.2 -/

/-- 5.2.1.5 / 7.2.2: `include` of the containment portion alone gives the containment
triples; `omit` of the containment portion gives the rest; both are applied. -/
theorem hints_general :
    Graph.eqvB (gOf (serve PexC srvNW (getPref assets (some { inc := some [V.PreferContainment] }))))
      [tri assets V.contains (assets ++ "a1"), tri assets V.contains (assets ++ "a2")] = true ∧
    Graph.eqvB (gOf (serve PexM srvNW (getPref assets (some { exc := some [V.PreferContainment] }))))
      ((assetsDoc.filter (fun t => t.p ≠ V.contains)) ++
        [tri nw oAsset (assets ++ "a1"), tri nw oAsset (assets ++ "a2")]) = true ∧
    (serve PexC srvNW (getPref assets (some { inc := some [V.PreferContainment] }))).1.preferenceApplied
      = true := by
  decide +kernel

/-- 4.2.6.1: HEAD is answered on an RDF source, a container and an LDP-NR, without entity. -/
theorem head_supported :
    (serve Pex srv1 { method := .HEAD, uri := c1 }).1.status = 200 ∧
    (serve Pex srv1 { method := .HEAD, uri := c1 }).1.graph = none ∧
    (serve Pnr (serve Pnr srvC postPng).2 { method := .HEAD, uri := c1 ++ "pic" }).1.status = 200 := by
  decide +kernel

/-- 5.5.1.2: a non-RDF POST to the advisors Indirect Container (relation `foaf:primaryTopic`)
creates nothing (400). -/
theorem indirect_nr_refused :
    let rq : Req := { method := .POST, uri := advs, contentType := some png, body := .raw "x",
                      slug := some "img" }
    (serve Pnr srvNW rq).1.status = 400 ∧ (serve Pnr srvNW rq).2 = srvNW := by
  decide +kernel

/-! ## Section 2 "Link", client clauses, `Accept-Post` -/

/-- Section 2, "Link": the representation of the Basic Container of Example 2 links to its
contained resources (by URI), not to an unrelated URI. -/
theorem ex2_links :
    LinksTo (repr' Pex srv1 c1) (c1 ++ "r1") ∧ ¬ LinksTo (repr' Pex srv1 c1) "http://example.org/x" := by
  decide +kernel

/-- A client that retrieves `c1`, changes the title and PUTs the result with the entity tag it
got (4.2.4.5, 4.3.1.11), then POSTs to the container it now knows (5.2.3.1). -/
def goodClient : Client :=
  let g := repr' Pall srv1 c1
  let g' := g.filter (fun t => t.p ≠ dctTitle) ++ [trl c1 dctTitle "T"]
  [getTtl c1, { put c1 (asBody g') with ifMatch := some 1 }, postTo c1 newRs]

/-- The same without `If-Match`, dropping a triple it did not mean to change, and POSTing to a
URI it never retrieved. -/
def badClient : Client :=
  let g := repr' Pall srv1 c1
  [getTtl c1, put c1 (asBody (g.filter (fun t => t.p ≠ dctTitle))),
   postTo "http://example.org/other/" newRs]

/-- The changed triple of the good client. -/
def changedTitle : Graph := [trl c1 dctTitle "A very simple container"]

theorem client_clauses :
    clientUsesIfMatch (runLog (serve Pall) srv1 goodClient).1 = true ∧
    clientPreserves Pall changedTitle (runLog (serve Pall) srv1 goodClient).1 = true ∧
    clientPostsToKnownLdpc (runLog (serve Pall) srv1 goodClient).1 = true ∧
    ((runLog (serve Pall) srv1 goodClient).1.map (·.2.status)) = [200, 204, 201] ∧
    clientUsesIfMatch (runLog (serve Pall) srv1 badClient).1 = false ∧
    clientPreserves Pall [] (runLog (serve Pall) srv1 badClient).1 = false ∧
    clientPostsToKnownLdpc (runLog (serve Pall) srv1 badClient).1 = false := by
  decide +kernel

/-- 7.1.1: the `Accept-Post` value the server sends for Example 2's container, written out,
is the document's header value and parses back to the same media types. -/
theorem acceptPost_written :
    ((serve Pex srv1 (getTtl c1)).1.acceptPost.map renderAcceptPost) =
      some "text/turtle, application/ld+json" ∧
    parseAcceptPostLine "Accept-Post: text/turtle, application/ld+json" =
      ((serve Pex srv1 (getTtl c1)).1.acceptPost.map (·.map MediaType.toRange)) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Ldp.Examples
