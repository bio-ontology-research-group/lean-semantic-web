import Owl2Verify.SemWeb.Full.SolidWac.Server
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Examples

  Checks of the translation on small worked cases: the N3 Patch example of Solid 5.3.1, the
  ASK queries of WAC 5.3.3, the effective ACL resource algorithm, origin evaluation, and the
  reference server on a small storage.  Expected values come from the document text (cited in
  each doc comment), not from running the code.
-/

namespace Owl2Verify.SemWeb.Full.SolidWac
namespace Ex

/-! ## N3 Patch: the example of Solid 5.3.1 -/

def exNs : String := "http://www.example.org/terms#"
def person : Term := .iri "https://pod.example/notes/a.ttl#p"
def familyName : Term := .iri (exNs ++ "familyName")
def givenName : Term := .iri (exNs ++ "givenName")

/-- `_:rename a solid:InsertDeletePatch; solid:where { ?person ex:familyName "Garcia". };
solid:inserts { ?person ex:givenName "Alex". }; solid:deletes { ?person ex:givenName
"Claudia". }.` -/
def renameDoc : N3Doc :=
  let r : PTerm := .t (.bnode "rename")
  let pv : PTerm := .var "person"
  [⟨r, piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩,
   ⟨r, piri V.solidWhere, .formula [.tp ⟨pv, .t familyName, .t (.lit "Garcia")⟩]⟩,
   ⟨r, piri V.solidInserts, .formula [.tp ⟨pv, .t givenName, .t (.lit "Alex")⟩]⟩,
   ⟨r, piri V.solidDeletes, .formula [.tp ⟨pv, .t givenName, .t (.lit "Claudia")⟩]⟩]

def claudia : Graph := [⟨person, familyName, .lit "Garcia"⟩, ⟨person, givenName, .lit "Claudia"⟩]

/-- "This N3 Patch instructs to rename Claudia Garcia into Alex Garcia": the result. -/
theorem n3_example_rename :
    processN3Patch (some claudia) renameDoc =
      .ok [⟨person, familyName, .lit "Garcia"⟩, ⟨person, givenName, .lit "Alex"⟩] := by
  decide +kernel

/-- "... on the condition that no other Garcia family members are present in the target RDF
document": with two Garcias there are two mappings, so 409 (step 3). -/
theorem n3_example_two_garcias :
    processN3Patch (some (claudia ++ [⟨.iri "https://pod.example/notes/a.ttl#q", familyName,
      .lit "Garcia"⟩])) renameDoc = .err 409 := by
  decide +kernel

/-- No Garcia: no mapping, 409 (step 3). -/
theorem n3_example_no_mapping : processN3Patch (some []) renameDoc = .err 409 := by decide +kernel

/-- Garcia present but the deleted triple absent: 409 (step 5). -/
theorem n3_example_missing_delete :
    processN3Patch (some [⟨person, familyName, .lit "Garcia"⟩]) renameDoc = .err 409 := by
  decide +kernel

/-- The patch requires Read (conditions), Append (insertions), Read and Write (deletions). -/
theorem n3_example_modes :
    (parsePatch renameDoc).map Patch.modes = some [.read, .append, .read, .write] := by
  decide +kernel

/-- A blank node in `?insertions` violates the fourth Solid constraint: 422. -/
theorem n3_bnode_insert_422 :
    processN3Patch none [⟨.t (.iri "#p"), piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩,
      ⟨.t (.iri "#p"), piri V.solidInserts, .formula [.tp ⟨.t (.bnode "b"), .t givenName, .t (.lit "x")⟩]⟩]
      = .err 422 := by
  decide +kernel

/-- A variable of `?insertions` not in `?conditions`: 422. -/
theorem n3_unbound_var_422 :
    processN3Patch none [⟨.t (.iri "#p"), piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩,
      ⟨.t (.iri "#p"), piri V.solidInserts, .formula [.tp ⟨.var "x", .t givenName, .t (.lit "x")⟩]⟩]
      = .err 422 := by
  decide +kernel

/-- Two patch resources: 422 (exactly one patch resource). -/
theorem n3_two_resources_422 :
    processN3Patch none [⟨.t (.iri "#p"), piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩,
      ⟨.t (.iri "#q"), piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩] = .err 422 := by
  decide +kernel

/-- Missing `solid:InsertDeletePatch` type (only `solid:Patch`): 422. -/
theorem n3_untyped_422 :
    processN3Patch none [⟨.t (.iri "#p"), piri V.rdfType, .t (piri V.solidPatch)⟩] = .err 422 := by
  decide +kernel

/-- A nested formula in `?insertions`: 422 (general constraint). -/
theorem n3_nested_422 :
    processN3Patch none [⟨.t (.iri "#p"), piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩,
      ⟨.t (.iri "#p"), piri V.solidInserts, .formula [.other]⟩] = .err 422 := by
  decide +kernel

/-- An insert-only patch on a missing resource starts from the empty dataset (step 1). -/
theorem n3_create :
    processN3Patch none [⟨.t (.iri "#p"), piri V.rdfType, .t (piri V.solidInsertDeletePatch)⟩,
      ⟨.t (.iri "#p"), piri V.solidInserts, .formula [.tp ⟨.t person, .t givenName, .t (.lit "Alex")⟩]⟩]
      = .ok [⟨person, givenName, .lit "Alex"⟩] := by
  decide +kernel

/-! ## A small storage -/

def o : String := "https://pod.example"
def root : Uri := Uri.root o
def notes : Uri := ⟨o, ["notes"], true, none⟩
def noteA : Uri := ⟨o, ["notes", "a.ttl"], false, none⟩
def pub : Uri := ⟨o, ["public"], true, none⟩
def pubP : Uri := ⟨o, ["public", "p.ttl"], false, none⟩
def alice : String := "https://alice.example/profile#me"
def bob : String := "https://bob.example/profile#me"
def carol : String := "https://carol.example/profile#me"
def app : String := "https://app.example"

/-- An Authorization node with its triples. -/
def authz (id : String) (accessTo dflt : List Uri) (modes : List Mode) (agents classes origins : List String) : Graph :=
  let s : Term := .iri id
  [⟨s, .iri V.rdfType, .iri V.Authorization⟩] ++
  accessTo.map (fun u => ⟨s, .iri V.accessTo, u.term⟩) ++
  dflt.map (fun u => ⟨s, .iri V.aclDefault, u.term⟩) ++
  modes.map (fun m => ⟨s, .iri V.mode, .iri m.iri⟩) ++
  agents.map (fun a => ⟨s, .iri V.agent, .iri a⟩) ++
  classes.map (fun a => ⟨s, .iri V.agentClass, .iri a⟩) ++
  origins.map (fun a => ⟨s, .iri V.origin, .iri a⟩)

/-- The root ACL resource: the owner Alice has Read, Write, Control on the root and by default
below it; Carol may append below the root; app.example may read and write. -/
def rootAcl : Graph :=
  authz "https://pod.example/.acl#owner" [root] [root] [.read, .write, .control] [alice] [] [] ++
  authz "https://pod.example/.acl#carol" [] [root] [.append] [carol] [] [] ++
  authz "https://pod.example/.acl#app" [root] [root] [.read, .write] [] [] [app]

/-- The ACL resource of /public/: public read, owner as at the root. -/
def pubAcl : Graph :=
  authz "https://pod.example/public/.acl#owner" [pub] [pub] [.read, .write, .control] [alice] [] [] ++
  authz "https://pod.example/public/.acl#public" [pub] [pub] [.read] [] [V.foafAgent] []

def ttl (g : Graph) (t : Nat) : Res := ⟨some g, "", "text/turtle", t⟩

def st0 : St :=
  ⟨[(root, ttl [] 0), (notes, ttl [] 0), (noteA, ttl claudia 0), (pub, ttl [] 0), (pubP, ttl [] 0)],
   [(root.acl, rootAcl), (pub.acl, pubAcl)], [root], [(root, alice)], 0⟩

def pol : Policy := ⟨⟨fun _ => [], fun _ => false⟩, false, true,
  fun r => r.str ++ ".well-known/solid", fun s => s.getD "new"⟩

def rq (m : Method) (u : Uri) (ag : Option String) : Req :=
  ⟨m, u, ag, none, [], none, none, false, false, none, []⟩

/-- A request with a body and a Content-Type. -/
def rqb (m : Method) (u : Uri) (ag : Option String) (b : Body) (ct : String) : Req :=
  { rq m u ag with body := some b, contentType := some ct }

/-! ## WAC 5.1 Effective ACL resource -/

/-- /notes/a.ttl has no ACL resource with a representation, nor has /notes/: the effective ACL
resource is the root's (WAC 5.1, "inherits Authorizations from the closest container resource
(heading towards the root container)"). -/
theorem eff_notes : effectiveAcl st0.aclStore noteA = some "https://pod.example/.acl" := by
  decide +kernel

/-- /public/p.ttl inherits from /public/'s ACL resource, the closest one. -/
theorem eff_public : effectiveAcl st0.aclStore pubP = some "https://pod.example/public/.acl" := by
  decide +kernel

/-- The root's own ACL resource is its effective ACL resource. -/
theorem eff_root : effAclAnchor st0.aclStore root = some (root.acl, root) := by decide +kernel

/-! ## WAC 5.3.3: the ASK queries -/

/-- First ASK query (accessTo, agent, mode) on the root ACL: matches for Alice and Write on the
root; the evaluator agrees. -/
theorem ask1 :
    (authorizations rootAcl).any (fun a => a.accessTo.contains root.term &&
      a.agents.contains (.iri alice) && a.modes.contains (.iri V.Write)) = true ∧
    needGranted pol.env st0.aclStore ⟨some alice, none⟩ ⟨root, [.write]⟩ = true := by
  decide +kernel

/-- Second ASK query (default, agentClass, required mode or a superclass of it): Carol's
Authorization names `acl:Append`; a request requiring Append under /notes/ is granted by it,
but one requiring Write is not ("when a request requires acl:Append, then access will be
granted to agents having acl:Write", not the converse). -/
theorem ask2 :
    needGranted pol.env st0.aclStore ⟨some carol, none⟩ ⟨noteA, [.append]⟩ = true ∧
    needGranted pol.env st0.aclStore ⟨some carol, none⟩ ⟨noteA, [.write]⟩ = false ∧
    needGranted pol.env st0.aclStore ⟨some alice, none⟩ ⟨noteA, [.append]⟩ = true := by
  decide +kernel

/-- Third ASK query (agentGroup with vcard:hasMember in the group's document). -/
theorem ask3 :
    let grp := "https://pod.example/groups#friends"
    let acl := authz "https://pod.example/.acl#g" [root] [] [.read] [] [] [] ++
      [⟨.iri "https://pod.example/.acl#g", .iri V.agentGroup, .iri grp⟩]
    let env : Env := ⟨fun g => if g = grp then [tri grp V.vcardHasMember bob] else [], fun _ => false⟩
    let S : AclStore := ⟨fun u => some u.acl, fun a => if a = root.acl then some acl else none, Uri.parent⟩
    needGranted env S ⟨some bob, none⟩ ⟨root, [.read]⟩ = true ∧
    needGranted env S ⟨some carol, none⟩ ⟨root, [.read]⟩ = false := by
  decide +kernel

/-- `acl:Access` as an `acl:mode` value: the ASK query of 5.3.3 (`rdfs:subClassOf+`) matches
it for every mode, the evaluator (following the Note "not intended to be used for setting or
matching access privileges") does not (Observation 2). -/
theorem access_mode_value :
    let a := describe (authz "#x" [root] [] [] [bob] [] [] ++
      [⟨.iri "#x", .iri V.mode, .iri V.Access⟩]) (.iri "#x")
    a.askModeMatch .read = true ∧ a.grantsMode .read = false := by
  decide +kernel

/-- 5.2: an Authorization without an access subject is not applicable. -/
theorem not_applicable :
    authorizations (authz "#x" [root] [] [.read] [] [] []) = [] := by decide +kernel

/-! ## WAC 5.3.2 Web Origin Authorization -/

/-- With an Origin header that no Authorization names, Alice's read of /notes/a.ttl is refused;
from app.example (named by `acl:origin`) it is granted; a public resource needs no origin
match ("when the required access mode is not available to all agents"). -/
theorem origin_cases :
    needGranted pol.env st0.aclStore ⟨some alice, some "https://evil.example"⟩ ⟨noteA, [.read]⟩ = false ∧
    needGranted pol.env st0.aclStore ⟨some alice, some app⟩ ⟨noteA, [.read]⟩ = true ∧
    needGranted pol.env st0.aclStore ⟨some alice, none⟩ ⟨noteA, [.read]⟩ = true ∧
    needGranted pol.env st0.aclStore ⟨some bob, some "https://evil.example"⟩ ⟨pubP, [.read]⟩ = true := by
  decide +kernel

/-- An origin alone does not grant: Bob from app.example is refused ("BOTH the user AND the
origin must have the required access"). -/
theorem origin_not_alone :
    needGranted pol.env st0.aclStore ⟨some bob, some app⟩ ⟨noteA, [.read]⟩ = false := by
  decide +kernel

/-! ## The reference server -/

/-- Alice reads /notes/a.ttl: 200, the graph, WAC-Allow for user and public (6.1), the acl link
(WAC 3.1). -/
theorem srv_get_alice :
    let r := (serve pol st0 (rq .GET noteA (some alice))).1
    r.status = 200 ∧ r.graph = some claudia ∧
    r.wacAllow = some "user=\"read write append control\",public=\"\"" ∧
    r.links.contains ("acl", "https://pod.example/notes/a.ttl.acl") := by
  decide +kernel

/-- Bob is refused with 403, an unauthenticated client with 401 (Solid 2.1). -/
theorem srv_get_refused :
    (serve pol st0 (rq .GET noteA (some bob))).1.status = 403 ∧
    (serve pol st0 (rq .GET noteA none)).1.status = 401 := by
  decide +kernel

/-- The public may read /public/p.ttl but not write it. -/
theorem srv_public :
    (serve pol st0 (rq .GET pubP none)).1.status = 200 ∧
    (serve pol st0 (rqb .PUT pubP none (.rdf []) "text/turtle")).1.status = 401 := by
  decide +kernel

/-- The ACL resource of /notes/ has no representation: Alice (Control inherited from the root)
gets 404 (WAC 3.2); Bob gets 403. -/
theorem srv_acl_404 :
    (serve pol st0 (rq .GET notes.acl (some alice))).1.status = 404 ∧
    (serve pol st0 (rq .GET notes.acl (some bob))).1.status = 403 := by
  decide +kernel

/-- The root's ACL resource has a representation (WAC 3.2). -/
theorem srv_root_acl :
    (serve pol st0 (rq .GET root.acl (some alice))).1.graph = some rootAcl := by
  decide +kernel

/-- DELETE of the root container or its ACL resource: 405, and DELETE is not in Allow (Solid
5.4).  DELETE of a non-empty container: 409. -/
theorem srv_delete_protect :
    (serve pol st0 (rq .DELETE root (some alice))).1.status = 405 ∧
    (serve pol st0 (rq .DELETE root.acl (some alice))).1.status = 405 ∧
    !(serve pol st0 (rq .GET root (some alice))).1.allow.contains .DELETE ∧
    (serve pol st0 (rq .DELETE notes (some alice))).1.status = 409 := by
  decide +kernel

/-- DELETE of /notes/a.ttl: 204, and the containment triple disappears (Solid 5.4). -/
theorem srv_delete_containment :
    let s1 := (serve pol st0 (rq .DELETE noteA (some alice))).2
    (serve pol st0 (rq .DELETE noteA (some alice))).1.status = 204 ∧
    st0.containment notes = [tri notes.str V.ldpContains noteA.str] ∧
    s1.containment notes = [] := by
  decide +kernel

/-- POST to /notes/ by Carol (Append by default from the root): 201 with a Location under
/notes/ (Solid 5.3, "URI paths ending with /{id} in container /"). -/
theorem srv_post_carol :
    let r := (serve pol st0 { rqb .POST notes (some carol) (.rdf []) "text/turtle" with slug := some "c.ttl" }).1
    r.status = 201 ∧ r.location = some "https://pod.example/notes/c.ttl" := by
  decide +kernel

/-- PUT with content but no Content-Type: 400 (Solid 2.1). -/
theorem srv_no_content_type :
    (serve pol st0 { rq .PUT noteA (some alice) with body := some (.rdf []) }).1.status = 400 := by
  decide +kernel

/-- PUT to /new/deep/x.ttl creates the intermediate containers (Solid 5.3) and the root lists
/new/ (Solid 4.2). -/
theorem srv_put_intermediate :
    let x : Uri := ⟨o, ["new", "deep", "x.ttl"], false, none⟩
    let r := serve pol st0 (rqb .PUT x (some alice) (.rdf []) "text/turtle")
    r.1.status = 201 ∧ (r.2.get? ⟨o, ["new", "deep"], true, none⟩).isSome ∧
    (r.2.containment root).contains (tri root.str V.ldpContains "https://pod.example/new/") := by
  decide +kernel

/-- PUT on a container whose body contains a containment triple: 409 (Solid 5.3). -/
theorem srv_put_containment_409 :
    (serve pol st0 (rqb .PUT notes (some alice) (.rdf [tri notes.str V.ldpContains noteA.str]) "text/turtle")).1.status = 409 := by
  decide +kernel

/-- The N3 Patch example sent by PATCH: Alice may (Read and Write); Carol may not (the patch
has deletions, which need Read and Write). -/
theorem srv_patch :
    let p := rqb .PATCH noteA (some alice) (.n3 renameDoc) "text/n3"
    (serve pol st0 p).1.status = 204 ∧
    ((serve pol st0 p).2.get? noteA).bind Res.graph =
      some [⟨person, familyName, .lit "Garcia"⟩, ⟨person, givenName, .lit "Alex"⟩] ∧
    (serve pol st0 { p with agent := some carol }).1.status = 403 := by
  decide +kernel

/-- Trailing slash: /notes (no slash) answers 301 to /notes/ after authorization (Solid 3.1). -/
theorem srv_slash_redirect :
    let r := (serve pol st0 (rq .GET ⟨o, ["notes"], false, none⟩ (some alice))).1
    r.status = 301 ∧ r.location = some "https://pod.example/notes/" ∧
    (serve pol st0 (rq .GET ⟨o, ["notes"], false, none⟩ (some bob))).1.status = 403 := by
  decide +kernel

/-- A PUT to the root ACL resource that removes every Control Authorization is refused (WAC
3.2 keeps holding). -/
theorem srv_root_acl_keep :
    (serve pol st0 (rqb .PUT root.acl (some alice) (.rdf (authz "#r" [root] [] [.read] [alice] [] [])) "text/turtle")).1.status = 409 := by
  decide +kernel

/-- Storage advertisement and owner (Solid 4.1). -/
theorem srv_storage_links :
    let r := (serve pol st0 (rq .HEAD root (some alice))).1
    r.links.contains ("type", V.pimStorage) ∧
    r.links.contains (V.solidStorageDescription, "https://pod.example/.well-known/solid") ∧
    r.links.contains (V.solidOwner, alice) ∧ r.graph = none := by
  decide +kernel

/-- CORS (Solid 8.1, WAC 5.3.2 and 5.3.4): Access-Control-Allow-Origin echoes the Origin,
Vary lists Origin, WAC-Allow is exposed. -/
theorem srv_cors :
    let r := (serve pol st0 { rq .GET pubP none with origin := some "https://evil.example" }).1
    r.status = 200 ∧ r.acao = some "https://evil.example" ∧ r.vary.contains "Origin" ∧
    r.aceh.contains "WAC-Allow" := by
  decide +kernel

/-- Container representation: containment triples and contained-resource metadata (4.2,
4.2.1). -/
theorem srv_container_repr :
    let g := ((serve pol st0 (rq .GET notes (some alice))).1.graph).getD []
    g.contains (tri notes.str V.ldpContains noteA.str) ∧
    g.contains ⟨noteA.term, .iri V.statSize, .lit "2"⟩ := by
  decide +kernel

/-- Solid 5: POST to a non-container is not supported: 405 (after authorization). -/
theorem srv_post_file_405 :
    (serve pol st0 (rqb .POST noteA (some alice) (.rdf []) "text/turtle")).1.status = 405 := by
  decide +kernel

/-- Solid 4.3.2: a description resource follows the subject's rule: Alice may write the
description of /notes/a.ttl, Bob may not. -/
theorem srv_description :
    (serve pol st0 (rqb .PUT noteA.descr (some alice) (.rdf []) "text/turtle")).1.status = 201 ∧
    (serve pol st0 (rqb .PUT noteA.descr (some bob) (.rdf []) "text/turtle")).1.status = 403 := by
  decide +kernel

/-- WAC 7.2: a foreign-namespaced access mode grants nothing. -/
theorem foreign_mode :
    let acl := authz "#f" [root] [] [] [bob] [] [] ++ [⟨.iri "#f", .iri V.mode, .iri "http://example.org/ns#Delete"⟩]
    let S : AclStore := ⟨fun u => some u.acl, fun a => if a = root.acl then some acl else none, Uri.parent⟩
    grantedModes pol.env S ⟨some bob, none⟩ root = [] := by
  decide +kernel

/-- WAC 5.3: an inherited Authorization applies through `acl:default`, not `acl:accessTo`:
an `acl:accessTo` of the root does not reach /notes/a.ttl. -/
theorem accessTo_not_inherited :
    let acl := authz "#a" [root] [] [.read] [bob] [] []
    let S : AclStore := ⟨fun u => some u.acl, fun a => if a = root.acl then some acl else none, Uri.parent⟩
    needGranted pol.env S ⟨some bob, none⟩ ⟨root, [.read]⟩ = true ∧
    needGranted pol.env S ⟨some bob, none⟩ ⟨noteA, [.read]⟩ = false := by
  decide +kernel

end Ex
end Owl2Verify.SemWeb.Full.SolidWac
