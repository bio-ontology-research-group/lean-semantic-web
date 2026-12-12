import Owl2Verify.SemWeb.Full.SolidWac.Rdf
/-!
  Owl2Verify.SemWeb.Full.SolidWac.Wac

  Web Access Control, Version 1.0.0 (Draft Community Group Report, 12 May 2024), Sections 1.1,
  3, 4, 5 and 7: the URI and container model, the ACL resource association, Authorizations
  read from an ACL resource's RDF graph, Authorization Conformance (5.2), access modes and
  their subclass relation (4.2), access subjects (4.3), the Effective ACL Resource Algorithm
  (5.1), Authorization Evaluation including Web Origin Authorization (5.3, 5.3.2), the
  normative operation requirements of 5.3.1 and the HTTP-method table of its Note.

  Modelling notes.
  * URIs: a URI is a record (origin, path segments, trailing slash, auxiliary tag).  The
    container hierarchy is the slash hierarchy of Solid Protocol 3.1 (WAC itself leaves
    "container resource" abstract; the hierarchy is a parameter in the generic algorithm
    `effAclAux`, instantiated with `Uri.parent`).  The association resource -> ACL resource is
    a field of the store (`AclStore.aclOf`), so clients never compute it from strings (3.1).
  * Authentication and verification are outside WAC (Note "Specification Orthogonality"): a
    request context carries the authenticated agent, if any, and the Origin header value.
  * Group documents are a parameter (`Env.groupDoc`: the RDF graph obtained by dereferencing a
    group IRI); implicitly trusted origins (Note "Trusted Origins") are a parameter.
-/

namespace Owl2Verify.SemWeb.Full.SolidWac

/-! ## 1.1 Terminology: URIs, resources, containers -/

/-- Kinds of auxiliary resources (Solid Protocol 4.3: "Web Access Control", "Description
Resource"). -/
inductive Aux where
  | acl
  | desc
  deriving DecidableEq, Repr

/-- A URI (WAC 1.1 "URI", RFC 3986) restricted to what the documents observe: the origin
(scheme and authority), the path as a list of segments, whether the path ends with a slash,
and, for an auxiliary resource, its kind (the server's association, see `aclOf`). -/
structure Uri where
  origin : String
  segs : List String
  slash : Bool
  aux : Option Aux
  deriving DecidableEq, Repr

/-- The string form of a URI.  Auxiliary resources get the suffix `.acl` / `.meta` (one
possible server choice; the documents leave the URI to the server). -/
def Uri.str (u : Uri) : String :=
  let path := "/" ++ String.intercalate "/" u.segs ++
    (if u.slash && !u.segs.isEmpty then "/" else "")
  let suffix := match u.aux with
    | none => ""
    | some .acl => ".acl"
    | some .desc => ".meta"
  u.origin ++ path ++ suffix

/-- The IRI term of a URI. -/
def Uri.term (u : Uri) : Term := .iri u.str

/-- A well-formed URI: the empty path is the root and ends with a slash, segments are
non-empty and contain no slash. -/
def Uri.wf (u : Uri) : Bool :=
  (!u.segs.isEmpty || u.slash) && u.segs.all (fun s => !s.isEmpty && !(s.toList.contains '/'))

/-- Solid 3.1: "Paths ending with a slash denote a container resource." -/
def Uri.isContainer (u : Uri) : Bool := u.slash && u.aux.isNone

/-- The root container of an origin (WAC 1.1 "root container"). -/
def Uri.root (o : String) : Uri := ⟨o, [], true, none⟩

/-- The container resource of a resource: the hierarchy given by the slash semantics (Solid
3.1); the root has none.  Auxiliary resources have no container in this model. -/
def Uri.parent (u : Uri) : Option Uri :=
  if u.aux.isSome then none
  else match u.segs with
    | [] => none
    | _ :: _ => some ⟨u.origin, u.segs.dropLast, true, none⟩

/-- The URI that differs only in the trailing slash (Solid 3.1). -/
def Uri.twin (u : Uri) : Uri := { u with slash := !u.slash }

/-- The subject resource of an auxiliary resource. -/
def Uri.subject (u : Uri) : Uri := { u with aux := none }

/-- The URI of the ACL resource that the reference server associates with a resource (one
fixed server choice; WAC 3.1 leaves it to the server). -/
def Uri.acl (u : Uri) : Uri := { u with aux := some .acl }

/-- The URI of the description resource that the reference server associates with a
resource. -/
def Uri.descr (u : Uri) : Uri := { u with aux := some .desc }

/-- `c` is an ancestor container of `u` (`c` is reached by one or more `parent` steps). -/
def Uri.ancestors (u : Uri) : List Uri :=
  if u.aux.isSome then []
  else ((List.range u.segs.length).reverse.map (fun k => (⟨u.origin, u.segs.take k, true, none⟩ : Uri)))

/-! ## 4.2 Access modes -/

/-- The four access modes of WAC 4.2 (`acl:Read`, `acl:Write`, `acl:Append`, `acl:Control`). -/
inductive Mode where
  | read
  | write
  | append
  | control
  deriving DecidableEq, Repr

/-- The IRI of an access mode. -/
def Mode.iri : Mode → String
  | .read => V.Read
  | .write => V.Write
  | .append => V.Append
  | .control => V.Control

/-- All access modes, in the order of WAC 4.2. -/
def Mode.all : List Mode := [.read, .write, .append, .control]

/-- Recognise an access-mode IRI; any other IRI (including `acl:Access` and foreign-namespaced
modes) is unrecognised (WAC 7.2). -/
def Mode.ofIri (s : String) : Option Mode := Mode.all.find? (fun m => decide (m.iri = s))

/-- WAC 5.3: "When a request requires an access mode (acl:mode) which is a limitation of
another access mode, then access is granted if either mode is allowed by an Authorization."
`Mode.implies g r`: an Authorization allowing `g` allows a request requiring `r`; the
"limitation" relation is the subclass relation of the ACL ontology. -/
def Mode.implies (g r : Mode) : Bool :=
  decide (g = r) || aclOntology.subClassOfPlus r.iri g.iri

/-- The `implies` table: only `acl:Write` implies another mode (`acl:Append`). -/
theorem Mode.implies_table :
    (Mode.all.flatMap (fun g => Mode.all.filterMap
      (fun r => if g ≠ r ∧ Mode.implies g r then some (g, r) else none))) =
      [(Mode.write, Mode.append)] := by
  decide +kernel

/-! ## 4 Authorization rule, 5.2 Authorization Conformance -/

/-- The description of a node of an ACL resource's graph, as the properties WAC 4 names
(the values are the objects of the corresponding triples). -/
structure Authz where
  id : Term
  types : List Term
  accessTo : List Term
  default : List Term
  accessToClass : List Term
  modes : List Term
  agents : List Term
  groups : List Term
  classes : List Term
  origins : List Term
  deriving DecidableEq, Repr

/-- Read the description of node `s` in graph `g`. -/
def describe (g : Graph) (s : Term) : Authz :=
  ⟨s, objs g s V.rdfType, objs g s V.accessTo, objs g s V.aclDefault, objs g s V.accessToClass,
   objs g s V.mode, objs g s V.agent, objs g s V.agentGroup, objs g s V.agentClass,
   objs g s V.origin⟩

/-- WAC 5.2: "An applicable Authorization has the following properties: At least one
rdf:type property whose object is acl:Authorization. At least one acl:accessTo or acl:default
property value (Access Objects). At least one acl:mode property value (Access Modes). At least
one acl:agent, acl:agentGroup, acl:agentClass or acl:origin property value (Access
Subjects)." -/
def Authz.applicable (a : Authz) : Bool :=
  a.types.contains (.iri V.Authorization) &&
  !(a.accessTo ++ a.default).isEmpty &&
  !a.modes.isEmpty &&
  !(a.agents ++ a.groups ++ a.classes ++ a.origins).isEmpty

/-- The applicable Authorizations of an ACL resource's graph (one per distinct subject). -/
def authorizations (g : Graph) : List Authz :=
  ((dedup (g.map (·.s))).map (describe g)).filter Authz.applicable

/-- The access modes an Authorization allows.  WAC 7.2: "Consumers of Authorizations that
encounter unrecognised access modes MUST NOT stop processing ... and MUST continue processing
the access modes as if those properties were not present"; acl:Access is not used for
matching (4.2 Note: "It is not intended to be used for setting or matching access
privileges"). -/
def Authz.allowedModes (a : Authz) : List Mode :=
  a.modes.filterMap (fun t => match t with | .iri x => Mode.ofIri x | _ => none)

/-- The Authorization allows a request that requires mode `r` (WAC 5.3, mode implication). -/
def Authz.grantsMode (a : Authz) (r : Mode) : Bool :=
  a.allowedModes.any (fun g => Mode.implies g r)

/-- The literal access-mode match of the second ASK query of WAC 5.3.3: the Authorization's
`acl:mode` value is the required mode, or the required mode is `rdfs:subClassOf+` of it, with
any class allowed as value (including `acl:Access`). -/
def Authz.askModeMatch (a : Authz) (r : Mode) : Bool :=
  a.modes.any (fun t => match t with
    | .iri x => decide (x = r.iri) || aclOntology.subClassOfPlus r.iri x
    | _ => false)

/-! ## 4.3 Access subjects -/

/-- Parameters of evaluation that the documents leave outside WAC. -/
structure Env where
  /-- The RDF graph obtained by dereferencing a group IRI (4.3: "the members of the group are
  specified with the vcard:hasMember predicate"). -/
  groupDoc : String → Graph
  /-- Origins the implementation implicitly allows (5.3.2 Note "Trusted Origins"). -/
  trustedOrigin : String → Bool

/-- The request context: the authenticated agent (none = unauthenticated; authentication is
outside WAC) and the value of the Origin header, if present. -/
structure Ctx where
  agent : Option String
  origin : Option String
  deriving DecidableEq, Repr

/-- 4.3 `acl:agentGroup`: agent `w` is a member of group `grp`. -/
def groupMember (env : Env) (grp w : String) : Bool :=
  decide (⟨.iri grp, .iri V.vcardHasMember, .iri w⟩ ∈ env.groupDoc grp)

/-- 4.3: the Authorization's access subjects include the requesting agent, through
`acl:agent`, `acl:agentGroup`, or `acl:agentClass` with the two classes the document defines:
`foaf:Agent` ("any agent, i.e., the public") and `acl:AuthenticatedAgent` ("any authenticated
agent").  Other agent classes match nobody (no behaviour is defined for them). -/
def Authz.matchesAgent (env : Env) (a : Authz) (agent : Option String) : Bool :=
  a.classes.contains (.iri V.foafAgent) ||
  (agent.isSome && a.classes.contains (.iri V.AuthenticatedAgent)) ||
  (match agent with
   | some w => a.agents.contains (.iri w) ||
       a.groups.any (fun t => match t with | .iri grp => groupMember env grp w | _ => false)
   | none => false)

/-- 4.3 `acl:origin`: the Authorization names origin `o`. -/
def Authz.matchesOrigin (a : Authz) (o : String) : Bool := a.origins.contains (.iri o)

/-! ## 3.1 ACL resource association, 5.1 Effective ACL Resource -/

/-- The server state WAC needs: the ACL resource directly associated with a resource (a
function: 3.1 "Servers MUST NOT directly associate more than one ACL resource to a
resource"), the representation of an ACL resource if it has one (3.2), and the container
hierarchy. -/
structure AclStore where
  aclOf : Uri → Option Uri
  aclDoc : Uri → Option Graph
  container : Uri → Option Uri

/-- 5.1 Effective ACL Resource Algorithm.  "1. Let resource be the resource. 2. Let aclResource
be the ACL resource of resource. 3. If resource has an associated aclResource with a
representation, return aclResource. 4. Otherwise, repeat the steps using the container
resource of resource."  The result also carries the resource whose ACL it is (the resource
itself or the container it is inherited from), which 5.3 needs to choose between
`acl:accessTo` and `acl:default`.  The loop is bounded by `fuel` (modelling note: for the slash
hierarchy, depth + 1 steps always suffice, `effAcl_fuel_enough`); no result when the root is
reached without an ACL representation. -/
def effAclAux (S : AclStore) : Nat → Uri → Option (Uri × Uri)
  | 0, _ => none
  | n + 1, r =>
    match (S.aclOf r).bind (fun a => (S.aclDoc a).map (fun _ => a)) with
    | some a => some (a, r)
    | none => match S.container r with
      | some c => effAclAux S n c
      | none => none

/-- The effective ACL resource of `r` with its anchor (fuel: path depth + 1). -/
def effAclAnchor (S : AclStore) (r : Uri) : Option (Uri × Uri) :=
  effAclAux S (r.segs.length + 1) r

/-- 5.1: "Returns string (the URI of an ACL Resource)." -/
def effectiveAcl (S : AclStore) (r : Uri) : Option String :=
  (effAclAnchor S r).map (fun p => p.1.str)

/-- The store built from the slash hierarchy and a server's ACL association. -/
def slashStore (aclOf : Uri → Option Uri) (aclDoc : Uri → Option Graph) : AclStore :=
  ⟨aclOf, aclDoc, Uri.parent⟩

/-- 5.1: when the resource's own ACL resource has a representation, it is the effective ACL
resource ("When an ACL resource associated with a resource has a representation ..., it is
the effective ACL resource of the requested resource"). -/
theorem effAcl_own (S : AclStore) (r a : Uri) (g : Graph) (n : Nat)
    (h1 : S.aclOf r = some a) (h2 : S.aclDoc a = some g) :
    effAclAux S (n + 1) r = some (a, r) := by
  simp [effAclAux, h1, h2]

/-- 5.1: otherwise the result is that of the container ("repeat the steps using the container
resource of resource"). -/
theorem effAcl_inherit (S : AclStore) (r c : Uri) (n : Nat)
    (h1 : ∀ a, S.aclOf r = some a → S.aclDoc a = none) (h2 : S.container r = some c) :
    effAclAux S (n + 1) r = effAclAux S n c := by
  cases ha : S.aclOf r with
  | none => simp [effAclAux, ha, h2]
  | some a => simp [effAclAux, ha, h1 a ha, h2]

/-- Under the slash hierarchy, the fuel depth + 1 is enough: if the root container of the
origin has an ACL resource with a representation, every subject resource of that origin has an
effective ACL resource (the property the ontology comment states as "The highest directory
must have an ACL file"). -/
theorem effAcl_fuel_enough (aclOf : Uri → Option Uri) (aclDoc : Uri → Option Graph)
    (o : String) (a : Uri) (g : Graph)
    (hroot1 : aclOf (Uri.root o) = some a) (hroot2 : aclDoc a = some g) :
    ∀ (n : Nat) (segs : List String) (sl : Bool), segs.length + 1 = n → (segs = [] → sl = true) →
      (effAclAux (slashStore aclOf aclDoc) n ⟨o, segs, sl, none⟩).isSome := by
  intro n
  induction n with
  | zero => intro segs sl h; omega
  | succ n ih =>
    intro segs sl hlen hsl
    cases segs with
    | nil =>
      have : sl = true := hsl rfl
      subst this
      have := effAcl_own (slashStore aclOf aclDoc) (Uri.root o) a g n hroot1 hroot2
      simp only [Uri.root] at this
      simp [this]
    | cons x xs =>
      have hpar : Uri.parent ⟨o, x :: xs, sl, none⟩ = some ⟨o, (x :: xs).dropLast, true, none⟩ := by
        simp [Uri.parent]
      have hl : ((x :: xs).dropLast).length + 1 = n := by
        simp [List.length_dropLast] at hlen ⊢; omega
      have ih' := ih _ true hl (fun _ => rfl)
      cases hx : aclOf ⟨o, x :: xs, sl, none⟩ with
      | none =>
        simp only [effAclAux, slashStore, hx, Option.bind_none, hpar]
        exact ih'
      | some b =>
        cases hb : aclDoc b with
        | none =>
          simp only [effAclAux, slashStore, hx, hb, Option.bind_some, Option.map_none, hpar]
          exact ih'
        | some _ => simp [effAclAux, slashStore, hx, hb]

/-! ## 5.3 Authorization Evaluation -/

/-- The Authorizations that are evaluated for a request on `r`: the applicable Authorizations
(5.2) of the effective ACL resource that apply "explicitly (via acl:accessTo)" when the ACL
resource is `r`'s own, or "inherited (via acl:default)" naming the container whose ACL
resource it is (5.3, and the first two ASK queries of 5.3.3). -/
def evalAuths (S : AclStore) (r : Uri) : Option (List Authz) :=
  match effAclAnchor S r with
  | none => none
  | some (acl, anchor) =>
    let g := (S.aclDoc acl).getD []
    some ((authorizations g).filter (fun a =>
      if anchor = r then a.accessTo.contains r.term else a.default.contains anchor.term))

/-- Some Authorization allows mode `m` to the requesting agent (agent, group or class). -/
def agentGrants (env : Env) (auths : List Authz) (agent : Option String) (m : Mode) : Bool :=
  auths.any (fun a => a.grantsMode m && a.matchesAgent env agent)

/-- Some Authorization allows mode `m` to all agents (`acl:agentClass foaf:Agent`). -/
def publicGrants (auths : List Authz) (m : Mode) : Bool :=
  auths.any (fun a => a.grantsMode m && a.classes.contains (.iri V.foafAgent))

/-- Some Authorization allows mode `m` to origin `o` (`acl:origin`). -/
def originGrants (auths : List Authz) (o : String) (m : Mode) : Bool :=
  auths.any (fun a => a.grantsMode m && a.matchesOrigin o)

/-- 5.3 and 5.3.2: mode `m` is granted.  Without an Origin header, "The presence of the
acl:origin property and its value is taken into account in the evaluation only when the HTTP
request includes the Origin header": an Authorization for the agent suffices.  With an Origin
header, "the requested operation is granted ... when there is a match for: an Authorization
allowing access to the requesting agent (acl:agent, acl:agentGroup, acl:agentClass); an
Authorization with an acl:origin property value that of Origin's field-value, when the
required access mode is not available to all agents (acl:agentClass foaf:Agent); and the
required access mode is allowed for the requesting agent and the origin."  Origins in the
trusted list need no `acl:origin` match (5.3.2 Note). -/
def modeGranted (env : Env) (auths : List Authz) (ctx : Ctx) (m : Mode) : Bool :=
  agentGrants env auths ctx.agent m &&
  (match ctx.origin with
   | none => true
   | some o => publicGrants auths m || env.trustedOrigin o || originGrants auths o m)

/-- An access requirement: one of the modes `anyOf` on `target` (5.3.1 "acl:Append or
acl:Write"). -/
structure Need where
  target : Uri
  anyOf : List Mode
  deriving DecidableEq, Repr

/-- A requirement is met: the effective ACL resource of the target exists and one of the
modes is granted. -/
def needGranted (env : Env) (S : AclStore) (ctx : Ctx) (n : Need) : Bool :=
  match evalAuths S n.target with
  | none => false
  | some auths => n.anyOf.any (modeGranted env auths ctx)

/-- 5.3: "Evaluation stops when all access permission requests have been granted by one or
more Authorizations. ... Access is granted when conforming Authorizations are matched,
otherwise access is denied." -/
def authorized (env : Env) (S : AclStore) (ctx : Ctx) (needs : List Need) : Bool :=
  needs.all (needGranted env S ctx)

/-! ## 5.3.1 Reading and Writing Resources: operations and required modes -/

/-- The operations of 5.3.1 ("read operations ... write operations ... append operations ...
control operations"). -/
inductive Op where
  /-- read a resource -/
  | read (r : Uri)
  /-- create `r` as a member of a container; `removes` is never true for a creation, but the
  flag records "as needed by the operation" for creations by PUT (full replacement). -/
  | create (r : Uri) (needsWrite : Bool)
  /-- update a resource; `removes`: the update removes information -/
  | update (r : Uri) (removes : Bool)
  /-- delete a resource contained in `container` -/
  | delete (r : Uri) (container : Option Uri)
  /-- read or write the ACL resource of subject resource `r` -/
  | control (r : Uri)
  deriving DecidableEq, Repr

/-- The normative requirements of 5.3.1:
"When an operation requests to read a resource, the server MUST match an Authorization
allowing the acl:Read access privilege on the resource."
"When an operation requests to create a resource as a member of a container resource, the
server MUST match an Authorization allowing the acl:Append or acl:Write access privilege (as
needed by the operation) on the resource to be created."
"When an operation requests to update a resource, the server MUST match an Authorization
allowing the acl:Append or acl:Write access privilege on the resource."
"When an operation requests to delete a resource, the server MUST match Authorizations
allowing the acl:Write access privilege on the resource and the containing container."
"When an operation requests to read and write an ACL resource, the server MUST match an
Authorization allowing the acl:Control access privilege on the resource."
"As needed by the operation" is read with 4.2 (Append adds but does not remove). -/
def opNeeds : Op → List Need
  | .read r => [⟨r, [.read]⟩]
  | .create r w => [⟨r, if w then [.write] else [.append, .write]⟩]
  | .update r rm => [⟨r, if rm then [.write] else [.append, .write]⟩]
  | .delete r c => ⟨r, [.write]⟩ :: (match c with | some k => [⟨k, [.write]⟩] | none => [])
  | .control r => [⟨r, [.control]⟩]

/-- HTTP methods (RFC 9110) used by the two documents. -/
inductive Method where
  | GET | HEAD | OPTIONS | POST | PUT | PATCH | DELETE
  deriving DecidableEq, Repr

/-- The 5.3.1 Note "HTTP Method and Access Mode Mapping" (non-normative), as a table.
Arguments: method, target URI, whether the target has a representation, its container, whether
a PATCH deletes, and the subject resource when the target is an ACL resource.
"When the target of the HTTP request is the ACL resource, the operation can only be allowed
with the acl:Control access mode."  GET: "acl:Read".  POST: "either acl:Append or acl:Write"
(to the target).  PUT: "Creating a new resource requires acl:Append and/or acl:Write access to
the container as well as acl:Write access to the (new) resource. Replacing an existing resource
requires only acl:Write access to the resource itself."  PATCH: "acl:Append can allow requests
to insert but not delete operations, whereas acl:Write would allow both operations. To create
a new resource, acl:Append or acl:Write access mode to the container is additionally
required."  DELETE: "the acl:Write access mode would be required."  HEAD is read like GET;
OPTIONS needs nothing (the table is silent). -/
def methodNeeds (m : Method) (t : Uri) (exists_ : Bool) (container : Option Uri)
    (patchDeletes : Bool) (aclSubject : Option Uri) : List Need :=
  match aclSubject with
  | some s => if m = .OPTIONS then [] else [⟨s, [.control]⟩]
  | none =>
    let cont : List Need := match container with
      | some c => [⟨c, [.append, .write]⟩]
      | none => []
    match m with
    | .GET | .HEAD => [⟨t, [.read]⟩]
    | .OPTIONS => []
    | .POST => [⟨t, [.append, .write]⟩]
    | .PUT => if exists_ then [⟨t, [.write]⟩] else cont ++ [⟨t, [.write]⟩]
    | .PATCH =>
      [⟨t, if patchDeletes then [.write] else [.append, .write]⟩] ++ (if exists_ then [] else cont)
    | .DELETE => [⟨t, [.write]⟩]

/-! ## 6.1 data: the access modes granted to the user and to the public -/

/-- The modes granted on `r` in context `ctx` (for the WAC-Allow header; modes implied by a
granted mode are listed too). -/
def grantedModes (env : Env) (S : AclStore) (ctx : Ctx) (r : Uri) : List Mode :=
  Mode.all.filter (fun m => needGranted env S ctx ⟨r, [m]⟩)

/-! ## 3.2 ACL resource representation: conditions on a store -/

/-- 3.2: "The ACL resource of the root container MUST include an Authorization allowing the
acl:Control access privilege (acl:Control access mode)." -/
def RootAclHasControl (S : AclStore) (root : Uri) : Prop :=
  ∃ a g, S.aclOf root = some a ∧ S.aclDoc a = some g ∧
    (authorizations g).any (fun x => x.grantsMode .control) = true

/-- 3.2: "Servers who want a resource to inherit Authorizations (Effective ACL Resource) from a
container resource MUST NOT have a representation for the ACL resource that is associated with
the resource." `inherit r` is the server's wish. -/
def InheritNoRep (S : AclStore) (inherit : Uri → Bool) : Prop :=
  ∀ r a, inherit r = true → S.aclOf r = some a → S.aclDoc a = none

/-- 3.1: "Servers MUST NOT directly associate more than one ACL resource to a resource", stated
on a relation (the store's function form makes it hold by construction). -/
def AtMostOneAcl (assoc : Uri → Uri → Prop) : Prop :=
  ∀ r a b, assoc r a → assoc r b → a = b

/-- The function form of the store satisfies 3.1. -/
theorem aclOf_at_most_one (S : AclStore) : AtMostOneAcl (fun r a => S.aclOf r = some a) := by
  intro r a b ha hb; rw [ha] at hb; exact Option.some.inj hb

/-! ## 7.2 Access Mode Extensions -/

/-- 7.2: "Consumers of Authorizations that encounter unrecognised access modes MUST NOT stop
processing ... and MUST continue processing the access modes as if those properties were not
present."  Adding `acl:mode` values that are not recognised does not change the modes an
Authorization allows. -/
theorem unrecognised_modes_ignored (a : Authz) (extra : List Term)
    (h : ∀ t ∈ extra, ∀ x, t = .iri x → Mode.ofIri x = none) :
    ({ a with modes := a.modes ++ extra } : Authz).allowedModes = a.allowedModes := by
  simp only [Authz.allowedModes, List.filterMap_append]
  have : extra.filterMap (fun t => match t with | .iri x => Mode.ofIri x | _ => none) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro t ht
    cases t with
    | iri x => exact h _ ht x rfl
    | lit _ => rfl
    | bnode _ => rfl
  rw [this, List.append_nil]

/-- 7.2: "Foreign-namespaced access modes are allowed in ACL resources, but they MUST NOT cause
increased access": the grant of every mode is unchanged. -/
theorem foreign_modes_no_increase (a : Authz) (extra : List Term)
    (h : ∀ t ∈ extra, ∀ x, t = .iri x → Mode.ofIri x = none) (m : Mode) :
    ({ a with modes := a.modes ++ extra } : Authz).grantsMode m = a.grantsMode m := by
  simp only [Authz.grantsMode]
  rw [unrecognised_modes_ignored a extra h]

end Owl2Verify.SemWeb.Full.SolidWac
