import Owl2Verify.SemWeb.Full.Lws.Json
/-!
  Owl2Verify.SemWeb.Full.Lws.Discovery

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026), Sections 2 to 5:
  the terms of Sections 2 and 3, the abstract operations and core responses of Section 3
  (marked "Feature at Risk"), the authentication / authorization delegation of Section 4 (a
  parameter), and the storage description resource of Section 5 (data model 5.1.1, discovery
  link 5.1.2, the `MoveResource` capability 5.1.3, the `StorageRoot` service 5.1.4, the
  `application/cid` serialisation and `@context` 5.1.5), with the document's Examples 1 to 3.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## Section 3: the LWS vocabulary namespace -/

/-- The LWS namespace (3, "This class is identified by the IRI
https://www.w3.org/ns/lws#StorageResource"). -/
def lwsNs : String := "https://www.w3.org/ns/lws#"

/-- The IRI of an LWS vocabulary term. -/
def lws (n : String) : String := lwsNs ++ n

/-- 3: "This class is identified by the IRI https://www.w3.org/ns/lws#StorageResource." -/
def StorageResourceIri : String := lws "StorageResource"

/-- 10.1.1: "The URI https://www.w3.org/ns/lws/v1 identifies the LWS profile"; it is also the
JSON-LD context URL of Section 11. -/
def lwsProfile : String := "https://www.w3.org/ns/lws/v1"

/-- 5.1.5: the controlled identifier context URL. -/
def cidContext : String := "https://www.w3.org/ns/cid/v1"

/-! ## Sections 2.1, 2.2 and 3: terms -/

/-- 3 "agent — a person, social entity, or software identified by a URI" (and 2.1 "requesting
agent"): an agent is represented by its URI. -/
abbrev Agent := String

/-- 3 / 6.1: "Resources in LWS are classified as either: Container ... Data resource". -/
inductive ResKind where
  | container
  | dataResource
  deriving DecidableEq, Repr

/-- The type name of a kind as used in representations (7.1.2: `"DataResource"` or
`"Container"`). -/
def ResKind.name : ResKind → String
  | .container => "Container"
  | .dataResource => "DataResource"

/-- The type IRI of a kind (8.2: `https://www.w3.org/ns/lws#Container` /
`https://www.w3.org/ns/lws#DataResource`). -/
def ResKind.iri (k : ResKind) : String := lws k.name

/-- 3 "auxiliary resource": "This specification defines linkset resource and metadata resource
as types of auxiliary resources, but LWS Servers are free to manage additional kinds". -/
inductive AuxKind where
  | linkset
  | metadata
  | other (name : String)
  deriving Repr

/-- 3 "auxiliary resource — a Storage Resource that plays a particular role with respect to a
Storage Resource, called its primary resource, and whose lifetime is bound to the primary
resource"; "Some auxiliary resources may ... be identical to their primary resource". -/
structure AuxResource where
  kind : AuxKind
  uri : String
  primary : String
  deriving Repr

/-- 2.2 "authorization — the process of determining whether an agent has permission to access
a specific resource or perform one of a set of operations" and Section 4: authentication and
authorization are defined by the Linked Web Storage OAuth Profile [LWS10-OAUTH], an editor's
draft outside this translation.  They are therefore a parameter: `authenticate` maps the
credentials of a request to the requesting agent (`none` when no valid credentials were
presented: 2.2 "authentication — the process of verifying the identity of an agent executing a
request"), and `permits` is the access decision of the resource manager (2.2 "resource manager
— An agent that has permission to control access to a served resource"), which the server
enforces. -/
structure AuthZ (Op : Type) where
  permits : Option Agent → Op → String → Bool

/-- 3 "storage controller — an agent that controls all resources in a storage", for a given
"controls" relation (a parameter of the authorization model). -/
def IsStorageController (controls : Agent → String → Prop) (resources : List String)
    (a : Agent) : Prop :=
  ∀ r ∈ resources, controls a r

/-- 2.2: a resource manager "may keep a served resource private, may make it publicly
available to anyone, or may limit its visibility to a constrained set of requesting agents";
2: "private (i.e., available only to its owner), restricted ..., or public". -/
inductive Visibility where
  | priv (owner : Agent)
  | restricted (agents : List Agent)
  | anyone
  deriving Repr

/-- The read decision of a visibility setting. -/
def Visibility.allows : Visibility → Option Agent → Bool
  | .priv o, some a => strEq a o
  | .priv _, none => false
  | .restricted as, some a => strIn a as
  | .restricted _, none => false
  | .anyone, _ => true

/-! ## Section 3 (Feature at Risk): operations and core responses -/

/-- 3: "An operation is any of the following actions that can be performed on a served
resource: create resource, read resource, update resource, delete resource". -/
inductive Operation where
  | create
  | read
  | update
  | delete
  deriving DecidableEq, Repr

/-- The responses of Section 3 and Section 8 (8.2 "Possible Responses", 8.7 "LWS response"). -/
inductive LwsResponse where
  /-- 3 "success - the operation is believed to have completed". -/
  | success
  /-- 8.2 "Created: The operation succeeded". -/
  | created
  /-- 8.7 "Deleted (no content to return)". -/
  | deleted
  /-- 8.7 "Bad Request (invalid input or constraints)". -/
  | badRequest
  /-- 3 "not permitted"; 8.2 "The client's identity is known, but they do not have
  permission". -/
  | notPermitted
  /-- 3 "unknown requester"; 8.2 "The server does not recognize the client's identity". -/
  | unknownRequester
  /-- 8.2 "Target Not Found". -/
  | targetNotFound
  /-- 8.2 "Conflict". -/
  | conflict
  /-- 3 "unknown error - reserved for error conditions that arise that are not anticipated". -/
  | unknownError
  deriving DecidableEq, Repr

/-- 3: "the following core responses apply to any operation: success, not permitted, unknown
requester, unknown error"; "A success response is not defined for the create resource
operation. See instead created."  8.2 adds Created, Target Not Found and Conflict for create.
Read as: which abstract responses an operation may produce.  (The document lists the possible
responses of read, update and delete only informally: "a notification of failure"; target not
found and conflict are admitted for them as 8.4 and 8.5 use 404, 409 and 412.) -/
def responseAllowed : Operation → LwsResponse → Bool
  | .create, .success => false
  | .create, .deleted => false
  | .read, .created => false
  | .read, .deleted => false
  | .update, .created => false
  | .update, .deleted => false
  | .delete, .created => false
  | _, _ => true

theorem create_has_no_success : responseAllowed .create .success = false := rfl

/-! ## Section 5.1.1: the storage description data model -/

/-- 5.1.1 capability: "each capability is described by a map containing the following
properties. Additional properties MAY be present. id - OPTIONAL. If present, its value MUST be
a URI. type - REQUIRED. Its value MUST be a string or a set of strings." -/
def validCapability (U : UriSyntax) (c : Json) : Bool :=
  c.isObj &&
    (match c.get? "id" with
     | none => true
     | some v => match v with | .str s => U.isUri s | _ => false) &&
    (match c.get? "type" with
     | some t => t.isStrOrStrSet
     | none => false)

/-- 5.1.1 service: "id - OPTIONAL ... a URI. type - REQUIRED ... a string or a set of strings.
serviceEndpoint - REQUIRED. Its value MUST be a URI." -/
def validService (U : UriSyntax) (s : Json) : Bool :=
  s.isObj &&
    (match s.get? "id" with
     | none => true
     | some v => match v with | .str x => U.isUri x | _ => false) &&
    (match s.get? "type" with
     | some t => t.isStrOrStrSet
     | none => false) &&
    (match s.get? "serviceEndpoint" with
     | some (.str e) => U.isUri e
     | _ => false)

/-- A service "whose type equals" `t` (5.1.1 "a service whose type equals StorageRoot"):
read as for the storage `type` (a string equal to `t`, or a set containing it), since a
service `type` may be a set (Observation 2). -/
def serviceHasType (s : Json) (t : String) : Bool :=
  match s.get? "type" with
  | some v => v.typeIs t
  | none => false

/-- The services of a description with type `t`. -/
def servicesOfType (d : Json) (t : String) : List Json :=
  (d.getArr "service").filter (fun s => serviceHasType s t)

/-- The capabilities of a description with type `t`. -/
def capabilitiesOfType (d : Json) (t : String) : List Json :=
  (d.getArr "capability").filter (fun c =>
    match c.get? "type" with | some v => v.typeIs t | none => false)

/-- 5.1.1 data model of a storage description resource, for a storage whose canonical URI is
`storage`:
* "id - REQUIRED. Its value MUST be the canonical URI of the storage";
* "type - REQUIRED. Its value MUST be a string that equals Storage or a set of strings that
  contains an item equal to Storage (case-sensitive)";
* "capability - OPTIONAL. Its value MUST be a set of capabilities";
* "service - REQUIRED. Its value MUST be a set of services ... The set MUST contain a service
  whose type equals StorageRoot" (also 5.1.4).
Conformance to the general CID data model [CID-1.0] is a parameter (`cidValid`). -/
def validStorageDescription (U : UriSyntax) (cidValid : Json → Bool) (storage : String)
    (d : Json) : Bool :=
  d.isObj && cidValid d &&
    (match d.get? "id" with
     | some (.str i) => U.isUri i && strEq i storage
     | _ => false) &&
    (match d.get? "type" with
     | some t => t.typeIs "Storage"
     | none => false) &&
    (match d.get? "capability" with
     | none => true
     | some (.arr cs) => cs.all (validCapability U)
     | some _ => false) &&
    (match d.get? "service" with
     | some (.arr ss) => ss.all (validService U) && ss.any (fun s => serviceHasType s "StorageRoot")
     | _ => false)

/-! ## Section 5.1.4: the StorageRoot service -/

/-- 5.1.4: "A storage description resource MUST contain a StorageRoot service whose
serviceEndpoint is the URI of the storage root container." -/
def hasStorageRootService (d : Json) (root : String) : Bool :=
  (servicesOfType d "StorageRoot").any (fun s => match s.getStr? "serviceEndpoint" with
    | some e => strEq e root
    | none => false)

/-- The storage root a client discovers from a description: the endpoint of the first
`StorageRoot` service. -/
def discoveredRoot (d : Json) : Option String :=
  match servicesOfType d "StorageRoot" with
  | s :: _ => s.getStr? "serviceEndpoint"
  | [] => none

/-! ## Section 5.1.5: serialisation -/

/-- 5.1.5: "The @context property MUST be an array starting with the URIs
https://www.w3.org/ns/cid/v1 and https://www.w3.org/ns/lws/v1." -/
def contextOk (d : Json) : Bool :=
  match d.get? "@context" with
  | some (.arr (.str a :: .str b :: _)) => strEq a cidContext && strEq b lwsProfile
  | _ => false

/-- 5.1.2 / 5.1.5 / 10.1: "A storage description MUST be serializable with the media type
application/cid". -/
def cidMediaType : String := "application/cid"

/-- A storage description document as served in `application/cid`: the 5.1.1 data model, the
5.1.4 root service for the storage root `root`, and the 5.1.5 `@context`. -/
def conformingStorageDescription (U : UriSyntax) (cidValid : Json → Bool)
    (storage root : String) (d : Json) : Bool :=
  validStorageDescription U cidValid storage d && hasStorageRootService d root && contextOk d

/-! ## Section 5.1.2: discovery link -/

/-- 5.1.2: the link relation `https://www.w3.org/ns/lws#storage`. -/
def storageRel : String := lws "storage"

/-! ## Section 5.1.3: the MoveResource capability -/

/-- 5.1.3 `MoveResource` capability properties: "appliesTo - OPTIONAL. If present, its value
MUST be a set of strings"; "preservesIdentifier - OPTIONAL. If present, its value MUST be a
boolean". -/
def validMoveResource (c : Json) : Bool :=
  (match c.get? "appliesTo" with
   | none => true
   | some v => v.isStrSet) &&
  (match c.get? "preservesIdentifier" with
   | none => true
   | some (.bool _) => true
   | some _ => false)

/-- 5.1.3: does the description describe "a capability whose type equals MoveResource"? -/
def describesMove (d : Json) : Bool := !(capabilitiesOfType d "MoveResource").isEmpty

/-- 5.1.3: "If the property is absent, the capability applies to data resources only."  The
types the (first) `MoveResource` capability applies to; several such capabilities are not
addressed by the document (Observation 3). -/
def moveAppliesTo (d : Json) : List String :=
  match capabilitiesOfType d "MoveResource" with
  | c :: _ => match c.get? "appliesTo" with
    | some v => v.strs
    | none => ["DataResource"]
  | [] => []

/-- 5.1.3 / 8.6: what a client may assume about identifier preservation: "If the property is
absent, clients MUST NOT assume that identifiers are preserved". -/
def clientMayAssumePreserved (d : Json) : Bool :=
  match capabilitiesOfType d "MoveResource" with
  | c :: _ => match c.get? "preservesIdentifier" with
    | some (.bool true) => true
    | _ => false
  | [] => false

/-- 5.1.3: "Clients MUST NOT assume that the up link is modifiable in the absence of this
capability": a client may assume that the up link of a resource of type `kind` is modifiable
only if the capability is described and applies to that type. -/
def clientMayAssumeMovable (d : Json) (kind : ResKind) : Bool :=
  describesMove d && strIn kind.name (moveAppliesTo d)

/-- What a server allows, for the move clauses of 5.1.3 and 8.6. -/
structure MoveSupport where
  /-- the server allows clients to change the up link of data resources -/
  dataResources : Bool
  /-- the server allows clients to change the up link of containers -/
  containers : Bool
  /-- the server preserves the identifier of a moved resource -/
  preservesId : Bool
  deriving Repr

/-- 5.1.3 / 8.1.1 / 8.6 / 14.3: a storage description is truthful about moves:
* "A storage that allows clients to change the up link ... MUST describe a capability whose
  type equals MoveResource" (5.1.3, 8.1.1, 8.6);
* "A server that does not allow it ... MUST NOT describe a MoveResource capability" (8.6);
* "Servers MAY support changing the up link of a container, and MUST indicate that they do so
  by including Container in the appliesTo property"; a server "that supports moving data
  resources but not containers ... MUST NOT include Container in the appliesTo property" (8.6);
* the capability, when present, is well formed (5.1.3).
A server that moves containers but not data resources is not addressed by the document; it
must still describe the capability. -/
def MoveCapabilityTruthful (m : MoveSupport) (d : Json) : Prop :=
  ((m.dataResources || m.containers) = true ↔ describesMove d = true) ∧
  (describesMove d = true → (m.containers = true ↔ strIn "Container" (moveAppliesTo d) = true)) ∧
  (capabilitiesOfType d "MoveResource").all validMoveResource = true

/-- The decidable form of `MoveCapabilityTruthful`. -/
def moveCapabilityTruthfulB (m : MoveSupport) (d : Json) : Bool :=
  ((m.dataResources || m.containers) == describesMove d) &&
  (!describesMove d || (m.containers == strIn "Container" (moveAppliesTo d))) &&
  (capabilitiesOfType d "MoveResource").all validMoveResource

theorem moveCapabilityTruthfulB_iff (m : MoveSupport) (d : Json) :
    moveCapabilityTruthfulB m d = true ↔ MoveCapabilityTruthful m d := by
  unfold moveCapabilityTruthfulB MoveCapabilityTruthful
  cases (m.dataResources || m.containers) <;> cases describesMove d <;>
    cases m.containers <;> cases strIn "Container" (moveAppliesTo d) <;>
    cases (capabilitiesOfType d "MoveResource").all validMoveResource <;> simp

/-! ## The document's Examples 1 to 3 (Section 5) -/

/-- The `@context` value of Examples 1 to 3. -/
def ctxCidLws : Json := .arr [.str cidContext, .str lwsProfile]

/-- The `StorageRoot` service of Examples 1 to 3. -/
def rootService : Json :=
  .obj [("type", .str "StorageRoot"), ("serviceEndpoint", .str "https://storage.example/root/")]

/-- Example 1: Minimum storage description resource. -/
def example1 : Json :=
  .obj [("@context", ctxCidLws), ("id", .str "https://storage.example/"),
    ("type", .str "Storage"), ("service", .arr [rootService])]

/-- Example 2: Storage description resource advertising that clients may move resources
between containers. -/
def example2 : Json :=
  .obj [("@context", ctxCidLws), ("id", .str "https://storage.example/"),
    ("type", .str "Storage"),
    ("capability", .arr [.obj [("type", .str "MoveResource"),
      ("appliesTo", .arr [.str "DataResource", .str "Container"]),
      ("preservesIdentifier", .bool true)]]),
    ("service", .arr [rootService])]

/-- Example 3: Storage description resource (with extension capabilities and services). -/
def example3 : Json :=
  .obj [("@context", ctxCidLws), ("id", .str "https://storage.example/"),
    ("type", .str "Storage"),
    ("capability", .arr [
      .obj [("type", .str "https://feature.example/PatchSupport"),
        ("format", .obj [("text/turtle", .arr [.str "application/sparql-update"]),
          ("application/n-triples", .arr [.str "application/sparql-update"]),
          ("application/linkset+json", .arr [.str "application/json-patch+json",
            .str "application/merge-patch+json"])])],
      .obj [("type", .str "https://feature.example/ResumableUploads")],
      .obj [("type", .str "https://feature.example/ContentNegotiation"),
        ("source", .str "application/ld+json"),
        ("target", .arr [.str "text/turtle", .str "application/n-triples"])],
      .obj [("type", .str "https://feature.example/ContentNegotiation"),
        ("source", .str "image/jpeg"), ("target", .arr [.str "image/png"])]]),
    ("service", .arr [rootService,
      .obj [("type", .str "NotificationService"),
        ("serviceEndpoint", .str "https://storage.example/notification/api"),
        ("subscriptionType", .arr [.str "WebhookSubscription"])],
      .obj [("type", .str "TypeIndexService"),
        ("serviceEndpoint", .str "https://storage.example/types/index")],
      .obj [("type", .str "TypeSearchService"),
        ("serviceEndpoint", .str "https://storage.example/types/search")],
      .obj [("type", .str "DataSharingService"),
        ("serviceEndpoint", .str "https://storage.example/sharing/api")]])]

/-- A CID validity stand-in that accepts every object (CID conformance is a parameter). -/
def anyCid : Json → Bool := Json.isObj

theorem example1_conforms : conformingStorageDescription toyUri anyCid
    "https://storage.example/" "https://storage.example/root/" example1 = true := by decide
theorem example2_conforms : conformingStorageDescription toyUri anyCid
    "https://storage.example/" "https://storage.example/root/" example2 = true := by decide
theorem example3_conforms : conformingStorageDescription toyUri anyCid
    "https://storage.example/" "https://storage.example/root/" example3 = true := by decide

theorem example1_root : discoveredRoot example1 = some "https://storage.example/root/" := by
  decide

/-- Example 1 describes no MoveResource capability, so a client MUST NOT assume the up link of
any resource is modifiable. -/
theorem example1_no_move : clientMayAssumeMovable example1 .dataResource = false := by decide

/-- Example 2: moving both kinds, identifiers preserved; it is truthful exactly for a server
that moves both kinds. -/
theorem example2_move :
    clientMayAssumeMovable example2 .container = true ∧
    clientMayAssumePreserved example2 = true ∧
    moveCapabilityTruthfulB ⟨true, true, true⟩ example2 = true ∧
    moveCapabilityTruthfulB ⟨true, false, true⟩ example2 = false := by decide

/-- 5.1.3 default: a MoveResource capability without `appliesTo` applies to data resources
only, and without `preservesIdentifier` no preservation may be assumed. -/
theorem move_defaults :
    let d : Json := .obj [("capability", .arr [.obj [("type", .str "MoveResource")]])]
    moveAppliesTo d = ["DataResource"] ∧ clientMayAssumeMovable d .container = false ∧
    clientMayAssumePreserved d = false := by decide

/-- 5.1.1: the type check is case-sensitive. -/
theorem type_case_sensitive :
    validStorageDescription toyUri anyCid "https://storage.example/"
      (example1.set "type" (.str "storage")) = false := by decide

/-- 5.1.5: a context array in the wrong order is rejected. -/
theorem context_order :
    contextOk (example1.set "@context" (.arr [.str lwsProfile, .str cidContext])) = false := by
  decide

end Owl2Verify.SemWeb.Full.Lws
