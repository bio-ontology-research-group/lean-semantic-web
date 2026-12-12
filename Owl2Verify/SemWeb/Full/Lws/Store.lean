import Owl2Verify.SemWeb.Full.Lws.Discovery
/-!
  Owl2Verify.SemWeb.Full.Lws.Store

  Linked Web Storage Protocol 1.0 (W3C Working Draft 03 December 2026), Sections 6 and 7:
  the state of a storage (resources, containment by `up` links and `items` lists, metadata
  links), the containment integrity conditions of 6.3, the container listing condition of
  6.5, the container representation of 7.1 (generation and validation), and the RDF reading of
  a container representation that 10.1.1 relies on (RDF isomorphism with other media types).

  Modelling notes.
  * A storage state lists its resources; each resource records its kind, its `up` link (its
    parent container), and, for containers, the `items` list the server maintains.  The
    document keeps both (6.2: "The containment relationship ... is expressed via the rel="up"
    link relation"; "A container's members are listed in its representation using the items
    property"), so both are state and their agreement is an integrity condition (`itemsAgree`).
  * Ancestor chains are computed with fuel equal to the number of resources; on a finite store
    a longer chain must repeat a resource, so this fuel finds every cycle (stated, not proved).
  * A representation's size is the number of characters of the stored content (the document
    says bytes; byte length of an encoding is not modelled).
  * The LWS JSON-LD context document (Section 11) is not part of the draft ("TODO"): the RDF
    reading `toTriples` follows the term mapping visible in the three tabs of 7.1.4.
-/

namespace Owl2Verify.SemWeb.Full.Lws

/-! ## Typed links (8.1.1 "Metadata Model") -/

/-- 8.1.1: "All metadata in LWS is expressed as a set of typed links originating from a
resource (the link context). Each link consists of: A link target ... A relation type ...
Optional target attributes". -/
structure Link where
  target : String
  rel : String
  attrs : List (String × String) := []
  deriving Repr, Inhabited

/-- Kernel-friendly equality of links (attributes compared in order). -/
def Link.beq (a b : Link) : Bool :=
  strEq a.target b.target && strEq a.rel b.rel &&
    a.attrs.length == b.attrs.length &&
    (a.attrs.zip b.attrs).all (fun p => strEq p.1.1 p.2.1 && strEq p.1.2 p.2.2)

/-- Links of relation `rel`. -/
def linksOf (ls : List Link) (rel : String) : List Link := ls.filter (fun l => strEq l.rel rel)

/-- Is there a link with relation `rel` and target `t`? -/
def hasLink (ls : List Link) (rel t : String) : Bool :=
  ls.any (fun l => strEq l.rel rel && strEq l.target t)

/-! ## Notification events recorded by the server (used by Section 9) -/

/-- An event on a resource, as the server records it for notifications (9.2.3 activity types
Create, Update, Delete, Move; `target` / `origin` as in 9.2.2). -/
structure Event where
  kind : String
  object : String
  objKind : ResKind
  target : Option String := none
  origin : Option String := none
  actor : Option Agent := none
  deriving Repr

/-! ## Storage state -/

/-- A Storage Resource held by the server (3 "Storage Resource", "container", "data
resource"). -/
structure Res where
  uri : String
  kind : ResKind
  /-- the target of the `up` link (6.2); `none` only for the storage root (3) -/
  parent : Option String
  /-- the `items` list a container's representation shows (6.2); empty for data resources -/
  items : List String := []
  /-- the stored content of a data resource -/
  content : String := ""
  /-- 7.1.3: "the media type with which a client most recently created or replaced the
  resource" -/
  format : String := ""
  /-- further media types the server can produce by content negotiation (7.1.3) -/
  altFormats : List String := []
  /-- 7.1.2: "additional user-defined types as URIs" -/
  userTypes : List String := []
  /-- user-managed metadata links (8.1.1 "Core Metadata" other than up / items, and
  "User-Defined") -/
  userLinks : List Link := []
  /-- 7.1.2 `modified`: "The date and time the resource was last modified" -/
  modified : String := ""
  /-- entity tag of the resource (8.3 "Responses MUST include an ETag header") -/
  etag : Nat := 0
  /-- entity tag of its linkset resource (8.1.1 "Managing Metadata") -/
  metaEtag : Nat := 0
  deriving Repr

/-- A storage (3 "storage — a set of hierarchically organized HTTP resources"), with the
bookkeeping the reference server needs. -/
structure Store where
  /-- the canonical URI of the storage (5.1.1 `id`) -/
  storage : String
  /-- the storage root (3 "storage root") -/
  root : String
  res : List Res
  /-- a clock used for `modified` and entity tags -/
  clock : Nat := 1
  /-- previous identifiers of moved resources and their new identifiers (8.6 "301 Moved
  Permanently") -/
  moved : List (String × String) := []
  /-- the event log for notifications (Section 9), most recent last -/
  events : List Event := []
  deriving Repr

/-- The resource with URI `u`. -/
def Store.find? (s : Store) (u : String) : Option Res := s.res.find? (fun r => strEq r.uri u)

/-- Is `u` a resource of the storage? -/
def Store.has (s : Store) (u : String) : Bool := (s.find? u).isSome

/-- Is `u` a container of the storage? -/
def Store.isContainer (s : Store) (u : String) : Bool :=
  match s.find? u with
  | some r => r.kind == .container
  | none => false

/-- The `items` of `u` (empty when `u` is not a container). -/
def Store.itemsOf (s : Store) (u : String) : List String :=
  match s.find? u with
  | some r => r.items
  | none => []

/-- The parent of `u`. -/
def Store.parentOf (s : Store) (u : String) : Option String := (s.find? u).bind (·.parent)

/-- Ancestors of `u` by following `up` links, with fuel. -/
def ancestorsF (rs : List Res) : Nat → String → List String
  | 0, _ => []
  | n + 1, u =>
    match (rs.find? (fun r => strEq r.uri u)).bind (·.parent) with
    | some p => p :: ancestorsF rs n p
    | none => []

/-- The ancestors of `u` (its parent, its parent's parent, ...). -/
def Store.ancestors (s : Store) (u : String) : List String := ancestorsF s.res s.res.length u

/-- Is `d` (directly or indirectly) contained in `a`? (9.3.2 "transitively contained"; 8.6
"one of its own descendants") -/
def Store.isDescendant (s : Store) (d a : String) : Bool := strIn a (s.ancestors d)

/-- All resources transitively contained in `a`. -/
def Store.descendants (s : Store) (a : String) : List String :=
  (s.res.filter (fun r => s.isDescendant r.uri a)).map (·.uri)

/-! ## Section 6.3: containment integrity -/

/-- URIs are unique (6.4 "Resources are identified by URIs"). -/
def uniqueUris (s : Store) : Bool :=
  (s.res.map (·.uri)).zipIdx.all (fun (u, i) =>
    ((s.res.map (·.uri)).drop (i + 1)).all (fun v => !strEq u v))

/-- 3 / 6.1: "Every LWS storage has a storage root"; "The storage root is the only Storage
Resource that does not have a parent"; it is a container. -/
def rootOk (s : Store) : Bool :=
  (match s.find? s.root with
   | some r => r.kind == .container && r.parent.isNone
   | none => false) &&
  s.res.all (fun r => strEq r.uri s.root || r.parent.isSome)

/-- 6.2: the `up` links and the `items` lists agree: every item of a container has that
container as parent, every resource with a parent is an item of it and its parent is a
container, and data resources list no items. -/
def itemsAgree (s : Store) : Bool :=
  s.res.all (fun c =>
    c.items.all (fun u => match s.find? u with
      | some r => r.parent == some c.uri
      | none => false) &&
    (c.kind == .container || c.items.isEmpty)) &&
  s.res.all (fun r => match r.parent with
    | some p => s.isContainer p && strIn r.uri (s.itemsOf p)
    | none => true)

/-- 6.3 "No orphans: Every non-root resource MUST be reachable from the storage root through
the containment hierarchy." -/
def noOrphans (s : Store) : Bool :=
  s.res.all (fun r => strEq r.uri s.root || strIn s.root (s.ancestors r.uri))

/-- 6.3 "No cycles: A container MUST NOT directly or indirectly contain itself." -/
def noCycles (s : Store) : Bool := s.res.all (fun r => !strIn r.uri (s.ancestors r.uri))

/-- 6.3 "The server MUST maintain containment integrity at all times": the state conditions
(the transition conditions Creation / Deletion / Move are clauses on operations, see
`Lws.Clauses`). -/
def containmentIntegrity (s : Store) : Bool :=
  uniqueUris s && rootOk s && itemsAgree s && noOrphans s && noCycles s

/-- 6.3, as a proposition. -/
def ContainmentIntegrity (s : Store) : Prop := containmentIntegrity s = true

/-! ## Section 6.5: container membership and authorization -/

/-- 6.5: "If a client has read access to a container, the container representation MUST
include the identifiers for all resources contained in that container to which the client has
access. It MAY also contain the identifiers for resources contained in that container to which
the client does not have access."  `listed` are the identifiers of the representation (all
pages together). -/
def ListingOk (s : Store) (canRead : String → Bool) (c : String) (listed : List String) :
    Prop :=
  (∀ u, strIn u (s.itemsOf c) = true → canRead u = true → strIn u listed = true) ∧
  (∀ u, strIn u listed = true → strIn u (s.itemsOf c) = true)

/-- The decidable form of `ListingOk`. -/
def listingOkB (s : Store) (canRead : String → Bool) (c : String) (listed : List String) :
    Bool :=
  (s.itemsOf c).all (fun u => !canRead u || strIn u listed) &&
  listed.all (fun u => strIn u (s.itemsOf c))

theorem strEq_iff (a b : String) : strEq a b = true ↔ a = b := by
  unfold strEq
  constructor
  · intro h; exact String.toList_inj.mp (by simpa using h)
  · intro h; subst h; simp

theorem strIn_iff (a : String) (l : List String) : strIn a l = true ↔ a ∈ l := by
  induction l with
  | nil => simp [strIn]
  | cons b bs ih => simp [strIn, Bool.or_eq_true, ih, strEq_iff]

theorem listingOkB_iff (s : Store) (canRead : String → Bool) (c : String)
    (listed : List String) :
    listingOkB s canRead c listed = true ↔ ListingOk s canRead c listed := by
  unfold listingOkB ListingOk
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', strIn_iff]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun u hu hr => ?_, fun u hu => h2 u hu⟩
    rcases h1 u hu with h | h
    · simp [hr] at h
    · exact h
  · intro ⟨h1, h2⟩
    refine ⟨fun u hu => ?_, fun u hu => h2 u hu⟩
    cases hr : canRead u
    · exact Or.inl rfl
    · exact Or.inr (h1 u hu hr)

/-! ## Section 7.1: container representation -/

/-- 7.1.2 `type` of a contained resource description: the kind name, or an array of the kind
name and the user-defined types ("e.g., ["DataResource", "http://example.org/customType"]"). -/
def typeJson (r : Res) : Json :=
  if r.userTypes.isEmpty then .str r.kind.name
  else .arr (.str r.kind.name :: r.userTypes.map Json.str)

/-- 7.1.3: a representation description `{"format": ..., "size": ...}`. -/
def reprJson (fmt : String) (size : Nat) : Json :=
  .obj [("format", .str fmt), ("size", .num size)]

/-- 7.1.3: the representations of a data resource the server describes: first the media type
of the most recent create / replace, then the others it can produce.  The size of the other
representations is not known to the model; the stored size is reported for all of them. -/
def reprsJson (r : Res) : Json :=
  .arr ((r.format :: r.altFormats).map (fun f => reprJson f r.content.length))

/-- 7.1.2: "Each entry in the items array describes a resource contained in the container"
(member order as in 7.1.4: type, id, representations, modified). -/
def describe (r : Res) : Json :=
  match r.kind with
  | .dataResource =>
    .obj [("type", typeJson r), ("id", .str r.uri), ("representations", reprsJson r),
      ("modified", .str r.modified)]
  | .container =>
    .obj [("type", typeJson r), ("id", .str r.uri), ("modified", .str r.modified)]

/-- 7.1.1 / 10.1.3.1: a container representation for container `c` showing the resources
`page` with `total` resources disclosed in all ("When the container listing is paginated,
items contains only the current page"; "The composite resource's id, type, and totalItems
properties reflect the full membership"). -/
def containerRepPage (s : Store) (c : String) (total : Nat) (page : List String) : Json :=
  .obj [("@context", .str lwsProfile), ("id", .str c), ("type", .str "Container"),
    ("totalItems", .num total),
    ("items", .arr (page.filterMap (fun u => (s.find? u).map describe)))]

/-- A full (unpaginated) container representation listing `visible`. -/
def containerRep (s : Store) (c : String) (visible : List String) : Json :=
  containerRepPage s c visible.length visible

/-- 7.1.3: "A representation description MUST include: format: The media type"; "SHOULD
include: size ... expressed as an integer" (`strict` adds the SHOULD). -/
def validReprDescription (strict : Bool) (j : Json) : Bool :=
  j.isObj && (match j.get? "format" with | some (.str _) => true | _ => false) &&
    (!strict || match j.get? "size" with | some (.num n) => decide (0 ≤ n) | _ => false)

/-- 7.1.2: "A contained resource description MUST include: id: The URI of the contained
resource. type: ... MUST be "DataResource" or "Container", or an array containing at least one
of these two strings"; "The description of a data resource MUST also include: representations:
An array of one or more representation descriptions"; "SHOULD include: modified" (`strict` adds
the SHOULDs).  A description is that of a data resource when its type names DataResource. -/
def validContainedDescription (U : UriSyntax) (strict : Bool) (j : Json) : Bool :=
  j.isObj &&
    (match j.get? "id" with | some (.str u) => U.isUriRef u | _ => false) &&
    (match j.get? "type" with
     | some t => (t.isStr || t.isStrSet) && (t.typeIs "DataResource" || t.typeIs "Container")
     | none => false) &&
    (match j.get? "type" with
     | some t =>
       !t.typeIs "DataResource" ||
         (match j.get? "representations" with
          | some (.arr (x :: xs)) => (x :: xs).all (validReprDescription strict)
          | _ => false)
     | none => true) &&
    (!strict || match j.get? "modified" with | some (.str _) => true | _ => false)

/-- 7.1.1: "A container representation MUST include the following properties: id: The URI of
the container. type: The value "Container". totalItems: An integer ... items: An array of
contained resource descriptions ... If the container is empty, this MUST be an empty array." -/
def validContainerRep (U : UriSyntax) (strict : Bool) (j : Json) : Bool :=
  j.isObj &&
    (match j.get? "id" with | some (.str u) => U.isUriRef u | _ => false) &&
    (match j.get? "type" with | some (.str t) => strEq t "Container" | _ => false) &&
    (match j.get? "totalItems" with | some (.num n) => decide (0 ≤ n) | _ => false) &&
    (match j.get? "items" with
     | some (.arr xs) => xs.all (validContainedDescription U strict)
     | _ => false)

/-- 7.1.1: "totalItems: An integer indicating the total number of resources contained in the
container which can be disclosed to the client. This count SHOULD be accurate but MAY be
approximate": accuracy, for the set of disclosable resources. -/
def totalItemsAccurate (j : Json) (disclosable : List String) : Bool :=
  match j.get? "totalItems" with
  | some (.num n) => n == (disclosable.length : Int)
  | _ => false

/-- 7.1.3: "The array MUST describe the representation in the media type with which a client
most recently created or replaced the resource". -/
def reprIncludesLast (r : Res) (descr : Json) : Bool :=
  (descr.getArr "representations").any (fun x => match x.getStr? "format" with
    | some f => strEq f r.format
    | none => false)

/-! ## The RDF reading of an LWS-profile representation (7.1.4 tabs, 10.1.1) -/

/-- An RDF term. -/
inductive Term where
  | iri (s : String)
  | lit (lex : String) (dt : String)
  | bnode (s : String)
  deriving Repr, Inhabited

/-- Kernel-friendly equality of terms. -/
def Term.beq : Term → Term → Bool
  | .iri a, .iri b => strEq a b
  | .lit a d, .lit b e => strEq a b && strEq d e
  | .bnode a, .bnode b => strEq a b
  | _, _ => false

/-- An RDF triple. -/
structure Triple where
  s : Term
  p : String
  o : Term
  deriving Repr, Inhabited

/-- Kernel-friendly equality of triples. -/
def Triple.beq (a b : Triple) : Bool := a.s.beq b.s && strEq a.p b.p && a.o.beq b.o

/-- Set inclusion of graphs (lists of triples). -/
def graphSub (g h : List Triple) : Bool := g.all (fun t => h.any (fun u => t.beq u))

/-- Set equality of graphs. -/
def graphEqv (g h : List Triple) : Bool := graphSub g h && graphSub h g

/-- Rename blank nodes by a finite map (unmapped names are kept). -/
def renameB (m : List (String × String)) : Term → Term
  | .bnode b => match m.find? (fun p => strEq p.1 b) with
    | some (_, c) => .bnode c
    | none => .bnode b
  | t => t

/-- RDF isomorphism with a given blank node bijection `m` (RDF Concepts: graphs are isomorphic
when a bijection between their blank nodes maps one onto the other).  The bijection is a
witness supplied by the caller; it must be injective, which `isomorphicVia` also checks. -/
def isomorphicVia (m : List (String × String)) (g h : List Triple) : Bool :=
  (m.map (·.2)).zipIdx.all (fun (u, i) => ((m.map (·.2)).drop (i + 1)).all (fun v => !strEq u v)) &&
  graphEqv (g.map (fun t => ⟨renameB m t.s, t.p, renameB m t.o⟩)) h

/-- XSD datatype IRIs used by the 7.1.4 tabs. -/
def xsd (n : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ n
/-- `rdf:type`. -/
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
/-- `dcterms:` terms. -/
def dcterms (n : String) : String := "http://purl.org/dc/terms/" ++ n
/-- `schema:size`. -/
def schemaSize : String := "http://schema.org/size"

/-- The LWS context maps the type names of the document to LWS IRIs; other type values are
URIs and stay as they are (7.1.4: `"Container"` becomes `lws:Container`,
`"http://example.org/customType"` stays). -/
def typeTerm (t : String) : Term :=
  if strIn t ["Container", "DataResource", "Storage", "StorageResource"] then .iri (lws t)
  else .iri t

/-- Triples of a representation description (blank node `b`). -/
def reprTriples (b : String) (x : Json) : List Triple :=
  (match x.getStr? "format" with
   | some f => [⟨.bnode b, dcterms "format", .lit f (xsd "string")⟩]
   | none => []) ++
  (match x.get? "size" with
   | some (.num n) => [⟨.bnode b, schemaSize, .lit (toString n) (xsd "long")⟩]
   | _ => [])

/-- Triples of a contained resource description; blank nodes are named `b<i>.<k>`. -/
def itemTriples (U : UriSyntax) (base : String) (i : Nat) (x : Json) : List Triple :=
  match x.getStr? "id" with
  | none => []
  | some id =>
    let S : Term := .iri (U.resolve base id)
    ((match x.get? "type" with | some t => t.strs | none => []).map
        (fun t => (⟨S, rdfType, typeTerm t⟩ : Triple))) ++
    ((x.getArr "representations").zipIdx.flatMap (fun (r, k) =>
        let b := "b" ++ toString i ++ "." ++ toString k
        (⟨S, lws "representations", .bnode b⟩ : Triple) :: reprTriples b r)) ++
    (match x.getStr? "modified" with
     | some m => [⟨S, dcterms "modified", .lit m (xsd "dateTime")⟩]
     | none => [])

/-- 10.1.1 / 7.1.4: the RDF that a container representation in the LWS profile encodes, with
relative references resolved against `base`. -/
def toTriples (U : UriSyntax) (base : String) (j : Json) : List Triple :=
  match j.getStr? "id" with
  | none => []
  | some id =>
    let S : Term := .iri (U.resolve base id)
    ((match j.get? "type" with | some t => t.strs | none => []).map
        (fun t => (⟨S, rdfType, typeTerm t⟩ : Triple))) ++
    (match j.get? "totalItems" with
     | some (.num n) => [⟨S, lws "totalItems", .lit (toString n) (xsd "integer")⟩]
     | _ => []) ++
    ((j.getArr "items").zipIdx.flatMap (fun (x, i) =>
      (match x.getStr? "id" with
       | some u => [(⟨S, lws "items", .iri (U.resolve base u)⟩ : Triple)]
       | none => []) ++ itemTriples U base i x))

end Owl2Verify.SemWeb.Full.Lws
