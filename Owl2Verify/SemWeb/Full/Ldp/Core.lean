/-!
  Owl2Verify.SemWeb.Full.Ldp.Core

  Linked Data Platform 1.0 (W3C Recommendation, 26 February 2015), Sections 2-3, 7:
  the terms of the document as Lean definitions on a local RDF graph model and a minimal HTTP
  request/response model (no import of any other module of the library), the LDP vocabulary
  IRIs, the interaction models (the class hierarchy of Fig. 2 and Fig. 3, prose reading), the
  container configuration read from a container's triples (5.4.1.3 to 5.5.1.2), and the
  syntax of the `Prefer` request header preferences (7.2.2).

  Modelling notes.
  * RDF graphs are lists of triples read as sets (membership is the only observation).
  * HTTP is a record model: a request carries the parsed pieces the clauses speak about
    (method, URI, Accept ranges, Content-Type, `Link` headers, `Slug`, `If-Match`, `Prefer`,
    an entity that is an RDF graph with relative references, or opaque bytes).  Turtle and
    JSON-LD parsing and serialisation, URI resolution (RFC 3987) and the HTTP/1.1 protocol
    itself are parameters (see `Ldp.Server.Policy`).
-/

namespace Owl2Verify.SemWeb.Full.Ldp

/-! ## RDF terms and graphs (local model) -/

/-- An RDF term (IRI, literal, or blank node); no datatypes are needed by the clauses. -/
inductive Term where
  | iri (s : String)
  | lit (s : String)
  | bnode (s : String)
  deriving DecidableEq, Repr

/-- An RDF triple (generalised: any term in subject and object position). -/
structure Triple where
  s : Term
  p : String
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph, read as a set of triples. -/
abbrev Graph := List Triple

/-- Shorthand for a triple of three IRIs. -/
def tri (a p b : String) : Triple := ⟨.iri a, p, .iri b⟩

/-- Decidable set inclusion of graphs. -/
def Graph.subB (g h : Graph) : Bool := g.all (fun t => decide (t ∈ h))

/-- Decidable equality of graphs as sets. -/
def Graph.eqvB (g h : Graph) : Bool := g.subB h && h.subB g

/-- The objects of the triples with subject `s` and predicate `p`. -/
def objs (g : Graph) (s p : String) : List Term :=
  (g.filter (fun t => decide (t.s = .iri s ∧ t.p = p))).map (·.o)

/-! ## Section 2.1: the LDP namespace and vocabulary IRIs -/

/-- 2.1: "The namespace for LDP is http://www.w3.org/ns/ldp#." -/
def ns : String := "http://www.w3.org/ns/ldp#"

/-- The IRI of a term of the LDP namespace. -/
def ldp (n : String) : String := ns ++ n

/-! IRIs of the LDP terms the document uses (Sections 4, 5, 7). -/
namespace V
def Resource : String := ldp "Resource"
def RDFSource : String := ldp "RDFSource"
def NonRDFSource : String := ldp "NonRDFSource"
def Container : String := ldp "Container"
def BasicContainer : String := ldp "BasicContainer"
def DirectContainer : String := ldp "DirectContainer"
def IndirectContainer : String := ldp "IndirectContainer"
def contains : String := ldp "contains"
def member : String := ldp "member"
def membershipResource : String := ldp "membershipResource"
def hasMemberRelation : String := ldp "hasMemberRelation"
def isMemberOfRelation : String := ldp "isMemberOfRelation"
def insertedContentRelation : String := ldp "insertedContentRelation"
def MemberSubject : String := ldp "MemberSubject"
def constrainedBy : String := ldp "constrainedBy"
def PreferContainment : String := ldp "PreferContainment"
def PreferMembership : String := ldp "PreferMembership"
def PreferMinimalContainer : String := ldp "PreferMinimalContainer"
def PreferEmptyContainer : String := ldp "PreferEmptyContainer"
/-- `rdf:type`. -/
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
/-- `rdf:Bag`, `rdf:Seq`, `rdf:List` (5.2.1.3). -/
def rdfBag : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#Bag"
def rdfSeq : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#Seq"
def rdfList : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#List"
end V

/-! ## Interaction models and the class hierarchy (Fig. 2, Fig. 3, 4.x, 5.x) -/

/-- The LDP classes that can be named in a `Link: rel="type"` header (4.2.1.4, 4.4.1.2,
5.2.1.4, 5.2.3.4). -/
inductive LdpClass where
  | resource | rdfSource | nonRdfSource | container | basic | direct | indirect
  deriving DecidableEq, Repr

/-- The IRI of an LDP class. -/
def LdpClass.iri : LdpClass → String
  | .resource => V.Resource
  | .rdfSource => V.RDFSource
  | .nonRdfSource => V.NonRDFSource
  | .container => V.Container
  | .basic => V.BasicContainer
  | .direct => V.DirectContainer
  | .indirect => V.IndirectContainer

/-- Recognise an LDP class IRI. -/
def LdpClass.ofIri (s : String) : Option LdpClass :=
  [LdpClass.resource, .rdfSource, .nonRdfSource, .container, .basic, .direct, .indirect].find?
    (fun c => decide (c.iri = s))

/-- The immediate "MUST also be a conforming ..." relation of the clauses: 4.3.1.1 (RS is a
conforming Resource), 4.4.1.1 (NR), 5.2.1.1 (LDPC is a conforming RS), 5.3.1.1 and 5.4.1.1
(BC, DC are conforming LDPCs), 5.5.1.1 (IC is a conforming DC).  This is behavioural
conformance (which clauses a resource must follow), used for honouring requested interaction
models (5.2.3.4); it is NOT the `rdf:type` inference the clauses allow clients to draw, which
is `LdpClass.inferable` (for the Indirect Container only `ldp:Container`), and which the
vocabulary's `rdfs:subClassOf` matches (`vocabulary_matches_inferences`). -/
def LdpClass.parent : LdpClass → Option LdpClass
  | .resource => none
  | .rdfSource => some .resource
  | .nonRdfSource => some .resource
  | .container => some .rdfSource
  | .basic => some .container
  | .direct => some .container
  | .indirect => some .direct

/-- Reflexive-transitive subclass test (the hierarchy has depth at most 5; fuel 5). -/
def LdpClass.isAAux : Nat → LdpClass → LdpClass → Bool
  | 0, a, b => decide (a = b)
  | n + 1, a, b => decide (a = b) || (match a.parent with
      | some p => LdpClass.isAAux n p b
      | none => false)

/-- `a` is `b` or a subclass of `b` (prose hierarchy). -/
def LdpClass.isA (a b : LdpClass) : Bool := LdpClass.isAAux 6 a b

/-- The `rdf:type` triple LDP clients MAY infer for a resource of this class, without its
materialisation in the representation: 4.3.1.1 (an LDP-RS: `ldp:Resource`), 5.2.1.1 (an
LDPC: `ldp:RDFSource`), 5.3.1.1, 5.4.1.1 and 5.5.1.1 (Basic, Direct and Indirect Containers:
`ldp:Container`).  4.4.1.1 grants no inference for an LDP-NR. -/
def LdpClass.inferable : LdpClass → Option LdpClass
  | .resource => none
  | .rdfSource => some .resource
  | .nonRdfSource => none
  | .container => some .rdfSource
  | .basic => some .container
  | .direct => some .container
  | .indirect => some .container

/-! ## Section 2: Link, Client, Server (the terms) -/

/-- Section 2, "Link": "A relationship between two resources when one resource
(representation) refers to the other resource by means of a URI": the representation `g`
(of some resource) links to the resource `b` when one of its triples names `b` as subject or
object (an RDF representation refers to resources only through its terms). -/
def LinksTo (g : Graph) (b : String) : Prop :=
  ∃ t ∈ g, t.s = .iri b ∨ t.o = .iri b

instance (g : Graph) (b : String) : Decidable (LinksTo g b) := by
  unfold LinksTo; exact inferInstance

/-- The interaction model of a hosted resource: the most specific LDP type it is served as
(5.2.3.4: "the interaction model of a resource is fixed when the resource is created"). -/
inductive Model where
  | rdfSource | nonRdfSource | basic | direct | indirect
  deriving DecidableEq, Repr

/-- The most specific class of a model. -/
def Model.cls : Model → LdpClass
  | .rdfSource => .rdfSource
  | .nonRdfSource => .nonRdfSource
  | .basic => .basic
  | .direct => .direct
  | .indirect => .indirect

/-- LDPCs: the three container models. -/
def Model.isContainer : Model → Bool
  | .basic | .direct | .indirect => true
  | _ => false

/-- LDP-RS (RDF sources, including containers). -/
def Model.isRS : Model → Bool
  | .nonRdfSource => false
  | _ => true

/-- The classes a resource of this model is an instance of (type closure). -/
def Model.classes (m : Model) : List LdpClass :=
  [LdpClass.resource, .rdfSource, .nonRdfSource, .container, .basic, .direct, .indirect].filter
    (fun c => m.cls.isA c)

/-- The classes whose `Link: rel="type"` headers a response must / may carry:
`ldp:Resource` always (4.2.1.4), plus the most specific type of the model (5.2.1.4 for
containers, 4.4.1.2 MAY for LDP-NR, informative Examples 2, 4 for RS). -/
def Model.typeLinks (m : Model) : List String :=
  [V.Resource, m.cls.iri]

/-- The model a class selects for a created resource: for an RDF entity (`rdfBody`) the
LDP-RS models (`ldp:Resource` and `ldp:RDFSource` give an RDF source, `ldp:Container` a Basic
Container), for a non-RDF entity only `ldp:Resource` and `ldp:NonRDFSource`. -/
def LdpClass.toModel (rdfBody : Bool) : LdpClass → Option Model
  | .resource => some (if rdfBody then .rdfSource else .nonRdfSource)
  | .rdfSource => if rdfBody then some .rdfSource else none
  | .nonRdfSource => if rdfBody then none else some .nonRdfSource
  | .container => if rdfBody then some .basic else none
  | .basic => if rdfBody then some .basic else none
  | .direct => if rdfBody then some .direct else none
  | .indirect => if rdfBody then some .indirect else none

/-- 5.2.3.4: from the set of requested types, the interaction model the server must honour:
the requested class that is a subclass of all other requested ones.  `none` if the requested
interaction models are incoherent (cannot all be honoured). `rdfBody` says whether the
created resource is created from an RDF representation. -/
def resolveModel (reqs : List LdpClass) (rdfBody : Bool) : Option Model :=
  match reqs with
  | [] => some (if rdfBody then .rdfSource else .nonRdfSource)
  | _ =>
    match reqs.find? (fun m => reqs.all (fun x => m.isA x)) with
    | none => none
    | some m => m.toModel rdfBody

/-! ## HTTP (minimal model) -/

/-- HTTP methods with LDP clauses. -/
inductive Method where
  | GET | HEAD | OPTIONS | POST | PUT | PATCH | DELETE
  deriving DecidableEq, Repr

/-- A media type `type/subtype`. -/
structure MediaType where
  type : String
  sub : String
  deriving DecidableEq, Repr

/-- `text/turtle`. -/
def turtle : MediaType := ⟨"text", "turtle"⟩
/-- `application/ld+json`. -/
def jsonld : MediaType := ⟨"application", "ld+json"⟩

/-- A media range of an `Accept` header with its quality value in thousandths. -/
structure Range where
  type : String
  sub : String
  q : Nat := 1000
  deriving DecidableEq, Repr

/-- Does the range cover the media type (`*` wildcards)? -/
def Range.covers (r : Range) (m : MediaType) : Bool :=
  (decide (r.type = "*") || decide (r.type = m.type)) &&
  (decide (r.sub = "*") || decide (r.sub = m.sub))

/-- Specificity of a range (RFC 7231 5.3.2: more specific ranges override). -/
def Range.spec (r : Range) : Nat :=
  (if r.type = "*" then 0 else 1) + (if r.sub = "*" then 0 else 1)

/-- The quality an `Accept` header assigns to a media type (most specific covering range;
0 if none covers it). -/
def qOf (acc : List Range) (m : MediaType) : Nat :=
  match acc.filter (fun r => r.covers m) with
  | [] => 0
  | r :: rs => (rs.foldl (fun b x => if x.spec > b.spec then x else b) r).q

/-- An HTTP `Link` header value: target, relation type, optional context URI. -/
structure Link where
  target : String
  rel : String
  context : Option String := none
  deriving DecidableEq, Repr

/-! ## Request entities -/

/-- A relative reference in a request entity (the null relative URI, a fragment-only
reference, or another reference taken as already resolved). -/
inductive Ref where
  | null
  | frag (f : String)
  | other (r : String)
  deriving DecidableEq, Repr

/-- A term of an RDF entity as sent by a client, before resolution against a base. -/
inductive RTerm where
  | abs (t : Term)
  | rel (r : Ref)
  deriving DecidableEq, Repr

/-- A triple of a client-sent RDF entity (predicates are absolute). -/
structure RTriple where
  s : RTerm
  p : String
  o : RTerm
  deriving DecidableEq, Repr

/-- A request entity. -/
inductive Body where
  | none
  | rdf (g : List RTriple)
  | raw (data : String)
  deriving DecidableEq, Repr

/-! ## Section 7.2: preferences on the `Prefer` request header -/

/-- The parsed LDP preferences of a `Prefer: return=representation; include=..; omit=..`
header (7.2.2.1, 7.2.2.2). -/
structure Hints where
  retRep : Bool := true
  inc : Option (List String) := none
  exc : Option (List String) := none
  deriving DecidableEq, Repr

/-- WSP of RFC 5234: space or horizontal tab. -/
def isWsp (c : Char) : Bool := decide (c = ' ') || decide (c = '\t')

/-- Drop leading WSP. -/
def dropWsp : List Char → List Char
  | c :: cs => if isWsp c then dropWsp cs else c :: cs
  | [] => []

/-- Trim WSP at both ends. -/
def trimWsp (cs : List Char) : List Char := (dropWsp (dropWsp cs.reverse).reverse)

/-- Split into maximal runs of non-WSP characters. -/
def tokens (cs : List Char) : List (List Char) :=
  let r := cs.foldl (fun (st : List Char × List (List Char)) c =>
    if isWsp c then (if st.1 = [] then ([], st.2) else ([], st.2 ++ [st.1]))
    else (st.1 ++ [c], st.2)) ([], [])
  if r.1 = [] then r.2 else r.2 ++ [r.1]

/-- Remove a literal prefix. -/
def stripPre : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | a :: as, b :: bs => if a = b then stripPre as bs else none
  | _ :: _, [] => none

/-- A simple absolute-URI test (parameter of the grammar; RFC 3986 is delegated): a non-empty
scheme of letters, digits, `+ - .`, then `:`, and no WSP or double quote. -/
def simpleUri (cs : List Char) : Bool :=
  match cs.splitAt (cs.findIdx (fun c => decide (c = ':'))) with
  | (sch, ':' :: rest) =>
      !sch.isEmpty && sch.all (fun c => c.isAlphanum || c == '+' || c == '-' || c == '.')
      && !rest.isEmpty && rest.all (fun c => !isWsp c && c != '"')
  | _ => false

/-- DQUOTE-delimited string without inner DQUOTE. -/
def parseQuoted : List Char → Option (List Char)
  | '"' :: rest =>
    match rest.reverse with
    | '"' :: r => if '"' ∈ r then none else some r.reverse
    | _ => none
  | _ => none

/-- 7.2.2.1: `ldp-uri-list = DQUOTE *WSP URI *[ 1*WSP URI ] *WSP DQUOTE`, as the list of URIs. -/
def parseUriList (uriOk : List Char → Bool) (cs : List Char) : Option (List String) :=
  match parseQuoted cs with
  | none => none
  | some inner =>
    let ts := tokens inner
    if !ts.isEmpty && ts.all uriOk then some (ts.map String.ofList) else none

/-- 7.2.2.1 / 7.2.2.2: `include-parameter = "include" *WSP "=" *WSP ldp-uri-list`, and the
same with `omit`; the first argument is the parameter name. -/
def parseParam (name : String) (uriOk : List Char → Bool) (cs : List Char) :
    Option (List String) :=
  match stripPre name.toList cs with
  | none => none
  | some rest =>
    match dropWsp rest with
    | '=' :: r => parseUriList uriOk (dropWsp r)
    | _ => none

/-- Split at `;` outside double quotes. -/
def splitSemi (cs : List Char) : List (List Char) :=
  let r := cs.foldl (fun (st : Bool × List Char × List (List Char)) c =>
    if c = '"' then (!st.1, st.2.1 ++ [c], st.2.2)
    else if c = ';' ∧ st.1 = false then (st.1, [], st.2.2 ++ [st.2.1])
    else (st.1, st.2.1 ++ [c], st.2.2)) (false, [], [])
  r.2.2 ++ [r.2.1]

/-- Parse a `Prefer` header value `return=representation; include="..."; omit="..."`
(7.2.1, 7.2.2): other preferences and unparsable parameters are ignored, as RFC 7240
prescribes for unknown preference parameters. -/
def parseHints (uriOk : List Char → Bool) (cs : List Char) : Option Hints :=
  let ps := (splitSemi cs).map trimWsp
  match ps with
  | first :: rest =>
    if first = "return=representation".toList then
      some (rest.foldl (fun h p =>
        match parseParam "include" uriOk p, parseParam "omit" uriOk p with
        | some l, _ => { h with inc := some l }
        | none, some l => { h with exc := some l }
        | none, none => h) {})
    else none
  | [] => none

/-- 7.2.2.4: the three portions of an LDPC's triples that the defined URIs identify
(`ldp:PreferEmptyContainer` is the deprecated equivalent of `PreferMinimalContainer`). -/
inductive Portion where
  | containment | membership | minimal
  deriving DecidableEq, Repr

/-- 7.2.2.4: the portion a URI identifies; other URIs have no meaning. -/
def Portion.ofIri (s : String) : Option Portion :=
  if s = V.PreferContainment then some .containment
  else if s = V.PreferMembership then some .membership
  else if s = V.PreferMinimalContainer ∨ s = V.PreferEmptyContainer then some .minimal
  else none

end Owl2Verify.SemWeb.Full.Ldp
