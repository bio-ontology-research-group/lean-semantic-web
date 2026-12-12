/-!
  Owl2Verify.SemWeb.Full.SolidAuth.Rdf

  Access Control Policy (ACP), Version 0.9.0 (W3C Solid Community Group, Editor's Draft
  published 2022-05-18), Solid-OIDC Version 0.1.0 (Solid Community Group, 2022-03-28) and
  WebID 1.0 (WebID Community Group, Draft Community Group Report, 05 March 2014): the shared
  RDF layer.

  * a local RDF term / triple / graph model (no import of any other module of the library;
    written afresh in the style of `SolidWac.Rdf`, nothing imported from it);
  * the namespace table of ACP 1.2 and the prefixes used by Solid-OIDC and WebID;
  * the ACP ontology (ACP 1.6, `http://www.w3.org/ns/solid/acp#`, Turtle as served with
    `Accept: text/turtle`, `dc:issued "2022-05-18"`): every class, property and named
    individual as data, its RDF graph, and the integrity conditions stated in the ontology's
    comments as decidable checks.
-/

namespace Owl2Verify.SemWeb.Full.SolidAuth

/-! ## RDF terms, triples, graphs (ACP 1.1: "as defined in RDF 1.1 Concepts") -/

/-- ACP 1.1 "IRI", "literal", "blank node", "term".  Literals carry their lexical form and an
optional datatype or language tag string; "literal term equality" is structural equality of
the three components, and "IRI equality" is string equality (both by `DecidableEq`). -/
inductive Term where
  | iri (s : String)
  | lit (lex : String) (dtOrLang : String := "")
  | bnode (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- An RDF triple (ACP 1.1 "graph" is a set of these). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr, Inhabited

/-- ACP 1.1 "graph": an RDF graph, a list read as a set (membership is the only observation). -/
abbrev Graph := List Triple

/-- Shorthand for a triple of IRIs. -/
def tri (a p b : String) : Triple := ⟨.iri a, .iri p, .iri b⟩

/-- The objects of the triples with subject `s` and predicate IRI `p`. -/
def objs (g : Graph) (s : Term) (p : String) : List Term :=
  (g.filter (fun t => decide (t.s = s ∧ t.p = .iri p))).map (·.o)

/-- The subjects of the triples with predicate IRI `p` and object `o`. -/
def subjs (g : Graph) (p : String) (o : Term) : List Term :=
  (g.filter (fun t => decide (t.p = .iri p ∧ t.o = o))).map (·.s)

/-- Remove duplicates, keeping first occurrences. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

theorem mem_dedup {α : Type} [DecidableEq α] (a : α) : ∀ l : List α, a ∈ dedup l ↔ a ∈ l
  | [] => by simp [dedup]
  | b :: bs => by
    unfold dedup
    by_cases h : b ∈ bs
    · simp only [h, ite_true, mem_dedup a bs, List.mem_cons]
      constructor
      · intro x; exact Or.inr x
      · intro x; cases x with
        | inl e => subst e; exact h
        | inr x => exact x
    · simp only [h, ite_false, List.mem_cons, mem_dedup a bs]

/-! ## Namespaces (ACP 1.2; Solid-OIDC 6.1; WebID 2.1) -/

/-- ACP 1.2 `acp:`. -/
def acpNs : String := "http://www.w3.org/ns/solid/acp#"
/-- ACP 1.2 `acl:`. -/
def aclNs : String := "http://www.w3.org/ns/auth/acl#"
/-- ACP 1.2 `ex:`. -/
def exNs : String := "https://example.org/"
/-- ACP 1.2 `ldp:`. -/
def ldpNs : String := "http://www.w3.org/ns/ldp#"
/-- ACP 1.2 `rdf:`. -/
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- ACP 1.2 `rdfs:`. -/
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
/-- ACP 1.2 `owl:`. -/
def owlNs : String := "http://www.w3.org/2002/07/owl#"
/-- Solid-OIDC 6.1 `PREFIX solid: <http://www.w3.org/ns/solid/terms#>`. -/
def solidNs : String := "http://www.w3.org/ns/solid/terms#"
/-- WebID 2.1 "foaf | http://xmlns.com/foaf/0.1/". -/
def foafNs : String := "http://xmlns.com/foaf/0.1/"

/-- The ACP 1.2 namespace table, in document order. -/
def acpPrefixTable : List (String × String) :=
  [("acp", acpNs), ("acl", aclNs), ("ex", exNs), ("ldp", ldpNs), ("rdf", rdfNs),
   ("rdfs", rdfsNs), ("owl", owlNs)]

/-- `rdf:type`. -/
def rdfType : String := rdfNs ++ "type"
/-- `rdfs:subPropertyOf`. -/
def rdfsSubPropertyOf : String := rdfsNs ++ "subPropertyOf"

/-- An `acp:` IRI. -/
def acp (local_ : String) : String := acpNs ++ local_
/-- An `acl:` IRI. -/
def acl (local_ : String) : String := aclNs ++ local_
/-- An `ex:` IRI. -/
def ex (local_ : String) : String := exNs ++ local_

/-! ## The ACP vocabulary (ACP 3, 4, 5; ontology file) -/

namespace V
/-- ACP 3.1 `acp:Context`. -/
def Context := acp "Context"
/-- ACP 3.1 `acp:attribute`. -/
def attr := acp "attribute"
/-- ACP 3.1 `acp:target`. -/
def target := acp "target"
/-- ACP 3.1 `acp:mode`. -/
def mode := acp "mode"
/-- ACP 3.1 / 4.4 `acp:agent`. -/
def agent := acp "agent"
/-- ACP 3.1 `acp:creator`. -/
def creator := acp "creator"
/-- ACP 3.1 `acp:owner`. -/
def owner := acp "owner"
/-- ACP 3.1 / 4.4 `acp:client`. -/
def client := acp "client"
/-- ACP 3.1 / 4.4 `acp:issuer`. -/
def issuer := acp "issuer"
/-- ACP 3.1 / 4.4 `acp:vc`. -/
def vc := acp "vc"
/-- ACP 4.1 `acp:AccessControlResource`. -/
def AccessControlResource := acp "AccessControlResource"
/-- ACP 4.1 `acp:resource`. -/
def resource := acp "resource"
/-- ontology: `acp:accessControlResource`, "the inverse of acp:resource". -/
def accessControlResource := acp "accessControlResource"
/-- ACP 4.1 `acp:accessControl`. -/
def accessControl := acp "accessControl"
/-- ACP 4.1 `acp:memberAccessControl`. -/
def memberAccessControl := acp "memberAccessControl"
/-- ACP 4.2 `acp:AccessControl`. -/
def AccessControl := acp "AccessControl"
/-- ACP 4.2 `acp:apply`. -/
def apply := acp "apply"
/-- ACP 4.3 `acp:Policy`. -/
def Policy := acp "Policy"
/-- ACP 4.3 `acp:allow`. -/
def allow := acp "allow"
/-- ACP 4.3 `acp:deny`. -/
def deny := acp "deny"
/-- ACP 4.3 `acp:allOf`. -/
def allOf := acp "allOf"
/-- ACP 4.3 `acp:anyOf`. -/
def anyOf := acp "anyOf"
/-- ACP 4.3 `acp:noneOf`. -/
def noneOf := acp "noneOf"
/-- ACP 4.4 `acp:Matcher`. -/
def Matcher := acp "Matcher"
/-- ACP 4.4 `acp:PublicAgent`. -/
def PublicAgent := acp "PublicAgent"
/-- ACP 4.4 `acp:AuthenticatedAgent`. -/
def AuthenticatedAgent := acp "AuthenticatedAgent"
/-- ACP 4.4 `acp:CreatorAgent`. -/
def CreatorAgent := acp "CreatorAgent"
/-- ACP 4.4 `acp:OwnerAgent`. -/
def OwnerAgent := acp "OwnerAgent"
/-- ACP 4.4 `acp:PublicClient`. -/
def PublicClient := acp "PublicClient"
/-- ACP 4.4 `acp:PublicIssuer`. -/
def PublicIssuer := acp "PublicIssuer"
/-- ACP 4.4 `acp:AlwaysSatisfiedRestriction`. -/
def AlwaysSatisfiedRestriction := acp "AlwaysSatisfiedRestriction"
/-- ACP 5.1 `acp:AccessGrant`. -/
def AccessGrant := acp "AccessGrant"
/-- ACP 5.1 `acp:context`. -/
def context := acp "context"
/-- ACP 5.1 `acp:grant`. -/
def grant := acp "grant"
/-- ACP 5.2 `acp:AccessMode`. -/
def AccessMode := acp "AccessMode"
/-- `acl:Read` (used by the examples; ACP 5.2: "instances of ACL Access" may be used). -/
def aclRead := acl "Read"
/-- `acl:Write`. -/
def aclWrite := acl "Write"
end V

/-- ACP 3.1: the attributes "defined by this specification" (the eight sub-properties of
`acp:attribute`), in document order. -/
def specAttributes : List String :=
  [V.target, V.mode, V.agent, V.creator, V.owner, V.client, V.issuer, V.vc]

/-! ## The ACP ontology as data (ACP 1.6) -/

/-- A class of the ontology. -/
structure OntClass where
  iri : String
  label : String
  deriving DecidableEq, Repr

/-- A property of the ontology with the axioms the file gives it. `typed` records whether
the file states `a rdf:Property`. -/
structure OntProp where
  iri : String
  label : String
  typed : Bool
  domain : Option String := none
  range : Option String := none
  subPropertyOf : Option String := none
  inverseOf : Option String := none
  deriving DecidableEq, Repr

/-- A named individual of the ontology with its types (besides `owl:NamedIndividual`). -/
structure OntIndividual where
  iri : String
  label : String
  types : List String
  deriving DecidableEq, Repr

/-- The eight classes of the ontology file, in file order. -/
def ontClasses : List OntClass :=
  [⟨V.Context, "Context"⟩, ⟨V.AccessControlResource, "Access Control Resource"⟩,
   ⟨V.AccessControl, "Access Control"⟩, ⟨V.Policy, "Access Policy"⟩,
   ⟨V.Matcher, "Matcher"⟩, ⟨V.AlwaysSatisfiedRestriction, "Always Satisfied Restriction"⟩,
   ⟨V.AccessMode, "Access Mode"⟩, ⟨V.AccessGrant, "Access Grant"⟩]

/-- The twenty-one properties of the ontology file, in file order, with every domain, range,
sub-property and inverse axiom the file states. -/
def ontProps : List OntProp :=
  [{ iri := V.resource, label := "resource", typed := true,
     domain := some V.AccessControlResource, inverseOf := some V.accessControlResource },
   { iri := V.accessControlResource, label := "access control resource", typed := true,
     range := some V.AccessControlResource, inverseOf := some V.resource },
   { iri := V.accessControl, label := "access control", typed := true,
     domain := some V.AccessControlResource, range := some V.AccessControl },
   { iri := V.memberAccessControl, label := "member access control", typed := false,
     domain := some V.AccessControlResource, range := some V.AccessControl },
   { iri := V.apply, label := "apply", typed := true,
     domain := some V.AccessControl, range := some V.Policy },
   { iri := V.allow, label := "allow", typed := true,
     domain := some V.Policy, range := some V.AccessMode },
   { iri := V.deny, label := "deny", typed := true,
     domain := some V.Policy, range := some V.AccessMode },
   { iri := V.allOf, label := "all of", typed := true,
     domain := some V.Policy, range := some V.Matcher },
   { iri := V.anyOf, label := "any of", typed := true,
     domain := some V.Policy, range := some V.Matcher },
   { iri := V.noneOf, label := "none of", typed := true,
     domain := some V.Policy, range := some V.Matcher },
   { iri := V.attr, label := "attribute", typed := true, domain := some V.Context },
   { iri := V.target, label := "target", typed := false, subPropertyOf := some V.attr },
   { iri := V.mode, label := "mode", typed := false, subPropertyOf := some V.attr },
   { iri := V.agent, label := "agent", typed := false, subPropertyOf := some V.attr },
   { iri := V.creator, label := "creator", typed := false, subPropertyOf := some V.attr },
   { iri := V.owner, label := "owner", typed := false, subPropertyOf := some V.attr },
   { iri := V.client, label := "client", typed := false, subPropertyOf := some V.attr },
   { iri := V.issuer, label := "issuer", typed := false, subPropertyOf := some V.attr },
   { iri := V.vc, label := "vc", typed := false, subPropertyOf := some V.attr },
   { iri := V.context, label := "context", typed := false,
     domain := some V.AccessGrant, range := some V.Context },
   { iri := V.grant, label := "grant", typed := false,
     domain := some V.AccessGrant, range := some V.AccessMode }]

/-- The six named individuals of the ontology file, with their types. -/
def ontIndividuals : List OntIndividual :=
  [⟨V.PublicAgent, "Public Agent", [V.AlwaysSatisfiedRestriction]⟩,
   ⟨V.AuthenticatedAgent, "Authenticated Agent", []⟩,
   ⟨V.CreatorAgent, "Creator Agent", []⟩,
   ⟨V.OwnerAgent, "Owner Agent", []⟩,
   ⟨V.PublicClient, "Public Client", [V.AlwaysSatisfiedRestriction]⟩,
   ⟨V.PublicIssuer, "Public Issuer", [V.AlwaysSatisfiedRestriction]⟩]

/-- `rdfs:Class`, `rdf:Property`, `owl:NamedIndividual`, `owl:inverseOf`, `rdfs:domain`,
`rdfs:range`. -/
def rdfsClass := rdfsNs ++ "Class"
def rdfProperty := rdfNs ++ "Property"
def owlNamedIndividual := owlNs ++ "NamedIndividual"
def owlInverseOf := owlNs ++ "inverseOf"
def rdfsDomain := rdfsNs ++ "domain"
def rdfsRange := rdfsNs ++ "range"

/-- The axiom triples of one property. -/
def OntProp.triples (p : OntProp) : Graph :=
  (if p.typed then [tri p.iri rdfType rdfProperty] else []) ++
  (match p.domain with | some d => [tri p.iri rdfsDomain d] | none => []) ++
  (match p.range with | some r => [tri p.iri rdfsRange r] | none => []) ++
  (match p.subPropertyOf with | some q => [tri p.iri rdfsSubPropertyOf q] | none => []) ++
  (match p.inverseOf with | some q => [tri p.iri owlInverseOf q] | none => [])

/-- ACP 1.6: the logical part of the ontology as an RDF graph (labels, descriptions and
metadata are left out). -/
def ontologyGraph : Graph :=
  ontClasses.map (fun c => tri c.iri rdfType rdfsClass) ++
  ontProps.flatMap OntProp.triples ++
  ontIndividuals.flatMap (fun i =>
    tri i.iri rdfType owlNamedIndividual :: i.types.map (fun t => tri i.iri rdfType t))

/-! ## Integrity conditions of the ontology (decidable checks) -/

/-- Every domain and range names a class of the ontology. -/
def domainsRangesDeclared : Bool :=
  ontProps.all (fun p =>
    (match p.domain with | some d => ontClasses.any (·.iri == d) | none => true) &&
    (match p.range with | some r => ontClasses.any (·.iri == r) | none => true))

/-- `owl:inverseOf` is stated in both directions. -/
def inversesSymmetric : Bool :=
  ontProps.all (fun p => match p.inverseOf with
    | some q => ontProps.any (fun r => r.iri == q && r.inverseOf == some p.iri)
    | none => true)

/-- ACP 3.1: the eight attributes defined by the specification are exactly the properties
declared `rdfs:subPropertyOf acp:attribute` in the ontology. -/
def attributesAgree : Bool :=
  (ontProps.filter (·.subPropertyOf == some V.attr)).map (·.iri) == specAttributes

/-- The `acp:AlwaysSatisfiedRestriction` instances of the ontology. -/
def alwaysSatisfiedInOntology : List String :=
  (ontIndividuals.filter (·.types.contains V.AlwaysSatisfiedRestriction)).map (·.iri)

theorem ontology_counts :
    ontClasses.length = 8 ∧ ontProps.length = 21 ∧ ontIndividuals.length = 6 := by decide

theorem ontology_integrity :
    domainsRangesDeclared = true ∧ inversesSymmetric = true ∧ attributesAgree = true := by
  decide +kernel

/-- The public individuals (and only they) are typed `acp:AlwaysSatisfiedRestriction`. -/
theorem always_satisfied_individuals :
    alwaysSatisfiedInOntology = [V.PublicAgent, V.PublicClient, V.PublicIssuer] := by
  decide +kernel

/-- Eleven of the twenty-one properties carry no `a rdf:Property` (Observation 9). -/
theorem untyped_properties :
    (ontProps.filter (fun p => !p.typed)).map (·.iri) =
      [V.memberAccessControl, V.target, V.mode, V.agent, V.creator, V.owner, V.client,
       V.issuer, V.vc, V.context, V.grant] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SolidAuth
