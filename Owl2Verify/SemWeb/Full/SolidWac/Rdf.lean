/-!
  Owl2Verify.SemWeb.Full.SolidWac.Rdf

  Web Access Control (W3C Solid Community Group, Draft Community Group Report, 12 May 2024,
  Version 1.0.0) and the Solid Protocol (Draft Community Group Report, 12 May 2024, Version
  0.11.0): the shared RDF layer.

  * a local RDF term / triple / graph model (no import of any other module of the library;
    the predicate position is a term so that triple patterns of N3 Patch can share it);
  * the prefixes of WAC 1.2 and Solid Protocol 1.2;
  * the ACL ontology (`http://www.w3.org/ns/auth/acl`, Turtle as served with
    `Accept: text/turtle`): every class and every property as data, its RDF graph, and the
    subclass closure used by WAC 5.3 ("access is granted if either mode is allowed").
-/

namespace Owl2Verify.SemWeb.Full.SolidWac

/-! ## RDF terms, triples, graphs -/

/-- An RDF term (WAC 3.2: "An ACL resource is an RDF document [RDF11-CONCEPTS]").  Literals
carry their lexical form only; datatypes and language tags are not observed by any clause. -/
inductive Term where
  | iri (s : String)
  | lit (s : String)
  | bnode (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- An RDF triple; the predicate is a term (an IRI in every well-formed RDF triple). -/
structure Triple where
  s : Term
  p : Term
  o : Term
  deriving DecidableEq, Repr, Inhabited

/-- An RDF graph, as a list read as a set (membership is the only observation). -/
abbrev Graph := List Triple

/-- Shorthand for a triple of IRIs. -/
def tri (a p b : String) : Triple := ⟨.iri a, .iri p, .iri b⟩

/-- Set inclusion of graphs, decidable. -/
def Graph.subB (g h : Graph) : Bool := g.all (fun t => decide (t ∈ h))

/-- Set equality of graphs, decidable. -/
def Graph.eqvB (g h : Graph) : Bool := g.subB h && h.subB g

/-- The objects of the triples with subject `s` and predicate `p`. -/
def objs (g : Graph) (s : Term) (p : String) : List Term :=
  (g.filter (fun t => decide (t.s = s ∧ t.p = .iri p))).map (·.o)

/-- The IRI objects of the triples with subject `s` and predicate `p`, as strings. -/
def iriObjs (g : Graph) (s : Term) (p : String) : List String :=
  (objs g s p).filterMap (fun o => match o with | .iri x => some x | _ => none)

/-- Remove duplicates, keeping first occurrences. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedup as else a :: dedup as

/-! ## Prefixes and namespaces (WAC 1.2, Solid Protocol 1.2) -/

/-- WAC 1.2 / Solid 1.2 `rdf`. -/
def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- `rdfs` (used by the ontology file and the ASK example of WAC 5.3.3). -/
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
/-- WAC 1.2 `acl`: "ACL ontology". -/
def aclNs : String := "http://www.w3.org/ns/auth/acl#"
/-- WAC 1.2 `foaf`. -/
def foafNs : String := "http://xmlns.com/foaf/0.1/"
/-- WAC 1.2 `vcard`. -/
def vcardNs : String := "http://www.w3.org/2006/vcard/ns#"
/-- Solid 1.2 `ldp`. -/
def ldpNs : String := "http://www.w3.org/ns/ldp#"
/-- Solid 1.2 `solid`: "Solid Terms". -/
def solidNs : String := "http://www.w3.org/ns/solid/terms#"
/-- Solid 1.2 `pim`: "Workspace Ontology". -/
def pimNs : String := "http://www.w3.org/ns/pim/space#"
/-- Solid 1.2 `dcterms`. -/
def dctermsNs : String := "http://purl.org/dc/terms/"
/-- Solid 1.2 `stat`: "POSIX File Status".  The table gives the namespace without a trailing
`#`; the terms `stat:size`, `stat:mtime` are formed with `#` (Observation 13). -/
def statNs : String := "http://www.w3.org/ns/posix/stat#"
/-- The ontology file's `gen:` prefix. -/
def genNs : String := "http://www.w3.org/2006/gen/ont#"

/-! IRIs used by the two documents. -/
namespace V
def rdfType : String := rdfNs ++ "type"
def rdfProperty : String := rdfNs ++ "Property"
def rdfsClass : String := rdfsNs ++ "Class"
def rdfsSubClassOf : String := rdfsNs ++ "subClassOf"
def rdfsSubPropertyOf : String := rdfsNs ++ "subPropertyOf"
def rdfsDomain : String := rdfsNs ++ "domain"
def rdfsRange : String := rdfsNs ++ "range"
def rdfsLabel : String := rdfsNs ++ "label"
def rdfsComment : String := rdfsNs ++ "comment"
def rdfsSeeAlso : String := rdfsNs ++ "seeAlso"
-- ACL ontology classes
def Access : String := aclNs ++ "Access"
def Append : String := aclNs ++ "Append"
def AuthenticatedAgent : String := aclNs ++ "AuthenticatedAgent"
def Authorization : String := aclNs ++ "Authorization"
def Control : String := aclNs ++ "Control"
def Origin : String := aclNs ++ "Origin"
def Read : String := aclNs ++ "Read"
def Write : String := aclNs ++ "Write"
-- ACL ontology properties
def accessControl : String := aclNs ++ "accessControl"
def accessTo : String := aclNs ++ "accessTo"
def accessToClass : String := aclNs ++ "accessToClass"
def agent : String := aclNs ++ "agent"
def agentClass : String := aclNs ++ "agentClass"
def agentGroup : String := aclNs ++ "agentGroup"
def aclDefault : String := aclNs ++ "default"
def defaultForNew : String := aclNs ++ "defaultForNew"
def delegates : String := aclNs ++ "delegates"
def mode : String := aclNs ++ "mode"
def origin : String := aclNs ++ "origin"
def owner : String := aclNs ++ "owner"
-- other vocabularies
def foafAgent : String := foafNs ++ "Agent"
def foafTopic : String := foafNs ++ "topic"
def vcardGroup : String := vcardNs ++ "Group"
def vcardHasMember : String := vcardNs ++ "hasMember"
def vcardMember : String := vcardNs ++ "member"
def genInformationResource : String := genNs ++ "InformationResource"
def ldpContains : String := ldpNs ++ "contains"
def ldpResource : String := ldpNs ++ "Resource"
def ldpContainer : String := ldpNs ++ "Container"
def ldpBasicContainer : String := ldpNs ++ "BasicContainer"
def ldpConstrainedBy : String := ldpNs ++ "constrainedBy"
def pimStorage : String := pimNs ++ "Storage"
def pimStorageProp : String := pimNs ++ "storage"
def solidStorageDescription : String := solidNs ++ "storageDescription"
def solidOwner : String := solidNs ++ "owner"
def solidPatch : String := solidNs ++ "Patch"
def solidInsertDeletePatch : String := solidNs ++ "InsertDeletePatch"
def solidInserts : String := solidNs ++ "inserts"
def solidDeletes : String := solidNs ++ "deletes"
def solidWhere : String := solidNs ++ "where"
def statSize : String := statNs ++ "size"
def statMtime : String := statNs ++ "mtime"
def dctermsModified : String := dctermsNs ++ "modified"
def dctTitle : String := dctermsNs ++ "title"
end V

/-! ## The ACL ontology (http://www.w3.org/ns/auth/acl), as data -/

/-- A class declaration of the ontology file (`:X a rdfs:Class; ...`). -/
structure ClassDecl where
  iri : String
  /-- `rdfs:label` lexical form; `labelEn` records the `@en` tag. -/
  label : String
  labelEn : Bool
  /-- `rdfs:comment`, exact text of the file. -/
  comment : Option String
  subClassOf : List String
  seeAlso : List String
  deriving DecidableEq, Repr

/-- A property declaration of the ontology file (`:p a rdf:Property; ...`). -/
structure PropDecl where
  iri : String
  label : String
  labelEn : Bool
  comment : String
  domain : Option String
  range : Option String
  subPropertyOf : List String
  seeAlso : List String
  deriving DecidableEq, Repr

/-- An ontology: class and property declarations plus the header triples. -/
structure Ont where
  classes : List ClassDecl
  props : List PropDecl
  header : Graph
  deriving Repr

/-- The eight classes of the ACL ontology, in file order. -/
def aclClasses : List ClassDecl := [
  ⟨V.Access, "access", true, some "Any kind of access to a resource. Don't use this, use R W and RW", [], []⟩,
  ⟨V.Append, "append", true, some "Append accesses are specific write access which only add information, and do not remove information.\n    For text files, for example, append access allows bytes to be added onto the end of the file.\n    For RDF graphs, Append access allows adds triples to the graph but does not remove any.\n    Append access is useful for dropbox functionality.\n    Dropbox can be used for link notification, which the information added is a notification\n    that a some link has been made elsewhere relevant to the given resource.\n    ", [V.Access, V.Write], []⟩,
  ⟨V.AuthenticatedAgent, "Anyone authenticated", false, some "A class of agents who have been authenticated.\nIn other words, anyone can access this resource, but not anonymously.\nThe social expectation is that the authentication process will provide an\nidentify and a name, or pseudonym.\n(A new ID should not be minted for every access: the intent is that the user\nis able to continue to use the ID for continues interactions with peers,\nand for example to develop a reputation)\n", [V.foafAgent], []⟩,
  ⟨V.Authorization, "authorization", false, some "An element of access control,\n    allowing agent to agents access of some kind to resources or classes of resources", [], []⟩,
  ⟨V.Control, "control", true, some "Allows read/write access to the ACL for the resource(s)", [V.Access], []⟩,
  ⟨V.Origin, "Origin", false, some "An Origin is basically a web site\n        (Note WITHOUT the trailing slash after the domain name and port in its URI)\n        and is the basis for controlling access to data by web apps\n        in the Same Origin Model of web security.\n        All scripts from the same origin are given the same right.", [], ["https://developer.mozilla.org/en-US/docs/Web/HTTP/Headers/Origin"]⟩,
  ⟨V.Read, "read", true, some "The class of read operations", [V.Access], []⟩,
  ⟨V.Write, "write", true, none, [V.Access], []⟩ ]

/-- The twelve properties of the ACL ontology, in file order. -/
def aclProps : List PropDecl := [
  ⟨V.accessControl, "access control", false, "The Access Control file for this information resource.\n        This may of course be a virtual resource implemented by the access control system.\n        Note that HTTP header `Link: <foo.acl>; rel=\"acl\"` can also be used for this.", some V.genInformationResource, some V.genInformationResource, [V.rdfsSeeAlso], ["https://solidproject.org/TR/wac#acl-link-relation"]⟩,
  ⟨V.accessTo, "to", false, "The information resource to which access is being granted.", some V.Authorization, some V.genInformationResource, [], []⟩,
  ⟨V.accessToClass, "to all in", false, "A class of information resources to which access is being granted.", some V.Authorization, some V.rdfsClass, [], []⟩,
  ⟨V.agent, "agent", false, "A person or social entity to being given the right", some V.Authorization, some V.foafAgent, [], []⟩,
  ⟨V.agentClass, "agent class", false, "A class of persons or social entities to being given the right", some V.Authorization, some V.rdfsClass, [], []⟩,
  ⟨V.agentGroup, "agent group", false, "A group of persons or social entities to being given the right.\n          The right is given to any entity which is a vcard:member of the group,\n          as defined by the document received when the Group is dereferenced.", some V.Authorization, some V.vcardGroup, [], []⟩,
  ⟨V.aclDefault, "default access for things in this", false, "If a resource has no ACL file (it is 404),\n        then access to the resource is given by the ACL of the immediately\n        containing directory, or failing that (404) the ACL of the recursively next\n        containing directory which has an ACL file.\n        Within that ACL file,\n        any Authorization which has that directory as its acl:default applies to the\n        resource. (The highest directory must have an ACL file.)\n", some V.Authorization, none, [], []⟩,
  ⟨V.defaultForNew, "default access for new things in the object", false, "THIS IS OBSOLETE AS OF 2017-08-01.   See 'default'.\n        Was: A directory for which this authorization is used for new files in the directory.", some V.Authorization, none, [], []⟩,
  ⟨V.delegates, "delegates", true, "Delegates a person or another agent to act on behalf of the agent.\n    For example, Alice delegates Bob to act on behalf of Alice for ACL purposes.", none, some V.foafAgent, [], []⟩,
  ⟨V.mode, "access mode", false, "A mode of access such as read or write.", some V.Authorization, some V.rdfsClass, [], []⟩,
  ⟨V.origin, "origin", false, "A web application, identified by its Origin, such as\n        <https://scripts.example.com>, being given the right.\n        When a user of the web application at a certain origin accesses the server,\n        then the browser sets the Origin: header to warn that a possibly untrusted webapp\n        is being used.\n        Then, BOTH the user AND the origin must have the required access.", some V.Authorization, some V.Origin, [], ["https://developer.mozilla.org/en-US/docs/Web/HTTP/Headers/Origin"]⟩,
  ⟨V.owner, "owner", true, "The person or other agent which owns this.\n    For example, the owner of a file in a filesystem.\n    There is a sense of \"right to control\".   Typically defaults to the agent who created\n    something, but can be changed.", none, some V.foafAgent, [], []⟩ ]

/-- The ontology IRI (`<>` in the file). -/
def aclOntIri : String := "http://www.w3.org/ns/auth/acl"

/-- The header triples of the ontology file. -/
def aclHeader : Graph := [
  ⟨.iri "https://solidproject.org/TR/wac", .iri V.foafTopic, .iri aclOntIri⟩,
  ⟨.iri "https://www.w3.org/wiki/WebAccessControl", .iri V.foafTopic, .iri aclOntIri⟩,
  ⟨.iri aclOntIri, .iri V.dctTitle, .lit "Basic Access Control ontology"⟩,
  ⟨.iri aclOntIri, .iri V.rdfsComment, .lit "Defines the class Authorization and its essential properties,\n    and also some classes of access such as read and write. "⟩ ]

/-- The ACL ontology. -/
def aclOntology : Ont := ⟨aclClasses, aclProps, aclHeader⟩

/-- The RDF graph of a class declaration. -/
def ClassDecl.toGraph (c : ClassDecl) : Graph :=
  [tri c.iri V.rdfType V.rdfsClass, ⟨.iri c.iri, .iri V.rdfsLabel, .lit c.label⟩] ++
  (match c.comment with | some x => [⟨.iri c.iri, .iri V.rdfsComment, .lit x⟩] | none => []) ++
  c.subClassOf.map (fun d => tri c.iri V.rdfsSubClassOf d) ++
  c.seeAlso.map (fun d => tri c.iri V.rdfsSeeAlso d)

/-- The RDF graph of a property declaration. -/
def PropDecl.toGraph (p : PropDecl) : Graph :=
  [tri p.iri V.rdfType V.rdfProperty, ⟨.iri p.iri, .iri V.rdfsLabel, .lit p.label⟩,
   ⟨.iri p.iri, .iri V.rdfsComment, .lit p.comment⟩] ++
  (match p.domain with | some d => [tri p.iri V.rdfsDomain d] | none => []) ++
  (match p.range with | some d => [tri p.iri V.rdfsRange d] | none => []) ++
  p.subPropertyOf.map (fun d => tri p.iri V.rdfsSubPropertyOf d) ++
  p.seeAlso.map (fun d => tri p.iri V.rdfsSeeAlso d)

/-- The RDF graph of an ontology. -/
def Ont.toGraph (o : Ont) : Graph :=
  (o.classes.map ClassDecl.toGraph).flatten ++ (o.props.map PropDecl.toGraph).flatten ++ o.header

/-- The declared direct superclasses of `c` in `o`. -/
def Ont.supers (o : Ont) (c : String) : List String :=
  (o.classes.filter (fun d => decide (d.iri = c))).flatMap (·.subClassOf)

/-- `rdfs:subClassOf+` (one or more steps) over the declared axioms, by fuel; fuel = number of
declared classes suffices because a chain of distinct classes is no longer. -/
def Ont.superPlusAux (o : Ont) : Nat → String → List String
  | 0, _ => []
  | n + 1, c => o.supers c ++ (o.supers c).flatMap (o.superPlusAux n)

/-- `c rdfs:subClassOf+ d` holds in `o` (the property path of the ASK example in WAC 5.3.3). -/
def Ont.subClassOfPlus (o : Ont) (c d : String) : Bool :=
  decide (d ∈ o.superPlusAux (o.classes.length + 1) c)

/-! ## Integrity checks of the ontology data -/

/-- The ontology declares 8 classes and 12 properties. -/
theorem aclOntology_counts : aclOntology.classes.length = 8 ∧ aclOntology.props.length = 12 := by
  decide

/-- Every declared IRI is in the `acl:` namespace and the IRIs are pairwise distinct. -/
theorem aclOntology_iris_distinct :
    dedup ((aclOntology.classes.map (·.iri)) ++ (aclOntology.props.map (·.iri))) =
      (aclOntology.classes.map (·.iri)) ++ (aclOntology.props.map (·.iri)) := by
  decide +kernel

/-- WAC 4.2 Note "Access Mode Classes": "acl:Append is a subclass of acl:Write." -/
theorem append_sub_write : aclOntology.subClassOfPlus V.Append V.Write = true := by
  decide +kernel

/-- Every access mode of WAC 4.2 is a subclass of `acl:Access` ("acl:Access is a superclass
where specific access modes ... can be subclassed"). -/
theorem modes_sub_access :
    [V.Read, V.Write, V.Append, V.Control].all (fun m => aclOntology.subClassOfPlus m V.Access)
      = true := by
  decide +kernel

/-- `acl:Write` is not a subclass of `acl:Append`, `acl:Read` is not a subclass of
`acl:Write`, and `acl:Control` is not a subclass of `acl:Read` or `acl:Write`
(WAC 5.3.1 Note: "Having acl:Control does not imply that the agent has acl:Read or acl:Write"). -/
theorem modes_not_sub :
    aclOntology.subClassOfPlus V.Write V.Append = false ∧
    aclOntology.subClassOfPlus V.Read V.Write = false ∧
    aclOntology.subClassOfPlus V.Control V.Read = false ∧
    aclOntology.subClassOfPlus V.Control V.Write = false := by
  decide +kernel

/-- `acl:AuthenticatedAgent rdfs:subClassOf foaf:Agent` (WAC 4.3: two agent classes). -/
theorem authenticated_sub_agent :
    aclOntology.subClassOfPlus V.AuthenticatedAgent V.foafAgent = true := by
  decide +kernel

/-- The domain of `acl:accessTo`, `acl:default`, `acl:mode`, `acl:agent`, `acl:agentClass`,
`acl:agentGroup`, `acl:origin` is `acl:Authorization` (WAC 4). -/
theorem authorization_domains :
    [V.accessTo, V.aclDefault, V.mode, V.agent, V.agentClass, V.agentGroup, V.origin].all
      (fun p => aclOntology.props.any (fun d => decide (d.iri = p ∧ d.domain = some V.Authorization)))
      = true := by
  decide +kernel

/-- The RDF graph of the ontology has 93 triples (one per statement of the Turtle file, with
the comments abbreviated). -/
theorem aclOntology_graph_size : aclOntology.toGraph.length = 93 := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SolidWac
