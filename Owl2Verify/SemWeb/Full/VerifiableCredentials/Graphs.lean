import Owl2Verify.SemWeb.Full.VerifiableCredentials.Basic

/-!
# Verifiable Credentials Data Model v2.0: terminology and core data model (sections 2, 3, 5.12)

Claims, graphs, the default graph and named graphs, verifiable credential graphs, proof graphs,
presentations.  RDF graphs are defined locally (no import of the RDF modules).  Which graphs a
securing mechanism has to protect (5.13) is a definition over a dataset.
-/

namespace Owl2Verify.SemWeb.Full.VerifiableCredentials

/-- Namespace of the credentials vocabulary. -/
def credNs : String := "https://www.w3.org/2018/credentials#"
/-- Namespace of the security vocabulary (home of `proof`). -/
def secNs : String := "https://w3id.org/security#"
/-- `rdf:type`. -/
def rdfTypeIri : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"

/-- A node of a graph. -/
inductive Node where
  | iri (s : String)
  | blank (label : String)
  deriving Repr, BEq

/-- The value of a claim: a node or a literal. -/
inductive Value where
  | node (n : Node)
  | lit (lex : String) (datatype : String) (lang : Option String)
  deriving Repr, BEq

/-- Section 3.1: "A claim is a statement about a subject ... expressed using
subject-property-value relationships." -/
structure Claim where
  subject : Node
  property : String
  value : Value
  deriving Repr, BEq

/-- Section 2: "graph: A set of claims, forming a network of information". -/
abbrev Graph := List Claim

/-- Section 2: "default graph: The graph containing all claims that are not explicitly part of a
named graph"; "named graph: A graph associated with specific properties, such as
verifiableCredential". -/
structure Dataset where
  default : Graph
  named : List (Node × Graph)
  deriving Repr, BEq

/-- Section 2: "credential: A set of one or more claims made by an issuer." -/
structure Credential where
  issuer : Node
  claims : Graph
  deriving Repr, BEq

/-- A credential has at least one claim (section 2, "one or more"). -/
def Credential.wellFormed (c : Credential) : Bool := !c.claims.isEmpty

/-- Section 1.2 / 2: roles an entity can take in the ecosystem. -/
inductive Role where
  | issuer | holder | verifier | subject | verifiableDataRegistry
  deriving Repr, BEq

/-- Section 2 (holder): "A holder is often, but not always, a subject".  An entity may take
several roles; this is just the relation "entity `e` performs role `r`" as data. -/
structure Entity where
  id : Node
  roles : List Role
  deriving Repr, BEq

/-- Section 4.13: a credential is self-asserted when its issuer is the holder of the
presentation. -/
def selfAsserted (c : Credential) (holder : Node) : Bool := c.issuer == holder

/-! ## Graph queries -/

def Graph.hasType (g : Graph) (n : Node) (t : String) : Bool :=
  g.any (fun c => c.subject == n && c.property == rdfTypeIri && c.value == .node (.iri t))

/-- Nodes of the graph typed as verifiable credential or enveloped verifiable credential. -/
def Graph.credentialNodes (g : Graph) : List Node :=
  (g.filterMap (fun c =>
    if c.property == rdfTypeIri &&
       (c.value == .node (.iri (credNs ++ "VerifiableCredential")) ||
        c.value == .node (.iri (credNs ++ "EnvelopedVerifiableCredential")))
    then some c.subject else none)).eraseDups

/-- Section 5.12: "each value associated with the verifiableCredential property ... is a
separate named graph of type VerifiableCredentialGraph which contains a single verifiable
credential or an enveloped verifiable credential." -/
def Graph.isVerifiableCredentialGraph (g : Graph) : Bool := g.credentialNodes.length == 1

/-- Objects of `property` on subject `n`. -/
def Graph.objects (g : Graph) (n : Node) (property : String) : List Value :=
  g.filterMap (fun c => if c.subject == n && c.property == property then some c.value else none)

def Dataset.graphNamed (ds : Dataset) (n : Node) : Option Graph :=
  (ds.named.find? (fun p => p.1 == n)).map (·.2)

def Dataset.graphNames (ds : Dataset) : List Node := ds.named.map (·.1)

/-- Number of information graphs of a dataset (Figures 6 to 15 count them). -/
def Dataset.graphCount (ds : Dataset) : Nat := 1 + ds.named.length

/-- Nodes of the default graph that are verifiable presentations. -/
def Dataset.presentationNodes (ds : Dataset) : List Node :=
  (ds.default.filterMap (fun c =>
    if c.property == rdfTypeIri && c.value == .node (.iri (credNs ++ "VerifiablePresentation"))
    then some c.subject else none)).eraseDups

/-- Graph names that a node points to by `property` (the graph-container properties
`verifiableCredential` and `proof` of the base context). -/
def Graph.graphRefs (g : Graph) (n : Node) (property : String) : List Node :=
  (g.objects n property).filterMap (fun v => match v with | .node m => some m | _ => none)

/-- Names of the proof graphs referred to by the credential or presentation nodes of `g`. -/
def Graph.proofGraphNames (g : Graph) : List Node :=
  (g.filterMap (fun c => if c.property == secNs ++ "proof" then
      (match c.value with | .node m => some m | _ => none) else none)).eraseDups

/-- Section 3.3 / Figure 9 and Figure 14: the verifiable presentation graph (default graph) is
well formed when it has exactly one presentation node, every `verifiableCredential` value names a
verifiable credential graph, and every proof reference names an existing named graph. -/
def Dataset.isPresentationDataset (ds : Dataset) : Bool :=
  match ds.presentationNodes with
  | [vp] =>
    (ds.default.graphRefs vp (credNs ++ "verifiableCredential")).all (fun gn =>
      match ds.graphNamed gn with
      | some g => g.isVerifiableCredentialGraph
      | none => false)
    && ds.default.proofGraphNames.all (fun p => (ds.graphNamed p).isSome)
  | _ => false

/-- Section 3.2 / Figure 6: a credential dataset has a verifiable credential graph as default
graph and every proof reference names an existing proof graph. -/
def Dataset.isCredentialDataset (ds : Dataset) : Bool :=
  ds.default.isVerifiableCredentialGraph
    && ds.default.proofGraphNames.all (fun p => (ds.graphNamed p).isSome)

/-- Names of the proof graphs that secure the document itself (the proof references of the
default graph). -/
def Dataset.ownProofGraphs (ds : Dataset) : List Node := ds.default.proofGraphNames

/-- Section 5.13: "The securing mechanism MUST secure all graphs in the verifiable credential or
the verifiable presentation, except for any proof graphs securing the verifiable credential or
the verifiable presentation itself."  `none` is the default graph. -/
def Dataset.graphsToSecure (ds : Dataset) : List (Option Node) :=
  none :: (ds.graphNames.filter (fun n => !(ds.ownProofGraphs.contains n))).map some

/-- Section 5.12: graph separation.  A blank node label is only meaningful inside one graph;
scoping it by the graph name keeps equal labels of different credential graphs apart. -/
def scopeNode (graph : Option Node) (n : Node) : Option Node × Node := (graph, n)

/-- A graph viewed from a dataset with the `@context`-defined graph containers merges nothing:
the union of two named graphs is only formed explicitly. -/
def Graph.merge (a b : Graph) : Graph := a ++ b

/-! ## Interface to JSON-LD processing (a parameter) -/

/-- JSON-LD processing is a parameter of the translation: a processor turns a document into the
dataset it denotes (`none` = a JSON-LD error such as a protected term redefinition). -/
structure JsonLdProcessor where
  toDataset : Json → Option Dataset

/-- The requirement that the `@container: @graph` definitions of the base context put every
object value of `verifiableCredential` into a named verifiable credential graph (5.12, 6.1,
B.1).  A hypothesis on a processor, not an assumption of the translation. -/
def JsonLdProcessor.GraphContainerLaw (p : JsonLdProcessor) : Prop :=
  ∀ j ds, p.toDataset j = some ds →
    ∀ v ∈ ((j.get? "verifiableCredential").map Json.items).getD [],
      v.isObj = true → ∃ n g, (n, g) ∈ ds.named ∧ g.isVerifiableCredentialGraph = true

end Owl2Verify.SemWeb.Full.VerifiableCredentials
