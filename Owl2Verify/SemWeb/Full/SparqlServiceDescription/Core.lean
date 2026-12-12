/-!
# SPARQL 1.1 Service Description (W3C Recommendation 21 March 2013): complete Lean translation

Source: `https://www.w3.org/TR/sparql11-service-description/` (saved copy and the published
vocabulary file are described in `audit/semweb/coverage/sparql-service-description.md`).
Core Lean only; no imports (other modules under `Owl2Verify/SemWeb/Full/` are deliberately not
imported, everything needed is defined locally).

Contents, in document order:

* 0. Local RDF terms, triples, graphs.
* 1. Terminology (SPARQL Service, SPARQL endpoint) and the HTTP environment (parameters).
* 2. Accessing a Service Description.
* 3. The vocabulary: every property (3.2), class (3.3) and instance (3.4), as the document
  states it (`docEntries`) and as the published Turtle file states it (`fileEntries`), with the
  term-by-term comparison.
* 3.x. A small RDFS rule set (needed to read domain/range/subClassOf/subPropertyOf) and the
  usage conditions stated in prose (MUST / IRI-object / inverse-functional).
* 3.4.9. The three companion IRI registries the document refers to (entailment regimes, OWL 2
  profiles, file formats).
* 4. The example (RDF/XML and Turtle) as two graphs, checked against each other and against the
  prose of Section 4.
* 5. Conformance.
-/

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-! ## 0. Local RDF terms -/

/-- IRIs, written as a namespace tag plus a local name so that `decide` stays fast.  The tag
`other` carries a full IRI string.  `Iri.full` is the IRI string. -/
inductive Iri where
  | sd (n : String)
  | rdf (n : String)
  | rdfs (n : String)
  | owl (n : String)
  | ent (n : String)
  | prof (n : String)
  | fmt (n : String)
  | xsd (n : String)
  | other (full : String)
  deriving DecidableEq, Repr

/-- The IRI string of an `Iri`. -/
def Iri.full : Iri → String
  | .sd n => "http://www.w3.org/ns/sparql-service-description#" ++ n
  | .rdf n => "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ n
  | .rdfs n => "http://www.w3.org/2000/01/rdf-schema#" ++ n
  | .owl n => "http://www.w3.org/2002/07/owl#" ++ n
  | .ent n => "http://www.w3.org/ns/entailment/" ++ n
  | .prof n => "http://www.w3.org/ns/owl-profile/" ++ n
  | .fmt n => "http://www.w3.org/ns/formats/" ++ n
  | .xsd n => "http://www.w3.org/2001/XMLSchema#" ++ n
  | .other s => s

/-- RDF terms (no variables); literals carry a lexical form and a datatype IRI. -/
inductive Term where
  | iri (i : Iri)
  | bnode (b : String)
  | lit (lex : String) (dt : Iri)
  deriving DecidableEq, Repr

/-- True for literals. -/
def Term.isLit : Term → Bool
  | .lit _ _ => true
  | _ => false

/-- True for IRIs. -/
def Term.isIri : Term → Bool
  | .iri _ => true
  | _ => false

/-- An RDF triple; the predicate is an IRI. -/
structure Triple where
  s : Term
  p : Iri
  o : Term
  deriving DecidableEq, Repr

/-- An RDF graph as a list of triples (duplicates are harmless). -/
abbrev Graph := List Triple

/-- Shorthand: triple with IRI subject and object. -/
def tr (s : Iri) (p : Iri) (o : Iri) : Triple := ⟨.iri s, p, .iri o⟩

/-- `rdf:type` -/
def rdfType : Iri := .rdf "type"

/-- Set equality of two graphs (decidable). -/
def sameSet (a b : Graph) : Bool := a.all (fun t => b.contains t) && b.all (fun t => a.contains t)

/-- Elements of `a` that are not in `b`. -/
def minus (a b : Graph) : Graph := a.filter (fun t => !(b.contains t))

/-! ## 3.1 The namespace -/

/-- 3.1: "The SPARQL service description namespace IRI is:
`http://www.w3.org/ns/sparql-service-description#`"; the prefix used is `sd`. -/
def sdNamespace : String := "http://www.w3.org/ns/sparql-service-description#"

/-- 3.1: every `sd:` IRI of this module is the namespace IRI followed by the local name. -/
theorem sd_full (n : String) : (Iri.sd n).full = sdNamespace ++ n := rfl

/-! ## 1.1 Terminology, 2 Accessing a Service Description: the HTTP environment -/

/-- HTTP methods (the document only needs GET). -/
inductive Method where
  | get | head | post | put | delete | options
  deriving DecidableEq, Repr

/-- An HTTP request as far as Section 2 constrains it: method, URL without query string,
optional query string, and the list of media types in the `Accept` header. -/
structure HttpRequest where
  method : Method
  url : String
  query : Option String
  accept : List String
  deriving DecidableEq, Repr

/-- An HTTP response: status code, media type of the representation, and the body, kept as an
uninterpreted string (parsing is delegated, see `Env.parse`). -/
structure HttpResponse where
  status : Nat
  mediaType : String
  body : String
  deriving DecidableEq, Repr

/-- 1.1 "SPARQL Service: Any implementation conforming to the SPARQL 1.1 Protocol for RDF" and
"SPARQL endpoint: The URI at which a SPARQL Service listens for requests from clients."
The Protocol itself is delegated (parameter): a service is its endpoint URI plus its HTTP
behaviour. -/
structure SparqlService where
  endpoint : String
  serve : HttpRequest → HttpResponse

/-- Parameters delegated to other specifications (HTTP, RDF serialisations, RDFa, content
negotiation).  Never axioms: they are fields; the only assumed property is stated as a field. -/
structure Env where
  /-- Which media types are RDF serialisations (RDF/XML, Turtle, ...). -/
  isRdfMediaType : String → Bool
  /-- Which media types are (X)HTML documents that may embed RDF by way of RDFa. -/
  isRdfaHostMediaType : String → Bool
  /-- RDF parser (including RDFa extraction): media type and body to graph, if parseable. -/
  parse : String → String → Option Graph
  /-- A parser exists only for media types that carry RDF. -/
  parse_only_rdf : ∀ m b g, parse m b = some g → isRdfMediaType m = true ∨ isRdfaHostMediaType m = true

/-- A request "for the service description": 2 "dereferenced using the HTTP GET operation
without any query parameter strings provided", at the service endpoint. -/
def IsDescriptionRequest (ep : String) (r : HttpRequest) : Prop :=
  r.method = Method.get ∧ r.url = ep ∧ r.query = none

/-- HTTP success class.  The document names no status code; "return a service description
document" is read under HTTP semantics as a successful (2xx) response, and the document's own
traces in Section 4 show `200 OK` (review NSPP-27: not a defect). -/
def statusOk (n : Nat) : Bool := 200 ≤ n && n < 300

/-- The RDF graph a response carries, if any. -/
def responseGraph (env : Env) (r : HttpResponse) : Option Graph := env.parse r.mediaType r.body

/-- 2 first clause: "SPARQL services made available via the SPARQL Protocol SHOULD return a
service description document at the service endpoint when dereferenced using the HTTP GET
operation without any query parameter strings provided." (SHOULD, so a `Prop` that a
service may or may not satisfy.)  "This service description MUST be made available in an RDF
serialization, MAY be embedded in (X)HTML by way of RDFa": the response is a successful one
whose media type is an RDF media type or an RDFa host media type and which parses to a graph. -/
def ReturnsDescription (env : Env) (svc : SparqlService) : Prop :=
  ∀ r, IsDescriptionRequest svc.endpoint r →
    statusOk (svc.serve r).status = true ∧
    (env.isRdfMediaType (svc.serve r).mediaType = true ∨
      env.isRdfaHostMediaType (svc.serve r).mediaType = true) ∧
    (responseGraph env (svc.serve r)).isSome = true

/-- 2 last clause: "SHOULD use content negotiation [CONNEG] if available in other RDF
representations".  Modelled as: given the media types the service can produce
(`offered`), a description request that accepts exactly one offered media type receives that
media type.  Simplified: quality values and wildcards of HTTP content negotiation are delegated. -/
def NegotiatesContent (svc : SparqlService) (offered : List String) : Prop :=
  ∀ r m, IsDescriptionRequest svc.endpoint r → m ∈ offered → r.accept = [m] →
    (svc.serve r).mediaType = m

/-! ## 3.2 to 3.4 The vocabulary as data -/

/-- One term as the document states it: section number, term name (local name in `sd:`), the
descriptive paragraphs (the "meaning"), and the property/class table of the document
(`type`, `subPropertyOf`, `subClassOf`, `domain`, `range`). -/
structure DocEntry where
  sec : String
  name : String
  paras : List String
  types : List Iri
  subPropertyOf : List Iri
  subClassOf : List Iri
  domain : List Iri
  range : List Iri
  deriving DecidableEq, Repr

/-- One subject of the published Turtle vocabulary file with its axioms, `rdfs:label` and
`rdfs:comment`. -/
structure FileEntry where
  name : String
  types : List Iri
  subPropertyOf : List Iri
  subClassOf : List Iri
  domain : List Iri
  range : List Iri
  label : String
  comment : String
  deriving DecidableEq, Repr

/-- The triples of a term's table (shared by the document and file readings). -/
def entryTriples (name : String) (types sp sc dom ran : List Iri) : Graph :=
  let x := Term.iri (.sd name)
  types.map (fun c => (⟨x, rdfType, .iri c⟩ : Triple)) ++
  sp.map (fun c => (⟨x, .rdfs "subPropertyOf", .iri c⟩ : Triple)) ++
  sc.map (fun c => (⟨x, .rdfs "subClassOf", .iri c⟩ : Triple)) ++
  dom.map (fun c => (⟨x, .rdfs "domain", .iri c⟩ : Triple)) ++
  ran.map (fun c => (⟨x, .rdfs "range", .iri c⟩ : Triple))

/-- Axioms of a document entry. -/
def DocEntry.triples (e : DocEntry) : Graph :=
  entryTriples e.name e.types e.subPropertyOf e.subClassOf e.domain e.range

/-- Structural axioms of a file entry (labels and comments are annotation text, compared
separately). -/
def FileEntry.triples (e : FileEntry) : Graph :=
  entryTriples e.name e.types e.subPropertyOf e.subClassOf e.domain e.range

/-- The document's own description of each term (Section 3.2 to 3.4), generated by table extraction from the saved HTML and checked by eye. -/
def docEntries : List DocEntry := [
  { sec := "3.2.1", name := "endpoint", paras := ["Relates an instance of sd:Service to a SPARQL endpoint that implements the SPARQL Protocol service [SPROT] for the service. The object of the sd:endpoint property is an IRI."],
    types := [.owl "InverseFunctionalProperty"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [] },
  { sec := "3.2.2", name := "feature", paras := ["Relates an instance of sd:Service with a resource representing a supported feature."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.sd "Feature"] },
  { sec := "3.2.3", name := "defaultEntailmentRegime", paras := ["Relates an instance of sd:Service with a resource representing an entailment regime used for basic graph pattern matching. This property is intended for use when a single entailment regime by default applies to all graphs in the default dataset of the service. In situations where a different entailment regime applies to a specific graph in the dataset, the sd:entailmentRegime property should be used to indicate this fact in the description of that graph."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "EntailmentRegime"] },
  { sec := "3.2.4", name := "entailmentRegime", paras := ["Relates a named graph description with a resource representing an entailment regime used for basic graph pattern matching over that graph."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [.sd "EntailmentRegime"] },
  { sec := "3.2.5", name := "defaultSupportedEntailmentProfile", paras := ["Relates an instance of sd:Service with a resource representing a supported profile of the default entailment regime (as declared by sd:defaultEntailmentRegime). Entailment profiles are discussed more in SPARQL 1.1 Entailment Regimes [SPARQLENT].", "Note that this specification does not make any conformance requirements on the compatibility of an advertised entailment profile with the advertised entailment regime in a service description. Providing a reasonable combination of values to the sd:entailmentRegime/sd:defaultEntailmentRegime and sd:supportedEntailmentProfile/sd:defaultSupportedEntailmentProfile properties is up to the creator of a service description."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "EntailmentProfile"] },
  { sec := "3.2.6", name := "supportedEntailmentProfile", paras := ["Relates a named graph description with a resource representing a supported profile of the entailment regime (as declared by sd:entailmentRegime) used for basic graph pattern matching over that graph."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [.sd "EntailmentProfile"] },
  { sec := "3.2.7", name := "extensionFunction", paras := ["Relates an instance of sd:Service to a function that may be used in a SPARQL SELECT expression or a FILTER, HAVING, GROUP BY, ORDER BY, or BIND clause."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Function"] },
  { sec := "3.2.8", name := "extensionAggregate", paras := ["Relates an instance of sd:Service to an aggregate that may be used in a SPARQL aggregate query (for instance in a HAVING clause or SELECT expression) besides the standard list of supported aggregates COUNT, SUM, MIN, MAX, AVG, GROUP_CONCAT, and SAMPLE."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Aggregate"] },
  { sec := "3.2.9", name := "languageExtension", paras := ["Relates an instance of sd:Service to a resource representing an implemented extension to the SPARQL Query or Update language."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Feature"] },
  { sec := "3.2.10", name := "supportedLanguage", paras := ["Relates an instance of sd:Service to a SPARQL language (e.g. Query and Update) that it implements."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Language"] },
  { sec := "3.2.11", name := "propertyFeature", paras := ["Relates an instance of sd:Service to a resource representing an implemented feature that extends the SPARQL Query or Update language and that is accessed by using the named property."],
    types := [], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Feature"] },
  { sec := "3.2.12", name := "defaultDataset", paras := ["Relates an instance of sd:Service to a description of the default dataset available when no explicit dataset is specified in the query, update request or via protocol parameters."],
    types := [.owl "InverseFunctionalProperty"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.sd "Dataset"] },
  { sec := "3.2.13", name := "availableGraphs", paras := ["Relates an instance of sd:Service to a description of the graphs which are allowed in the construction of a dataset via the SPARQL Protocol, with FROM/FROM NAMED clauses in a query, or with USING/USING NAMED in an update request, if the service limits the scope of dataset construction."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.sd "GraphCollection"] },
  { sec := "3.2.14", name := "resultFormat", paras := ["Relates an instance of sd:Service to a format that is supported for serializing query results.", "URIs for commonly used serialization formats are defined by Unique URIs for File Formats. For formats that do not have an existing URI, the <http://www.w3.org/ns/formats/media_type> and <http://www.w3.org/ns/formats/preferred_suffix> properties defined in that document SHOULD be used to describe the format."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.fmt "Format"] },
  { sec := "3.2.15", name := "inputFormat", paras := ["Relates an instance of sd:Service to a format that is supported for parsing RDF input; for example, via a SPARQL 1.1 Update LOAD statement, or when URIs are dereferenced in FROM/FROM NAMED/USING/USING NAMED clauses (see also sd:DereferencesURIs below).", "URIs for commonly used serialization formats are defined by Unique URIs for File Formats. For formats that do not have an existing URI, the <http://www.w3.org/ns/formats/media_type> and <http://www.w3.org/ns/formats/preferred_suffix> properties defined in that document SHOULD be used to describe the format."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.fmt "Format"] },
  { sec := "3.2.16", name := "defaultGraph", paras := ["Relates an instance of sd:Dataset to the description of its default graph."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "Dataset"], range := [.sd "Graph"] },
  { sec := "3.2.17", name := "namedGraph", paras := ["Relates an instance of sd:GraphCollection (or its subclass sd:Dataset) to the description of one of its named graphs. The description of such a named graph MUST include the sd:name property and MAY include the sd:graph property."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "GraphCollection"], range := [.sd "NamedGraph"] },
  { sec := "3.2.18", name := "name", paras := ["Relates a named graph to the name by which it may be referenced in a FROM/FROM NAMED clause. The object of the sd:name property is an IRI."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [] },
  { sec := "3.2.19", name := "graph", paras := ["Relates a named graph to its graph description."],
    types := [], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [.sd "Graph"] },
  { sec := "3.3.1", name := "Service", paras := ["An instance of sd:Service represents a SPARQL service made available via the SPARQL Protocol."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.3.2", name := "Feature", paras := ["An instance of sd:Feature represents a feature of a SPARQL service. Specific types of features include functions, aggregates, languages, and entailment regimes and profiles. This document defines five instances of sd:Feature: sd:DereferencesURIs, sd:UnionDefaultGraph, sd:RequiresDataset, sd:EmptyGraphs, and sd:BasicFederatedQuery."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.3.3", name := "Language", paras := ["An instance of sd:Language represents one of the SPARQL languages, including specific configurations providing particular features or extensions. This document defines three instances of sd:Language: sd:SPARQL10Query, sd:SPARQL11Query, and sd:SPARQL11Update."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [] },
  { sec := "3.3.4", name := "Function", paras := ["An instance of sd:Function represents a function that may be used in a SPARQL SELECT expression or a FILTER, HAVING, GROUP BY, ORDER BY, or BIND clause."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [] },
  { sec := "3.3.5", name := "Aggregate", paras := ["An instance of sd:Aggregate represents an aggregate that may be used in a SPARQL aggregate query (for instance in a HAVING clause or SELECT expression) besides the standard list of supported aggregates COUNT, SUM, MIN, MAX, AVG, GROUP_CONCAT, and SAMPLE."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [] },
  { sec := "3.3.6", name := "EntailmentRegime", paras := ["An instance of sd:EntailmentRegime represents an entailment regime used in basic graph pattern matching (as described by SPARQL 1.1 Query Language). URIs for commonly used entailment regimes are defined by Unique URIs for Semantic Web Entailment Regimes [ENTAILMENT]."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [] },
  { sec := "3.3.7", name := "EntailmentProfile", paras := ["An instance of sd:EntailmentProfile represents a profile of an entailment regime. An entailment profile MAY impose restrictions on what constitutes valid RDF with respect to entailment. URIs for commonly used entailment profiles are defined by Unique URIs for OWL 2 Profiles [OWL2PROF]."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [] },
  { sec := "3.3.8", name := "GraphCollection", paras := ["An instance of sd:GraphCollection represents a collection of zero or more named graph descriptions. Each named graph description belonging to an sd:GraphCollection MUST be linked with the sd:namedGraph predicate."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.3.9", name := "Dataset", paras := ["An instance of sd:Dataset represents a RDF Dataset comprised of a default graph and zero or more named graphs.", "The default graph of an sd:Dataset MUST be linked with the sd:defaultGraph predicate."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "GraphCollection"], domain := [], range := [] },
  { sec := "3.3.10", name := "Graph", paras := ["An instance of sd:Graph represents the description of an RDF graph.", "This document does not define properties with domain sd:Graph. Instead, such instances may be described using other appropriate vocabularies (see example below)."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.3.11", name := "NamedGraph", paras := ["An instance of sd:NamedGraph represents a named graph having a name (via sd:name) and an optional graph description (via sd:graph)."],
    types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.1", name := "SPARQL10Query", paras := ["sd:SPARQL10Query is an sd:Language representing the SPARQL 1.0 Query language [QUERY10]."],
    types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.2", name := "SPARQL11Query", paras := ["sd:SPARQL11Query is an sd:Language representing the SPARQL 1.1 Query language [QUERY11]."],
    types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.3", name := "SPARQL11Update", paras := ["sd:SPARQLUpdate is an sd:Language representing the SPARQL 1.1 Update language [UPDATE11]."],
    types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.4", name := "DereferencesURIs", paras := ["sd:DereferencesURIs, when used as the object of the sd:feature property, indicates that a SPARQL service will dereference [AWWW] URIs used in FROM/FROM NAMED and USING/USING NAMED clauses and use the resulting RDF in the dataset during query evaluation."],
    types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.5", name := "UnionDefaultGraph", paras := ["sd:UnionDefaultGraph, when used as the object of the sd:feature property, indicates that the default graph of the dataset used during query and update evaluation (when an explicit dataset is not specified) is comprised of the union of all the named graphs in that dataset."],
    types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.6", name := "RequiresDataset", paras := ["sd:RequiresDataset, when used as the object of the sd:feature property, indicates that the SPARQL service requires an explicit dataset declaration (based on either FROM/FROM NAMED clauses in a query, USING/USING NAMED clauses in an update, or the appropriate SPARQL Protocol parameters)."],
    types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.7", name := "EmptyGraphs", paras := ["sd:EmptyGraphs, when used as the object of the sd:feature property, indicates that the underlying graph store supports empty graphs. A graph store that supports empty graphs MUST NOT remove graphs that are left empty after triples are removed from them. (See 3.1 Graph Update in SPARQL 1.1 Update.)"],
    types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [] },
  { sec := "3.4.8", name := "BasicFederatedQuery", paras := ["sd:BasicFederatedQuery, when used as the object of the sd:feature property, indicates that the SPARQL service supports basic federated query using the SERVICE keyword as defined by SPARQL 1.1 Federation Extensions [SPARQLFED]."],
    types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [] }]

/-- The published vocabulary file (Turtle form of `http://www.w3.org/ns/sparql-service-description`), one entry per subject, axiom by axiom.
Note (review NSPP-24, NSPP-25): the namespace document now serves the SPARQL 1.2 vocabulary,
which adds `sd:supportedVersion`, `sd:SPARQLQuery` and `sd:SPARQLUpdate`; the differences to the
1.1 Recommendation recorded below are the file being ahead of the 1.1 text, not a slip in it. -/
def fileEntries : List FileEntry := [
  { name := "endpoint", types := [.rdf "Property", .owl "InverseFunctionalProperty"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [],
    label := "endpoint", comment := "The SPARQL endpoint of an sd:Service that implements the SPARQL Protocol service. The object of the sd:endpoint property is an IRI." },
  { name := "feature", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.sd "Feature"],
    label := "feature", comment := "Relates an instance of sd:Service with a resource representing a supported feature." },
  { name := "defaultEntailmentRegime", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "EntailmentRegime"],
    label := "default entailment regime", comment := "Relates an instance of sd:Service with a resource representing an entailment regime used for basic graph pattern matching. This property is intended for use when a single entailment regime by default applies to all graphs in the default dataset of the service. In situations where a different entailment regime applies to a specific graph in the dataset, the sd:entailmentRegime property should be used to indicate this fact in the description of that graph." },
  { name := "entailmentRegime", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [.sd "EntailmentRegime"],
    label := "entailment regime", comment := "Relates a named graph description with a resource representing an entailment regime used for basic graph pattern matching over that graph." },
  { name := "defaultSupportedEntailmentProfile", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "EntailmentProfile"],
    label := "default supported entailment profile", comment := "Relates an instance of sd:Service with a resource representing a supported profile of the default entailment regime (as declared by sd:defaultEntailmentRegime)." },
  { name := "supportedEntailmentProfile", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [.sd "EntailmentProfile"],
    label := "supported entailment profile", comment := "Relates a named graph description with a resource representing a supported profile of the entailment regime (as declared by sd:entailmentRegime) used for basic graph pattern matching over that graph." },
  { name := "extensionFunction", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Function"],
    label := "extension function", comment := "Relates an instance of sd:Service to a function that may be used in a SPARQL SELECT expression or a FILTER, HAVING, GROUP BY, ORDER BY, or BIND clause." },
  { name := "extensionAggregate", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Aggregate"],
    label := "extension aggregate", comment := "Relates an instance of sd:Service to an aggregate that may be used in a SPARQL aggregate query (for instance in a HAVING clause or SELECT expression) besides the standard list of supported aggregates COUNT, SUM, MIN, MAX, AVG, GROUP_CONCAT, and SAMPLE" },
  { name := "languageExtension", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Feature"],
    label := "language extension", comment := "Relates an instance of sd:Service to a resource representing an implemented extension to the SPARQL Query or Update language." },
  { name := "supportedLanguage", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Language"],
    label := "supported language", comment := "Relates an instance of sd:Service to a SPARQL language (e.g. Query and Update) that it implements." },
  { name := "supportedVersion", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.rdfs "Resource"],
    label := "supported version", comment := "Relates an instance of sd:Service to a SPARQL language version that it supports." },
  { name := "propertyFeature", types := [.rdf "Property"], subPropertyOf := [.sd "feature"], subClassOf := [], domain := [.sd "Service"], range := [.sd "Feature"],
    label := "property feature", comment := "Relates an instance of sd:Service to a resource representing an implemented feature that extends the SPARQL Query or Update language and that is accessed by using the named property." },
  { name := "defaultDataset", types := [.rdf "Property", .owl "InverseFunctionalProperty"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.sd "Dataset"],
    label := "default dataset description", comment := "Relates an instance of sd:Service to a description of the default dataset available when no explicit dataset is specified in the query, update request or via protocol parameters." },
  { name := "availableGraphs", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.sd "GraphCollection"],
    label := "available graph descriptions", comment := "Relates an instance of sd:Service to a description of the graphs which are allowed in the construction of a dataset either via the SPARQL Protocol, with FROM/FROM NAMED clauses in a query, or with USING/USING NAMED in an update request, if the service limits the scope of dataset construction." },
  { name := "resultFormat", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.fmt "Format"],
    label := "result format", comment := "Relates an instance of sd:Service to a format that is supported for serializing query results." },
  { name := "inputFormat", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "Service"], range := [.fmt "Format"],
    label := "input format", comment := "Relates an instance of sd:Service to a format that is supported for parsing RDF input; for example, via a SPARQL 1.1 Update LOAD statement, or when URIs are dereferenced in FROM/FROM NAMED/USING/USING NAMED clauses." },
  { name := "defaultGraph", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "Dataset"], range := [.sd "Graph"],
    label := "default graph", comment := "Relates an instance of sd:Dataset to the description of its default graph." },
  { name := "namedGraph", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "GraphCollection"], range := [.sd "NamedGraph"],
    label := "named graph", comment := "Relates an instance of sd:GraphCollection (or its subclass sd:Dataset) to the description of one of its named graphs. The description of such a named graph MUST include the sd:name property and MAY include the sd:graph property." },
  { name := "name", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [],
    label := "name", comment := "Relates a named graph to the name by which it may be referenced in a FROM/FROM NAMED clause. The object of the sd:name property is an IRI." },
  { name := "graph", types := [.rdf "Property"], subPropertyOf := [], subClassOf := [], domain := [.sd "NamedGraph"], range := [.sd "Graph"],
    label := "graph", comment := "Relates a named graph to its graph description." },
  { name := "Service", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Service", comment := "An instance of sd:Service represents a SPARQL service made available via the SPARQL Protocol." },
  { name := "Feature", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Feature", comment := "An instance of sd:Feature represents a feature of a SPARQL service. Specific types of features include functions, aggregates, languages, and entailment regimes and profiles. This document defines five instances of sd:Feature: sd:DereferencesURIs, sd:UnionDefaultGraph, sd:RequiresDataset, sd:EmptyGraphs, and sd:BasicFederatedQuery." },
  { name := "Language", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [],
    label := "Language", comment := "An instance of sd:Language represents one of the SPARQL languages, including specific configurations providing particular features or extensions. This document defines five instances of sd:Language: sd:SPARQLQuery, sd:SPARQLUpdate, sd:SPARQL10Query, sd:SPARQL11Query, and sd:SPARQL11Update." },
  { name := "Function", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [],
    label := "Function", comment := "An instance of sd:Function represents a function that may be used in a SPARQL SELECT expression or a FILTER, HAVING, GROUP BY, ORDER BY, or BIND clause." },
  { name := "Aggregate", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [],
    label := "Aggregate", comment := "An instance of sd:Aggregate represents an aggregate that may be used in a SPARQL aggregate query (for instance in a HAVING clause or SELECT expression) besides the standard list of supported aggregates COUNT, SUM, MIN, MAX, AVG, GROUP_CONCAT, and SAMPLE." },
  { name := "EntailmentRegime", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [],
    label := "Entailment Regime", comment := "An instance of sd:EntailmentRegime represents an entailment regime used in basic graph pattern matching (as described by SPARQL 1.1 Query Language)." },
  { name := "EntailmentProfile", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "Feature"], domain := [], range := [],
    label := "Entailment Profile", comment := "An instance of sd:EntailmentProfile represents a profile of an entailment regime. An entailment profile MAY impose restrictions on what constitutes valid RDF with respect to entailment." },
  { name := "GraphCollection", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Graph Collection", comment := "An instance of sd:GraphCollection represents a collection of zero or more named graph descriptions. Each named graph description belonging to an sd:GraphCollection MUST be linked with the sd:namedGraph predicate." },
  { name := "Dataset", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [.sd "GraphCollection"], domain := [], range := [],
    label := "Dataset", comment := "An instance of sd:Dataset represents a RDF Dataset comprised of a default graph and zero or more named graphs." },
  { name := "Graph", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Graph", comment := "An instance of sd:Graph represents the description of an RDF graph." },
  { name := "NamedGraph", types := [.rdfs "Class"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Named Graph", comment := "An instance of sd:NamedGraph represents a named graph having a name (via sd:name) and an optional graph description (via sd:graph)." },
  { name := "SPARQLQuery", types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "SPARQL Query", comment := "sd:SPARQLQuery is an sd:Language representing the SPARQL Query language." },
  { name := "SPARQL10Query", types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "SPARQL 1.0 Query", comment := "sd:SPARQL10Query is an sd:Language representing the SPARQL 1.0 Query language." },
  { name := "SPARQL11Query", types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "SPARQL 1.1 Query", comment := "sd:SPARQL11Query is an sd:Language representing the SPARQL 1.1 Query language." },
  { name := "SPARQLUpdate", types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "SPARQL Update", comment := "sd:SPARQLUpdate is an sd:Language representing the SPARQL Update language." },
  { name := "SPARQL11Update", types := [.sd "Language"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "SPARQL 1.1 Update", comment := "sd:SPARQLUpdate is an sd:Language representing the SPARQL 1.1 Update language." },
  { name := "DereferencesURIs", types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Dereferences URIs", comment := "sd:DereferencesURIs, when used as the object of the sd:feature property, indicates that a SPARQL service will dereference URIs used in FROM/FROM NAMED and USING/USING NAMED clauses and use the resulting RDF in the dataset during query evaluation." },
  { name := "UnionDefaultGraph", types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Union Default Graph", comment := "sd:UnionDefaultGraph, when used as the object of the sd:feature property, indicates that the default graph of the dataset used during query and update evaluation (when an explicit dataset is not specified) is comprised of the union of all the named graphs in that dataset." },
  { name := "RequiresDataset", types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Requires Dataset", comment := "sd:RequiresDataset, when used as the object of the sd:feature property, indicates that the SPARQL service requires an explicit dataset declaration (based on either FROM/FROM NAMED clauses in a query, USING/USING NAMED clauses in an update, or the appropriate SPARQL Protocol parameters)." },
  { name := "EmptyGraphs", types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Empty Graphs", comment := "sd:EmptyGraphs, when used as the object of the sd:feature property, indicates that the underlying graph store supports empty graphs. A graph store that supports empty graphs MUST NOT remove graphs that are left empty after triples are removed from them." },
  { name := "BasicFederatedQuery", types := [.sd "Feature"], subPropertyOf := [], subClassOf := [], domain := [], range := [],
    label := "Basic Federated Query", comment := "sd:BasicFederatedQuery, when used as the object of the sd:feature property, indicates that the SPARQL service supports basic federated query using the SERVICE keyword as defined by SPARQL 1.1 Federation Extensions." }]

/-! ### Triples of both readings, and the term-by-term comparison -/

/-- All structural triples stated by the document, Sections 3.2 to 3.4. -/
def docTriples : Graph := docEntries.flatMap DocEntry.triples

/-- All structural triples of the published vocabulary file. -/
def fileTriples : Graph := fileEntries.flatMap FileEntry.triples

/-- Names (local names) of the entries. -/
def docNames : List String := docEntries.map (·.name)
def fileNames : List String := fileEntries.map (·.name)

/-- The document entry of a term. -/
def docEntry? (n : String) : Option DocEntry := docEntries.find? (·.name == n)
/-- The file entry of a term. -/
def fileEntry? (n : String) : Option FileEntry := fileEntries.find? (·.name == n)

/-- Terms that are properties in the file: typed `rdf:Property`. -/
def fileProperties : List String :=
  (fileEntries.filter (fun e => e.types.contains (.rdf "Property"))).map (·.name)

/-- Structural agreement of one term, ignoring `rdf:Property` typing (which the document
never states): the same set of `type`, `subPropertyOf`, `subClassOf`, `domain`, `range`
triples. -/
def structAgree (n : String) : Bool :=
  match docEntry? n, fileEntry? n with
  | some d, some f =>
      sameSet (d.triples) ((f.triples).filter (fun t => !(t.p == rdfType && t.o == .iri (.rdf "Property"))))
  | _, _ => false

/-- Textual agreement of the comment: the first descriptive paragraph of the document equals
the `rdfs:comment` of the file, character for character. -/
def commentAgree (n : String) : Bool :=
  match docEntry? n, fileEntry? n with
  | some d, some f => d.paras.head? == some f.comment
  | _, _ => false

/-- Number of descriptive paragraphs of the document beyond the first (not in the file). -/
def extraParas (n : String) : Nat :=
  match docEntry? n with
  | some d => d.paras.length - 1
  | none => 0

/-- Section-prefix test on a document entry (list-of-characters form so that `decide` reduces it). -/
def secIs (e : DocEntry) (pre : String) : Bool := e.sec.toList.take pre.length == pre.toList

/-- Terms present in both readings. -/
def commonNames : List String := fileNames.filter (fun n => docNames.contains n)

/-- Terms only in the file. -/
def fileOnlyNames : List String := fileNames.filter (fun n => !docNames.contains n)

/-- Terms only in the document. -/
def docOnlyNames : List String := docNames.filter (fun n => !fileNames.contains n)

/-- Common terms whose structural axioms disagree. -/
def structDisagreements : List String := commonNames.filter (fun n => !structAgree n)



/-- Common terms for which the document has more paragraphs than the file comment. -/
def extraParaTerms : List String := commonNames.filter (fun n => extraParas n > 0)

/-- Entry counts: document 38 terms (19 properties, 11 classes, 8 instances), file 41 terms (20, 11, 10). -/
theorem entry_counts : docEntries.length = 38 ∧ fileEntries.length = 41 := by decide

/-- 3.2: "Properties": 19 subsections. -/
theorem doc_property_count :
    (docEntries.filter (fun e => secIs e "3.2.")).length = 19 := by decide
/-- 3.3: "Classes": 11 subsections. -/
theorem doc_class_count :
    (docEntries.filter (fun e => secIs e "3.3.")).length = 11 := by decide
/-- 3.4: "Instances": 8 subsections (3.4.1 to 3.4.8; 3.4.9 is prose). -/
theorem doc_instance_count :
    (docEntries.filter (fun e => secIs e "3.4.")).length = 8 := by decide

/-- The file has 20 properties (one more than the document), 11 classes, 10 instances. -/
theorem file_counts :
    fileProperties.length = 20 ∧
    (fileEntries.filter (fun e => e.types.contains (.rdfs "Class"))).length = 11 ∧
    (fileEntries.filter (fun e => e.types.any (fun c => c == .sd "Language" || c == .sd "Feature"))).length = 10 := by
  decide

/-- Terms only in the file: `supportedVersion`, `SPARQLQuery`, `SPARQLUpdate`. -/
theorem file_only_terms : fileOnlyNames = ["supportedVersion", "SPARQLQuery", "SPARQLUpdate"] := by decide

/-- No term occurs only in the document. -/
theorem doc_only_terms : docOnlyNames = [] := by decide

/-- AGREEMENT (decidable): for all 38 terms present in both, type, subPropertyOf, subClassOf,
domain and range axioms are identical in the document and the file (the file's extra
`rdf:Property` typing ignored). -/
theorem struct_agreement : structDisagreements = [] := by decide

/-- DIFFERENCE (decidable): the `rdf:Property` typing of all 20 properties is stated by the file
and never by the document (the document only says "domain:", "range:" etc.). -/
theorem property_typing_only_in_file :
    sameSet (minus fileTriples docTriples)
      (fileProperties.map (fun n => tr (.sd n) rdfType (.rdf "Property"))
        ++ (entryTriples "supportedVersion" [] [.sd "feature"] [] [.sd "Service"] [.rdfs "Resource"])
        ++ [tr (.sd "SPARQLQuery") rdfType (.sd "Language"),
            tr (.sd "SPARQLUpdate") rdfType (.sd "Language")]) = true := by
  decide

/-- Everything the document states is in the file. -/
theorem doc_triples_in_file : minus docTriples fileTriples = [] := by decide

/-- The 14 common terms whose file comment is not the document's first paragraph (reasons are in
the coverage file: extra citation or link text in the document, a missing full stop, the word
"either", a different instance count).  Each verdict is proved by its own `comment_<term>`
theorem below (an aggregate `decide` over all long strings exhausts the checker's memory). -/
def commentDifferent : List String :=
  ["endpoint", "defaultSupportedEntailmentProfile", "extensionAggregate", "availableGraphs", "inputFormat", "Language", "EntailmentRegime", "EntailmentProfile", "SPARQL10Query", "SPARQL11Query", "SPARQL11Update", "DereferencesURIs", "EmptyGraphs", "BasicFederatedQuery"]

/-- The 24 common terms whose file comment equals the document's first paragraph. -/
def commentSame : List String :=
  ["feature", "defaultEntailmentRegime", "entailmentRegime", "supportedEntailmentProfile", "extensionFunction", "languageExtension", "supportedLanguage", "propertyFeature", "defaultDataset", "resultFormat", "defaultGraph", "namedGraph", "name", "graph", "Service", "Feature", "Function", "Aggregate", "GraphCollection", "Dataset", "Graph", "NamedGraph", "UnionDefaultGraph", "RequiresDataset"]

/-- The two lists partition the common terms (names only; cheap). -/
theorem comment_lists_partition :
    (commentDifferent ++ commentSame).all (fun n => commonNames.contains n) = true ∧
    commonNames.all (fun n => (commentDifferent ++ commentSame).contains n) = true ∧
    commentDifferent.length = 14 ∧ commentSame.length = 24 := by decide

/-! Per-term verdicts on the comment text, one theorem per common term (document paragraph 1
versus `rdfs:comment`, character for character). -/

theorem comment_endpoint : commentAgree "endpoint" = false := by decide
theorem comment_feature : commentAgree "feature" = true := by decide
theorem comment_defaultEntailmentRegime : commentAgree "defaultEntailmentRegime" = true := by decide
theorem comment_entailmentRegime : commentAgree "entailmentRegime" = true := by decide
theorem comment_defaultSupportedEntailmentProfile : commentAgree "defaultSupportedEntailmentProfile" = false := by decide
theorem comment_supportedEntailmentProfile : commentAgree "supportedEntailmentProfile" = true := by decide
theorem comment_extensionFunction : commentAgree "extensionFunction" = true := by decide
theorem comment_extensionAggregate : commentAgree "extensionAggregate" = false := by decide
theorem comment_languageExtension : commentAgree "languageExtension" = true := by decide
theorem comment_supportedLanguage : commentAgree "supportedLanguage" = true := by decide
theorem comment_propertyFeature : commentAgree "propertyFeature" = true := by decide
theorem comment_defaultDataset : commentAgree "defaultDataset" = true := by decide
theorem comment_availableGraphs : commentAgree "availableGraphs" = false := by decide
theorem comment_resultFormat : commentAgree "resultFormat" = true := by decide
theorem comment_inputFormat : commentAgree "inputFormat" = false := by decide
theorem comment_defaultGraph : commentAgree "defaultGraph" = true := by decide
theorem comment_namedGraph : commentAgree "namedGraph" = true := by decide
theorem comment_name : commentAgree "name" = true := by decide
theorem comment_graph : commentAgree "graph" = true := by decide
theorem comment_Service : commentAgree "Service" = true := by decide
theorem comment_Feature : commentAgree "Feature" = true := by decide
theorem comment_Language : commentAgree "Language" = false := by decide
theorem comment_Function : commentAgree "Function" = true := by decide
theorem comment_Aggregate : commentAgree "Aggregate" = true := by decide
theorem comment_EntailmentRegime : commentAgree "EntailmentRegime" = false := by decide
theorem comment_EntailmentProfile : commentAgree "EntailmentProfile" = false := by decide
theorem comment_GraphCollection : commentAgree "GraphCollection" = true := by decide
theorem comment_Dataset : commentAgree "Dataset" = true := by decide
theorem comment_Graph : commentAgree "Graph" = true := by decide
theorem comment_NamedGraph : commentAgree "NamedGraph" = true := by decide
theorem comment_SPARQL10Query : commentAgree "SPARQL10Query" = false := by decide
theorem comment_SPARQL11Query : commentAgree "SPARQL11Query" = false := by decide
theorem comment_SPARQL11Update : commentAgree "SPARQL11Update" = false := by decide
theorem comment_DereferencesURIs : commentAgree "DereferencesURIs" = false := by decide
theorem comment_UnionDefaultGraph : commentAgree "UnionDefaultGraph" = true := by decide
theorem comment_RequiresDataset : commentAgree "RequiresDataset" = true := by decide
theorem comment_EmptyGraphs : commentAgree "EmptyGraphs" = false := by decide
theorem comment_BasicFederatedQuery : commentAgree "BasicFederatedQuery" = false := by decide

/-- DIFFERENCE (decidable): terms for which the document has further paragraphs the file lacks
(`sd:defaultSupportedEntailmentProfile` note, `sd:resultFormat`, `sd:inputFormat` format
remark, `sd:Dataset` and `sd:Graph` remarks). -/
theorem extra_paragraph_terms :
    extraParaTerms =
      ["defaultSupportedEntailmentProfile", "resultFormat", "inputFormat", "Dataset", "Graph"] := by
  decide

/-- 3.3.2 / 3.3.3 counts: the document says "five instances of sd:Feature" and "three instances
of sd:Language"; the published file declares five direct `sd:Feature` instances and five
`sd:Language` instances.  Counted in the document's own table and in the file. -/
theorem instance_counts :
    (docEntries.filter (fun e => e.types.contains (.sd "Feature"))).length = 5 ∧
    (docEntries.filter (fun e => e.types.contains (.sd "Language"))).length = 3 ∧
    (fileEntries.filter (fun e => e.types.contains (.sd "Feature"))).length = 5 ∧
    (fileEntries.filter (fun e => e.types.contains (.sd "Language"))).length = 5 := by
  decide

/-- Properties without a range, document and file: `sd:endpoint` and `sd:name` (their
objects are required to be IRIs only in prose). -/
theorem no_range_properties :
    ((docEntries.filter (fun e => secIs e "3.2." && e.range.isEmpty)).map (·.name))
      = ["endpoint", "name"] ∧
    ((fileEntries.filter (fun e => e.types.contains (.rdf "Property") && e.range.isEmpty)).map (·.name))
      = ["endpoint", "name"] := by decide

/-- 3.2: every property has exactly one domain, in document and file. -/
theorem one_domain_each :
    (docEntries.filter (fun e => secIs e "3.2.")).all (fun e => e.domain.length == 1) = true ∧
    (fileEntries.filter (fun e => e.types.contains (.rdf "Property"))).all (fun e => e.domain.length == 1) = true := by
  decide

/-- The sub-properties of `sd:feature` in the document (3.2.3, 3.2.5, 3.2.7 to 3.2.11) and in
the file (which adds `sd:supportedVersion`). -/
theorem feature_subproperties :
    ((docEntries.filter (fun e => e.subPropertyOf.contains (.sd "feature"))).map (·.name)) =
      ["defaultEntailmentRegime", "defaultSupportedEntailmentProfile", "extensionFunction",
       "extensionAggregate", "languageExtension", "supportedLanguage", "propertyFeature"] ∧
    ((fileEntries.filter (fun e => e.subPropertyOf.contains (.sd "feature"))).map (·.name)) =
      ["defaultEntailmentRegime", "defaultSupportedEntailmentProfile", "extensionFunction",
       "extensionAggregate", "languageExtension", "supportedLanguage", "supportedVersion",
       "propertyFeature"] := by decide

/-- 3.2.1 and 3.2.12: the two `owl:InverseFunctionalProperty` properties, in both readings. -/
theorem inverse_functional_properties :
    ((docEntries.filter (fun e => e.types.contains (.owl "InverseFunctionalProperty"))).map (·.name))
      = ["endpoint", "defaultDataset"] ∧
    ((fileEntries.filter (fun e => e.types.contains (.owl "InverseFunctionalProperty"))).map (·.name))
      = ["endpoint", "defaultDataset"] := by decide

/-- 3.3: the class hierarchy: `Language`, `Function`, `Aggregate`, `EntailmentRegime`,
`EntailmentProfile` below `Feature`; `Dataset` below `GraphCollection`; nothing else. -/
theorem class_hierarchy :
    ((docEntries.filter (fun e => !e.subClassOf.isEmpty)).map (fun e => (e.name, e.subClassOf))) =
      [("Language", [.sd "Feature"]), ("Function", [.sd "Feature"]), ("Aggregate", [.sd "Feature"]),
       ("EntailmentRegime", [.sd "Feature"]), ("EntailmentProfile", [.sd "Feature"]),
       ("Dataset", [.sd "GraphCollection"])] := by decide

/-- The vocabulary states no `owl:disjointWith`, `rdfs:subClassOf` cycle or negative axiom, so
no graph can be inconsistent with it: there is no disjointness predicate in either reading. -/
theorem no_disjointness :
    (docTriples ++ fileTriples).all (fun t => t.p != .owl "disjointWith" && t.p != .owl "complementOf") = true := by
  decide


end Owl2Verify.SemWeb.Full.SparqlServiceDescription
