import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Example1
import Owl2Verify.SemWeb.Full.SparqlServiceDescription.Negotiation

/-!
# Section 4: the HTTP traces of the example, transcribed

"The following HTTP traces illustrate the retrieval of a service description from the SPARQL
endpoint http://www.example/sparql/."  Each request and response is transcribed field by field
(start line, every header, body verbatim).  Parsing the bodies is delegated; their hand-parsed
graphs are `exampleRdfXml` and `exampleTurtle`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlServiceDescription

set_option maxRecDepth 100000

/-- An HTTP request message as printed: request line (method, request target, version) and the
header fields in order. -/
structure HttpRequestTrace where
  method : Method
  target : String
  version : String
  headers : List (String × String)
  deriving DecidableEq, Repr

/-- An HTTP response message as printed: status line, header fields in order, body. -/
structure HttpResponseTrace where
  version : String
  status : Nat
  reason : String
  headers : List (String × String)
  body : String
  deriving DecidableEq, Repr

/-- Value of the first header field with name `n`. -/
def header? (hs : List (String × String)) (n : String) : Option String :=
  (hs.find? (fun h => h.1 == n)).map (·.2)

/-- The request as the abstract `HttpRequest` of Section 2: URL `http://` + Host + target (the
targets of the document have no query string), `Accept` as one media range per element. -/
def HttpRequestTrace.toRequest (t : HttpRequestTrace) : HttpRequest :=
  { method := t.method,
    url := "http://" ++ (header? t.headers "Host").getD "" ++ t.target,
    query := none,
    accept := (header? t.headers "Accept").toList }

/-- The response as the abstract `HttpResponse`: status, `Content-Type`, body. -/
def HttpResponseTrace.toResponse (t : HttpResponseTrace) : HttpResponse :=
  ⟨t.status, (header? t.headers "Content-Type").getD "", t.body⟩

/-- 4.1: the body of the RDF/XML response, verbatim. -/
def rdfXmlBody : String :=
  "<?xml version=\"1.0\" encoding=\"utf-8\"?>
<rdf:RDF
   xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"
   xmlns:sd=\"http://www.w3.org/ns/sparql-service-description#\"
   xmlns:prof=\"http://www.w3.org/ns/owl-profile/\"
   xmlns:void=\"http://rdfs.org/ns/void#\">
  <sd:Service>
    <sd:endpoint rdf:resource=\"http://www.example/sparql/\"/>
    <sd:supportedLanguage rdf:resource=\"http://www.w3.org/ns/sparql-service-description#SPARQL11Query\"/>
    <sd:resultFormat rdf:resource=\"http://www.w3.org/ns/formats/RDF_XML\"/>
    <sd:resultFormat rdf:resource=\"http://www.w3.org/ns/formats/Turtle\"/>
    <sd:feature rdf:resource=\"http://www.w3.org/ns/sparql-service-description#DereferencesURIs\"/>
    <sd:defaultEntailmentRegime rdf:resource=\"http://www.w3.org/ns/entailment/RDFS\"/>
    <sd:extensionFunction>
      <sd:Function rdf:about=\"http://example.org/Distance\"/>
    </sd:extensionFunction>
    <sd:defaultDataset>
      <sd:Dataset>
        <sd:defaultGraph>
          <sd:Graph>
            <void:triples rdf:datatype=\"http://www.w3.org/2001/XMLSchema#integer\">100</void:triples>
          </sd:Graph>
        </sd:defaultGraph>
        <sd:namedGraph>
          <sd:NamedGraph>
            <sd:name rdf:resource=\"http://www.example/named-graph\"/>
            <sd:entailmentRegime rdf:resource=\"http://www.w3.org/ns/entailment/OWL-RDF-Based\"/>
            <sd:supportedEntailmentProfile rdf:resource=\"http://www.w3.org/ns/owl-profile/RL\"/>
            <sd:graph>
              <sd:Graph>
                <void:triples rdf:datatype=\"http://www.w3.org/2001/XMLSchema#integer\">2000</void:triples>
              </sd:Graph>
            </sd:graph>
          </sd:NamedGraph>
        </sd:namedGraph>
      </sd:Dataset>
    </sd:defaultDataset>
  </sd:Service>
</rdf:RDF>
"

/-- 4.2: the body of the Turtle response, verbatim. -/
def turtleBody : String :=
  "@prefix sd: <http://www.w3.org/ns/sparql-service-description#> .
@prefix ent: <http://www.w3.org/ns/entailment/> .
@prefix prof: <http://www.w3.org/ns/owl-profile/> .
@prefix void: <http://rdfs.org/ns/void#> .

[] a sd:Service ;
    sd:endpoint <http://www.example/sparql/> ;
    sd:supportedLanguage sd:SPARQL11Query ;
    sd:resultFormat <http://www.w3.org/ns/formats/RDF_XML>, <http://www.w3.org/ns/formats/Turtle> ;
    sd:extensionFunction <http://example.org/Distance> ;
    sd:feature sd:DereferencesURIs ;
    sd:defaultEntailmentRegime ent:RDFS ;
    sd:defaultDataset [
        a sd:Dataset ;
        sd:defaultGraph [
            a sd:Graph ;
            void:triples 100
        ] ;
        sd:namedGraph [
            a sd:NamedGraph ;
            sd:name <http://www.example/named-graph> ;
            sd:entailmentRegime ent:OWL-RDF-Based ;
            sd:supportedEntailmentProfile prof:RL ;
            sd:graph [
                a sd:Graph ;
                void:triples 2000
            ]
        ]
    ] .

<http://example.org/Distance> a sd:Function .
"

/-- 4.1 request: "GET /sparql/ HTTP/1.1 / Host: www.example". -/
def trace41Request : HttpRequestTrace :=
  ⟨.get, "/sparql/", "HTTP/1.1", [("Host", "www.example")]⟩

/-- 4.1 response: "HTTP/1.1 200 OK", Date, Server, Connection, Content-Type
`application/rdf+xml`, then the RDF/XML body. -/
def trace41Response : HttpResponseTrace :=
  ⟨"HTTP/1.1", 200, "OK",
   [("Date", "Fri, 09 Oct 2009 17:31:12 GMT"), ("Server", "Apache/1.3.29 (Unix) PHP/4.3.4 DAV/1.0.3"),
    ("Connection", "close"), ("Content-Type", "application/rdf+xml")], rdfXmlBody⟩

/-- 4.2 request: "GET /sparql/ HTTP/1.1 / Host: www.example / Accept: text/turtle". -/
def trace42Request : HttpRequestTrace :=
  ⟨.get, "/sparql/", "HTTP/1.1", [("Host", "www.example"), ("Accept", "text/turtle")]⟩

/-- 4.2 response: as 4.1 but Content-Type `text/turtle` and the Turtle body. -/
def trace42Response : HttpResponseTrace :=
  ⟨"HTTP/1.1", 200, "OK",
   [("Date", "Fri, 09 Oct 2009 17:31:12 GMT"), ("Server", "Apache/1.3.29 (Unix) PHP/4.3.4 DAV/1.0.3"),
    ("Connection", "close"), ("Content-Type", "text/turtle")], turtleBody⟩

/-- Both traced requests are requests for the service description in the sense of Section 2
(GET at the endpoint, no query string); 4.1 sends no `Accept` header, 4.2 accepts Turtle. -/
theorem traces_are_description_requests :
    IsDescriptionRequest exEndpoint trace41Request.toRequest ∧
    IsDescriptionRequest exEndpoint trace42Request.toRequest ∧
    trace41Request.toRequest.accept = [] ∧ trace42Request.toRequest.accept = ["text/turtle"] := by
  unfold IsDescriptionRequest; decide

/-- Both traced responses are successful and carry an RDF media type of the example service. -/
theorem traces_responses :
    trace41Response.toResponse.status = 200 ∧ trace41Response.toResponse.mediaType = "application/rdf+xml" ∧
    trace42Response.toResponse.status = 200 ∧ trace42Response.toResponse.mediaType = "text/turtle" := by
  decide

/-- The media types the example service offers, in its order of preference on ties ("no content
negotiation ... is used" in 4.1, where no `Accept` header is sent and RDF/XML comes back). -/
def exampleOffered : List String := ["application/rdf+xml", "text/turtle"]

/-- The body the example service sends for a media type. -/
def exampleBody (m : String) : String := if m == "text/turtle" then turtleBody else rdfXmlBody

end Owl2Verify.SemWeb.Full.SparqlServiceDescription
