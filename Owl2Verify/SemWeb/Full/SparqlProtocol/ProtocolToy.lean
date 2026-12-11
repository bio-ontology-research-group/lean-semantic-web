import Owl2Verify.SemWeb.Full.SparqlProtocol.Common
import Owl2Verify.SemWeb.Full.SparqlProtocol.Protocol

/-!
# SPARQL 1.1 Protocol: toy engine for the examples

The query texts of Section 3 as constants, and a small engine (`exEngine`) whose data make every
example of the document produce exactly the rows the document shows.  Used by
`ProtocolExamples1`, `ProtocolExamples2`, `ProtocolExamples3`.
-/

set_option maxRecDepth 100000

namespace Owl2Verify.SemWeb.Full.SparqlProtocol

/-- Query text of an example in the document. -/
def qCreator : String :=
  "PREFIX dc: <http://purl.org/dc/elements/1.1/> \nSELECT ?book ?who \nWHERE { ?book dc:creator ?who }\n"

/-- Query text of an example in the document. -/
def qConstruct : String :=
  "PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>\nPREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX myfoaf: <http://www.example/jose/foaf.rdf#>\n\nCONSTRUCT { myfoaf:jose foaf:depiction <http://www.example/jose/jose.jpg>.\n            myfoaf:jose foaf:schoolHomepage <http://www.edu.example/>.\n            ?s ?p ?o.}\nWHERE { ?s ?p ?o. myfoaf:jose foaf:nick \"Jo\".\n       FILTER ( ! (?s = myfoaf:kendall && ?p = foaf:knows && ?o = myfoaf:edd ) \n              && ! ( ?s = myfoaf:julia && ?p = foaf:mbox && ?o = <mailto:julia@mail.example> )\n\t      && ! ( ?s = myfoaf:julia && ?p = rdf:type && ?o = foaf:Person))\n}"

/-- Query text of an example in the document. -/
def qAsk : String :=
  "PREFIX dc: <http://purl.org/dc/elements/1.1/> \nASK WHERE { ?book dc:creator \"J.K. Rowling\"}"

/-- Query text of an example in the document. -/
def qDescribe : String :=
  "PREFIX books: <http://www.example/book/>\nDESCRIBE books:book6"

/-- Query text of an example in the document. -/
def qPub : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX dc: <http://purl.org/dc/elements/1.1/>\n\nSELECT ?who ?g ?mbox\nWHERE {  ?g dc:publisher ?who .\n   GRAPH ?g { ?x foaf:mbox ?mbox }\n}"

/-- Query text of an example in the document. -/
def qPubFrom : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX dc: <http://purl.org/dc/elements/1.1/>\n\nSELECT ?who ?g ?mbox\nFROM <http://www.example/publishers>\nFROM NAMED <http://www.example/alice>\nFROM NAMED <http://www.example/bob>\nWHERE { ?g dc:publisher ?who .\n        GRAPH ?g { ?x foaf:mbox ?mbox }\n}"

/-- Query text of an example in the document. -/
def qPubAmbig : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX dc: <http://purl.org/dc/elements/1.1/>\n\nSELECT ?who ?g ?mbox\nFROM <http://www.example/publishers>\nFROM NAMED <http://www.example/john>\nFROM NAMED <http://www.example/susan>\nWHERE { ?g dc:publisher ?who .\n        GRAPH ?g { ?x foaf:mbox ?mbox }\n}"

/-- Query text of an example in the document. -/
def qMalformed : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nSELECT ?name\nWHERE { ?x foaf:name ?name\nORDER BY ?name }"

/-- Query text of an example in the document. -/
def qRefused : String :=
  "PREFIX bio: <http://bio.example/schema/#>\nSELECT ?valence\nFROM <http://another.example/protein-db.rdf>\nWHERE { ?x bio:protein ?valence }\nORDER BY ?valence"

/-- Query text of an example in the document. -/
def qLong : String :=
  "PREFIX : <http://www.w3.org/2002/12/cal/icaltzd#>\nPREFIX Chi: <http://www.w3.org/2002/12/cal/test/Chiefs.ics#>\nPREFIX New: <http://www.w3.org/2002/12/cal/tzd/America/New_York#>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n\nSELECT ?summary\nWHERE {\n    {\n\tChi:D603E2AC-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-09-08T16:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:09:27Z\"^^xsd:dateTime;\n         :dtstart \"2002-09-08T13:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D603E2AC-C1C9-11D6-9446-003065F198AC\" .\n   \t}\n\tUNION\n    {\n\tChi:D603E90B-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-09-15T16:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:10:19Z\"^^xsd:dateTime;\n         :dtstart \"2002-09-15T13:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D603E90B-C1C9-11D6-9446-003065F198AC\" .\n   \t}\n\tUNION\n    {\n\tChi:D603ED6E-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-09-22T16:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:11:05Z\"^^xsd:dateTime;\n         :dtstart \"2002-09-22T13:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D603ED6E-C1C9-11D6-9446-003065F198AC\" .\n   \t}\n\tUNION\n    {\n\tChi:D603F18C-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-09-29T16:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:15:46Z\"^^xsd:dateTime;\n         :dtstart \"2002-09-29T13:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D603F18C-C1C9-11D6-9446-003065F198AC\" .\n   \t}\n\tUNION\n    {\n\tChi:D603F5B7-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-11-04\"^^xsd:date;\n         :dtstamp \"2002-09-06T03:12:53Z\"^^xsd:dateTime;\n         :dtstart \"2002-11-03\"^^xsd:date;\n         :summary ?summary;\n         :uid \"D603F5B7-C1C9-11D6-9446-003065F198AC\" .\n   \t}\n\tUNION\n    {\n\tChi:D603F9D7-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-11-10T20:15:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:14:12Z\"^^xsd:dateTime;\n         :dtstart \"2002-11-10T17:15:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D603F9D7-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D604022C-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-11-17T17:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:14:51Z\"^^xsd:dateTime;\n         :dtstart \"2002-11-17T14:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D604022C-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D604065C-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-10-06T19:05:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:16:54Z\"^^xsd:dateTime;\n         :dtstart \"2002-10-06T16:05:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D604065C-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6040A7E-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-10-13T19:15:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:17:51Z\"^^xsd:dateTime;\n         :dtstart \"2002-10-13T16:15:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6040A7E-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6040E96-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-10-20T16:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:18:32Z\"^^xsd:dateTime;\n         :dtstart \"2002-10-20T13:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6040E96-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6041270-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-10-27T17:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:19:15Z\"^^xsd:dateTime;\n         :dtstart \"2002-10-27T14:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6041270-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6041673-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-11-24T20:05:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:22:09Z\"^^xsd:dateTime;\n         :dtstart \"2002-11-24T17:05:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6041673-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6041A73-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-12-01T17:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:22:52Z\"^^xsd:dateTime;\n         :dtstart \"2002-12-01T14:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6041A73-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D60421EF-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-12-08T17:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:24:04Z\"^^xsd:dateTime;\n         :dtstart \"2002-12-08T14:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D60421EF-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6042660-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-12-15T20:05:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:25:03Z\"^^xsd:dateTime;\n         :dtstart \"2002-12-15T17:05:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6042660-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6042A93-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-12-22T17:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:25:47Z\"^^xsd:dateTime;\n         :dtstart \"2002-12-22T14:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6042A93-C1C9-11D6-9446-003065F198AC\" .\n    }\n\tUNION\n    {\n\tChi:D6042EDF-C1C9-11D6-9446-003065F198AC     a :Vevent;\n         :dtend \"2002-12-28T21:00:00\"^^New:tz;\n         :dtstamp \"2002-09-06T03:26:51Z\"^^xsd:dateTime;\n         :dtstart \"2002-12-28T18:00:00\"^^New:tz;\n         :summary ?summary;\n         :uid \"D6042EDF-C1C9-11D6-9446-003065F198AC\" .\n    }\n}"

/-- Query text of an example in the document. -/
def qI18n : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nPREFIX 食: <http://www.w3.org/2001/sw/DataAccess/tests/data/i18n/kanji.ttl#>\nSELECT ?name ?food \nWHERE { [ foaf:name ?name ; 食:食べる ?food ] . }"

/-- Encoded text from the document. -/
def enc311 : String :=
  "PREFIX%20dc%3A%20%3Chttp%3A%2F%2Fpurl.org%2Fdc%2Felements%2F1.1%2F%3E%20%0ASELECT%20%3Fbook%20%3Fwho%20%0AWHERE%20%7B%20%3Fbook%20dc%3Acreator%20%3Fwho%20%7D%0A"

/-- Encoded text from the document. -/
def enc312 : String :=
  "PREFIX%20dc%3A%20%3Chttp%3A%2F%2Fpurl.org%2Fdc%2Felements%2F1.1%2F%3E%20%0ASELECT%20%3Fbook%20%3Fwho%20%0AWHERE%20%7B%20%3Fbook%20dc%3Acreator%20%3Fwho%20%7D%0A"

/-- Encoded text from the document. -/
def enc3113 : String :=
  "PREFIX%20foaf%3A%20%3Chttp%3A%2F%2Fxmlns.com%2Ffoaf%2F0.1%2F%3E%0APREFIX%20%E9%A3%9F%3A%20%3Chttp%3A%2F%2Fwww.w3.org%2F2001%2Fsw%2FDataAccess%2Ftests%2Fdata%2Fi18n%2Fkanji.ttl%23%3E%0ASELECT%20%3Fname%20%3Ffood%20%0AWHERE%20%7B%20%5B%20foaf%3Aname%20%3Fname%20%3B%20%E9%A3%9F%3A%E9%A3%9F%E3%81%B9%E3%82%8B%20%3Ffood%20%5D%20.%20%7D"

/-- Encoded text from the document. -/
def enc321 : String :=
  "INSERT%20DATA%20%7B%20%3Ca%3E%20%3Cp%3E%20%3Cb%3E%20%7D"

/-- Encoded text from the document. -/
def enc324 : String :=
  "DELETE%20DATA%20%7B%20%3Ca%3E%20%3Cp%3E%20%3Cold%3E%20%7D%20%3B%0AINSERT%20DATA%20%7B%20%3Ca%3E%20%3Cp%3E%20%3Cnew%3E%20%7D"

/-- Encoded text from the document. -/
def body325 : String :=
  "using-named-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Falice%2Ffoaf.rdf&using-named-graph-uri=http%3A%2F%2Flocalhost%3A8888%2Feve%2Ffoaf.rdf&update=PREFIX%20foaf%3A%20%3Chttp%3A%2F%2Fxmlns.com%2Ffoaf%2F0.1%2F%3E%0AINSERT%20%7B%20GRAPH%20%3Chttp%3A%2F%2Flocalhost%3A8888%2Fpeople%3E%20%7B%20%3Fperson%20%3Fproperty%20%3Fvalue%20%7D%20%7D%0AWHERE%20%7B%20GRAPH%20%3Fg%20%7B%20%3Fperson%20%3Fproperty%20%3Fvalue%20%3B%20foaf%3AgivenName%20%27Fred%27%20%7D%20%7D"

/-- Update text of 3.2.3. -/
def qUpd3 : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nDELETE { ?person ?property ?value }\nWHERE { ?person ?property ?value ; foaf:givenName 'Fred' }"

/-- Update text of 3.2.5 and 3.2.6. -/
def qUpd5 : String :=
  "PREFIX foaf: <http://xmlns.com/foaf/0.1/>\nINSERT { GRAPH <http://localhost:8888/people> { ?person ?property ?value } }\nWHERE { GRAPH ?g { ?person ?property ?value ; foaf:givenName 'Fred' } }"

/-- Placeholders of the document: "EncodedQuery" stands for the URL-encoded query string of the
example (Section 3 introduction).  The numbered placeholders stand for the query texts `qConstruct`,
`qAsk`, ... above; their percent-encoding is not evaluated in the kernel (memory), see the coverage file. -/
def pConstruct : String := "EncodedQuery313"
def pAsk : String := "EncodedQuery314"
def pDescribe : String := "EncodedQuery315"
def pPub : String := "EncodedQuery316"
def pPubFrom : String := "EncodedQuery317"
def pPubAmbig : String := "EncodedQuery318"
def pMalformed : String := "EncodedQuery319"
def pRefused : String := "EncodedQuery3110"
def pLong : String := "EncodedQuery3111"
def pLongDirect : String := "UnencodedQuery3112"
def pI18n : String := "EncodedQuery3113"

/-! ## A toy engine for the examples of Section 3

The examples elide result rows ("..."); the toy engine's data are chosen so that its results are
exactly the rows shown, and the elided rows are absent (modelling note). -/

def dcNs : String := "http://purl.org/dc/elements/1.1/"
def foafNs : String := "http://xmlns.com/foaf/0.1/"
def xsdString : String := "http://www.w3.org/2001/XMLSchema#string"
def uri (s : String) : Term := .iri s
def plain (s : String) : Term := .lit s xsdString none
def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def dcCreator : Term := uri (dcNs ++ "creator")
def dcTitle : Term := uri (dcNs ++ "title")
def dcPublisher : Term := uri (dcNs ++ "publisher")
def foafMbox : Term := uri (foafNs ++ "mbox")
def foafName : Term := uri (foafNs ++ "name")
def foafNick : Term := uri (foafNs ++ "nick")
def icalSummary : Term := uri "http://www.w3.org/2002/12/cal/icaltzd#summary"
def kanjiEat : Term := uri "http://www.w3.org/2001/sw/DataAccess/tests/data/i18n/kanji.ttl#食べる"
def book5 : Term := uri "http://www.example/book/book5"
def book6 : Term := uri "http://www.example/book/book6"
def anon5 : Term := .bnode "r29392923r2922"
def jose : Term := uri "http://www.example/jose/foaf.rdf#jose"

/-- The graphs the toy service can retrieve. -/
def exGraphs : List (IRI × Graph) :=
  [ ("http://www.example/service-default",
      [tr book5 dcCreator anon5, tr (.bnode "p1") foafName (plain "太郎"), tr (.bnode "p1") kanjiEat (plain "寿司")]),
    ("http://www.other.example/books", [tr (uri "http://www.other.example/book/book1") dcCreator (plain "Author One")]),
    ("http://www.example/jose-foaf.rdf", [tr jose foafName (plain "Jose Jimeñez"), tr jose foafNick (plain "Jo")]),
    ("http://www.example/books", [tr (uri "http://www.example/book/book9") dcCreator (plain "J.K. Rowling"),
                                   tr book6 dcTitle (plain "Example Book #6 ")]),
    ("http://www.example/publishers",
      [tr (uri "http://www.example/alice") dcPublisher (plain "Alice Hacker"),
       tr (uri "http://www.example/john") dcPublisher (plain "John Hacker"),
       tr (uri "http://www.example/susan") dcPublisher (plain "Susan Hacker")]),
    ("http://www.example/morepublishers",
      [tr (uri "http://www.example/bob") dcPublisher (plain "Bob Hacker"),
       tr (uri "http://www.example/alice") dcPublisher (plain "Alice Hacker"),
       tr (uri "http://www.example/foaf-bob") dcPublisher (plain "Bob Hacker")]),
    ("http://www.example/alice", [tr (.bnode "x") foafMbox (uri "mailto:alice@work.example")]),
    ("http://www.example/bob", [tr (.bnode "x") foafMbox (uri "mailto:bob@oldcorp.example")]),
    ("http://www.example/john", [tr (.bnode "x") foafMbox (uri "mailto:john@home.example")]),
    ("http://www.example/susan", [tr (.bnode "x") foafMbox (uri "mailto:susan@home.example")]),
    ("http://www.example/foaf-bob", [tr (.bnode "x") foafMbox (uri "mailto:bob@oldcorp.example")]),
    ("http://your.example/foaf-alice", []),
    ("http://this.example/john/foaf", []),
    ("http://another.example/calendar.rdf",
      [tr (uri "urn:e1") icalSummary (plain "Chiefs vs. Cleveland @ Cleveland Stadium"),
       tr (uri "urn:e2") icalSummary (plain "Chiefs vs. Jacksonville @ Arrowhead Stadium")]) ]

/-- All parsed queries of the toy service. -/
def exQueries : List ParsedQuery :=
  [ { form := .select, text := qCreator },
    { form := .construct, text := pConstruct },
    { form := .ask, text := pAsk },
    { form := .describe, text := pDescribe },
    { form := .select, text := pPub },
    { form := .select, text := pPubFrom,
      fromClause := ⟨["http://www.example/publishers"], ["http://www.example/alice", "http://www.example/bob"]⟩ },
    { form := .select, text := pPubAmbig,
      fromClause := ⟨["http://www.example/publishers"], ["http://www.example/john", "http://www.example/susan"]⟩ },
    { form := .select, text := pRefused, fromClause := ⟨["http://another.example/protein-db.rdf"], []⟩ },
    { form := .select, text := pLong },
    { form := .select, text := pI18n } ]

/-- The join of 3.1.6: publishers of graph names, their `foaf:mbox`. -/
def pubJoin (ds : Dataset) : List Solution :=
  (ds.default.filter (fun t => t.p == dcPublisher)).flatMap fun t =>
    match t.s with
    | .iri g =>
      match assocGet g ds.named with
      | some G => (G.filter (fun u => u.p == foafMbox)).map fun u => [("who", t.o), ("g", t.s), ("mbox", u.o)]
      | none => []
    | _ => []

/-- Rows of one predicate of the default graph. -/
def rowsOf (p : Term) (v1 v2 : String) (ds : Dataset) : List Solution :=
  (ds.default.filter (fun t => t.p == p)).map fun t => [(v1, t.s), (v2, t.o)]

/-- The SELECT part of the toy evaluator: variables and rows. -/
def exSelect (pq : ParsedQuery) (ds : Dataset) : List String × List Solution :=
  if pq.text == pPub || pq.text == pPubFrom || pq.text == pPubAmbig then (["who", "g", "mbox"], pubJoin ds)
  else if pq.text == pLong then (["summary"], (rowsOf icalSummary "s" "summary" ds).map fun r => r.drop 1)
  else if pq.text == pI18n then
    (["name", "food"],
      (ds.default.filter (fun t => t.p == foafName)).flatMap fun t =>
        (ds.default.filter (fun u => u.p == kanjiEat && u.s == t.s)).map fun u => [("name", t.o), ("food", u.o)])
  else (["book", "who"], rowsOf dcCreator "book" "who" ds)

/-- The toy evaluator. -/
def exEval (pq : ParsedQuery) (ds : Dataset) : QueryResult :=
  match pq.form with
  | .select => .select (exSelect pq ds).1 (exSelect pq ds).2
  | .ask => .ask (ds.default.any (fun t => t.p == dcCreator && t.o == plain "J.K. Rowling"))
  | .construct =>
    .graph ([tr jose (uri (foafNs ++ "depiction")) (uri "http://www.example/jose/jose.jpg"),
             tr jose (uri (foafNs ++ "schoolHomepage")) (uri "http://www.edu.example/")] ++ ds.default)
  | .describe => .graph (ds.default.filter (fun t => t.s == book6))

/-- Resolve a relative reference against a base (a crude stand-in for RFC 3986 5.2: absolute
references stay, others replace the last path segment of the base). -/
def resolveSimple (base ref : IRI) : IRI :=
  if isAbsoluteIri ref then ref
  else String.ofList ((base.toList.reverse.dropWhile (· ≠ '/')).reverse) ++ ref

/-- Base IRI of the toy service (the update examples are sent to `http://localhost:8888/test`). -/
def exBase : IRI := "http://localhost:8888/test"

def u1 : String := "INSERT DATA { <a> <p> <b> }"
def u4a : String := "DELETE DATA { <a> <p> <old> }"
def u4b : String := "INSERT DATA { <a> <p> <new> }"
def uWith : String := "WITH <http://localhost:8888/people> DELETE { ?s ?p ?o } WHERE { ?s ?p ?o }"

/-- The updates the toy service parses. -/
def exUpdates : List (String × List UpdOp) :=
  [ (u1, [{ text := u1 }]),
    (qUpd3, [{ text := qUpd3 }]),
    (u4a ++ " ;\n" ++ u4b, [{ text := u4a }, { text := u4b }]),
    (qUpd5, [{ text := qUpd5 }]),
    ("EncodedUpdate325", [{ text := qUpd5 }]),
    (uWith, [{ text := uWith, withGraph := some "http://localhost:8888/people" }]) ]

def tripleOf (a p b : String) : Triple :=
  tr (uri (resolveSimple exBase a)) (uri (resolveSimple exBase p)) (uri (resolveSimple exBase b))

/-- Execution of one operation of the toy service: the data operations by `GSOp`; the
`WHERE`-based ones are no-ops (their evaluation is a parameter; only the dataset treatment is
checked in the examples). -/
def exOp (op : UpdOp) : List GSOp :=
  if op.text == u1 then [.insertData .default [tripleOf "a" "p" "b"]]
  else if op.text == u4a then [.deleteData .default [tripleOf "a" "p" "old"]]
  else if op.text == u4b then [.insertData .default [tripleOf "a" "p" "new"]]
  else []

/-- The toy engine. -/
def exEngine : Engine where
  parseQuery s := exQueries.find? (fun q => q.text == (if s == pLongDirect then pLong else s))
  parseUpdate s := (exUpdates.find? (fun p => p.1 == s)).map (·.2)
  load g := assocGet g exGraphs
  defaultDataset := ⟨["http://www.example/service-default"], []⟩
  evalQuery := exEval
  execUpdate ops st := GSOp.execSeq (ops.flatMap exOp) st
  allowsClientDataset := true
  supportsQuery := true
  supportsUpdate := true
  baseIri := exBase
  eval_form := by
    intro pq ds
    rcases pq with ⟨f, b, fc, t⟩
    cases f <;> simp [exEval, QueryResult.matchesForm]

/-- The empty store used for the query examples. -/
def st0 : GraphStore := {}

/-- Helper: a response with a content type. -/
def okResp (ct : String) (b : RespBody) : Response :=
  { status := 200, headers := [("Content-Type", ct)], body := b }

def xmlRes (r : QueryResult) : Response := okResp "application/sparql-results+xml" (.results .xml r)

def hdrs (xs : List (String × String)) : List (String × String) := xs

def getQ (host query : String) (hs : List (String × String) := []) : Request :=
  { method := .get, host := host, path := "/sparql/", query := some query, headers := hs }


end Owl2Verify.SemWeb.Full.SparqlProtocol
