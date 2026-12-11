import Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesDatasets

  The worked examples of sections 11 (Aggregates), 12 (Subqueries), 13 (RDF Dataset) and
  14 (Basic Federated Query). For section 13, the graphs printed as "located at" or "Named
  graph" IRIs are supplied through the `retrieve` parameter, or directly as the dataset the
  service uses; blank nodes of each graph are tagged with the graph so that graphs do not
  share blank nodes.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesDatasets

open Owl2Verify.SemWeb.Full.SparqlQueryForms

/-- Tag the blank nodes of a graph (separate documents do not share blank nodes). -/
def tagB (t : Str) (g : Graph) : Graph :=
  g.map fun (s, p, o) =>
    let r : Term → Term := fun | .bnode b => .bnode (t ++ ['.'] ++ b) | x => x
    (r s, p, r o)

/-- Read a graph and tag its blank nodes; the empty graph on a syntax error. -/
def rd (t s : Str) : Graph := match readData s with
  | .ok g => tagB t g
  | .error _ => []

/-! ## 11 Aggregates -/

def d111 : Str := k!"@prefix : <http://books.example/> .

:org1 :affiliates :auth1, :auth2 .
:auth1 :writesBook :book1, :book2 .
:book1 :price 9 .
:book2 :price 5 .
:auth2 :writesBook :book3 .
:book3 :price 7 .
:org2 :affiliates :auth3 .
:auth3 :writesBook :book4 .
:book4 :price 7 ."

def q111 : Str := k!"PREFIX : <http://books.example/>
SELECT (SUM(?lprice) AS ?totalPrice)
WHERE {
  ?org :affiliates ?auth .
  ?auth :writesBook ?book .
  ?book :price ?lprice .
}
GROUP BY ?org
HAVING (SUM(?lprice) > 10)"

/-- 11.1 the single result 21 ("removes all groups where SUM(?lprice) is not greater than
10": the :org2 group has sum 7). -/
example : resIs (selectOn d111 q111) ⟨[k!"totalPrice"], [[ilit k!"21"]]⟩ = true := by decide +kernel

/-- Without HAVING both groups appear. -/
example : resIs (selectOn d111 k!"PREFIX : <http://books.example/>
SELECT (SUM(?lprice) AS ?totalPrice)
WHERE { ?org :affiliates ?auth . ?auth :writesBook ?book . ?book :price ?lprice . }
GROUP BY ?org") ⟨[k!"totalPrice"], [[ilit k!"21"], [ilit k!"7"]]⟩ = true := by decide +kernel

/-- 11.1 "aggregate expressions are required to be aliased ... in order to project them": an
unaliased aggregate is not a SELECT item. -/
example : isErr (parseQuery k!"SELECT SUM(?x) { ?s ?p ?x }") = true := by decide +kernel
/-- 11.1 "It is an error for aggregates to project variables with a name already used in
other aggregate projections, or in the WHERE clause." -/
example : ((fun q => q.levels.all aggAliasOK) <$> parseQuery q111).toOption = some true := by
  decide +kernel
example : ((fun q => q.levels.all aggAliasOK) <$>
    parseQuery k!"SELECT (SUM(?x) AS ?x) { ?s ?p ?x }").toOption = some false := by decide +kernel
example : ((fun q => q.levels.all aggAliasOK) <$>
    parseQuery k!"SELECT (SUM(?x) AS ?t) (MIN(?x) AS ?t) { ?s ?p ?x }").toOption = some false := by
  decide +kernel

/-- 11.2 "If aggregates are used in the query level ... but the GROUP BY term is not used,
then this is taken to be a single implicit group, to which all solutions belong." -/
example : resIs (selectOn d111 k!"SELECT (COUNT(*) AS ?c) { ?s ?p ?o }")
    ⟨[k!"c"], [[ilit k!"11"]]⟩ = true := by decide +kernel

/-- 11.2 test data realising the solution sequence S = ({?x→2, ?y→3}, {?x→2, ?y→5},
{?x→6, ?y→7}) (the document gives no data). -/
def d112 : Str := k!"@prefix : <http://example/> .
:a1 :x 2 ; :y 3 .
:a2 :x 2 ; :y 5 .
:a3 :x 6 ; :y 7 ."

/-- 11.2 "group the solutions according to the value of ?x, and calculate the average of the
values of ?y for each group": averages 4 and 7. -/
example : resIs (selectOn d112 k!"PREFIX : <http://example/>
SELECT (AVG(?y) AS ?avg)
WHERE {
  ?a :x ?x ;
     :y ?y .
}
GROUP BY ?x") ⟨[k!"avg"], [[dlit k!"4.0"], [dlit k!"7.0"]]⟩ = true := by decide +kernel

/-- 11.2 "GROUP BY (?x + ?y AS ?z). This is equivalent to { ... BIND (?x + ?y AS ?z) } GROUP
BY ?z." (test data; same results). -/
example : (match selectOn d112 k!"PREFIX : <http://example/>
SELECT ?z (COUNT(*) AS ?n) { ?a :x ?x ; :y ?y } GROUP BY (?x + ?y AS ?z)",
    selectOn d112 k!"PREFIX : <http://example/>
SELECT ?z (COUNT(*) AS ?n) { ?a :x ?x ; :y ?y BIND (?x + ?y AS ?z) } GROUP BY ?z" with
    | .ok a, .ok b => musEq a b
    | _, _ => false) = true := by decide +kernel

/-- 11.3 "This will return average sizes, grouped by the subject, but only where the mean size
is greater than 10." (test data). -/
example : resIs (selectOn k!"@prefix : <http://data.example/> . :a :size 5 , 20 . :b :size 3 ."
    k!"PREFIX : <http://data.example/>
SELECT (AVG(?size) AS ?asize)
WHERE {
  ?x :size ?size
}
GROUP BY ?x
HAVING(AVG(?size) > 10)") ⟨[k!"asize"], [[dlit k!"12.5"]]⟩ = true := by decide +kernel

/-- 11.4 "the following query is legal as ?x is given as a GROUP BY term." -/
example : ((fun q => q.levels.all aggProjectionOK) <$> parseQuery k!"PREFIX : <http://example.com/data/#>
SELECT ?x (MIN(?y) * 2 AS ?min)
WHERE {
  ?x :p ?y .
  ?x :q ?z .
} GROUP BY ?x (STR(?z))").toOption = some true := by decide +kernel
/-- 11.4 "it would not be legal to project STR(?z) as this is not a simple variable
expression" -/
example : ((fun q => q.levels.all aggProjectionOK) <$> parseQuery k!"PREFIX : <http://example.com/data/#>
SELECT ?x (STR(?z) AS ?s)
WHERE { ?x :p ?y . ?x :q ?z . } GROUP BY ?x (STR(?z))").toOption = some false := by decide +kernel
/-- 11.4 "However, with GROUP BY (STR(?z) AS ?strZ) it would be possible to project ?strZ." -/
example : ((fun q => q.levels.all aggProjectionOK) <$> parseQuery k!"PREFIX : <http://example.com/data/#>
SELECT ?x ?strZ (MIN(?y) * 2 AS ?min)
WHERE { ?x :p ?y . ?x :q ?z . } GROUP BY ?x (STR(?z) AS ?strZ)").toOption = some true := by
  decide +kernel
/-- 11.4 a variable that is neither grouped nor aggregated may not be projected; "SAMPLE
aggregate" may be used instead. -/
example : ((fun q => q.levels.all aggProjectionOK) <$> parseQuery k!"SELECT ?x ?y (COUNT(*) AS ?n) { ?x ?p ?y } GROUP BY ?x").toOption =
    some false := by decide +kernel
example : ((fun q => q.levels.all aggProjectionOK) <$> parseQuery k!"SELECT ?x (SAMPLE(?y) AS ?sy) (COUNT(*) AS ?n) { ?x ?p ?y } GROUP BY ?x").toOption =
    some true := by decide +kernel
/-- 11.4 the legal query evaluates (test data). -/
example : resIs (selectOn k!"@prefix : <http://example.com/data/#> . :a :p 3 , 4 ; :q \"u\" ."
    k!"PREFIX : <http://example.com/data/#>
SELECT ?x (MIN(?y) * 2 AS ?min)
WHERE {
  ?x :p ?y .
  ?x :q ?z .
} GROUP BY ?x (STR(?z))") ⟨[k!"x", k!"min"], [[iri k!"http://example.com/data/#a", ilit k!"6"]]⟩ = true := by
  decide +kernel

def d115 : Str := k!"@prefix : <http://example.com/data/#> .

:x :p 1, 2, 3, 4 .
:y :p 1, _:b2, 3, 4 .
:z :p 1.0, 2.0, 3.0, 4 ."

/-- 11.5 the printed result: the :y row has ?g only ("the evaluation of Avg({1, _:b2, 3, 4}),
and (_:b2 + 4) / 2 is an error"). -/
example : resIs (selectOn d115 k!"PREFIX : <http://example.com/data/#>
SELECT ?g (AVG(?p) AS ?avg) ((MIN(?p) + MAX(?p)) / 2 AS ?c)
WHERE {
  ?g :p ?p .
}
GROUP BY ?g") ⟨[k!"g", k!"avg", k!"c"],
    [[iri k!"http://example.com/data/#x", dlit k!"2.5", dlit k!"2.5"],
     [iri k!"http://example.com/data/#y", unb, unb],
     [iri k!"http://example.com/data/#z", dlit k!"2.5", dlit k!"2.5"]]⟩ = true := by decide +kernel

/-! ## 12 Subqueries -/

def d12 : Str := k!"@prefix : <http://people.example/> .

:alice :name \"Alice\", \"Alice Foo\", \"A. Foo\" .
:alice :knows :bob, :carol .
:bob :name \"Bob\", \"Bob Bar\", \"B. Bar\" .
:carol :name \"Carol\", \"Carol Baz\", \"C. Baz\" ."

def q12 : Str := k!"PREFIX : <http://people.example/>
PREFIX : <http://people.example/>
SELECT ?y ?minName
WHERE {
  :alice :knows ?y .
  {
    SELECT ?y (MIN(?name) AS ?minName)
    WHERE {
      ?y :name ?name .
    } GROUP BY ?y
  }
}"

/-- 12 the printed result. -/
example : resIs (selectOn d12 q12) ⟨[k!"y", k!"minName"],
    [[iri k!"http://people.example/bob", slit k!"B. Bar"],
     [iri k!"http://people.example/carol", slit k!"C. Baz"]]⟩ = true := by decide +kernel

/-- 12 the inner query alone "produces the following solution sequence". -/
example : resIs (selectOn d12 k!"PREFIX : <http://people.example/>
SELECT ?y (MIN(?name) AS ?minName)
WHERE {
  ?y :name ?name .
} GROUP BY ?y") ⟨[k!"y", k!"minName"],
    [[iri k!"http://people.example/alice", slit k!"A. Foo"],
     [iri k!"http://people.example/bob", slit k!"B. Bar"],
     [iri k!"http://people.example/carol", slit k!"C. Baz"]]⟩ = true := by decide +kernel

/-- 12 "Which is joined with the results of the outer query". -/
example : resIs (selectOn d12 k!"PREFIX : <http://people.example/> SELECT ?y { :alice :knows ?y . }")
    ⟨[k!"y"], [[iri k!"http://people.example/bob"], [iri k!"http://people.example/carol"]]⟩ = true := by
  decide +kernel

/-- 12 the query as printed declares the prefix ':' twice, which 19.5 forbids (see
Observations). -/
example : (prefixNotRedeclaredOK <$> parseQuery q12).toOption = some false := by decide +kernel

/-- 12 "only variables projected out of the subquery will be visible, or in scope, to the
outer query": ?name of the subquery is not in scope outside. -/
example : (match parseQuery q12 with
    | .ok q => match q.level with
      | .mk _ _ _ w _ _ _ _ _ _ => (scopeGGP 1000 w).contains k!"name"
    | .error _ => true) = false := by decide +kernel

/-! ## 13.1 Examples of RDF Datasets -/

def g131dft : Str := k!"@prefix dc: <http://purl.org/dc/elements/1.1/> .

<http://example.org/bob>    dc:publisher  \"Bob\" .
<http://example.org/alice>  dc:publisher  \"Alice\" ."

def g131bob : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Bob\" .
_:a foaf:mbox <mailto:bob@oldcorp.example.org> ."

def g131alice : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Alice\" .
_:a foaf:mbox <mailto:alice@work.example.org> ."

def ds131 : Dataset := ⟨rd k!"d" g131dft,
  [(k!"http://example.org/bob", rd k!"bob" g131bob), (k!"http://example.org/alice", rd k!"alice" g131alice)]⟩

/-- 13.1 Example 1 "The triples in the named graphs are not visible in the default graph". -/
example : ds131.named.all (fun (_, g) => g.all fun t => !ds131.dflt.contains t) = true := by
  decide +kernel
/-- 13.1 Example 1 is a dataset (distinct graph names). -/
example : ds131.WF := by unfold Dataset.WF; decide +kernel

def g132dft : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:x foaf:name \"Bob\" .
_:x foaf:mbox <mailto:bob@oldcorp.example.org> .

_:y foaf:name \"Alice\" .
_:y foaf:mbox <mailto:alice@work.example.org> ."

def g132alice : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Alice\" .
_:a foaf:mbox <mailto:alice@work.example> ."

/-- 13.1 Example 2 "the named graphs contain the same triples as before": the alice graph
does not (mbox alice@work.example instead of alice@work.example.org; see Observations). -/
example : Graph.setEq (rd k!"alice" g132alice) (rd k!"alice" g131alice) = false := by decide +kernel
/-- 13.1 Example 2 "The RDF dataset includes an RDF merge of the named graphs in the default
graph": the printed default graph is isomorphic to the merge of Example 1's named graphs ... -/
example : Graph.isoBy [(k!".m0.bob.a", k!"x"), (k!".m1.alice.a", k!"y")]
    (Graph.mergeAll [rd k!"bob" g131bob, rd k!"alice" g131alice]) (match readData g132dft with
      | .ok g => g | .error _ => []) = true := by decide +kernel
/-- ... but not to the merge of Example 2's own named graphs. -/
example : Graph.isoBy [(k!".m0.bob.a", k!"x"), (k!".m1.alice.a", k!"y")]
    (Graph.mergeAll [rd k!"bob" g131bob, rd k!"alice" g132alice]) (match readData g132dft with
      | .ok g => g | .error _ => []) = false := by decide +kernel
/-- 13.1 "In an RDF merge, blank nodes in the merged graph are not shared with blank nodes
from the graphs being merged." -/
example : (Graph.mergeAll [rd k!"bob" g131bob, rd k!"alice" g131alice]).bnodes.all
    (fun b => !(rd k!"bob" g131bob ++ rd k!"alice" g131alice).bnodes.contains b) = true := by
  decide +kernel

/-! ## 13.2 Specifying RDF Datasets -/

def g1321 : Str := k!"@prefix  foaf:  <http://xmlns.com/foaf/0.1/> .

_:a  foaf:name     \"Alice\" .
_:a  foaf:mbox     <mailto:alice@work.example> ."

def g1322bob : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Bob\" .
_:a foaf:mbox <mailto:bob@oldcorp.example.org> ."

def g1322alice : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Alice\" .
_:a foaf:mbox <mailto:alice@work.example> ."

def g1323dft : Str := k!"@prefix dc: <http://purl.org/dc/elements/1.1/> .

<http://example.org/bob>    dc:publisher  \"Bob Hacker\" .
<http://example.org/alice>  dc:publisher  \"Alice Hacker\" ."

def g1323alice : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Alice\" .
_:a foaf:mbox <mailto:alice@work.example.org> ."

/-- The graphs that the IRIs of 13.2 identify (the `retrieve` parameter instance). -/
def ret132 (i : IRI) : Option Graph :=
  if i == k!"http://example.org/foaf/aliceFoaf" then some (rd k!"af" g1321)
  else if i == k!"http://example.org/bob" then some (rd k!"bob" g1322bob)
  else if i == k!"http://example.org/alice" then some (rd k!"alice" g1322alice)
  else if i == k!"http://example.org/dft.ttl" then some (rd k!"dft" g1323dft)
  else none

def P132 : Params := { P0 with retrieve := ret132 }

/-- 13.2.1 "the RDF Dataset contains a single default graph and no named graphs". -/
example : resIs (selectWith P132 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT  ?name
FROM    <http://example.org/foaf/aliceFoaf>
WHERE   { ?x foaf:name ?name }") ⟨[k!"name"], [[slit k!"Alice"]]⟩ = true := by decide +kernel
example : ((·.named.length) <$> datasetOfDescription P132 [k!"http://example.org/foaf/aliceFoaf"] []).toOption =
    some 0 := by decide +kernel
/-- 13.2 "it is used in place of any dataset that the query service would use": a service
dataset with other data is not consulted. -/
example : resIs (selectWith { P132 with serviceDataset := ⟨rd k!"o" g1322bob, []⟩ }
    k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT  ?name FROM <http://example.org/foaf/aliceFoaf> WHERE { ?x foaf:name ?name }")
    ⟨[k!"name"], [[slit k!"Alice"]]⟩ = true := by decide +kernel
/-- 13.2 "the protocol description overrides any description in the query itself". -/
example : resIs (selectWith { P132 with protocolDataset := some ([k!"http://example.org/bob"], []) }
    k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT  ?name FROM <http://example.org/foaf/aliceFoaf> WHERE { ?x foaf:name ?name }")
    ⟨[k!"name"], [[slit k!"Bob"]]⟩ = true := by decide +kernel
/-- 13.2 "A query service may refuse a query request if the dataset description is not
acceptable to the service." -/
example : isErr (selectWith { P132 with accepts := fun _ _ => false }
    k!"SELECT * FROM <http://example.org/foaf/aliceFoaf> WHERE { ?s ?p ?o }") = true := by
  decide +kernel
/-- 13.2.1 "If a query provides more than one FROM clause ... the default graph is the RDF
merge": two FROMs of graphs with the same blank node label give two people. -/
example : resIs (selectWith P132 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT ?x FROM <http://example.org/bob> FROM <http://example.org/alice> WHERE { ?x foaf:name ?n }")
    ⟨[k!"x"], [[bnd k!".m0.bob.a"], [bnd k!".m1.alice.a"]]⟩ = true := by decide +kernel

/-- 13.2.2 FROM NAMED alice, bob: two named graphs; 13.2 "If there is no FROM clause, but there
is one or more FROM NAMED clauses, then the dataset includes an empty graph for the default
graph." -/
example : ((fun d => (d.dflt.length, d.named.map Prod.fst)) <$>
    datasetOfDescription P132 [] [k!"http://example.org/alice", k!"http://example.org/bob"]).toOption =
    some (0, [k!"http://example.org/alice", k!"http://example.org/bob"]) := by decide +kernel
/-- 13.2.2 "Using the same IRI in two or more FROM NAMED clauses results in one named graph with
that IRI appearing in the dataset." -/
example : ((·.named.length) <$>
    datasetOfDescription P132 [] [k!"http://example.org/alice", k!"http://example.org/alice"]).toOption =
    some 1 := by decide +kernel

/-- The graphs of 13.2.3 (its alice graph has mbox alice@work.example.org). -/
def ret1323 (i : IRI) : Option Graph :=
  if i == k!"http://example.org/alice" then some (rd k!"alice" g1323alice) else ret132 i

def q1323 : Str := k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
PREFIX dc: <http://purl.org/dc/elements/1.1/>

SELECT ?who ?g ?mbox
FROM <http://example.org/dft.ttl>
FROM NAMED <http://example.org/alice>
FROM NAMED <http://example.org/bob>
WHERE
{
   ?g dc:publisher ?who .
   GRAPH ?g { ?x foaf:mbox ?mbox }
}"

/-- 13.2.3 "The RDF Dataset for this query contains a default graph and two named graphs."
(The document prints no result for this query.) -/
example : ((fun d => (d.dflt.length, d.named.length)) <$> (parseQuery q1323 >>= fun q =>
    queryDataset { P0 with retrieve := ret1323 } q)).toOption = some (2, 2) := by decide +kernel
example : isOk (selectWith { P0 with retrieve := ret1323 } q1323) = true := by decide +kernel

/-! ## 13.3 Querying the Dataset -/

def g133alice : Str := k!"@prefix  foaf:     <http://xmlns.com/foaf/0.1/> .
@prefix  rdf:      <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix  rdfs:     <http://www.w3.org/2000/01/rdf-schema#> .

_:a  foaf:name     \"Alice\" .
_:a  foaf:mbox     <mailto:alice@work.example> .
_:a  foaf:knows    _:b .

_:b  foaf:name     \"Bob\" .
_:b  foaf:mbox     <mailto:bob@work.example> .
_:b  foaf:nick     \"Bobby\" .
_:b  rdfs:seeAlso  <http://example.org/foaf/bobFoaf> .

<http://example.org/foaf/bobFoaf>
     rdf:type      foaf:PersonalProfileDocument ."

def g133bob : Str := k!"@prefix  foaf:     <http://xmlns.com/foaf/0.1/> .
@prefix  rdf:      <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix  rdfs:     <http://www.w3.org/2000/01/rdf-schema#> .

_:z  foaf:mbox     <mailto:bob@work.example> .
_:z  rdfs:seeAlso  <http://example.org/foaf/bobFoaf> .
_:z  foaf:nick     \"Robert\" .

<http://example.org/foaf/bobFoaf>
     rdf:type      foaf:PersonalProfileDocument ."

def ret133 (i : IRI) : Option Graph :=
  if i == k!"http://example.org/foaf/aliceFoaf" then some (rd k!"af" g133alice)
  else if i == k!"http://example.org/foaf/bobFoaf" then some (rd k!"bf" g133bob)
  else none

def P133 : Params := { P0 with retrieve := ret133 }

/-- 13.3.1 "the src variable bound to IRIs of the graph being matched". -/
example : resIs (selectWith P133 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>

SELECT ?src ?bobNick
FROM NAMED <http://example.org/foaf/aliceFoaf>
FROM NAMED <http://example.org/foaf/bobFoaf>
WHERE
  {
    GRAPH ?src
    { ?x foaf:mbox <mailto:bob@work.example> .
      ?x foaf:nick ?bobNick
    }
  }") ⟨[k!"src", k!"bobNick"], [[iri k!"http://example.org/foaf/aliceFoaf", slit k!"Bobby"],
      [iri k!"http://example.org/foaf/bobFoaf", slit k!"Robert"]]⟩ = true := by decide +kernel

/-- 13.3.2 "which yields a single solution". -/
example : resIs (selectWith P133 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
PREFIX data: <http://example.org/foaf/>

SELECT ?nick
FROM NAMED <http://example.org/foaf/aliceFoaf>
FROM NAMED <http://example.org/foaf/bobFoaf>
WHERE
  {
     GRAPH data:bobFoaf {
         ?x foaf:mbox <mailto:bob@work.example> .
         ?x foaf:nick ?nick }
  }") ⟨[k!"nick"], [[slit k!"Robert"]]⟩ = true := by decide +kernel

/-- 13.3.3 restricting possible graph IRIs. -/
example : resIs (selectWith P133 k!"PREFIX  data:  <http://example.org/foaf/>
PREFIX  foaf:  <http://xmlns.com/foaf/0.1/>
PREFIX  rdfs:  <http://www.w3.org/2000/01/rdf-schema#>

SELECT ?mbox ?nick ?ppd
FROM NAMED <http://example.org/foaf/aliceFoaf>
FROM NAMED <http://example.org/foaf/bobFoaf>
WHERE
{
  GRAPH data:aliceFoaf
  {
    ?alice foaf:mbox <mailto:alice@work.example> ;
           foaf:knows ?whom .
    ?whom  foaf:mbox ?mbox ;
           rdfs:seeAlso ?ppd .
    ?ppd  a foaf:PersonalProfileDocument .
  } .
  GRAPH ?ppd
  {
      ?w foaf:mbox ?mbox ;
         foaf:nick ?nick
  }
}") ⟨[k!"mbox", k!"nick", k!"ppd"], [[iri k!"mailto:bob@work.example", slit k!"Robert",
      iri k!"http://example.org/foaf/bobFoaf"]]⟩ = true := by decide +kernel

/-- 13.3 "Outside the use of GRAPH, matching is done using the default graph": with only FROM
NAMED the default graph is empty. -/
example : resIs (selectWith P133 k!"SELECT * FROM NAMED <http://example.org/foaf/aliceFoaf> { ?s ?p ?o }")
    ⟨[k!"s", k!"p", k!"o"], []⟩ = true := by decide +kernel

def g1334dft : Str := k!"@prefix dc: <http://purl.org/dc/elements/1.1/> .
@prefix g:  <tag:example.org,2005-06-06:> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .

g:graph1 dc:publisher \"Bob\" .
g:graph1 dc:date \"2004-12-06\"^^xsd:date .

g:graph2 dc:publisher \"Bob\" .
g:graph2 dc:date \"2005-01-10\"^^xsd:date ."

def g1334g1 : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Alice\" .
_:a foaf:mbox <mailto:alice@work.example> .

_:b foaf:name \"Bob\" .
_:b foaf:mbox <mailto:bob@oldcorp.example.org> ."

def g1334g2 : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:a foaf:name \"Alice\" .
_:a foaf:mbox <mailto:alice@work.example> .

_:b foaf:name \"Bob\" .
_:b foaf:mbox <mailto:bob@newcorp.example.org> ."

def ds1334 : Dataset := ⟨rd k!"d" g1334dft,
  [(k!"tag:example.org,2005-06-06:graph1", rd k!"g1" g1334g1),
   (k!"tag:example.org,2005-06-06:graph2", rd k!"g2" g1334g2)]⟩

def xsdDate : Str := k!"http://www.w3.org/2001/XMLSchema#date"

/-- 13.3.4 "The results show that the email address for "Bob" has changed." -/
example : resIs (selectWith (withDataset ds1334) k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
PREFIX dc:   <http://purl.org/dc/elements/1.1/>

SELECT ?name ?mbox ?date
WHERE
  {  ?g dc:publisher ?name ;
        dc:date ?date .
    GRAPH ?g
      { ?person foaf:name ?name ; foaf:mbox ?mbox }
  }") ⟨[k!"name", k!"mbox", k!"date"],
    [[slit k!"Bob", iri k!"mailto:bob@oldcorp.example.org", tlit k!"2004-12-06" xsdDate],
     [slit k!"Bob", iri k!"mailto:bob@newcorp.example.org", tlit k!"2005-01-10" xsdDate]]⟩ = true := by
  decide +kernel

/-! ## 14 Basic Federated Query -/

/-- A SERVICE parameter instance: the endpoint http://ex/sparql answers every request with
one solution binding ?n; any other endpoint fails. -/
def svc14 (t : Term) (_ : Alg) : Option (List Mu) :=
  match t with
  | .iri i => if i = k!"http://ex/sparql" then some [[(k!"n", .lit ⟨k!"remote", none, none⟩)]] else none
  | _ => none

def P14 : Params := { P0 with service := svc14 }

/-- 14 "This document incorporates the syntax for SPARQL federation extensions": SERVICE and
SERVICE SILENT parse; evaluation is delegated (parameter `service`). -/
example : resIs (selectWith P14 k!"SELECT ?n { SERVICE <http://ex/sparql> { ?s <p:name> ?n } }")
    ⟨[k!"n"], [[slit k!"remote"]]⟩ = true := by decide +kernel
/-- A failing endpoint makes the query fail; with SILENT it gives one empty solution
(SPARQL 1.1 Federated Query, as modelled in 18.6 of this module). -/
example : isErr (selectWith P14 k!"SELECT ?n { SERVICE <http://other/> { ?s <p:name> ?n } }") = true := by
  decide +kernel
example : resIs (selectWith P14 k!"SELECT ?n { SERVICE SILENT <http://other/> { ?s <p:name> ?n } }")
    ⟨[k!"n"], [[unb]]⟩ = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesDatasets
