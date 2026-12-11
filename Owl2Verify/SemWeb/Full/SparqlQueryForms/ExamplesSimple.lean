import Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSimple

  The worked examples of sections 2 ("Making Simple Queries") and 3 ("RDF Term
  Constraints"): data as printed, query as printed, printed result as a table; each check
  parses the data and the query, evaluates, and compares with the table by `decide`.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSimple

open Owl2Verify.SemWeb.Full.SparqlQueryForms

/-! ## 2.1 Writing a Simple Query -/

def d21 : Str := k!"<http://example.org/book/book1> <http://purl.org/dc/elements/1.1/title> \"SPARQL Tutorial\" ."

def q21 : Str := k!"SELECT ?title
WHERE
{
  <http://example.org/book/book1> <http://purl.org/dc/elements/1.1/title> ?title .
}"

/-- 2.1 "This query, on the data above, has one solution": title "SPARQL Tutorial". -/
example : resIs (selectOn d21 q21) ⟨[k!"title"], [[slit k!"SPARQL Tutorial"]]⟩ = true := by
  decide +kernel

/-! ## 2.2 Multiple Matches -/

def d22 : Str := k!"@prefix foaf:  <http://xmlns.com/foaf/0.1/> .

_:a  foaf:name   \"Johnny Lee Outlaw\" .
_:a  foaf:mbox   <mailto:jlow@example.com> .
_:b  foaf:name   \"Peter Goodguy\" .
_:b  foaf:mbox   <mailto:peter@example.org> .
_:c  foaf:mbox   <mailto:carol@example.org> ."

def q22 : Str := k!"PREFIX foaf:   <http://xmlns.com/foaf/0.1/>
SELECT ?name ?mbox
WHERE
  { ?x foaf:name ?name .
    ?x foaf:mbox ?mbox }"

def r22 : ResultTable := ⟨[k!"name", k!"mbox"],
  [[slit k!"Johnny Lee Outlaw", iri k!"mailto:jlow@example.com"],
   [slit k!"Peter Goodguy", iri k!"mailto:peter@example.org"]]⟩

/-- 2.2 the two solutions. -/
example : resIs (selectOn d22 q22) r22 = true := by decide +kernel

/-- 2.2 "all the variables used in the query pattern must be bound in every solution": the
basic graph pattern solutions before projection bind ?x, ?name and ?mbox. -/
example : (match selectOn d22 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/> SELECT * WHERE { ?x foaf:name ?name . ?x foaf:mbox ?mbox }" with
    | .ok s => s.all fun μ => μ.dom.length == 3
    | .error _ => false) = true := by decide +kernel

/-- 2.2 the two "subsets of the data" that provide the matches, as printed, use the
property foaf:box, which does not occur in the data (see Observations): the printed
subsets are not subgraphs of the data graph. -/
example : (match readData d22, readData k!"@prefix foaf:  <http://xmlns.com/foaf/0.1/> .
 _:a foaf:name  \"Johnny Lee Outlaw\" .
 _:a foaf:box   <mailto:jlow@example.com> .
 _:b foaf:name  \"Peter Goodguy\" .
 _:b foaf:box   <mailto:peter@example.org> ." with
    | .ok g, .ok h => h.all (g.contains ·)
    | _, _ => true) = false := by decide +kernel

/-! ## 2.3 Matching RDF Literals -/

def d23 : Str := k!"@prefix dt:   <http://example.org/datatype#> .
@prefix ns:   <http://example.org/ns#> .
@prefix :     <http://example.org/ns#> .
@prefix xsd:  <http://www.w3.org/2001/XMLSchema#> .

:x   ns:p     \"cat\"@en .
:y   ns:p     \"42\"^^xsd:integer .
:z   ns:p     \"abc\"^^dt:specialDatatype ."

/-- 2.3 "\"cat\"@en is an RDF literal with a lexical form \"cat\" and a language tag \"en\";
\"42\"^^xsd:integer is a typed literal with the datatype
http://www.w3.org/2001/XMLSchema#integer; and \"abc\"^^dt:specialDatatype is a typed
literal with the datatype http://example.org/datatype#specialDatatype." -/
example : (readData d23).toOption = some
    [(.iri k!"http://example.org/ns#x", .iri k!"http://example.org/ns#p", .lit ⟨k!"cat", none, some k!"en"⟩),
     (.iri k!"http://example.org/ns#y", .iri k!"http://example.org/ns#p", .lit ⟨k!"42", some xsdInteger, none⟩),
     (.iri k!"http://example.org/ns#z", .iri k!"http://example.org/ns#p",
      .lit ⟨k!"abc", some k!"http://example.org/datatype#specialDatatype", none⟩)] := by
  decide +kernel

/-- 2.3.1 "This following query has no solution because "cat" is not the same RDF literal as
"cat"@en". -/
example : resIs (selectOn d23 k!"SELECT ?v WHERE { ?v ?p \"cat\" }") ⟨[k!"v"], []⟩ = true := by
  decide +kernel

/-- 2.3.1 "the query below will find a solution where variable v is bound to :x". -/
example : resIs (selectOn d23 k!"SELECT ?v WHERE { ?v ?p \"cat\"@en }")
    ⟨[k!"v"], [[iri k!"http://example.org/ns#x"]]⟩ = true := by decide +kernel

/-- 2.3.2 "The pattern in the following query has a solution with variable v bound to :y." -/
example : resIs (selectOn d23 k!"SELECT ?v WHERE { ?v ?p 42 }")
    ⟨[k!"v"], [[iri k!"http://example.org/ns#y"]]⟩ = true := by decide +kernel

/-- 2.3.3 "The following query has a solution with variable v bound to :z." -/
example : resIs (selectOn d23 k!"SELECT ?v WHERE { ?v ?p \"abc\"^^<http://example.org/datatype#specialDatatype> }")
    ⟨[k!"v"], [[iri k!"http://example.org/ns#z"]]⟩ = true := by decide +kernel

/-! ## 2.4 Blank Node Labels in Query Results -/

def d24 : Str := k!"@prefix foaf:  <http://xmlns.com/foaf/0.1/> .

_:a  foaf:name   \"Alice\" .
_:b  foaf:name   \"Bob\" ."

def q24 : Str := k!"PREFIX foaf:   <http://xmlns.com/foaf/0.1/>
SELECT ?x ?name
WHERE  { ?x foaf:name ?name }"

/-- 2.4 the printed result with labels _:c and _:d, up to relabelling a ↦ c, b ↦ d. -/
example : resIsUpTo [(k!"a", k!"c"), (k!"b", k!"d")] (selectOn d24 q24)
    ⟨[k!"x", k!"name"], [[bnd k!"c", slit k!"Alice"], [bnd k!"d", slit k!"Bob"]]⟩ = true := by
  decide +kernel

/-- 2.4 "The results above could equally be given with different blank node labels": the
second printed table, labels _:r and _:s. -/
example : resIsUpTo [(k!"a", k!"r"), (k!"b", k!"s")] (selectOn d24 q24)
    ⟨[k!"x", k!"name"], [[bnd k!"r", slit k!"Alice"], [bnd k!"s", slit k!"Bob"]]⟩ = true := by
  decide +kernel

/-- 2.4 "the blank nodes used to match the query are different in the two solutions". -/
example : (match selectOn d24 q24 with
    | .ok [μ1, μ2] => μ1.get k!"x" != μ2.get k!"x"
    | _ => false) = true := by decide +kernel

/-! ## 2.5 Creating Values with Expressions -/

def d25 : Str := k!"@prefix foaf:  <http://xmlns.com/foaf/0.1/> .

_:a  foaf:givenName   \"John\" .
_:a  foaf:surname  \"Doe\" ."

/-- 2.5 the SELECT-expression form. -/
example : resIs (selectOn d25 k!"PREFIX foaf:   <http://xmlns.com/foaf/0.1/>
SELECT ( CONCAT(?G, \" \", ?S) AS ?name )
WHERE  { ?P foaf:givenName ?G ; foaf:surname ?S }")
    ⟨[k!"name"], [[slit k!"John Doe"]]⟩ = true := by decide +kernel

/-- 2.5 the BIND form, same result. -/
example : resIs (selectOn d25 k!"PREFIX foaf:   <http://xmlns.com/foaf/0.1/>
SELECT ?name
WHERE  {
   ?P foaf:givenName ?G ;
      foaf:surname ?S
   BIND(CONCAT(?G, \" \", ?S) AS ?name)
}")
    ⟨[k!"name"], [[slit k!"John Doe"]]⟩ = true := by decide +kernel

/-! ## 2.6 Building RDF Graphs -/

def d26 : Str := k!"@prefix org:    <http://example.com/ns#> .

_:a  org:employeeName   \"Alice\" .
_:a  org:employeeId     12345 .

_:b  org:employeeName   \"Bob\" .
_:b  org:employeeId     67890 ."

def q26 : Str := k!"PREFIX foaf:   <http://xmlns.com/foaf/0.1/>
PREFIX org:    <http://example.com/ns#>

CONSTRUCT { ?x foaf:name ?name }
WHERE  { ?x org:employeeName ?name }"

def g26 : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .

_:x foaf:name \"Alice\" .
_:y foaf:name \"Bob\" ."

/-- 2.6 the CONSTRUCT result graph, equal to the printed graph up to blank node renaming
(the variable ?x is bound to the data's blank nodes a, b; the printed graph uses x, y). -/
example : (match constructOn d26 q26, readData g26 with
    | .ok g, .ok h => Graph.isoBy [(k!"a", k!"x"), (k!"b", k!"y")] g h
    | _, _ => false) = true := by decide +kernel

/-! ## 3 RDF Term Constraints -/

def d3 : Str := k!"@prefix dc:   <http://purl.org/dc/elements/1.1/> .
@prefix :     <http://example.org/book/> .
@prefix ns:   <http://example.org/ns#> .

:book1  dc:title  \"SPARQL Tutorial\" .
:book1  ns:price  42 .
:book2  dc:title  \"The Semantic Web\" .
:book2  ns:price  23 ."

/-- 3.1 regex(?title, "^SPARQL"). -/
example : resIs (selectOn d3 k!"PREFIX  dc:  <http://purl.org/dc/elements/1.1/>
SELECT  ?title
WHERE   { ?x dc:title ?title
          FILTER regex(?title, \"^SPARQL\")
        }")
    ⟨[k!"title"], [[slit k!"SPARQL Tutorial"]]⟩ = true := by decide +kernel

/-- 3.1 "Regular expression matches may be made case-insensitive with the "i" flag." -/
example : resIs (selectOn d3 k!"PREFIX  dc:  <http://purl.org/dc/elements/1.1/>
SELECT  ?title
WHERE   { ?x dc:title ?title
          FILTER regex(?title, \"web\", \"i\" )
        }")
    ⟨[k!"title"], [[slit k!"The Semantic Web"]]⟩ = true := by decide +kernel

/-- 3.1 "regex matches only string literals": a non-string argument is an error, so the
filter removes every solution. -/
example : resIs (selectOn d3 k!"PREFIX ns: <http://example.org/ns#>
SELECT ?x WHERE { ?x ns:price ?p FILTER regex(?p, \"4\") }") ⟨[k!"x"], []⟩ = true := by
  decide +kernel

/-- 3.1 "regex can be used to match the lexical forms of other literals by using the str
function." -/
example : resIs (selectOn d3 k!"PREFIX ns: <http://example.org/ns#>
SELECT ?x WHERE { ?x ns:price ?p FILTER regex(str(?p), \"4\") }")
    ⟨[k!"x"], [[iri k!"http://example.org/book/book1"]]⟩ = true := by decide +kernel

/-- 3.2 "only :book2 matches the query because only :book2 has a price less than 30.5". -/
example : resIs (selectOn d3 k!"PREFIX  dc:  <http://purl.org/dc/elements/1.1/>
PREFIX  ns:  <http://example.org/ns#>
SELECT  ?title ?price
WHERE   { ?x ns:price ?price .
          FILTER (?price < 30.5)
          ?x dc:title ?title . }")
    ⟨[k!"title", k!"price"], [[slit k!"The Semantic Web", ilit k!"23"]]⟩ = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesSimple
