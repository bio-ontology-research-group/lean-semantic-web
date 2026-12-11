import Owl2Verify.SemWeb.Full.SparqlQueryForms.Harness

/-!
  Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesPatterns

  The worked examples of sections 5 (Graph Patterns), 6 (OPTIONAL), 7 (UNION), 8 (Negation),
  9 (Property Paths) and 10 (Assignment). Where the document gives data, query and printed
  result, the check runs the query on the data and compares with the printed table. Where it
  states that two forms are "equivalent" or "the same" without data, the check compares the
  algebra expressions, or (marked "test data") the results on a small graph written here.
-/

namespace Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesPatterns

open Owl2Verify.SemWeb.Full.SparqlQueryForms

/-- Two runs give the same multiset of solutions. -/
def sameRes (a b : Except Str (List Mu)) : Bool :=
  match a, b with
  | .ok x, .ok y => musEq x y
  | _, _ => false

/-- The query parses and translates. -/
def translates (s : Str) : Bool := isOk (parseQuery s >>= translateQuery)

/-- Kinds of the elements of the top group of a WHERE clause. -/
def topElems (q : Str) : List Elem :=
  match parseQuery q with
  | .ok qu => match qu.level with
    | .mk _ _ _ (.group els) _ _ _ _ _ _ => els
    | _ => []
  | .error _ => []

def foafP : Str := k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/> "

/-! ## 5.2 Group Graph Patterns -/

def d22 : Str := k!"@prefix foaf:  <http://xmlns.com/foaf/0.1/> .

_:a  foaf:name   \"Johnny Lee Outlaw\" .
_:a  foaf:mbox   <mailto:jlow@example.com> .
_:b  foaf:name   \"Peter Goodguy\" .
_:b  foaf:mbox   <mailto:peter@example.org> .
_:c  foaf:mbox   <mailto:carol@example.org> ."

def q52a : Str := k!"PREFIX foaf:    <http://xmlns.com/foaf/0.1/>
SELECT ?name ?mbox
WHERE  {
          ?x foaf:name ?name .
          ?x foaf:mbox ?mbox .
       }"

def q52b : Str := k!"PREFIX foaf:    <http://xmlns.com/foaf/0.1/>
SELECT ?name ?mbox
WHERE  { { ?x foaf:name ?name . }
         { ?x foaf:mbox ?mbox . }
       }"

/-- 5.2 "this query's query pattern is a group graph pattern of one basic graph pattern". -/
example : (match topElems q52a with | [.triples ts] => ts.length == 2 | _ => false) = true := by
  decide +kernel

/-- 5.2 "the query below has a different structure but would yield the same solutions as the
previous query" (on the data of 2.2). -/
example : sameRes (selectOn d22 q52a) (selectOn d22 q52b) = true := by decide +kernel
example : (algebraOf q52a == algebraOf q52b) = false := by decide +kernel

/-- 5.2.1 "SELECT ?x WHERE {} matches with one solution in which variable x is not bound",
on any graph including the empty graph. -/
example : resIs (selectOn k!"" k!"SELECT ?x WHERE {}") ⟨[k!"x"], [[unb]]⟩ = true := by decide +kernel
example : resIs (selectOn d22 k!"SELECT ?x WHERE {}") ⟨[k!"x"], [[unb]]⟩ = true := by decide +kernel

/-- 5.2.2 "The following patterns all have the same solutions": the three placements of
FILTER give the same algebra expression. -/
example : patternAlgebraOf (foafP ++ k!"SELECT * {  ?x foaf:name ?name .
    ?x foaf:mbox ?mbox .
    FILTER regex(?name, \"Smith\")
 }") = patternAlgebraOf (foafP ++ k!"SELECT * {  FILTER regex(?name, \"Smith\")
    ?x foaf:name ?name .
    ?x foaf:mbox ?mbox .
 }") := by decide +kernel
example : patternAlgebraOf (foafP ++ k!"SELECT * {  ?x foaf:name ?name .
    ?x foaf:mbox ?mbox .
    FILTER regex(?name, \"Smith\")
 }") = patternAlgebraOf (foafP ++ k!"SELECT * {  ?x foaf:name ?name .
    FILTER regex(?name, \"Smith\")
    ?x foaf:mbox ?mbox .
 }") := by decide +kernel

/-- 5.2.3 first: "a group of one basic graph pattern and that basic graph pattern consists of
two triple patterns". -/
example : (groupBGPs (topElems (foafP ++ k!"SELECT * {
    ?x foaf:name ?name .
    ?x foaf:mbox ?mbox .
  }"))).map List.length = [2] := by decide +kernel
/-- 5.2.3 second: "a group of one basic graph pattern and a filter ... the filter does not
break the basic graph pattern into two basic graph patterns". -/
example : (groupBGPs (topElems (foafP ++ k!"SELECT * {
    ?x foaf:name ?name . FILTER regex(?name, \"Smith\")
    ?x foaf:mbox ?mbox .
  }"))).map List.length = [2] := by decide +kernel
/-- 5.2.3 third: "a group of three elements, a basic graph pattern of one triple pattern, an
empty group, and another basic graph pattern of one triple pattern". -/
example : (let els := topElems (foafP ++ k!"SELECT * {
    ?x foaf:name ?name .
    {}
    ?x foaf:mbox ?mbox .
  }")
  (els.length, (groupBGPs els).map List.length)) = (3, [1, 1]) := by decide +kernel

/-! ## 6 OPTIONAL -/

/-- 6.1 "{ OPTIONAL { pattern } } is equivalent to: { { } OPTIONAL { pattern } }". -/
example : patternAlgebraOf k!"SELECT * { OPTIONAL { ?s <p:p> ?o } }" =
    patternAlgebraOf k!"SELECT * { { } OPTIONAL { ?s <p:p> ?o } }" := by decide +kernel

/-- 6.1 "The OPTIONAL keyword is left-associative": pattern OPTIONAL {p} OPTIONAL {p} is the
same as { pattern OPTIONAL {p} } OPTIONAL {p}. -/
example : patternAlgebraOf k!"SELECT * { ?s <p:a> ?o OPTIONAL { ?s <p:b> ?x } OPTIONAL { ?s <p:c> ?y } }" =
    patternAlgebraOf k!"SELECT * { { ?s <p:a> ?o OPTIONAL { ?s <p:b> ?x } } OPTIONAL { ?s <p:c> ?y } }" := by
  decide +kernel

def d61 : Str := k!"@prefix foaf:       <http://xmlns.com/foaf/0.1/> .
@prefix rdf:        <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .

_:a  rdf:type        foaf:Person .
_:a  foaf:name       \"Alice\" .
_:a  foaf:mbox       <mailto:alice@example.com> .
_:a  foaf:mbox       <mailto:alice@work.example> .

_:b  rdf:type        foaf:Person .
_:b  foaf:name       \"Bob\" ."

/-- 6.1 the three printed rows, "There is no value of mbox in the solution where the name is
"Bob"". -/
example : resIs (selectOn d61 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT ?name ?mbox
WHERE  { ?x foaf:name  ?name .
         OPTIONAL { ?x  foaf:mbox  ?mbox }
       }")
    ⟨[k!"name", k!"mbox"], [[slit k!"Alice", iri k!"mailto:alice@example.com"],
      [slit k!"Alice", iri k!"mailto:alice@work.example"], [slit k!"Bob", unb]]⟩ = true := by
  decide +kernel

def d62 : Str := k!"@prefix dc:   <http://purl.org/dc/elements/1.1/> .
@prefix :     <http://example.org/book/> .
@prefix ns:   <http://example.org/ns#> .

:book1  dc:title  \"SPARQL Tutorial\" .
:book1  ns:price  42 .
:book2  dc:title  \"The Semantic Web\" .
:book2  ns:price  23 ."

/-- 6.2 "No price appears for the book with title "SPARQL Tutorial"". -/
example : resIs (selectOn d62 k!"PREFIX  dc:  <http://purl.org/dc/elements/1.1/>
PREFIX  ns:  <http://example.org/ns#>
SELECT  ?title ?price
WHERE   { ?x dc:title ?title .
          OPTIONAL { ?x ns:price ?price . FILTER (?price < 30) }
        }")
    ⟨[k!"title", k!"price"], [[slit k!"SPARQL Tutorial", unb],
      [slit k!"The Semantic Web", ilit k!"23"]]⟩ = true := by decide +kernel

/-- 6.2 the FILTER inside OPTIONAL becomes the condition of the LeftJoin (18.2.2.6). -/
example : patternAlgebraOf k!"SELECT * { ?x <p:t> ?t OPTIONAL { ?x <p:p> ?p FILTER (?p < 30) } }" =
    k!"LeftJoin(BGP(?x <p:t> ?t), BGP(?x <p:p> ?p), (?p < \"30\"^^<http://www.w3.org/2001/XMLSchema#integer>))" := by
  decide +kernel

def d63 : Str := k!"@prefix foaf:       <http://xmlns.com/foaf/0.1/> .

_:a  foaf:name       \"Alice\" .
_:a  foaf:homepage   <http://work.example.org/alice/> .

_:b  foaf:name       \"Bob\" .
_:b  foaf:mbox       <mailto:bob@work.example> ."

/-- 6.3 two optional graph patterns. -/
example : resIs (selectOn d63 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT ?name ?mbox ?hpage
WHERE  { ?x foaf:name  ?name .
         OPTIONAL { ?x foaf:mbox ?mbox } .
         OPTIONAL { ?x foaf:homepage ?hpage }
       }")
    ⟨[k!"name", k!"mbox", k!"hpage"],
      [[slit k!"Alice", unb, iri k!"http://work.example.org/alice/"],
       [slit k!"Bob", iri k!"mailto:bob@work.example", unb]]⟩ = true := by decide +kernel

/-! ## 7 UNION -/

def d7 : Str := k!"@prefix dc10:  <http://purl.org/dc/elements/1.0/> .
@prefix dc11:  <http://purl.org/dc/elements/1.1/> .

_:a  dc10:title     \"SPARQL Query Language Tutorial\" .
_:a  dc10:creator   \"Alice\" .

_:b  dc11:title     \"SPARQL Protocol Tutorial\" .
_:b  dc11:creator   \"Bob\" .

_:c  dc10:title     \"SPARQL\" .
_:c  dc11:title     \"SPARQL (updated)\" ."

def p7 : Str := k!"PREFIX dc10:  <http://purl.org/dc/elements/1.0/>
PREFIX dc11:  <http://purl.org/dc/elements/1.1/>
"

example : resIs (selectOn d7 (p7 ++ k!"SELECT ?title
WHERE  { { ?book dc10:title  ?title } UNION { ?book dc11:title  ?title } }"))
    ⟨[k!"title"], [[slit k!"SPARQL Protocol Tutorial"], [slit k!"SPARQL"],
      [slit k!"SPARQL (updated)"], [slit k!"SPARQL Query Language Tutorial"]]⟩ = true := by
  decide +kernel

/-- 7 "x bound for solutions from the left branch of the UNION, and y bound for the solutions
from the right branch". -/
example : resIs (selectOn d7 (p7 ++ k!"SELECT ?x ?y
WHERE  { { ?book dc10:title ?x } UNION { ?book dc11:title  ?y } }"))
    ⟨[k!"x", k!"y"], [[unb, slit k!"SPARQL (updated)"], [unb, slit k!"SPARQL Protocol Tutorial"],
      [slit k!"SPARQL", unb], [slit k!"SPARQL Query Language Tutorial", unb]]⟩ = true := by
  decide +kernel

/-- 7 "This query will only match a book if it has both a title and creator predicate from
the same version of Dublin Core." -/
example : resIs (selectOn d7 (p7 ++ k!"SELECT ?title ?author
WHERE  { { ?book dc10:title ?title .  ?book dc10:creator ?author }
         UNION
         { ?book dc11:title ?title .  ?book dc11:creator ?author }
       }"))
    ⟨[k!"title", k!"author"], [[slit k!"SPARQL Query Language Tutorial", slit k!"Alice"],
      [slit k!"SPARQL Protocol Tutorial", slit k!"Bob"]]⟩ = true := by decide +kernel

/-! ## 8 Negation -/

def d81 : Str := k!"@prefix  :       <http://example/> .
@prefix  rdf:    <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
@prefix  foaf:   <http://xmlns.com/foaf/0.1/> .

:alice  rdf:type   foaf:Person .
:alice  foaf:name  \"Alice\" .
:bob    rdf:type   foaf:Person ."

/-- 8.1.1 NOT EXISTS. -/
example : resIs (selectOn d81 k!"PREFIX  rdf:    <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
PREFIX  foaf:   <http://xmlns.com/foaf/0.1/>

SELECT ?person
WHERE
{
    ?person rdf:type  foaf:Person .
    FILTER NOT EXISTS { ?person foaf:name ?name }
}") ⟨[k!"person"], [[iri k!"http://example/bob"]]⟩ = true := by decide +kernel

/-- 8.1.2 EXISTS. -/
example : resIs (selectOn d81 k!"PREFIX  rdf:    <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
PREFIX  foaf:   <http://xmlns.com/foaf/0.1/>

SELECT ?person
WHERE
{
    ?person rdf:type  foaf:Person .
    FILTER EXISTS { ?person foaf:name ?name }
}") ⟨[k!"person"], [[iri k!"http://example/alice"]]⟩ = true := by decide +kernel

/-- 8.1.1 / 8.1.2 "It does not generate any additional bindings": ?name is not bound. -/
example : (match selectOn d81 k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
SELECT * { ?person a foaf:Person . FILTER EXISTS { ?person foaf:name ?name } }" with
    | .ok s => s.all fun μ => μ.dom == [k!"person"]
    | .error _ => false) = true := by decide +kernel

def d82 : Str := k!"@prefix :       <http://example/> .
@prefix foaf:   <http://xmlns.com/foaf/0.1/> .

:alice  foaf:givenName \"Alice\" ;
        foaf:familyName \"Smith\" .

:bob    foaf:givenName \"Bob\" ;
        foaf:familyName \"Jones\" .

:carol  foaf:givenName \"Carol\" ;
        foaf:familyName \"Smith\" ."

/-- 8.2 MINUS. -/
example : resIs (selectOn d82 k!"PREFIX :       <http://example/>
PREFIX foaf:   <http://xmlns.com/foaf/0.1/>

SELECT DISTINCT ?s
WHERE {
   ?s ?p ?o .
   MINUS {
      ?s foaf:givenName \"Bob\" .
   }
}") ⟨[k!"s"], [[iri k!"http://example/carol"], [iri k!"http://example/alice"]]⟩ = true := by
  decide +kernel

def d831 : Str := k!"@prefix : <http://example/> .
:a :b :c ."

def abcRow : ResultTable := ⟨[k!"s", k!"p", k!"o"],
  [[iri k!"http://example/a", iri k!"http://example/b", iri k!"http://example/c"]]⟩

/-- 8.3.1 "evaluates to a result set with no solutions". -/
example : resIs (selectOn d831 k!"SELECT *
{
  ?s ?p ?o
  FILTER NOT EXISTS { ?x ?y ?z }
}") ⟨[k!"s", k!"p", k!"o"], []⟩ = true := by decide +kernel
/-- 8.3.1 "with MINUS, there is no shared variable ... so no bindings are eliminated". -/
example : resIs (selectOn d831 k!"SELECT *
{
   ?s ?p ?o
   MINUS
     { ?x ?y ?z }
}") abcRow = true := by decide +kernel
/-- 8.3.2 fixed pattern, NOT EXISTS: no solutions. -/
example : resIs (selectOn d831 k!"PREFIX : <http://example/>
SELECT *
{
  ?s ?p ?o
  FILTER NOT EXISTS { :a :b :c }
}") ⟨[k!"s", k!"p", k!"o"], []⟩ = true := by decide +kernel
/-- 8.3.2 fixed pattern, MINUS: one solution. -/
example : resIs (selectOn d831 k!"PREFIX : <http://example/>
SELECT *
{
  ?s ?p ?o
  MINUS { :a :b :c }
}") abcRow = true := by decide +kernel

def d833 : Str := k!"@prefix : <http://example.com/> .
:a :p 1 .
:a :q 1 .
:a :q 2 .

:b :p 3.0 .
:b :q 4.0 .
:b :q 5.0 ."

/-- 8.3.3 inner FILTER with NOT EXISTS. -/
example : resIs (selectOn d833 k!"PREFIX : <http://example.com/>
SELECT * WHERE {
        ?x :p ?n
        FILTER NOT EXISTS {
                ?x :q ?m .
                FILTER(?n = ?m)
        }
}") ⟨[k!"x", k!"n"], [[iri k!"http://example.com/b", dlit k!"3.0"]]⟩ = true := by decide +kernel

/-- 8.3.3 inner FILTER with MINUS, the query as printed (with PREFIX : <http://example/>,
see Observations). -/
example : resIs (selectOn d833 k!"PREFIX : <http://example/>
SELECT * WHERE {
        ?x :p ?n
        MINUS {
                ?x :q ?m .
                FILTER(?n = ?m)
        }
}") ⟨[k!"x", k!"n"], []⟩ = true := by decide +kernel

/-- 8.3.3 with the prefix of the data (http://example.com/), the printed two rows; "the FILTER
inside the pattern does not have a value for ?n and it is always unbound". -/
example : resIs (selectOn d833 k!"PREFIX : <http://example.com/>
SELECT * WHERE {
        ?x :p ?n
        MINUS {
                ?x :q ?m .
                FILTER(?n = ?m)
        }
}") ⟨[k!"x", k!"n"], [[iri k!"http://example.com/b", dlit k!"3.0"],
      [iri k!"http://example.com/a", ilit k!"1"]]⟩ = true := by decide +kernel

/-! ## 9 Property paths -/

def pfx9 : Str := k!"PREFIX : <http://example/> PREFIX foaf: <http://xmlns.com/foaf/0.1/> PREFIX dc: <http://purl.org/dc/elements/1.1/> PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#> PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> PREFIX ex: <http://example/ex#> "

/-- 9.1 precedence "Binary operator /" binds tighter than "Binary operator |", unary before
"^", and precedence is "left-to-right within groups". -/
example : patternAlgebraOf (pfx9 ++ k!"SELECT * { ?x :a/:b|:c ?y }") =
    patternAlgebraOf (pfx9 ++ k!"SELECT * { ?x (:a/:b)|:c ?y }") := by decide +kernel
example : patternAlgebraOf (pfx9 ++ k!"SELECT * { ?x ^:a* ?y }") =
    patternAlgebraOf (pfx9 ++ k!"SELECT * { ?x ^(:a*) ?y }") := by decide +kernel
example : patternAlgebraOf (pfx9 ++ k!"SELECT * { ?x (:a|:b)* ?y }") =
    k!"Path(?x, ZeroOrMorePath(alt(link(<http://example/a>), link(<http://example/b>))), ?y)" := by
  decide +kernel

/-- 9.1 "The order of IRIs, and reverse IRIs, in a negated property set is not significant
and they can occur in a mixed order." -/
example : sameRes (selectOn k!"<http://x/a> <http://x/p> <http://x/b> . <http://x/b> <http://x/q> <http://x/a> . <http://x/a> <http://x/r> <http://x/c> ."
      k!"SELECT * { ?s !(<http://x/p>|^<http://x/q>|<http://x/z>) ?o }")
    (selectOn k!"<http://x/a> <http://x/p> <http://x/b> . <http://x/b> <http://x/q> <http://x/a> . <http://x/a> <http://x/r> <http://x/c> ."
      k!"SELECT * { ?s !(^<http://x/q>|<http://x/z>|<http://x/p>) ?o }") = true := by decide +kernel

/-- 9.2 alternatives, prefixed and full forms are the same. -/
example : patternAlgebraOf (pfx9 ++ k!"SELECT * { :book1 dc:title|rdfs:label ?displayString }") =
    patternAlgebraOf (pfx9 ++ k!"SELECT * { :book1 <http://purl.org/dc/elements/1.1/title> | <http://www.w3.org/2000/01/rdf-schema#label> ?displayString }") := by
  decide +kernel

/-- Test data for the 9.2 examples (the document gives none). -/
def d92 : Str := k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> .
<http://ex/alice> foaf:mbox <mailto:alice@example> ; foaf:name \"Alice\" ;
  foaf:knows <http://ex/bob> , <http://ex/carol> .
<http://ex/bob> foaf:name \"Bob\" ; foaf:knows <http://ex/alice> , <http://ex/dave> .
<http://ex/carol> foaf:name \"Carol\" ; foaf:knows <http://ex/dave> .
<http://ex/dave> foaf:name \"Dave\" ."

/-- 9.2 "Find the names of people 2 "foaf:knows" links away ... This is the same as the
SPARQL query" with blank nodes, "or, with explicit variables" (as multisets, test data). -/
example : sameRes (selectOn d92 (pfx9 ++ k!"SELECT ?x ?name {
    ?x foaf:mbox <mailto:alice@example> .
    ?x foaf:knows/foaf:knows/foaf:name ?name .
  }")) (selectOn d92 (pfx9 ++ k!"SELECT ?x ?name
  {
     ?x  foaf:mbox <mailto:alice@example> .
     ?x  foaf:knows [ foaf:knows [ foaf:name ?name ]].
  }")) = true := by decide +kernel
example : sameRes (selectOn d92 (pfx9 ++ k!"SELECT ?x ?name {
    ?x foaf:mbox <mailto:alice@example> .
    ?x foaf:knows/foaf:knows/foaf:name ?name .
  }")) (selectOn d92 (pfx9 ++ k!"SELECT ?x ?name
  {
    ?x  foaf:mbox <mailto:alice@example> .
    ?x  foaf:knows ?a1 .
    ?a1 foaf:knows ?a2 .
    ?a2 foaf:name ?name .
  }")) = true := by decide +kernel
/-- On the test data, Alice herself is reached ("the example above may include Alice
herself"), and the FILTER ( ?x != ?y ) form avoids it. -/
example : (match selectOn d92 (pfx9 ++ k!"SELECT ?name {
    ?x foaf:mbox <mailto:alice@example> .
    ?x foaf:knows/foaf:knows/foaf:name ?name . }") with
    | .ok s => s.any fun μ => μ.get k!"name" == some (.lit ⟨k!"Alice", none, none⟩)
    | .error _ => false) = true := by decide +kernel
example : (match selectOn d92 (pfx9 ++ k!"SELECT ?name { ?x foaf:mbox <mailto:alice@example> .
    ?x foaf:knows/foaf:knows ?y .
    FILTER ( ?x != ?y )
    ?y foaf:name ?name
  }") with
    | .ok s => !s.isEmpty && s.all fun μ => μ.get k!"name" != some (.lit ⟨k!"Alice", none, none⟩)
    | .error _ => false) = true := by decide +kernel
/-- 9.2 "Inverse Property Paths: These two are the same query". -/
example : sameRes (selectOn d92 (pfx9 ++ k!"SELECT * { ?x foaf:mbox <mailto:alice@example> }"))
    (selectOn d92 (pfx9 ++ k!"SELECT * { <mailto:alice@example> ^foaf:mbox ?x }")) = true := by
  decide +kernel
/-- 9.2 "Inverse Path Sequence ... which is equivalent to (?gen1 is a system generated
variable)". -/
example : sameRes (selectOn d92 (pfx9 ++ k!"SELECT ?x ?y {
    ?x foaf:knows/^foaf:knows ?y .
    FILTER(?x != ?y)
  }")) (selectOn d92 (pfx9 ++ k!"SELECT ?x ?y {
    ?x foaf:knows ?gen1 .
    ?y foaf:knows ?gen1 .
    FILTER(?x != ?y)
  }")) = true := by decide +kernel
/-- 9.2 "Arbitrary length match: Find the names of all the people that can be reached from
Alice by foaf:knows" (test data: Bob, Carol, Dave and Alice herself via Bob). -/
example : resIs (selectOn d92 (pfx9 ++ k!"SELECT ?name {
    ?x foaf:mbox <mailto:alice@example> .
    ?x foaf:knows+/foaf:name ?name .
  }")) ⟨[k!"name"], [[slit k!"Bob"], [slit k!"Carol"], [slit k!"Dave"], [slit k!"Alice"]]⟩ = true := by
  decide +kernel
/-- The remaining 9.2 forms parse and translate; `<#me>` needs a base IRI. -/
example : isOk (parseQueryWith (some k!"http://example/doc") (pfx9 ++
    k!"SELECT * { ?ancestor (ex:motherOf|ex:fatherOf)+ <#me> }") >>= translateQuery) = true := by
  decide +kernel
example : translates (pfx9 ++ k!"SELECT * { <http://example/thing> rdf:type/rdfs:subClassOf* ?type }") = true := by
  decide +kernel
example : translates (pfx9 ++ k!"SELECT * { ?x rdf:type/rdfs:subClassOf* ?type }") = true := by
  decide +kernel
example : translates (pfx9 ++ k!"SELECT * { ?x ?p ?v . ?p rdfs:subPropertyOf* :property }") = true := by
  decide +kernel
example : translates (pfx9 ++ k!"SELECT * { ?x !(rdf:type|^rdf:type) ?y }") = true := by decide +kernel
/-- 9.2 "Elements in an RDF collection" (test data: the list (1 2)). -/
example : resIs (selectOn k!"@prefix : <http://example/> . :list <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> 1 ; <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:r . _:r <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> 2 ; <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> ."
    (pfx9 ++ k!"SELECT ?element { :list rdf:rest*/rdf:first ?element }"))
    ⟨[k!"element"], [[ilit k!"1"], [ilit k!"2"]]⟩ = true := by decide +kernel
/-- 9.2 negated property set (test data): "Find nodes connected but not by rdf:type (either
way round)": by 18.2.2.4 the mixed set is alt(NPS, inv(NPS)), so a link :a :p :b gives both
(a, b) and (b, a); the rdf:type link gives neither. -/
example : resIs (selectOn k!"<http://x/a> a <http://x/C> . <http://x/a> <http://x/p> <http://x/b> ."
    (pfx9 ++ k!"SELECT * { ?x !(rdf:type|^rdf:type) ?y }"))
    ⟨[k!"x", k!"y"], [[iri k!"http://x/a", iri k!"http://x/b"],
      [iri k!"http://x/b", iri k!"http://x/a"]]⟩ = true := by decide +kernel

def d93 : Str := k!"@prefix :       <http://example/> .

:order  :item :z1 .
:order  :item :z2 .

:z1 :name \"Small\" .
:z1 :price 5 .

:z2 :name \"Large\" .
:z2 :price 5 ."

/-- 9.3 "Evaluation of a property path expression can lead to duplicates": two equal rows. -/
example : resIs (selectOn d93 k!"PREFIX :   <http://example/>
SELECT *
{  ?s :item/:price ?x . }")
    ⟨[k!"s", k!"x"], [[iri k!"http://example/order", ilit k!"5"],
      [iri k!"http://example/order", ilit k!"5"]]⟩ = true := by decide +kernel
/-- 9.3 "with the intermediate variable (?_a), no rows in the results are duplicates". -/
example : resIs (selectOn d93 k!"PREFIX :   <http://example/>
SELECT *
{  ?s :item ?_a .
   ?_a :price ?x . }")
    ⟨[k!"s", k!"_a", k!"x"], [[iri k!"http://example/order", iri k!"http://example/z1", ilit k!"5"],
      [iri k!"http://example/order", iri k!"http://example/z2", ilit k!"5"]]⟩ = true := by
  decide +kernel
/-- 9.3 "The total cost of the order": 10. -/
example : resIs (selectOn d93 k!"PREFIX :   <http://example/>
  SELECT (sum(?x) AS ?total)
  {
    :order :item/:price ?x
  }") ⟨[k!"total"], [[ilit k!"10"]]⟩ = true := by decide +kernel

/-- 9.4 the first query as printed ends its first PREFIX declaration with a '.', which the
grammar does not allow (see Observations). -/
example : isErr (parseQuery k!"PREFIX  rdfs:   <http://www.w3.org/2000/01/rdf-schema#> .
  PREFIX  rdf:    <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
  SELECT ?x ?type
  {
    ?x rdf:type/rdfs:subClassOf* ?type
  }") = true := by decide +kernel
/-- 9.4 without the '.', on test data: all types and supertypes. -/
example : resIs (selectOn k!"<http://x/i> a <http://x/A> . <http://x/A> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://x/B> . <http://x/B> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://x/A> ."
    k!"PREFIX  rdfs:   <http://www.w3.org/2000/01/rdf-schema#>
  PREFIX  rdf:    <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
  SELECT ?x ?type
  {
    ?x rdf:type/rdfs:subClassOf* ?type
  }") ⟨[k!"x", k!"type"], [[iri k!"http://x/i", iri k!"http://x/A"],
      [iri k!"http://x/i", iri k!"http://x/B"]]⟩ = true := by decide +kernel
/-- 9.4 "Such connectivity matching does not introduce duplicates ... even if the repeated
path itself would otherwise result in duplicates"; "matching cycles does not lead to
undefined or infinite results" (test data with a cycle and two routes to :c). -/
example : resIs (selectOn k!"@prefix foaf: <http://xmlns.com/foaf/0.1/> . @prefix : <http://example/> .
:x foaf:knows :a , :b . :a foaf:knows :c . :b foaf:knows :c . :c foaf:knows :x ."
    k!"PREFIX foaf: <http://xmlns.com/foaf/0.1/>
  PREFIX :     <http://example/>
  SELECT ?person
  {
    :x foaf:knows+ ?person
  }") ⟨[k!"person"], [[iri k!"http://example/a"], [iri k!"http://example/b"],
      [iri k!"http://example/c"], [iri k!"http://example/x"]]⟩ = true := by decide +kernel

/-! ## 10 Assignment -/

def d101 : Str := k!"@prefix dc:   <http://purl.org/dc/elements/1.1/> .
@prefix :     <http://example.org/book/> .
@prefix ns:   <http://example.org/ns#> .

:book1  dc:title     \"SPARQL Tutorial\" .
:book1  ns:price     42 .
:book1  ns:discount  0.2 .

:book2  dc:title     \"The Semantic Web\" .
:book2  ns:price     23 .
:book2  ns:discount  0.25 ."

def q101a : Str := k!"PREFIX  dc:  <http://purl.org/dc/elements/1.1/>
PREFIX  ns:  <http://example.org/ns#>

SELECT  ?title ?price
{  ?x ns:price ?p .
   ?x ns:discount ?discount
   BIND (?p*(1-?discount) AS ?price)
   FILTER(?price < 20)
   ?x dc:title ?title .
}"

def q101b : Str := k!"PREFIX  dc:  <http://purl.org/dc/elements/1.1/>
PREFIX  ns:  <http://example.org/ns#>

SELECT  ?title ?price
{  { ?x ns:price ?p .
     ?x ns:discount ?discount
     BIND (?p*(1-?discount) AS ?price)
   }
   {?x dc:title ?title . }
   FILTER(?price < 20)
}"

def r101 : ResultTable := ⟨[k!"title", k!"price"], [[slit k!"The Semantic Web", dlit k!"17.25"]]⟩

example : resIs (selectOn d101 q101a) r101 = true := by decide +kernel
/-- 10.1 "Equivalent query (BIND ends the basic graph pattern; the FILTER applies to the whole
group graph pattern)": same result, and the same algebra expression. -/
example : resIs (selectOn d101 q101b) r101 = true := by decide +kernel
example : algebraOf q101a = algebraOf q101b := by decide +kernel
/-- 10.1 "Use of BIND ends the preceding basic graph pattern." -/
example : (groupBGPs (topElems q101a)).map List.length = [2, 1] := by decide +kernel
/-- 10.1 "The variable introduced by the BIND clause must not have been used in the group
graph pattern up to the point of use in BIND." -/
example : (bindOK_10_1 <$> parseQuery q101a).toOption = some true := by decide +kernel
example : (bindOK_10_1 <$> parseQuery k!"SELECT * { ?x <p:p> ?y BIND(1 AS ?y) }").toOption =
    some false := by decide +kernel
/-- The three formulations differ: a variable used only inside a FILTER before the BIND
violates 10.1 ("used in the group graph pattern") but neither 18.2.1 (not in-scope) nor
19.8 note 13 (not in the immediately preceding TriplesBlock). See Observations. -/
example : ((fun q => (bindOK_10_1 q, bindOK_18_2_1 q, bindOK_19_8 q)) <$>
    parseQuery k!"SELECT * { ?x <p:p> ?z FILTER(?y = 1) BIND(1 AS ?y) }").toOption =
    some (false, true, true) := by decide +kernel
/-- A variable bound by an earlier TriplesBlock that is not the immediately preceding one is
in-scope (18.2.1 violated) but 19.8 note 13 does not see it. -/
example : ((fun q => (bindOK_10_1 q, bindOK_18_2_1 q, bindOK_19_8 q)) <$>
    parseQuery k!"SELECT * { ?y <p:p> ?z OPTIONAL { ?z <p:q> ?w } ?a <p:r> ?b BIND(1 AS ?y) }").toOption =
    some (false, false, true) := by decide +kernel
/-- 10 "If the evaluation of the expression produces an error, the variable remains unbound
for that solution but the query evaluation continues." -/
example : resIs (selectOn k!"<http://x/a> <http://x/p> \"s\" ."
    k!"SELECT ?v { ?s ?p ?o BIND(?o + 1 AS ?v) }") ⟨[k!"v"], [[unb]]⟩ = true := by decide +kernel

/-- 10.2.1 "VALUES ?z { "abc" "def" } which is the same as using the general form:
VALUES (?z) { ("abc") ("def") }". -/
example : patternAlgebraOf k!"SELECT * { VALUES ?z { \"abc\" \"def\" } }" =
    patternAlgebraOf k!"SELECT * { VALUES (?z) { (\"abc\") (\"def\") } }" := by decide +kernel
example : resIs (selectOn k!"" k!"SELECT * { VALUES ?z { \"abc\" \"def\" } }")
    ⟨[k!"z"], [[slit k!"abc"], [slit k!"def"]]⟩ = true := by decide +kernel
/-- 10.2.1 "The second row has no value for ?y." -/
example : resIs (selectOn k!"" k!"PREFIX : <http://example/> SELECT * { VALUES (?x ?y) {
  (:uri1 1)
  (:uri2 UNDEF)
} }") ⟨[k!"x", k!"y"], [[iri k!"http://example/uri1", ilit k!"1"],
    [iri k!"http://example/uri2", unb]]⟩ = true := by decide +kernel

def d1022 : Str := k!"@prefix dc:   <http://purl.org/dc/elements/1.1/> .
@prefix :     <http://example.org/book/> .
@prefix ns:   <http://example.org/ns#> .

:book1  dc:title  \"SPARQL Tutorial\" .
:book1  ns:price  42 .
:book2  dc:title  \"The Semantic Web\" .
:book2  ns:price  23 ."

def p1022 : Str := k!"PREFIX dc:   <http://purl.org/dc/elements/1.1/>
PREFIX :     <http://example.org/book/>
PREFIX ns:   <http://example.org/ns#>
"

example : resIs (selectOn d1022 (p1022 ++ k!"SELECT ?book ?title ?price
{
   VALUES ?book { :book1 :book3 }
   ?book dc:title ?title ;
         ns:price ?price .
}")) ⟨[k!"book", k!"title", k!"price"],
    [[iri k!"http://example.org/book/book1", slit k!"SPARQL Tutorial", ilit k!"42"]]⟩ = true := by
  decide +kernel

def r1022 : ResultTable := ⟨[k!"book", k!"title", k!"price"],
  [[iri k!"http://example.org/book/book1", slit k!"SPARQL Tutorial", ilit k!"42"],
   [iri k!"http://example.org/book/book2", slit k!"The Semantic Web", ilit k!"23"]]⟩

/-- 10.2.2 "the keyword UNDEF is used instead of an RDF term". -/
example : resIs (selectOn d1022 (p1022 ++ k!"SELECT ?book ?title ?price
{
   ?book dc:title ?title ;
         ns:price ?price .
   VALUES (?book ?title)
   { (UNDEF \"SPARQL Tutorial\")
     (:book2 UNDEF)
   }
}")) r1022 = true := by decide +kernel

def q1022c : Str := p1022 ++ k!"SELECT ?book ?title ?price
{
   ?book dc:title ?title ;
         ns:price ?price .
}
VALUES (?book ?title)
{ (UNDEF \"SPARQL Tutorial\")
  (:book2 UNDEF)
}"

/-- 10.2.2 "This is a different query but, in the example situation, has the same results." -/
example : resIs (selectOn d1022 q1022c) r1022 = true := by decide +kernel
/-- The two queries differ in syntax; with 18.2.4.1 ("If the query has a trailing VALUES
clause: P := Join(P, ToMultiSet(data))", before projection) and this pattern they even have
the same algebra expression. -/
example : (algebraOf q1022c == algebraOf (p1022 ++ k!"SELECT ?book ?title ?price
{
   ?book dc:title ?title ;
         ns:price ?price .
   VALUES (?book ?title)
   { (UNDEF \"SPARQL Tutorial\")
     (:book2 UNDEF)
   }
}")) = true := by decide +kernel

end Owl2Verify.SemWeb.Full.SparqlQueryForms.ExamplesPatterns
