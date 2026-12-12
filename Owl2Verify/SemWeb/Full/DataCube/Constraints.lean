import Owl2Verify.SemWeb.Full.DataCube.Normalize
import Owl2Verify.SemWeb.Full.DataCube.Vocab

/-!
  Owl2Verify.SemWeb.Full.DataCube.Constraints

  Section 11 of the RDF Data Cube Vocabulary: well-formed cubes and the integrity constraints
  IC-0 to IC-21.  Each constraint is the abstract syntax of the document's SPARQL `ASK` query
  (the text is in the doc comment) and is evaluated with the evaluator of `Sparql.lean`; the
  query returns true when the graph *violates* the constraint.  IC-0 is a parameterised check,
  and IC-20 and IC-21 are the document's query templates with their instantiation queries.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

private def ev (x : String) : Ex := .var x
private def dsPath : Path := sq (I (qb "dataSet")) (I (qb "structure"))
private def cpPath : Path := sq (I (qb "component")) (I (qb "componentProperty"))
private def dscpPath : Path := sq dsPath cpPath
private def dscPath : Path := sq dsPath (I (qb "component"))

/-- IC-1. Unique DataSet: "Every qb:Observation has exactly one associated qb:DataSet."
```
ASK { { ?obs a qb:Observation . FILTER NOT EXISTS { ?obs qb:dataSet ?dataset1 . } }
      UNION { ?obs a qb:Observation ; qb:dataSet ?dataset1, ?dataset2 .
              FILTER (?dataset1 != ?dataset2) } }
``` -/
def ic1 : GP := grp [.union
  (grp [isA (V "obs") (qb "Observation"),
        .filter (.notExists (grp [T (V "obs") (I (qb "dataSet")) (V "dataset1")]))])
  (grp [isA (V "obs") (qb "Observation"),
        T (V "obs") (I (qb "dataSet")) (V "dataset1"),
        T (V "obs") (I (qb "dataSet")) (V "dataset2"),
        .filter (.ne (ev "dataset1") (ev "dataset2"))])]

/-- IC-2. Unique DSD: "Every qb:DataSet has exactly one associated qb:DataStructureDefinition."
```
ASK { { ?dataset a qb:DataSet . FILTER NOT EXISTS { ?dataset qb:structure ?dsd . } }
      UNION { ?dataset a qb:DataSet ; qb:structure ?dsd1, ?dsd2 . FILTER (?dsd1 != ?dsd2) } }
``` -/
def ic2 : GP := grp [.union
  (grp [isA (V "dataset") (qb "DataSet"),
        .filter (.notExists (grp [T (V "dataset") (I (qb "structure")) (V "dsd")]))])
  (grp [isA (V "dataset") (qb "DataSet"),
        T (V "dataset") (I (qb "structure")) (V "dsd1"),
        T (V "dataset") (I (qb "structure")) (V "dsd2"),
        .filter (.ne (ev "dsd1") (ev "dsd2"))])]

/-- IC-3. DSD includes measure: "Every qb:DataStructureDefinition must include at least one
declared measure."
```
ASK { ?dsd a qb:DataStructureDefinition .
      FILTER NOT EXISTS { ?dsd qb:component [qb:componentProperty [a qb:MeasureProperty]] } }
``` -/
def ic3 : GP := grp [isA (V "dsd") (qb "DataStructureDefinition"),
  .filter (.notExists (grp [T (V "dsd") (I (qb "component")) (V "_b1"),
    T (V "_b1") (I (qb "componentProperty")) (V "_b2"), isA (V "_b2") (qb "MeasureProperty")]))]

/-- IC-4. Dimensions have range: "Every dimension declared in a qb:DataStructureDefinition must
have a declared rdfs:range."
```
ASK { ?dim a qb:DimensionProperty . FILTER NOT EXISTS { ?dim rdfs:range [] } }
``` -/
def ic4 : GP := grp [isA (V "dim") (qb "DimensionProperty"),
  .filter (.notExists (grp [T (V "dim") (I (rdfs "range")) (V "_b1")]))]

/-- IC-5. Concept dimensions have code lists: "Every dimension with range skos:Concept must have
a qb:codeList."
```
ASK { ?dim a qb:DimensionProperty ; rdfs:range skos:Concept .
      FILTER NOT EXISTS { ?dim qb:codeList [] } }
``` -/
def ic5 : GP := grp [isA (V "dim") (qb "DimensionProperty"),
  T (V "dim") (I (rdfs "range")) (C (skos "Concept")),
  .filter (.notExists (grp [T (V "dim") (I (qb "codeList")) (V "_b1")]))]

/-- IC-6. Only attributes may be optional: "The only components of a
qb:DataStructureDefinition that may be marked as optional, using qb:componentRequired are
attributes."
```
ASK { ?dsd qb:component ?componentSpec .
      ?componentSpec qb:componentRequired "false"^^xsd:boolean ;
                     qb:componentProperty ?component .
      FILTER NOT EXISTS { ?component a qb:AttributeProperty } }
``` -/
def ic6 : GP := grp [T (V "dsd") (I (qb "component")) (V "componentSpec"),
  T (V "componentSpec") (I (qb "componentRequired")) (C falseLit),
  T (V "componentSpec") (I (qb "componentProperty")) (V "component"),
  .filter (.notExists (grp [isA (V "component") (qb "AttributeProperty")]))]

/-- IC-7. Slice Keys must be declared: "Every qb:SliceKey must be associated with a
qb:DataStructureDefinition."
```
ASK { ?sliceKey a qb:SliceKey .
      FILTER NOT EXISTS { [a qb:DataStructureDefinition] qb:sliceKey ?sliceKey } }
``` -/
def ic7 : GP := grp [isA (V "sliceKey") (qb "SliceKey"),
  .filter (.notExists (grp [isA (V "_b1") (qb "DataStructureDefinition"),
    T (V "_b1") (I (qb "sliceKey")) (V "sliceKey")]))]

/-- IC-8. Slice Keys consistent with DSD: "Every qb:componentProperty on a qb:SliceKey must also
be declared as a qb:component of the associated qb:DataStructureDefinition."
```
ASK { ?slicekey a qb:SliceKey; qb:componentProperty ?prop .
      ?dsd qb:sliceKey ?slicekey .
      FILTER NOT EXISTS { ?dsd qb:component [qb:componentProperty ?prop] } }
``` -/
def ic8 : GP := grp [isA (V "slicekey") (qb "SliceKey"),
  T (V "slicekey") (I (qb "componentProperty")) (V "prop"),
  T (V "dsd") (I (qb "sliceKey")) (V "slicekey"),
  .filter (.notExists (grp [T (V "dsd") (I (qb "component")) (V "_b1"),
    T (V "_b1") (I (qb "componentProperty")) (V "prop")]))]

/-- IC-9. Unique slice structure: "Each qb:Slice must have exactly one associated
qb:sliceStructure."
```
ASK { { ?slice a qb:Slice . FILTER NOT EXISTS { ?slice qb:sliceStructure ?key } }
      UNION { ?slice a qb:Slice ; qb:sliceStructure ?key1, ?key2;
              FILTER (?key1 != ?key2) } }
``` -/
def ic9 : GP := grp [.union
  (grp [isA (V "slice") (qb "Slice"),
        .filter (.notExists (grp [T (V "slice") (I (qb "sliceStructure")) (V "key")]))])
  (grp [isA (V "slice") (qb "Slice"),
        T (V "slice") (I (qb "sliceStructure")) (V "key1"),
        T (V "slice") (I (qb "sliceStructure")) (V "key2"),
        .filter (.ne (ev "key1") (ev "key2"))])]

/-- IC-10. Slice dimensions complete: "Every qb:Slice must have a value for every dimension
declared in its qb:sliceStructure."
```
ASK { ?slice qb:sliceStructure [qb:componentProperty ?dim] .
      FILTER NOT EXISTS { ?slice ?dim [] } }
``` -/
def ic10 : GP := grp [T (V "slice") (I (qb "sliceStructure")) (V "_b1"),
  T (V "_b1") (I (qb "componentProperty")) (V "dim"),
  .filter (.notExists (grp [Tv (V "slice") "dim" (V "_b2")]))]

/-- IC-11. All dimensions required: "Every qb:Observation has a value for each dimension
declared in its associated qb:DataStructureDefinition."
```
ASK { ?obs qb:dataSet/qb:structure/qb:component/qb:componentProperty ?dim .
      ?dim a qb:DimensionProperty;
      FILTER NOT EXISTS { ?obs ?dim [] } }
``` -/
def ic11 : GP := grp [T (V "obs") dscpPath (V "dim"), isA (V "dim") (qb "DimensionProperty"),
  .filter (.notExists (grp [Tv (V "obs") "dim" (V "_b1")]))]

/-- IC-12. No duplicate observations: "No two qb:Observations in the same qb:DataSet may have
the same value for all dimensions."
```
ASK { FILTER( ?allEqual )
  { SELECT (MIN(?equal) AS ?allEqual) WHERE {
      ?obs1 qb:dataSet ?dataset . ?obs2 qb:dataSet ?dataset .
      FILTER (?obs1 != ?obs2)
      ?dataset qb:structure/qb:component/qb:componentProperty ?dim .
      ?dim a qb:DimensionProperty .
      ?obs1 ?dim ?value1 . ?obs2 ?dim ?value2 .
      BIND( ?value1 = ?value2 AS ?equal)
    } GROUP BY ?obs1 ?obs2 } }
``` -/
def ic12 : GP := grp [.filter (ev "allEqual"),
  .sub (.mk [] [("allEqual", .min "equal")]
    (grp [T (V "obs1") (I (qb "dataSet")) (V "dataset"),
          T (V "obs2") (I (qb "dataSet")) (V "dataset"),
          .filter (.ne (ev "obs1") (ev "obs2")),
          T (V "dataset") (sq (I (qb "structure")) cpPath) (V "dim"),
          isA (V "dim") (qb "DimensionProperty"),
          Tv (V "obs1") "dim" (V "value1"),
          Tv (V "obs2") "dim" (V "value2"),
          .bind "equal" (.eq (ev "value1") (ev "value2"))])
    ["obs1", "obs2"] none)]

/-- IC-13. Required attributes: "Every qb:Observation has a value for each declared attribute
that is marked as required."
```
ASK { ?obs qb:dataSet/qb:structure/qb:component ?component .
      ?component qb:componentRequired "true"^^xsd:boolean ;
                 qb:componentProperty ?attr .
      FILTER NOT EXISTS { ?obs ?attr [] } }
``` -/
def ic13 : GP := grp [T (V "obs") dscPath (V "component"),
  T (V "component") (I (qb "componentRequired")) (C trueLit),
  T (V "component") (I (qb "componentProperty")) (V "attr"),
  .filter (.notExists (grp [Tv (V "obs") "attr" (V "_b1")]))]

/-- IC-14. All measures present: "In a qb:DataSet which does not use a Measure dimension then
each individual qb:Observation must have a value for every declared measure."
```
ASK { ?obs qb:dataSet/qb:structure ?dsd .
      FILTER NOT EXISTS { ?dsd qb:component/qb:componentProperty qb:measureType }
      ?dsd qb:component/qb:componentProperty ?measure .
      ?measure a qb:MeasureProperty;
      FILTER NOT EXISTS { ?obs ?measure [] } }
``` -/
def ic14 : GP := grp [T (V "obs") dsPath (V "dsd"),
  .filter (.notExists (grp [T (V "dsd") cpPath (C (qb "measureType"))])),
  T (V "dsd") cpPath (V "measure"), isA (V "measure") (qb "MeasureProperty"),
  .filter (.notExists (grp [Tv (V "obs") "measure" (V "_b1")]))]

/-- IC-15. Measure dimension consistent: "In a qb:DataSet which uses a Measure dimension then
each qb:Observation must have a value for the measure corresponding to its given
qb:measureType."
```
ASK { ?obs qb:dataSet/qb:structure ?dsd ; qb:measureType ?measure .
      ?dsd qb:component/qb:componentProperty qb:measureType .
      FILTER NOT EXISTS { ?obs ?measure [] } }
``` -/
def ic15 : GP := grp [T (V "obs") dsPath (V "dsd"),
  T (V "obs") (I (qb "measureType")) (V "measure"),
  T (V "dsd") cpPath (C (qb "measureType")),
  .filter (.notExists (grp [Tv (V "obs") "measure" (V "_b1")]))]

/-- IC-16. Single measure on measure dimension observation: "In a qb:DataSet which uses a
Measure dimension then each qb:Observation must only have a value for one measure (by IC-15
this will be the measure corresponding to its qb:measureType)."
```
ASK { ?obs qb:dataSet/qb:structure ?dsd ; qb:measureType ?measure ; ?omeasure [] .
      ?dsd qb:component/qb:componentProperty qb:measureType ;
           qb:component/qb:componentProperty ?omeasure .
      ?omeasure a qb:MeasureProperty .
      FILTER (?omeasure != ?measure) }
``` -/
def ic16 : GP := grp [T (V "obs") dsPath (V "dsd"),
  T (V "obs") (I (qb "measureType")) (V "measure"),
  Tv (V "obs") "omeasure" (V "_b1"),
  T (V "dsd") cpPath (C (qb "measureType")),
  T (V "dsd") cpPath (V "omeasure"),
  isA (V "omeasure") (qb "MeasureProperty"),
  .filter (.ne (ev "omeasure") (ev "measure"))]

/-- IC-17. All measures present in measures dimension cube: "In a qb:DataSet which uses a
Measure dimension then if there is a Observation for some combination of non-measure dimensions
then there must be other Observations with the same non-measure dimension values for each of
the declared measures."
```
ASK { { SELECT ?numMeasures (COUNT(?obs2) AS ?count) WHERE {
    { SELECT ?dsd (COUNT(?m) AS ?numMeasures) WHERE {
        ?dsd qb:component/qb:componentProperty ?m. ?m a qb:MeasureProperty .
      } GROUP BY ?dsd }
    ?obs1 qb:dataSet/qb:structure ?dsd; qb:dataSet ?dataset ; qb:measureType ?m1 .
    ?obs2 qb:dataSet ?dataset ; qb:measureType ?m2 .
    FILTER NOT EXISTS {
        ?dsd qb:component/qb:componentProperty ?dim .
        FILTER (?dim != qb:measureType)
        ?dim a qb:DimensionProperty .
        ?obs1 ?dim ?v1 . ?obs2 ?dim ?v2.
        FILTER (?v1 != ?v2) }
  } GROUP BY ?obs1 ?numMeasures HAVING (?count != ?numMeasures) } }
```
The `HAVING` clause mentions the alias `?count` of the select clause (Observation 11); see
`Cfg.havingSeesAliases`. -/
def ic17 : GP := grp [.sub (.mk ["numMeasures"] [("count", .count "obs2")]
  (grp [
    .sub (.mk ["dsd"] [("numMeasures", .count "m")]
      (grp [T (V "dsd") cpPath (V "m"), isA (V "m") (qb "MeasureProperty")]) ["dsd"] none),
    T (V "obs1") dsPath (V "dsd"),
    T (V "obs1") (I (qb "dataSet")) (V "dataset"),
    T (V "obs1") (I (qb "measureType")) (V "m1"),
    T (V "obs2") (I (qb "dataSet")) (V "dataset"),
    T (V "obs2") (I (qb "measureType")) (V "m2"),
    .filter (.notExists (grp [
      T (V "dsd") cpPath (V "dim"),
      .filter (.ne (ev "dim") (.const (qb "measureType"))),
      isA (V "dim") (qb "DimensionProperty"),
      Tv (V "obs1") "dim" (V "v1"),
      Tv (V "obs2") "dim" (V "v2"),
      .filter (.ne (ev "v1") (ev "v2"))]))])
  ["obs1", "numMeasures"] (some (.ne (ev "count") (ev "numMeasures"))))]

/-- IC-18. Consistent data set links: "If a qb:DataSet D has a qb:slice S, and S has an
qb:observation O, then the qb:dataSet corresponding to O must be D."
```
ASK { ?dataset qb:slice ?slice . ?slice qb:observation ?obs .
      FILTER NOT EXISTS { ?obs qb:dataSet ?dataset . } }
``` -/
def ic18 : GP := grp [T (V "dataset") (I (qb "slice")) (V "slice"),
  T (V "slice") (I (qb "observation")) (V "obs"),
  .filter (.notExists (grp [T (V "obs") (I (qb "dataSet")) (V "dataset")]))]

/-- IC-19 (first query, code list a `skos:ConceptScheme`): "If a dimension property has a
qb:codeList, then the value of the dimension property on every qb:Observation must be in the
code list."
```
ASK { ?obs qb:dataSet/qb:structure/qb:component/qb:componentProperty ?dim .
      ?dim a qb:DimensionProperty ; qb:codeList ?list .
      ?list a skos:ConceptScheme .
      ?obs ?dim ?v .
      FILTER NOT EXISTS { ?v a skos:Concept ; skos:inScheme ?list } }
``` -/
def ic19a : GP := grp [T (V "obs") dscpPath (V "dim"),
  isA (V "dim") (qb "DimensionProperty"),
  T (V "dim") (I (qb "codeList")) (V "list"),
  isA (V "list") (skos "ConceptScheme"),
  Tv (V "obs") "dim" (V "v"),
  .filter (.notExists (grp [isA (V "v") (skos "Concept"),
    T (V "v") (I (skos "inScheme")) (V "list")]))]

/-- IC-19 (second query, code list a `skos:Collection`):
```
ASK { ?obs qb:dataSet/qb:structure/qb:component/qb:componentProperty ?dim .
      ?dim a qb:DimensionProperty ; qb:codeList ?list .
      ?list a skos:Collection .
      ?obs ?dim ?v .
      FILTER NOT EXISTS { ?v a skos:Concept . ?list skos:member+ ?v } }
``` -/
def ic19b : GP := grp [T (V "obs") dscpPath (V "dim"),
  isA (V "dim") (qb "DimensionProperty"),
  T (V "dim") (I (qb "codeList")) (V "list"),
  isA (V "list") (skos "Collection"),
  Tv (V "obs") "dim" (V "v"),
  .filter (.notExists (grp [isA (V "v") (skos "Concept"),
    T (V "list") (.plus (I (skos "member"))) (V "v")]))]

/-- SKOS Reference (W3C Recommendation 18 August 2009), statement S36: "For any resource, every
item in the list given as the value of the skos:memberList property is also a value of the
skos:member property."  IC-19: "If the collection uses skos:memberList then the entailment of
skos:member values defined by S36 in [SKOS-REFERENCE] must be materialized before this check is
applied."  The list is read with `rdfListItems`, with fuel the size of the graph (a list in the
graph has at most that many cells). -/
def materializeS36 (g : Graph) : Graph :=
  g.addAll (g.flatMap (fun t =>
    if t.2.1 == skos "memberList" then
      (rdfListItems g (g.length + 1) t.2.2).map (fun x => (t.1, skos "member", x))
    else []))

/-- IC-19 as the document prescribes it: both queries, on the graph with the S36 entailments
materialized. -/
def ic19Violated (cfg : Cfg) (g : Graph) : Bool :=
  let g' := materializeS36 g
  ask g' ic19a cfg || ask g' ic19b cfg

/-- IC-20 instantiation query: "for each binding of ?p in
```
SELECT ?p WHERE { ?hierarchy a qb:HierarchicalCodeList ; qb:parentChildProperty ?p .
                  FILTER ( isIRI(?p) ) }
```" -/
def ic20Instantiation : Sel :=
  .mk ["p"] [] (grp [isA (V "hierarchy") (qb "HierarchicalCodeList"),
    T (V "hierarchy") (I (qb "parentChildProperty")) (V "p"),
    .filter (.isIri (ev "p"))]) [] none

/-- IC-20. Codes from hierarchy: the query template, with `$p` replaced by the IRI `p`:
```
ASK { ?obs qb:dataSet/qb:structure/qb:component/qb:componentProperty ?dim .
      ?dim a qb:DimensionProperty ; qb:codeList ?list .
      ?list a qb:HierarchicalCodeList .
      ?obs ?dim ?v .
      FILTER NOT EXISTS { ?list qb:hierarchyRoot/<$p>* ?v } }
``` -/
def ic20Template (p : Term) : GP := grp [T (V "obs") dscpPath (V "dim"),
  isA (V "dim") (qb "DimensionProperty"),
  T (V "dim") (I (qb "codeList")) (V "list"),
  isA (V "list") (qb "HierarchicalCodeList"),
  Tv (V "obs") "dim" (V "v"),
  .filter (.notExists (grp [T (V "list") (sq (I (qb "hierarchyRoot")) (.star (I p))) (V "v")]))]

/-- IC-21 instantiation query: "for each binding of ?p in
```
SELECT ?p WHERE { ?hierarchy a qb:HierarchicalCodeList; qb:parentChildProperty ?pcp .
                  FILTER( isBlank(?pcp) ) ?pcp owl:inverseOf ?p . FILTER( isIRI(?p) ) }
```" -/
def ic21Instantiation : Sel :=
  .mk ["p"] [] (grp [isA (V "hierarchy") (qb "HierarchicalCodeList"),
    T (V "hierarchy") (I (qb "parentChildProperty")) (V "pcp"),
    .filter (.isBlank (ev "pcp")),
    T (V "pcp") (I (owl "inverseOf")) (V "p"),
    .filter (.isIri (ev "p"))]) [] none

/-- IC-21. Codes from hierarchy (inverse): the query template:
```
ASK { ?obs qb:dataSet/qb:structure/qb:component/qb:componentProperty ?dim .
      ?dim a qb:DimensionProperty ; qb:codeList ?list .
      ?list a qb:HierarchicalCodeList .
      ?obs ?dim ?v .
      FILTER NOT EXISTS { ?list qb:hierarchyRoot/(^<$p>)* ?v } }
``` -/
def ic21Template (p : Term) : GP := grp [T (V "obs") dscpPath (V "dim"),
  isA (V "dim") (qb "DimensionProperty"),
  T (V "dim") (I (qb "codeList")) (V "list"),
  isA (V "list") (qb "HierarchicalCodeList"),
  Tv (V "obs") "dim" (V "v"),
  .filter (.notExists (grp [T (V "list")
    (sq (I (qb "hierarchyRoot")) (.star (.inv (I p)))) (V "v")]))]

/-- The bindings of `?p` found by an instantiation query. -/
def instances (cfg : Cfg) (g : Graph) (q : Sel) : List Term :=
  ((evalSel cfg g q).filterMap (fun r => r.lookup "p")).eraseDups

/-! ## IC-0: datatype consistency -/

/-- A datatype map (RDF Semantics, section 5.1): the recognised datatype IRIs and, for each, which
lexical forms denote a value.  This is the parameter of IC-0. -/
structure DatatypeMap where
  recognised : String → Bool
  valid : String → String → Bool

private def isIntegerLex (s : String) : Bool :=
  match parseDecimal s with
  | some (_, 0) => !(s.toList.contains '.')
  | _ => false

/-- Split a list of characters at `-`. -/
private def splitDash : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    match splitDash r with
    | [] => [[c]]
    | w :: ws => if c == '-' then [] :: w :: ws else (c :: w) :: ws

private def natOfDigits (cs : List Char) : Nat :=
  cs.foldl (fun a c => a * 10 + (c.toNat - '0'.toNat)) 0

private def isDateLex (s : String) : Bool :=
  match splitDash s.toList with
  | [y, m, d] =>
    y.length == 4 && y.all Char.isDigit && m.length == 2 && m.all Char.isDigit &&
    d.length == 2 && d.all Char.isDigit &&
    decide (1 ≤ natOfDigits m) && decide (natOfDigits m ≤ 12) &&
    decide (1 ≤ natOfDigits d) && decide (natOfDigits d ≤ 31)
  | _ => false

/-- A concrete datatype map for the datatypes that occur in the document's examples:
`xsd:string`, `xsd:boolean`, `xsd:integer`, `xsd:int`, `xsd:decimal`, `xsd:date`.  Simplified:
`xsd:date` is checked only for the shape `yyyy-mm-dd` with month 1 to 12 and day 1 to 31. -/
def xsdDatatypeMap : DatatypeMap where
  recognised := fun d => [nsXsd ++ "string", nsXsd ++ "boolean", nsXsd ++ "integer",
    nsXsd ++ "int", nsXsd ++ "decimal", nsXsd ++ "date", nsRdf ++ "langString"].contains d
  valid := fun d l =>
    if d == nsXsd ++ "boolean" then ["true", "false", "1", "0"].contains l
    else if d == nsXsd ++ "integer" then isIntegerLex l
    else if d == nsXsd ++ "int" then
      match parseDecimal l with
      | some (m, 0) => isIntegerLex l && decide (-2147483648 ≤ m) && decide (m ≤ 2147483647)
      | _ => false
    else if d == nsXsd ++ "decimal" then (parseDecimal l).isSome
    else if d == nsXsd ++ "date" then isDateLex l
    else true

/-- IC-0. Datatype consistency: "The RDF graph must be consistent under RDF D-entailment
[RDF-MT] using a datatype map containing all the datatypes used within the graph."  A graph is
inconsistent under D-entailment exactly when it contains an ill-typed literal of a datatype
of the map; `datatypesCovered` says that the map contains all the datatypes used. -/
def ic0Violated (dm : DatatypeMap) (g : Graph) : Bool :=
  g.any (fun t => match t.2.2 with
    | .lit l d _ => dm.recognised d && !(dm.valid d l)
    | _ => false)

/-- The side condition of IC-0: the datatype map contains all the datatypes used in the graph. -/
def datatypesCovered (dm : DatatypeMap) (g : Graph) : Bool :=
  g.all (fun t => match t.2.2 with
    | .lit _ d _ => dm.recognised d
    | _ => true)

/-! ## The constraints as one family -/

/-- Constraint number `n` is violated by `g` (the `ASK` query returns true). -/
def violated (dm : DatatypeMap) (cfg : Cfg) (g : Graph) : Nat → Bool
  | 0 => ic0Violated dm g
  | 1 => ask g ic1 cfg
  | 2 => ask g ic2 cfg
  | 3 => ask g ic3 cfg
  | 4 => ask g ic4 cfg
  | 5 => ask g ic5 cfg
  | 6 => ask g ic6 cfg
  | 7 => ask g ic7 cfg
  | 8 => ask g ic8 cfg
  | 9 => ask g ic9 cfg
  | 10 => ask g ic10 cfg
  | 11 => ask g ic11 cfg
  | 12 => ask g ic12 cfg
  | 13 => ask g ic13 cfg
  | 14 => ask g ic14 cfg
  | 15 => ask g ic15 cfg
  | 16 => ask g ic16 cfg
  | 17 => ask g ic17 cfg
  | 18 => ask g ic18 cfg
  | 19 => ic19Violated cfg g
  | 20 => (instances cfg g ic20Instantiation).any (fun p => ask g (ic20Template p) cfg)
  | 21 => (instances cfg g ic21Instantiation).any (fun p => ask g (ic21Template p) cfg)
  | _ => false

/-- The numbers of the constraints, IC-0 to IC-21. -/
def icNumbers : List Nat := List.range 22

/-- The constraints violated by `g`. -/
def violations (dm : DatatypeMap) (cfg : Cfg) (g : Graph) : List Nat :=
  icNumbers.filter (violated dm cfg g)

/-- The graph describes at least one instance of `qb:DataSet`. -/
def hasDataSet (g : Graph) : Bool :=
  g.any (fun t => t.2.1 == rdfType && t.2.2 == qb "DataSet")

/-- Section 11: "A well-formed RDF Data Cube is an a RDF graph describing one or more instances
of qb:DataSet for which each of the integrity checks defined here passes." -/
def wellFormed (dm : DatatypeMap) (cfg : Cfg) (g : Graph) : Bool :=
  hasDataSet g && (violations dm cfg g).isEmpty

/-- Section 11: "A well-formed abbreviated RDF Data Cube is an a RDF graph which, when expanded
using the normalization algorithm, yields a well-formed RDF Data Cube." -/
def wellFormedAbbreviated (dm : DatatypeMap) (cfg : Cfg) (g : Graph) : Bool :=
  wellFormed dm cfg (normalize g)

/-! ## Accessors for the notions of sections 5 to 8 -/

/-- The instances of a class. -/
def instancesOf (g : Graph) (c : Term) : List Term :=
  (g.filterMap (fun t => if t.2.1 == rdfType && t.2.2 == c then some t.1 else none)).eraseDups

/-- The component properties of a data structure definition (after Phase 1). -/
def componentsOf (g : Graph) (dsd : Term) : List Term :=
  ((objs g dsd (qb "component")).flatMap (fun cs => objs g cs (qb "componentProperty"))).eraseDups

def componentsOfKind (g : Graph) (dsd kind : Term) : List Term :=
  (componentsOf g dsd).filter (fun p => g.contains (p, rdfType, kind))

/-- Dimensions, measures and attributes of a DSD (6.1). -/
def dimensionsOf (g : Graph) (dsd : Term) : List Term := componentsOfKind g dsd (qb "DimensionProperty")
def measuresOf (g : Graph) (dsd : Term) : List Term := componentsOfKind g dsd (qb "MeasureProperty")
def attributesOf (g : Graph) (dsd : Term) : List Term := componentsOfKind g dsd (qb "AttributeProperty")

/-- 6.5: a DSD uses a measure dimension if `qb:measureType` is one of its components. -/
def usesMeasureDimension (g : Graph) (dsd : Term) : Bool :=
  (componentsOf g dsd).contains (qb "measureType")

/-- 7.2: the dimensions fixed by a slice key. -/
def sliceKeyDimensions (g : Graph) (key : Term) : List Term := objs g key (qb "componentProperty")

/-- 8.3: the nodes of a hierarchical code list reachable from a root by the parent-child
property (an IRI), with fuel. -/
def hierarchyNodes (g : Graph) (hcl p : Term) : List Term :=
  (objs g hcl (qb "hierarchyRoot")).flatMap (fun r => r :: reach (evalDir g true (I p)) (2 * g.length + 1) [] [r])
    |>.eraseDups

/-! ## Stated requirements without a numbered constraint -/

/-- 7.2: slice keys list "the component properties (which must be dimensions)". The document
has no constraint for this; IC-8 only requires them to be components. -/
def sliceKeyNonDimensions (g : Graph) : List Term :=
  ((instancesOf g (qb "SliceKey")).flatMap (fun k =>
    (sliceKeyDimensions g k).filter (fun p => !(g.contains (p, rdfType, qb "DimensionProperty"))))).eraseDups

/-- 12.10: "A hierarchy may have multiple roots but must have at least one."  No constraint. -/
def rootlessHierarchies (g : Graph) : List Term :=
  (instancesOf g (qb "HierarchicalCodeList")).filter (fun h => (objs g h (qb "hierarchyRoot")).isEmpty)

end Owl2Verify.SemWeb.Full.DataCube
