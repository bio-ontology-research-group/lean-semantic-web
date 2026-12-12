import Owl2Verify.SemWeb.Full.ShaclAf.Syntax

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.ExampleEngine

  Test instances of the parameters, used only to run the document's examples:
  * `toySparql`: a lookup table from the example query strings to their meaning, written by
    hand in Lean (it is not a SPARQL implementation; every other string is "not a query");
  * `toyCore`: a SHACL Core fragment (property shapes with predicate paths and sh:minCount,
    sh:maxCount, sh:datatype, sh:equals, sh:hasValue), enough for the shapes of the examples;
  * `toyFunctions`: the SHACL functions that the examples "assume" exist (ex:concat,
    ex:strlen, ex:lessThan, ex:displayLabel), as extension-language functions.
  Query strings are the document's queries with white space normalised to single spaces.
  The document's prefix declarations give sh:namespace as an IRI, which the SHACL 5.2.1
  mechanism ignores (Observation 3), so no PREFIX lines are prepended.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf.Examples

open Owl2Verify.SemWeb.Full.ShaclAf

/-! ## Graph-writing helpers -/

def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def a (x c : Term) : Triple := ⟨x, rdf "type", c⟩
def b (l : String) : Term := .bnode l

/-- A two-element SHACL list l1 → l2 → rdf:nil with the given members. -/
def list2 (l1 l2 : String) (x y : Term) : Graph :=
  [ tr (b l1) (rdf "first") x, tr (b l1) (rdf "rest") (b l2),
    tr (b l2) (rdf "first") y, tr (b l2) (rdf "rest") (rdf "nil") ]

/-- A one-element SHACL list. -/
def list1 (l : String) (x : Term) : Graph :=
  [ tr (b l) (rdf "first") x, tr (b l) (rdf "rest") (rdf "nil") ]

/-- 3.1 the prefix declaration of the document: `ex: sh:declare [ sh:prefix "ex" ;
    sh:namespace <http://example.com/ns#> ]`. -/
def prefixDeclTriples : Graph :=
  [ tr (ex "") (sh "declare") (b "decl"), tr (b "decl") (sh "prefix") (strLit "ex"),
    tr (b "decl") (sh "namespace") (.iri "http://example.com/ns#") ]

/-! ## The example queries -/

/-- 3.1 SELECT of ex:USCitizenShape's target. -/
def qUS : String := "SELECT ?this WHERE { ?this a ex:Person . ?this ex:bornIn ex:USA . }"
/-- The ASK query derived from qUS by replacing the SelectClause with ASK (3.1). -/
def qUSAsk : String := "ASK WHERE { ?this a ex:Person . ?this ex:bornIn ex:USA . }"
/-- 3.2 SELECT of ex:PeopleBornInCountryTarget. -/
def qTT : String := "SELECT ?this WHERE { ?this a ex:Person . ?this ex:bornIn $country . }"
/-- 4 SELECT of the annotation example. -/
def qAnn : String :=
  "SELECT $this ?message ?time WHERE { BIND (CONCAT(\"The \", \"message.\") AS ?message) . BIND (NOW() AS ?time) . }"
/-- 5.1 SELECT of ex:multiply. -/
def qMul : String := "SELECT ($op1 * $op2 AS ?result) WHERE { }"
/-- 8.1 CONSTRUCT of the SPARQL rule. -/
def qArea : String :=
  "CONSTRUCT { $this ex:area ?area . } WHERE { $this ex:width ?width . $this ex:height ?height . BIND (?width * ?height AS ?area) . }"
/-- 8.2.2 the two CONSTRUCT queries. -/
def qUncle : String :=
  "CONSTRUCT { $this ex:uncle ?uncle . } WHERE { $this ex:parent ?parent . ?parent ex:sibling ?uncle . ?uncle ex:gender ex:male . }"
def qCousin : String :=
  "CONSTRUCT { $this ex:cousin ?cousin . } WHERE { $this ex:uncle ?uncle . ?cousin ex:parent ?uncle . }"

/-- The time value the example engine returns for NOW() (the document's example value). -/
def exampleTime : Term := typedLit "2015-03-27T10:58:00" (xsd "dateTime")

/-! ## Hand-written meanings of the example queries -/

/-- Subjects x with x rdf:type ex:Person and x ex:bornIn c (BGP matching on plain triples). -/
def bornIn (G : Graph) (c : Term) : List Term :=
  dedup ((G.filter (fun t => t.p = rdf "type" && t.o = ex "Person")).map (·.s) |>.filter
    (fun x => decide (tr x (ex "bornIn") c ∈ G)))

/-- Restrict candidate this-bindings to a pre-bound this, if any. -/
def respectThis (μ : Solution) (xs : List Term) : List Term :=
  match μ.get "this" with
  | some t => xs.filter (· = t)
  | none => xs

def toySelect (G : Graph) (μ : Solution) (q : String) : Option (List String × List Solution) :=
  if q = qUS then some (["this"], (respectThis μ (bornIn G (ex "USA"))).map (fun x => [("this", x)]))
  else if q = qTT then
    match μ.get "country" with
    | some c => some (["this"], (respectThis μ (bornIn G c)).map (fun x => [("this", x)]))
    | none => some (["this"], [])
  else if q = qAnn then
    some (["this", "message", "time"],
      [(match μ.get "this" with | some t => [("this", t)] | none => []) ++
        [("message", strLit "The message."), ("time", exampleTime)]])
  else if q = qMul then
    match (μ.get "op1").bind termInt, (μ.get "op2").bind termInt with
    | some x, some y => some (["result"], [[("result", intLit (x * y))]])
    | _, _ => some (["result"], [[]])
  else none

def toyAsk (G : Graph) (μ : Solution) (q : String) : Option Bool :=
  if q = qUSAsk then
    match μ.get "this" with
    | some t => some (decide (t ∈ bornIn G (ex "USA")))
    | none => some !(bornIn G (ex "USA")).isEmpty
  else none

/-- Integer value of the single value of p at x. -/
def intAt (G : Graph) (x p : Term) : List Int := (values G x p).filterMap termInt

def toyConstruct (G : Graph) (μ : Solution) (q : String) : Option Graph :=
  match μ.get "this" with
  | none => if q = qArea || q = qUncle || q = qCousin then some [] else none
  | some t =>
    if q = qArea then
      some ((intAt G t (ex "width")).flatMap (fun w => (intAt G t (ex "height")).map (fun h =>
        tr t (ex "area") (intLit (w * h)))))
    else if q = qUncle then
      some (dedup ((values G t (ex "parent")).flatMap (fun p => ((values G p (ex "sibling")).filter
        (fun u => decide (tr u (ex "gender") (ex "male") ∈ G))).map (fun u => tr t (ex "uncle") u))))
    else if q = qCousin then
      some (dedup ((values G t (ex "uncle")).flatMap (fun u => (subjectsOf G (ex "parent") u).map
        (fun c => tr t (ex "cousin") c))))
    else none

/-- The example SPARQL engine. -/
def toySparql : SparqlEngine where
  select := toySelect
  ask := toyAsk
  construct := toyConstruct
  selectStar := fun _ => false
  selectToAsk := fun q => if q = qUS then some qUSAsk else none

/-! ## A SHACL Core fragment for the example shapes -/

/-- Conformance of n to shape s: every property shape [sh:path p] of s (predicate paths only)
    satisfies sh:minCount, sh:maxCount, sh:datatype, sh:equals and sh:hasValue. -/
def toyConforms (SG DG : Graph) (n s : Term) : Bool :=
  (values SG s (sh "property")).all (fun ps =>
    match values SG ps (sh "path") with
    | [p] =>
      let vs := values DG n p
      (values SG ps (sh "minCount")).all (fun m => match termInt m with
        | some k => decide (k ≤ (vs.length : Int)) | none => true) &&
      (values SG ps (sh "maxCount")).all (fun m => match termInt m with
        | some k => decide ((vs.length : Int) ≤ k) | none => true) &&
      (values SG ps (sh "datatype")).all (fun d => vs.all (fun v => match v, d with
        | .lit l, .iri dt => l.dt = dt | _, _ => false)) &&
      (values SG ps (sh "equals")).all (fun q => setEq vs (values DG n q)) &&
      (values SG ps (sh "hasValue")).all (fun h => decide (h ∈ vs))
    | _ => false)

def toyCore : ShaclCore where
  conforms := toyConforms
  wfShape := fun _ _ => true

/-! ## Example SHACL functions in an extension language -/

def lexOf : Option Term → Option String
  | some (.lit l) => some l.lex
  | some (.iri s) => some s
  | _ => none

/-- ex:concat, ex:strlen, ex:lessThan (7) and ex:displayLabel (6), "assumed" by the
    document. -/
def toyFunctions (_SG DG : Graph) (f : Term) (args : List (Option Term)) : Option (Option Term) :=
  if f = ex "concat" then
    some (match args with
      | [x, y] => match lexOf x, lexOf y with
        | some s, some t => some (strLit (s ++ t))
        | _, _ => none
      | _ => none)
  else if f = ex "strlen" then
    some (match args with
      | [x] => (lexOf x).map (fun s => intLit s.length)
      | _ => none)
  else if f = ex "lessThan" then
    some (match args with
      | [some x, some y] => match termInt x, termInt y with
        | some i, some j => some (if i < j then trueT else falseT)
        | _, _ => none
      | _ => none)
  else if f = ex "displayLabel" then
    some (match args with
      | [some x] => (values DG x (rdfs "label")).head?
      | _ => none)
  else none

/-- The example parameters. -/
def toyParams : Params where
  sparql := toySparql
  core := toyCore
  ext := { function := toyFunctions }

end Owl2Verify.SemWeb.Full.ShaclAf.Examples
