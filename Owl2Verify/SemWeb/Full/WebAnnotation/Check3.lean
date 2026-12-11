import Owl2Verify.SemWeb.Full.WebAnnotation.Check2
/-!
# Validity of an annotation: the two checks

`checkJson` is the check over the abstract annotation (the JSON shape of Model 3 to 5);
`checkGraph` is the check over its RDF graph. Both return the list of violated clauses.
`jsonSyntaxIssues` are the clauses that only the JSON serialization can express
(`@context`, array shapes, `schema:` prefixes).
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- The IRI of the context document (Model 3.1: "http://www.w3.org/ns/anno.jsonld MUST be one of them"). -/
def annoContextIri : String := "http://www.w3.org/ns/anno.jsonld"

/-- Clauses on a `@context` value. `required`: the resource MUST have one (annotation, collection,
standalone page); an embedded page SHOULD NOT have one (Model 5.2). -/
def contextIssues (who : Role) (sec : String) (required : Bool) (j : Json) : List Issue :=
  match j.raw "@context" with
  | none => if required then [issue .must sec who "@context:missing"] else []
  | some (.str s) => if s == annoContextIri then [] else [issue .must sec who "@context:anno.jsonld-missing"]
  | some (.arr xs) =>
    (if xs.isEmpty then [issue .must sec who "@context:empty"] else []) ++
    (if xs.length == 1 then [issue .must sec who "@context:single-value-must-be-string"] else []) ++
    (if xs.any (fun x => match x with | .str s => s == annoContextIri | _ => false) then []
     else [issue .must sec who "@context:anno.jsonld-missing"])
  | some _ => [issue .must sec who "@context:ill-formed"]

/-- All objects occurring in a JSON value (the value itself included), to a depth bound. -/
def allObjs : Nat → Json → List Json
  | 0, _ => []
  | n + 1, j =>
    match j with
    | .obj kvs => j :: kvs.flatMap (fun kv => allObjs n kv.2)
    | .arr xs => xs.flatMap (allObjs n)
    | _ => []

/-- Model 3.3.3: "The properties and class names MUST be prefixed in the JSON with schema:". -/
def audienceIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    (o.vals "audience").flatMap (fun a =>
      (a.keys.filter (fun k => !(k == "id" || k == "type" || k == "@context" || hasPrefix "schema:" k))).map
        (fun _ => issue .must "3.3.3" .audience "key-not-schema-prefixed")))

/-- Model 5.2: "Each Page MUST have an array of 1 or more Annotations as the value of items". -/
def pageItemsIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    if (o.strs "type").contains "AnnotationPage" then
      (match o.raw "items" with
       | some (.arr (_ :: _)) => []
       | _ => [issue .must "5.2" .page "items:not-a-nonempty-array"])
    else [])

/-- Model 5.2: an embedded page SHOULD NOT have an `@context`. -/
def embeddedPageContextIssues (j : Json) : List Issue :=
  (allObjs 12 j).flatMap (fun o =>
    (o.vals "first").flatMap (fun f =>
      if f.hasKey "@context" then [issue .should "5.2" .page "@context:embedded-page"] else []))

/-- The role of the root of a JSON document, from its `type`. -/
def rootCtx (j : Json) : Ctx :=
  let ts := (j.strs "type").map typeIri
  if ts.contains cCollection then .collection
  else if ts.contains cPage then .page
  else .annotation

/-- Clauses visible only in the JSON serialization. -/
def jsonSyntaxIssues (j : Json) : List Issue :=
  (match rootCtx j with
   | .collection => contextIssues .collection "5.1" true j
   | .page => contextIssues .page "5.2" true j
   | _ => contextIssues .annotation "3.1" true j) ++
  audienceIssues j ++ pageItemsIssues j ++ embeddedPageContextIssues j

/-- Validity check over the abstract annotation (the JSON shape): the violated clauses. -/
def checkJson (P : Params) (j : Json) : List Issue :=
  (jsonSyntaxIssues j ++ walk jsonView P walkFuel (rootCtx j) none j).eraseDups

/-- Validity check over the RDF graph: the violated clauses. -/
def checkGraph (P : Params) (g : Graph) : List Issue :=
  let V := graphView g
  let annos := g.subjectsWith rdfType (.iri cAnnotation)
  let colls := g.subjectsWith rdfType (.iri cCollection)
  let pages := g.subjectsWith rdfType (.iri cPage)
  let pageTotal (p : Term) : PageTotal :=
    ((((g.subjectsWith pFirst p) ++ (g.subjectsWith pLast p)).flatMap (fun c =>
      (V.attrs c).filterMap (fun x => if x.1 == pTotalItems then
        (match x.2 with | .lit l _ _ => natOfLit l | _ => none) else none))).head?)
  (annos.flatMap (walk V P walkFuel .annotation none) ++
   colls.flatMap (walk V P walkFuel .collection none) ++
   pages.flatMap (fun p => walk V P walkFuel .page (pageTotal p) p)).eraseDups

/-- No MUST-level clause is violated (conformance in the sense of the MUST / MUST NOT clauses). -/
def validJson (P : Params) (j : Json) : Bool := (mustOf (checkJson P j)).isEmpty
/-- No MUST-level clause is violated, over the graph. -/
def validGraph (P : Params) (g : Graph) : Bool := (mustOf (checkGraph P g)).isEmpty

/-- Two issue lists describe the same set of violated clauses. -/
def sameIssues (a b : List Issue) : Bool := a.all (fun i => b.contains i) && b.all (fun i => a.contains i)

/-- The JSON check and the graph check report the same violated clauses (MUST-level and SHOULD-level)
for a document, once the document is converted to RDF with `toGraph`. -/
def agrees (P : Params) (j : Json) : Bool :=
  sameIssues (checkJson P j) (checkGraph P (toGraph j))

end Owl2Verify.SemWeb.Full.WebAnnotation
