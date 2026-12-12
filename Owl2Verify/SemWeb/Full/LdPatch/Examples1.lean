import Owl2Verify.SemWeb.Full.LdPatch.Exec

/-!
# LD Patch: the full example of Section 2.1 (Examples 1-3) and Examples 19-23

The target graph (Example 1) and the expected output graph (Example 3) are read from the
document's Turtle text with the data-mode parser; the patch (Example 2, the body of the HTTP
request) is parsed and run by `serve`. The result is compared with Example 3 up to a renaming
of blank nodes given explicitly (`isoBy`). Expected values come from the document's text.
-/

namespace Owl2Verify.SemWeb.Full.LdPatch.Examples1
open Owl2Verify.SemWeb.Full.LdPatch

/-- Target IRI of Section 2.1 (Example 2: `PATCH /timbl HTTP/1.1`, `Host: example.org`). -/
def target : Text := cps! "http://example.org/timbl"

/-- Read a data graph (test equipment; `[]` if it does not parse). -/
def dataG (doc : Text) : Graph := match parseData sampleEnv target doc with
  | .ok g => g
  | .error _ => []

/-- Example 1, the target graph (Turtle text as printed). -/
def ex1Text : Text := cps! "@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n<#> a schema:Person ;\n  schema:alternateName \"TimBL\" ;\n  profile:first_name \"Tim\" ;\n  profile:last_name \"Berners-Lee\" ;\n  schema:workLocation [ schema:name \"W3C/MIT\" ] ;\n  schema:performerIn _:b1, _:b2 ;\n  ex:preferredLanguages ( \"en\" \"fr\" ).\n\n_:b1 schema:name \"F2F5 - Linked Data Platform\" ;\n  schema:url <https://www.w3.org/2012/ldp/wiki/F2F5> .\n\n_:b2 a schema:Event ;\n  schema:name \"TED 2009\" ;\n  schema:startDate \"2009-02-04\" ;\n  schema:url <http://conferences.ted.com/TED2009/> ."

/-- Example 2, the LD Patch document (body of the PATCH request, as printed). -/
def ex2Text : Text := cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n\nDelete { <#> profile:first_name \"Tim\" } .\nAdd {\n  <#> profile:first_name \"Timothy\" ;\n    profile:image <https://example.org/timbl.jpg> .\n} .\n\nBind ?workLocation <#> / schema:workLocation .\nCut ?workLocation .\n\nUpdateList <#> ex:preferredLanguages 1..2 ( \"fr-CH\" ) .\n\nBind ?event <#> / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ]  .\nAdd { ?event rdf:type schema:Event } .\n\nBind ?ted <http://conferences.ted.com/TED2009/> / ^schema:url ! .\nDelete { ?ted schema:startDate \"2009-02-04\" } .\nAdd {\n  ?ted schema:location [\n    schema:name \"Long Beach, California\" ;\n    schema:geo [\n      schema:latitude \"33.7817\" ;\n      schema:longitude \"-118.2054\"\n    ]\n  ]\n} ."

/-- Example 3, "the resulting (patched) document" (as printed). -/
def ex3Text : Text := cps! "@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n<#> a schema:Person ;\n  schema:alternateName \"TimBL\" ;\n  profile:first_name \"Timothy\" ;\n  profile:last_name \"Berners-Lee\" ;\n  profile:image <https://example.org/timbl.jpg> ;\n  schema:performerIn _:b1, _:b2 ;\n  ex:preferredLanguages ( \"en\" \"fr-CH\" ) .\n\n_:b1 a schema:Event ;\n  schema:name \"F2F5 - Linked Data Platform\" ;\n  schema:url <https://www.w3.org/2012/ldp/wiki/F2F5> .\n\n_:b2 a schema:Event ;\n  schema:name \"TED 2009\" ;\n  schema:url <http://conferences.ted.com/TED2009/> ;\n  schema:location [\n    schema:name \"Long Beach, California\";\n    schema:geo [ schema:latitude \"33.7817\" ; schema:longitude \"-118.2054\" ]\n  ] ."

def G1 : Graph := dataG ex1Text
def G3 : Graph := dataG ex3Text

/-- The response to Example 2. -/
def resp2 : Response := serve sampleEnv target G1 ex2Text

/-- Prologue used for the single statements of Examples 19-23. -/
def prologue : Text := cps! "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n@prefix schema: <http://schema.org/> .\n@prefix profile: <http://ogp.me/ns/profile#> .\n@prefix ex: <http://example.org/vocab#> .\n"

def runOn (G : Graph) (stmts : Text) : Response := serve sampleEnv target G (prologue ++ stmts)

/-! ## Example 2 applied to Example 1 gives Example 3 -/

/-- The patch of Example 2 is accepted (it conforms to the grammar and every statement succeeds). -/
theorem example2_status : resp2.code = 200 := by decide +kernel

/-- The renaming of blank nodes: `_:b1`, `_:b2` stay; the second cell of the old list ("en")
and the patch's new nodes (the new cell for "fr-CH", the location and geo nodes) map to the
anonymous nodes of Example 3. -/
def iso23 : List (BNode × BNode) :=
  [(.orig (cps! "b1"), .orig (cps! "b1")), (.orig (cps! "b2"), .orig (cps! "b2")),
   (.gen 1, .gen 0), (.fresh 0, .gen 1), (.fresh 1, .gen 2), (.fresh 2, .gen 3)]

/-- Section 2.1: applying Example 2 to Example 1 gives Example 3 (up to blank node names). -/
theorem example2_result : isoBy iso23 resp2.graph G3 = true := by decide +kernel

theorem example2_iso : Iso resp2.graph G3 := ⟨iso23, example2_result⟩

/-- Example 1 has 19 triples (8 about `<#>`, 1 for the work location, 4 for the two-cell list,
2 for `_:b1`, 4 for `_:b2`); Example 3 has 23. -/
theorem example1_size : G1.length = 19 ∧ G3.length = 23 := by decide +kernel

/-! ## Examples 19 and 20 (4.2, 4.3.1): the Bind of `?event` -/

/-- The value a variable has after running a document's statements (`none` on failure). -/
def bindingAfter (G : Graph) (stmts : Text) (v : Text) : Option Term :=
  match parse sampleEnv target (prologue ++ stmts) with
  | .ok p => match ESt.run { G := G, off := G.freshBound } p.stmts with
    | .ok st => st.vars.lookup v
    | .error _ => none
  | .error _ => none

/-- Example 20: "Bind ?event <#> / schema:performerIn [ / schema:url =
<https://www.w3.org/2012/ldp/wiki/F2F5> ] ." Example 19's text: the path "will look for all
events matching the predicate schema:performerIn, keeping only the one matching the IRI". In
Example 1 that node is `_:b1` (4.3.1 says `_:b2`; Observations). -/
theorem example20 :
    bindingAfter G1 (cps! "Bind ?event <#> / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ] .")
      (cps! "event") = some (.bnode (.orig (cps! "b1"))) := by decide +kernel

/-- Example 19 without the filter: two nodes, so Bind fails with 422 (4.3.8). -/
theorem example19_unfiltered :
    (runOn G1 (cps! "Bind ?event <#> / schema:performerIn .")).code = 422 := by decide +kernel

/-! ## Examples 21-23 on Example 1 -/

def tim : Term := .iri (cps! "http://example.org/timbl#")
def firstName : Term := .iri (cps! "http://ogp.me/ns/profile#first_name")
def image : Term := .iri (cps! "https://example.org/timbl.jpg")
def profileImage : Term := .iri (cps! "http://ogp.me/ns/profile#image")
def workLocation : Term := .iri (cps! "http://schema.org/workLocation")
def schemaName : Term := .iri (cps! "http://schema.org/name")
def lit (s : Text) : Term := .lit s .none

/-- Example 21 (first statement): the two triples are added, nothing else changes. -/
theorem example21 :
    let r := runOn G1 (cps! "Add {\n    <#> profile:first_name \"Timothy\" ;\n        profile:image <https://example.org/timbl.jpg> .\n} .")
    r.code = 200 ∧
    gEq r.graph (gUnion G1 [⟨tim, firstName, lit (cps! "Timothy")⟩, ⟨tim, profileImage, image⟩]) = true := by
  decide +kernel

/-- 4.3.2: "If an argument graph contains one or more triples that already exist in the target
graph, the Add operation does not fail." -/
theorem example21_existing :
    let r := runOn G1 (cps! "Add { <#> profile:first_name \"Tim\" } .")
    r.code = 200 ∧ gEq r.graph G1 = true := by decide +kernel

/-- Example 22 (first statement): the triple is removed. -/
theorem example22 :
    let r := runOn G1 (cps! "Delete { <#> profile:first_name \"Tim\" } .")
    r.code = 200 ∧ gEq r.graph (gMinus G1 [⟨tim, firstName, lit (cps! "Tim")⟩]) = true := by
  decide +kernel

/-- 4.3.4: Delete "does not fail if one of those triples did not exist in the target graph". -/
theorem example22_missing :
    let r := runOn G1 (cps! "Delete { <#> profile:first_name \"Timothy\" } .")
    r.code = 200 ∧ gEq r.graph G1 = true := by decide +kernel

/-- Example 23 after the Bind of Example 2: Cut removes the work-location node's outgoing arc
and its incoming arc (in Example 1 the anonymous node `[ schema:name "W3C/MIT" ]` is `gen 0`). -/
theorem example23 :
    let r := runOn G1 (cps! "Bind ?workLocation <#> / schema:workLocation .\nCut ?workLocation .")
    r.code = 200 ∧
    gEq r.graph (gMinus G1 [⟨tim, workLocation, .bnode (.gen 0)⟩,
                            ⟨.bnode (.gen 0), schemaName, lit (cps! "W3C/MIT")⟩]) = true := by
  decide +kernel

/-- 4.3.3 AddNew and 4.3.5 DeleteExisting on Example 1: the same triples as Examples 21 and 22
fail where Add and Delete succeed. -/
theorem addNew_deleteExisting :
    (runOn G1 (cps! "AddNew { <#> profile:first_name \"Tim\" } .")).code = 422 ∧
    (runOn G1 (cps! "DeleteExisting { <#> profile:first_name \"Timothy\" } .")).code = 422 ∧
    (runOn G1 (cps! "AddNew { <#> profile:first_name \"Timothy\" } .")).code = 200 ∧
    (runOn G1 (cps! "DeleteExisting { <#> profile:first_name \"Tim\" } .")).code = 200 := by
  decide +kernel

/-! ## The parsed form of Example 2 and Example 20 -/

/-- Example 2 parses to 4 prefix declarations and 10 statements, and every variable is bound
before it is used (4.3.8). -/
theorem example2_parsed :
    (match parse sampleEnv target ex2Text with
     | .ok p => p.prefixes.length == 4 && p.stmts.length == 10 && varsBoundBefore [] p.stmts
     | .error _ => false) = true := by decide +kernel

/-- Example 20 as abstract syntax: Var `event`, Value `<#>` (resolved against the target IRI,
4.1), Path `/ schema:performerIn [ / schema:url = <...F2F5> ]` (4.2, 4.3.1). -/
theorem example20_ast :
    (parse sampleEnv target (prologue ++ cps! "Bind ?event <#> / schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ] .")).map (·.stmts) =
    .ok [.bind (cps! "event") (.term tim)
      (.ofList [.step (.fwd (cps! "http://schema.org/performerIn")),
        .filter (.ofList [.step (.fwd (cps! "http://schema.org/url"))])
          (some (.term (.iri (cps! "https://www.w3.org/2012/ldp/wiki/F2F5"))))])] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.LdPatch.Examples1
