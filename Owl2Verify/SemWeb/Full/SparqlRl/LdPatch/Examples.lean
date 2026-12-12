import Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Core
/-!
  Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Examples

  The examples of LD Patch (Examples 1-24) as checks: the full example (Examples 1-3), the
  rdf:List manipulation examples (Examples 4-18), the slice expressions of 4.3.7, the path
  expression of Examples 19 and 20, the error conditions of 4.3.8, and the unambiguous blank
  nodes of Example 24. Hand translations into the abstract syntax; IRIs are written as short
  strings (`"me"` for `<http://example.org/timbl#>`, `"schema:name"` for
  `<http://schema.org/name>`, ...), except the RDF vocabulary.
-/

namespace Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Examples
open Owl2Verify.SemWeb.Full.SparqlRl Owl2Verify.SemWeb.Full.SparqlRl.LdPatch

def I (s : String) : Term := .iri s
def L (s : String) : Term := .lit { lex := s, dt := xsd "string" }
def Bn (s : String) : Term := .bnode (.label s)
def F (k : Nat) : Term := .bnode (.fresh k)
def t (s p o : Term) : Triple := ⟨s, p, o⟩
def rdfType : String := rdfNs "type"
def me : Term := I "me"
def ai (s : String) : ANode := .iri s
def al (s : String) : ANode := .lit { lex := s, dt := xsd "string" }
def lt (s : String) : Literal := { lex := s, dt := xsd "string" }

/-- Set equality of graphs. -/
def sameSet (A B : Graph) : Bool := A.all (B.contains ·) && B.all (A.contains ·)

/-! ## 2.1 Full example -/

/-- Example 1: the target graph. -/
def ex1 : Graph := [
  t me (I rdfType) (I "schema:Person"), t me (I "schema:alternateName") (L "TimBL"),
  t me (I "profile:first_name") (L "Tim"), t me (I "profile:last_name") (L "Berners-Lee"),
  t me (I "schema:workLocation") (Bn "w"), t (Bn "w") (I "schema:name") (L "W3C/MIT"),
  t me (I "schema:performerIn") (Bn "b1"), t me (I "schema:performerIn") (Bn "b2"),
  t me (I "ex:preferredLanguages") (Bn "l1"), t (Bn "l1") rdfFirst (L "en"),
  t (Bn "l1") rdfRest (Bn "l2"), t (Bn "l2") rdfFirst (L "fr"), t (Bn "l2") rdfRest rdfNil,
  t (Bn "b1") (I "schema:name") (L "F2F5 - Linked Data Platform"),
  t (Bn "b1") (I "schema:url") (I "https://www.w3.org/2012/ldp/wiki/F2F5"),
  t (Bn "b2") (I rdfType) (I "schema:Event"), t (Bn "b2") (I "schema:name") (L "TED 2009"),
  t (Bn "b2") (I "schema:startDate") (L "2009-02-04"),
  t (Bn "b2") (I "schema:url") (I "http://conferences.ted.com/TED2009/")]

/-- Example 19: `/ schema:performerIn [ / schema:url = <https://www.w3.org/2012/ldp/wiki/F2F5> ]`. -/
def path19 : Path := Path.ofList [.step (.fwd "schema:performerIn"),
  .filter (Path.ofList [.step (.fwd "schema:url")]) (some (.iri "https://www.w3.org/2012/ldp/wiki/F2F5"))]

/-- Example 2: the patch. -/
def patch2 : Patch where
  prefixes := [("rdf", rdfNs ""), ("schema", "http://schema.org/"),
    ("profile", "http://ogp.me/ns/profile#"), ("ex", "http://example.org/vocab#")]
  stmts := [
    .delete [⟨ai "me", "profile:first_name", al "Tim"⟩],
    .add [⟨ai "me", "profile:first_name", al "Timothy"⟩,
          ⟨ai "me", "profile:image", ai "https://example.org/timbl.jpg"⟩],
    .bind "workLocation" (.iri "me") (Path.ofList [.step (.fwd "schema:workLocation")]),
    .cut "workLocation",
    .updateList (.iri "me") "ex:preferredLanguages" ⟨some 1, some 2⟩ [al "fr-CH"] [],
    .bind "event" (.iri "me") path19,
    .add [⟨.var "event", rdfType, ai "schema:Event"⟩],
    .bind "ted" (.iri "http://conferences.ted.com/TED2009/")
      (Path.ofList [.step (.bwd "schema:url"), .unicity]),
    .delete [⟨.var "ted", "schema:startDate", al "2009-02-04"⟩],
    .add [⟨.var "ted", "schema:location", .bnode "x1"⟩,
          ⟨.bnode "x1", "schema:name", al "Long Beach, California"⟩,
          ⟨.bnode "x1", "schema:geo", .bnode "x2"⟩,
          ⟨.bnode "x2", "schema:latitude", al "33.7817"⟩,
          ⟨.bnode "x2", "schema:longitude", al "-118.2054"⟩]]

/-- Example 3: the patched graph (the new list cell is the first fresh blank node, the two
    blank nodes of the last Add the next ones; the document's result is up to blank node
    renaming). -/
def ex3 : Graph := [
  t me (I rdfType) (I "schema:Person"), t me (I "schema:alternateName") (L "TimBL"),
  t me (I "profile:first_name") (L "Timothy"), t me (I "profile:last_name") (L "Berners-Lee"),
  t me (I "profile:image") (I "https://example.org/timbl.jpg"),
  t me (I "schema:performerIn") (Bn "b1"), t me (I "schema:performerIn") (Bn "b2"),
  t me (I "ex:preferredLanguages") (Bn "l1"), t (Bn "l1") rdfFirst (L "en"),
  t (Bn "l1") rdfRest (F 0), t (F 0) rdfFirst (L "fr-CH"), t (F 0) rdfRest rdfNil,
  t (Bn "b1") (I rdfType) (I "schema:Event"),
  t (Bn "b1") (I "schema:name") (L "F2F5 - Linked Data Platform"),
  t (Bn "b1") (I "schema:url") (I "https://www.w3.org/2012/ldp/wiki/F2F5"),
  t (Bn "b2") (I rdfType) (I "schema:Event"), t (Bn "b2") (I "schema:name") (L "TED 2009"),
  t (Bn "b2") (I "schema:url") (I "http://conferences.ted.com/TED2009/"),
  t (Bn "b2") (I "schema:location") (F 1), t (F 1) (I "schema:name") (L "Long Beach, California"),
  t (F 1) (I "schema:geo") (F 2), t (F 2) (I "schema:latitude") (L "33.7817"),
  t (F 2) (I "schema:longitude") (L "-118.2054")]

/-- Examples 1-3: applying the patch of Example 2 to the graph of Example 1 gives the graph of
    Example 3 (served with status 200). -/
theorem full_example :
    (match applyPatch ex1 patch2 with | .ok G => sameSet G ex3 | .error _ => false) = true ∧
    (serve ex1 patch2 ["rdf", "schema", "profile", "ex"]).1 = 200 := by
  decide +kernel

/-- Examples 19 and 20: the path selects the event whose `schema:url` is the F2F5 page, which
    is `_:b1` of Example 1 (the text of 4.3.1 says `_:b2`, Observation 15). -/
theorem example20 :
    evalPath ex1 (fun v => ({ G := ex1 } : PState).value v) path19 [me] = .ok [Bn "b1"] := by
  decide +kernel

/-! ## 2.2 rdf:List manipulation examples -/

/-- Example 4: `<#> ex:preferredLanguages ( "lorem" "ipsum" "dolor" "sit" "amet" )`. -/
def ex4 : Graph := [
  t me (I "ex:preferredLanguages") (Bn "c1"),
  t (Bn "c1") rdfFirst (L "lorem"), t (Bn "c1") rdfRest (Bn "c2"),
  t (Bn "c2") rdfFirst (L "ipsum"), t (Bn "c2") rdfRest (Bn "c3"),
  t (Bn "c3") rdfFirst (L "dolor"), t (Bn "c3") rdfRest (Bn "c4"),
  t (Bn "c4") rdfFirst (L "sit"), t (Bn "c4") rdfRest (Bn "c5"),
  t (Bn "c5") rdfFirst (L "amet"), t (Bn "c5") rdfRest rdfNil]

def ul (sl : Slice) (elems : List String) : Patch :=
  { stmts := [.updateList (.iri "me") "ex:preferredLanguages" sl (elems.map al) []] }

/-- The list after the patch, and the size of the graph (a clean list of `n` members takes
    `2n + 1` triples). -/
def listAfter (p : Patch) : Option (List Term × Nat) :=
  match applyPatch ex4 p with
  | .ok G => match uniqueObj G me (I "ex:preferredLanguages") with
      | some o => (listMembers G (fuelOf G) o).map (·, G.length)
      | none => none
  | .error _ => none

def strs (l : List String) : List Term := l.map L

/-- Examples 5 and 6: replace the second element. -/
theorem example5_6 :
    listAfter (ul ⟨some 1, some 2⟩ ["fr"]) = some (strs ["lorem", "fr", "dolor", "sit", "amet"], 11) := by
  decide +kernel

/-- Examples 7 and 8: insert at index 2. -/
theorem example7_8 :
    listAfter (ul ⟨some 2, some 2⟩ ["en", "fr"]) =
      some (strs ["lorem", "ipsum", "en", "fr", "dolor", "sit", "amet"], 15) := by
  decide +kernel

/-- Examples 9 and 10: append. -/
theorem example9_10 :
    listAfter (ul ⟨none, none⟩ ["en", "fr"]) =
      some (strs ["lorem", "ipsum", "dolor", "sit", "amet", "en", "fr"], 15) := by
  decide +kernel

/-- Examples 11 and 12: replace everything after index 2. -/
theorem example11_12 :
    listAfter (ul ⟨some 2, none⟩ ["en", "fr"]) = some (strs ["lorem", "ipsum", "en", "fr"], 9) := by
  decide +kernel

/-- Examples 13 and 14: replace the last three elements. -/
theorem example13_14 :
    listAfter (ul ⟨some (-3), none⟩ ["en", "fr"]) = some (strs ["lorem", "ipsum", "en", "fr"], 9) := by
  decide +kernel

/-- Examples 15 and 16: remove the second and third elements. -/
theorem example15_16 :
    listAfter (ul ⟨some 1, some 3⟩ []) = some (strs ["lorem", "sit", "amet"], 7) := by
  decide +kernel

/-- Examples 17 and 18: empty the collection. -/
theorem example17_18 : listAfter (ul ⟨some 0, none⟩ []) = some ([], 1) := by decide +kernel

/-- Appendix A, Fig. 1 and 2: `UpdateList :s :p 2..4 ("foo" "bar" "baz")`. -/
theorem appendixA_figure :
    listAfter (ul ⟨some 2, some 4⟩ ["foo", "bar", "baz"]) =
      some (strs ["lorem", "ipsum", "foo", "bar", "baz", "amet"], 13) := by
  decide +kernel

/-- 4.3.7 slice expressions on `( "lorem" "ipsum" "dolor" "sit" "amet" )`: 2..4, 0.., 3..,
    -2.., 2..2, .. denote the slices listed in the text. -/
theorem slices :
    let xs := ["lorem", "ipsum", "dolor", "sit", "amet"]
    let sl := fun (s : Slice) => (normSlice 5 s).map (fun (a, b) => (xs.drop a).take (b - a))
    sl ⟨some 2, some 4⟩ = some ["dolor", "sit"] ∧ sl ⟨some 0, none⟩ = some xs ∧
    sl ⟨some 3, none⟩ = some ["sit", "amet"] ∧ sl ⟨some (-2), none⟩ = some ["sit", "amet"] ∧
    normSlice 5 ⟨some 2, some 2⟩ = some (2, 2) ∧ normSlice 5 ⟨none, none⟩ = some (5, 5) := by
  decide +kernel

/-- The graph-level algorithm agrees with the list-level meaning ("it replaces a slice of a list
    by another list") on the examples above. -/
theorem slice_agreement :
    let xs := strs ["lorem", "ipsum", "dolor", "sit", "amet"]
    listAfter (ul ⟨some 1, some 3⟩ ["x"]) = some (sliceReplace xs 1 3 (strs ["x"]), 9) ∧
    listAfter (ul ⟨some (-1), none⟩ ["x", "y"]) = some (sliceReplace xs 4 5 (strs ["x", "y"]), 13) := by
  decide +kernel

/-- 4.2 StepAt: index 1 is "ipsum"; index -1 is the last element. -/
theorem stepAt_examples :
    stepAt ex4 1 (stepFwd ex4 (I "ex:preferredLanguages") [me]) = [L "ipsum"] ∧
    stepAt ex4 (-1) (stepFwd ex4 (I "ex:preferredLanguages") [me]) = [L "amet"] := by
  decide +kernel

/-! ## 4.3.8 Error handling -/

def run (p : List Stmt) : Except Status Graph := applyPatch ex1 { stmts := p }

theorem errors_422 :
    -- a Bind that matches two nodes
    run [.bind "x" (.iri "me") (Path.ofList [.step (.fwd "schema:performerIn")])] = .error .unprocessable ∧
    -- a violated unicity constraint
    run [.bind "x" (.iri "me") (Path.ofList [.step (.fwd "schema:performerIn"), .unicity])] =
      .error .unprocessable ∧
    -- Cut on a variable not bound to a blank node
    run [.bind "x" (.iri "me") .nil, .cut "x"] = .error .unprocessable ∧
    -- Cut that removes no triple
    run [.bind "x" (.iri "me") (Path.ofList [.step (.fwd "schema:workLocation")]), .cut "x", .cut "x"] =
      .error .unprocessable ∧
    -- DeleteExisting of a missing triple
    run [.deleteExisting [⟨ai "me", "profile:first_name", al "Bob"⟩]] = .error .unprocessable ∧
    -- AddNew of an existing triple
    run [.addNew [⟨ai "me", "profile:first_name", al "Tim"⟩]] = .error .unprocessable ∧
    -- UpdateList on a subject and predicate without a collection object
    run [.updateList (.iri "me") "schema:alternateName" ⟨some 0, none⟩ [] []] = .error .unprocessable ∧
    -- UpdateList with an index beyond the length
    run [.updateList (.iri "me") "ex:preferredLanguages" ⟨some 5, none⟩ [] []] = .error .unprocessable := by
  decide +kernel

theorem errors_400 :
    -- wrong slice order "2868..42"
    (serve ex4 { stmts := [.updateList (.iri "me") "ex:preferredLanguages" ⟨some 2868, some 42⟩ [] []] } []).1 = 400 ∧
    -- a variable used before it is bound
    (serve ex1 { stmts := [.cut "x"] } []).1 = 400 ∧
    -- an undeclared prefix
    (serve ex1 { stmts := [] } ["foaf"]).1 = 400 := by
  decide +kernel

/-- Atomicity: an Add followed by a failing DeleteExisting leaves the graph unchanged. -/
theorem atomic_example :
    serve ex1 { stmts := [.add [⟨ai "me", "profile:nick", al "TBL"⟩],
      .deleteExisting [⟨ai "me", "profile:first_name", al "Bob"⟩]] } [] = (422, ex1) := by
  decide +kernel

/-- AddNew and DeleteExisting behave like Add and Delete when they succeed. -/
theorem addNew_deleteExisting_ok :
    (match run [.addNew [⟨ai "me", "profile:nick", al "TBL"⟩]] with
      | .ok G => G.contains (t me (I "profile:nick") (L "TBL")) | _ => false) = true ∧
    (match run [.deleteExisting [⟨ai "me", "profile:first_name", al "Tim"⟩]] with
      | .ok G => !G.contains (t me (I "profile:first_name") (L "Tim")) | _ => false) = true := by
  decide +kernel

/-- 4.1 "The scope of blank node identifiers is the whole LD Patch document": the same label in
    two Add statements denotes the same new blank node, distinct from those of the target. -/
theorem bnode_scope :
    run [.add [⟨ai "me", "p:a", .bnode "z"⟩], .add [⟨.bnode "z", "p:b", al "v"⟩]] =
      .ok (ex1 ++ [t me (I "p:a") (F 0), t (F 0) (I "p:b") (L "v")]) := by
  decide +kernel

/-- 4.3.1 "Another Bind can override the value of a previously bound variable". -/
theorem rebind :
    run [.bind "x" (.iri "me") .nil, .bind "x" (.iri "other") .nil,
      .add [⟨.var "x", "p:a", al "v"⟩]] = .ok (ex1 ++ [t (I "other") (I "p:a") (L "v")]) := by
  decide +kernel

/-! ## 4.3.9 Pathological graph, Example 24 -/

def ex24 : Graph := [
  t me (I "foaf:name") (L "Alice"), t me (I "foaf:knows") (Bn "b1"), t me (I "foaf:knows") (Bn "b2"),
  t (Bn "b1") (I rdfType) (I "foaf:Person"), t (Bn "b2") (I rdfType) (I "foaf:Person"),
  t (Bn "b2") (I "schema:workLocation") (Bn "b3"), t (Bn "b3") (I "schema:name") (L "W3C/MIT")]

/-- "The blank nodes _:b2 and _:b3 are unambiguous as they can be reached unambiguously from the
    literal "W3C/MIT"." -/
theorem example24_unambiguous : Unambiguous ex24 (Bn "b3") ∧ Unambiguous ex24 (Bn "b2") :=
  ⟨⟨L "W3C/MIT", Path.ofList [.step (.bwd "schema:name")], trivial, by decide +kernel⟩,
   ⟨L "W3C/MIT", Path.ofList [.step (.bwd "schema:name"), .step (.bwd "schema:workLocation")],
     trivial, by decide +kernel⟩⟩

/-- `_:b1` is not reached unambiguously by the obvious paths: from `<#>` by `foaf:knows`
    (two nodes) or with the filter `[ / rdf:type ]` (still two nodes). -/
theorem example24_b1_paths :
    evalPath ex24 (fun _ => .error .badRequest) (Path.ofList [.step (.fwd "foaf:knows")]) [me] =
      .ok [Bn "b1", Bn "b2"] ∧
    evalPath ex24 (fun _ => .error .badRequest) (Path.ofList [.step (.fwd "foaf:knows"),
      .filter (Path.ofList [.step (.fwd rdfType)]) none]) [me] = .ok [Bn "b1", Bn "b2"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.SparqlRl.LdPatch.Examples
