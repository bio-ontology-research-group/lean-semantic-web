import Owl2Verify.SemWeb.Full.Rml.Toy

/-!
  Owl2Verify.SemWeb.Full.Rml.CoreExamples

  Part 6: the worked examples of RML-Core (Examples 1–19, the §8.3.1 table, §11.2, §13) run
  through the translation by kernel evaluation (`decide`).  Expected values are those printed in
  the specification; where the printed value cannot be what the normative text produces, the
  theorem states what the text produces and that it differs (see the Observations).
-/

namespace Owl2Verify.SemWeb.Full.Rml.CoreExamples

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy

def ex (l : String) : String := "http://example.com/ns#" ++ l

/-! ## Example 1: the input data sources (iterations read off by hand) -/

/-- `images.json` with iterator `$.Images[*]`: one logical iteration. -/
def imageIt : It :=
  [ ("$.ID", [.num 116]), ("$.Width", [.num 800]), ("$.Height", [.num 600]),
    ("$.Title.Lang", [.str "en"]), ("$.Title.Value", [.str "View from 15th Floor"]),
    ("$.Keywords", [.str "building", .str "city", .str "view"]),
    ("$.Thumbnail.Url", [.str "http://www.example.com/image/481989943"]),
    ("$.Animated", [.bool false]) ]

/-- `album.json` with iterator `$.Album`: one logical iteration. -/
def albumIt : It :=
  [ ("$.ID", [.num 43]), ("$.Title", [.str "City Views"]),
    ("$.Description", [.str "A collection of stunning cityscape images."]),
    ("$.CreatedDate", [.str "2023-10-01"]), ("$.DateFormat", [.str "date"]),
    ("$.Author", [.str "Zoë Krüger"]),
    ("$.Images[*].ID", [.num 116, .num 117]),
    ("$.Images[*].Reference", [.str "http://www.example.com/image/481989943",
                               .str "http://www.example.com/image/481989944"]) ]

def env1 : Env It JV := mkEnv [("images.json", [imageIt]), ("album.json", [albumIt])]

def imageLS : LogicalSource := jsonSource "images.json" "$.Images[*]"
def albumLS : LogicalSource := jsonSource "album.json" "$.Album"

/-! ## Examples 2–4: simple mappings and a join -/

def imageTM : TriplesMap :=
  { name := "ImageTriplesMap", logicalSource := some imageLS
    subjectMap := { tm := .tpl "http://data.example.com/image/{$.ID}", classes := [ex "Image"] }
    predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "height")], objectMaps := [.term (.ref "$.Height")] } ] }

def albumTM : TriplesMap :=
  { name := "AlbumTriplesMap", logicalSource := some albumLS
    subjectMap := { tm := .tpl "http://data.example.com/album/{$.ID}", classes := [ex "Album"] }
    predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "title")], objectMaps := [.term (.ref "$.Title")] },
        { predicateMaps := [.constIRI (ex "hasImage")],
          objectMaps := [.ref "ImageTriplesMap" [.mk (.ref "$.Images[*].ID") (.ref "$.ID")]] } ] }

def mapping2 : Mapping := { triplesMaps := [imageTM, albumTM] }

def img116 : Term := I "http://data.example.com/image/116"
def alb43 : Term := I "http://data.example.com/album/43"

/-- Example 2 "Desired RDF output". -/
def example2Output : List Triple :=
  [ T img116 (I rdfType) (I (ex "Image")), T img116 (I (ex "height")) (N "600"),
    T alb43 (I rdfType) (I (ex "Album")), T alb43 (I (ex "title")) (S "City Views"),
    T alb43 (I (ex "hasImage")) img116 ]

/-- Examples 2–4: the complete mapping produces exactly the desired output, in the default graph,
    without data errors. -/
theorem example2 :
    let d := outputDataset env1 mapping2 {}
    sameTriples d.dflt example2Output = true ∧ d.named = [] ∧
    dataValidator env1 mapping2 {} = [] := by decide +kernel


/-- Example 3 (first part): the image triples map alone. -/
theorem example3_images :
    sameTriples (outputDataset env1 { triplesMaps := [imageTM] } {}).dflt
      [T img116 (I rdfType) (I (ex "Image")), T img116 (I (ex "height")) (N "600")] = true := by
  decide +kernel

/-- Example 3 (second part): the album triples map without the join. -/
theorem example3_album :
    sameTriples (outputDataset env1
      { triplesMaps := [{ albumTM with predicateObjectMaps := albumTM.predicateObjectMaps.take 1 }] } {}).dflt
      [T alb43 (I rdfType) (I (ex "Album")), T alb43 (I (ex "title")) (S "City Views")] = true := by
  decide +kernel

/-- The mapping of Examples 2–4 satisfies every MUST condition checked by `mappingErrors`. -/
theorem example2_valid : mappingErrors toySyntax mapping2 = [] := by decide +kernel

/-! ## Example 5: base IRI declared in the triples map (§4.1.1) -/

def tm5 : TriplesMap :=
  { name := "TriplesMap", logicalSource := some albumLS
    baseIRI := some "http://example.com/baseIRI/"
    subjectMap := { tm := .tpl "{$.ID}", classes := [ex "Album"] }
    predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "title")], objectMaps := [.term (.ref "$.Title")] } ] }

theorem example5 :
    sameTriples (outputDataset env1 { triplesMaps := [tm5] } {}).dflt
      [T (I "http://example.com/baseIRI/43") (I rdfType) (I (ex "Album")),
       T (I "http://example.com/baseIRI/43") (I (ex "title")) (S "City Views")] = true := by
  decide +kernel

/-- §4.1.1 "If no specific base IRI is provided ... the default base IRI ... MUST be
    http://example.org/". -/
theorem default_base_iri :
    sameTriples (outputDataset env1 { triplesMaps := [{ tm5 with baseIRI := none }] } {}).dflt
      [T (I "http://example.org/43") (I rdfType) (I (ex "Album")),
       T (I "http://example.org/43") (I (ex "title")) (S "City Views")] = true := by
  decide +kernel

/-- §4.1.1 SHOULD conditions on base IRIs. -/
theorem base_iri_should :
    baseIRIShould "http://example.com/baseIRI/" = true ∧ baseIRIShould "http://example.org/" = true ∧
    baseIRIShould "http://example.com/a?b/" = false ∧ baseIRIShould "http://example.com/a" = false := by
  decide

/-! ## Example 6: a triples map with two predicate-object maps -/

def tm6 : TriplesMap :=
  { name := "TM", logicalSource := some imageLS
    subjectMap := { tm := .tpl "http://data.example.com/image/{$.ID}" }
    predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "height")], objectMaps := [.term (.ref "$.Height")] },
        { predicateMaps := [.constIRI (ex "width")], objectMaps := [.term (.ref "$.Width")] } ] }

theorem example6 :
    sameTriples (outputDataset env1 { triplesMaps := [tm6] } {}).dflt
      [T img116 (I (ex "height")) (N "600"), T img116 (I (ex "width")) (N "800")] = true := by
  decide +kernel

/-! ## Example 7: a multi-valued reference (§8.2) -/

def tm7 : TriplesMap :=
  { tm6 with predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "keyword")], objectMaps := [.term (.ref "$.Keywords")] } ] }

theorem example7 :
    sameTriples (outputDataset env1 { triplesMaps := [tm7] } {}).dflt
      [T img116 (I (ex "keyword")) (S "building"), T img116 (I (ex "keyword")) (S "city"),
       T img116 (I (ex "keyword")) (S "view")] = true := by
  decide +kernel

/-! ## Examples 8–11 and the §8.3.1 table: templates -/

/-- The terms a subject map generates on one iteration. -/
def subjTerms (env : Env It JV) (tm : TriplesMap) (it : It) : TOut :=
  genTerms env { triplesMaps := [tm] } 12 (ctxOf env tm 0) .subject (0, it) tm.subjectMap.tm

theorem example8 : (subjTerms env1 tm6 imageIt).terms = [img116] := by decide +kernel

def authorTM (tt : Option TermType) : TriplesMap :=
  { name := "AuthorTriplesMap", logicalSource := some albumLS
    subjectMap := { tm := match tt with
      | none => .tpl "http://data.example.com/author/{$.Author}"
      | some t => (TermMap.tpl "http://data.example.com/author/{$.Author}").withTermType t } }

/-- Example 9: "<http://data.example.com/author/Zoë%20Krüger>". -/
theorem example9 :
    (subjTerms env1 (authorTM none) albumIt).terms = [I "http://data.example.com/author/Zoë%20Krüger"] := by
  decide +kernel

/-- Example 10 prints `<http://data.example.com/author/Zoë Krüger>` for term type
    `rml:UnsafeIRI`.  Under §12.2 step 2 that string is not a valid absolute IRI (it contains a
    space), nor is it after prepending the base IRI, so a data error is raised and no IRI is
    generated (Observation 9).  (The approximate IRI check of the toy model rejects spaces, as
    RFC 3987 does.) -/
theorem example10_data_error :
    (subjTerms env1 (authorTM (some .unsafeIri)) albumIt).terms = [] ∧
    (subjTerms env1 (authorTM (some .unsafeIri)) albumIt).errs =
      [.invalidIRI "http://example.org/http://data.example.com/author/Zoë Krüger"] := by
  decide +kernel

/-- Example 11: backslash escapes.  The Turtle string `"\\{\\{\\{ \\\\o/ {Title} \\\\o/ \\}\\}\\}"`
    (Lean string escapes coincide with Turtle's) yields `"{{{ \o/ Hello World! \o/ }}}"`. -/
theorem example11 :
    (genTerms env1 { triplesMaps := [] } 12 (ctxOf env1 tm6 0) .object
      (0, [("Title", [.str "Hello World!"])])
      ((TermMap.tpl "\\{\\{\\{ \\\\o/ {Title} \\\\o/ \\}\\}\\}").withTermType .literal)).terms =
      [S "{{{ \\o/ Hello World! \\o/ }}}"] := by
  decide +kernel

/-- §8.3.1 table of IRI-safe and URI-safe versions (all five rows). -/
theorem iri_uri_safe_table :
    iriSafe "42" = "42" ∧ uriSafe "42" = "42" ∧
    iriSafe "Hello World!" = "Hello%20World%21" ∧ uriSafe "Hello World!" = "Hello%20World%21" ∧
    iriSafe "2011-08-23T22:17:00Z" = "2011-08-23T22%3A17%3A00Z" ∧
    uriSafe "2011-08-23T22:17:00Z" = "2011-08-23T22%3A17%3A00Z" ∧
    iriSafe "~A_17.1-2¢" = "~A_17.1-2¢" ∧ uriSafe "~A_17.1-2¢" = "~A_17.1-2%C2%A2" ∧
    iriSafe "Zoë Krüger" = "Zoë%20Krüger" ∧ uriSafe "Zoë Krüger" = "Zo%C3%AB%20Kr%C3%BCger" := by
  decide

/-- §7.1.3 valid string templates: unbalanced or unescaped braces and lone backslashes are
    rejected; escapes are resolved inside and outside references. -/
theorem template_syntax :
    parseTemplate "{a" = none ∧ parseTemplate "a}" = none ∧ parseTemplate "{a{b}}" = none ∧
    parseTemplate "a\\b" = none ∧
    parseTemplate "x{a\\}b}" = some [.lit 'x', .ref "a}b"] ∧
    templateShould [.lit 'x'] = false := by
  decide

/-- §7.1.3 step 2.2: "If values is an empty list, then return NULL"; otherwise the n-ary
    Cartesian product of the reference values fills the template. -/
theorem template_value_cases :
    templateValue [.ref "a", .lit '-', .ref "b"]
      (fun r => if r = "a" then ["1", "2"] else ["x"]) id = some ["1-x", "2-x"] ∧
    templateValue [.ref "a", .lit '-', .ref "b"]
      (fun r => if r = "a" then ["1", "2"] else []) id = none := by
  decide

/-! ## Examples 12–14: language and datatype maps -/

def withObject (om : TermMap) (p : String) (base : TriplesMap) : TriplesMap :=
  { base with predicateObjectMaps := [ { predicateMaps := [.constIRI (ex p)], objectMaps := [.term om] } ] }

/-- Example 12: `"View from 15th Floor"@en`. -/
theorem example12 :
    (outputDataset env1 { triplesMaps :=
      [withObject ((TermMap.ref "$.Title.Value").withLanguageMap (.ref "$.Title.Lang")) "title" tm6] } {}).dflt =
      [T img116 (I (ex "title")) (Term.langStr "View from 15th Floor" "en")] := by
  decide +kernel

def albumSubj : TriplesMap :=
  { name := "AlbumTM", logicalSource := some albumLS
    subjectMap := { tm := .tpl "http://data.example.com/album/{$.ID}" } }

/-- Example 13: `"2023-10-01"^^xsd:date`.  The example places the object map in
    `<#ImageTriplesMap>`, but `CreatedDate` and `DateFormat` occur only in `album.json`, so the
    map is run on the album iteration (Observation 10). -/
theorem example13 :
    (outputDataset env1 { triplesMaps :=
      [withObject ((TermMap.ref "$.CreatedDate").withDatatypeMap
          (.tpl "http://www.w3.org/2001/XMLSchema#{$.DateFormat}")) "createdOn" albumSubj] } {}).dflt =
      [T alb43 (I (ex "createdOn")) (.lit "2023-10-01" (xsd "date") none)] := by
  decide +kernel

/-- Example 14: `"116"^^xsd:positiveInteger` (shortcut `rml:datatype` = constant datatype map). -/
theorem example14 :
    (outputDataset env1 { triplesMaps :=
      [withObject ((TermMap.ref "$.ID").withDatatypeMap (.constIRI (xsd "positiveInteger"))) "id" tm6] } {}).dflt =
      [T img116 (I (ex "id")) (.lit "116" (xsd "positiveInteger") none)] := by
  decide +kernel

/-- §11.2 "For example, "X"^^xsd:boolean is ill-typed because xsd:boolean is a validatable RDF
    datatype in RML, and "X" is not in the lexical space of xsd:boolean". -/
theorem illtyped_boolean :
    (datatypeOverride toySyntax "X" (xsd "boolean")).toOption = none ∧
    illTyped toySyntax "X" (xsd "boolean") = true ∧
    (datatypeOverride toySyntax "true" (xsd "boolean")).toOption = some (.lit "true" (xsd "boolean") none) := by
  decide

/-- §4.3 (2): an ill-typed datatype override raises a data error that the data validator
    reports, and the triple is not generated. -/
theorem illtyped_reported :
    let m : Mapping := { triplesMaps :=
      [withObject ((TermMap.ref "$.Title").withDatatypeMap (.constIRI (xsd "boolean"))) "b" albumSubj] }
    (outputDataset env1 m {}).dflt = [] ∧
    dataValidator env1 m {} = [.illTyped "City Views" (xsd "boolean")] := by
  decide +kernel

/-! ## §8.4.1 default term types -/

theorem default_term_types :
    termTypeOf .object (.ref "x") = .literal ∧ termTypeOf .object (.tpl "x{y}") = .iri ∧
    termTypeOf .object ((TermMap.tpl "x{y}").withLanguageMap (.const (S "en"))) = .literal ∧
    termTypeOf .subject (.ref "x") = .iri ∧ termTypeOf .graph (.ref "x") = .iri ∧
    termTypeOf .object ((TermMap.ref "x").withTermType .iri) = .iri := by
  decide

/-! ## Examples 15–18: joins -/

def thumbTM (ls : LogicalSource) (name : String) : TriplesMap :=
  { name, logicalSource := some ls
    subjectMap := { tm := (TermMap.ref "$.Thumbnail.Url").withTermType .iri } }

def imageThumb (parent : String) : TriplesMap :=
  { tm6 with name := "ImageTriplesMap", predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "hasThumbnail")], objectMaps := [.ref parent []] } ] }

/-- Example 15: no join condition is needed because the logical sources are the same; the
    object is the subject the parent triples map generates on the same iteration,
    `<http://www.example.com/image/481989943>`.  The example prints
    `<http://data.example.com/image/116/thumbnail>`, which the input data cannot produce
    (Observation 11). -/
theorem example15 :
    let d := outputDataset env1
      { triplesMaps := [imageThumb "ThumbnailTriplesMap", thumbTM imageLS "ThumbnailTriplesMap"] } {}
    d.dflt = [T img116 (I (ex "hasThumbnail")) (I "http://www.example.com/image/481989943")] ∧
    T img116 (I (ex "hasThumbnail")) (I "http://data.example.com/image/116/thumbnail") ∉ d.dflt := by
  decide +kernel

/-- Example 17: the logical source written with a blank node and an `rdfs:label` is effectively
    equal to `<#ImageLogicalSource>` (label and node name are not effective properties, and are
    not represented), so again no join condition is needed and the mapping is valid. -/
theorem example17 :
    jsonSource "images.json" "$.Images[*]" = imageLS ∧
    mappingErrors toySyntax
      { triplesMaps := [imageThumb "ThumbnailTriplesMap2",
                        thumbTM (jsonSource "images.json" "$.Images[*]") "ThumbnailTriplesMap2"] } = [] := by
  decide +kernel

/-- §9.2 MUST: a referencing object map between triples maps whose logical sources are not
    effectively equal needs a join condition. -/
theorem join_required :
    mappingErrors toySyntax { triplesMaps := [imageThumb "Album", { albumSubj with name := "Album" }] } =
      ["§9.2 join condition required for ImageTriplesMap -> Album"] := by
  decide +kernel

/-- Example 16 (= Example 4 with explicit child and parent maps; Example 18 is the same with the
    shortcuts, expanded by the reader in `Graph.lean`): "the first ID field in the Images array of
    the album.json input source is joined with the ID field in the images.json input source". -/
theorem example16 :
    T alb43 (I (ex "hasImage")) img116 ∈ (outputDataset env1 mapping2 {}).dflt ∧
    T alb43 (I (ex "hasImage")) (I "http://data.example.com/image/117") ∉
      (outputDataset env1 mapping2 {}).dflt := by
  decide +kernel

/-! ## Example 19: graph maps (§10) -/

/-- Constant graph map on the subject map: all triples go to `ex:AlbumGraph`. -/
theorem example19_constant :
    let d := outputDataset env1 { triplesMaps :=
      [{ imageTM with subjectMap := { imageTM.subjectMap with graphMaps := [.constIRI (ex "AlbumGraph")] } }] } {}
    d.dflt = [] ∧
    (d.graph? (I (ex "AlbumGraph"))).map (sameTriples ·
      [T img116 (I rdfType) (I (ex "Image")), T img116 (I (ex "height")) (N "600")]) = some true := by
  decide +kernel

/-- Template graph map: IRI-named named graphs per image ID. -/
theorem example19_template :
    let d := outputDataset env1 { triplesMaps :=
      [{ imageTM with subjectMap := { imageTM.subjectMap with
          graphMaps := [.tpl "http://data.example.com/graph/{$.ID}"] } }] } {}
    d.dflt = [] ∧ (d.named.map (·.1)) = [I "http://data.example.com/graph/116"] := by
  decide +kernel

/-- Blank-node graph map on a predicate-object map: the `ex:title` triples go to a blank node
    named graph, the class triple stays in the default graph. -/
theorem example19_blank :
    let d := outputDataset env1 { triplesMaps :=
      [{ imageTM with predicateObjectMaps :=
          [ { predicateMaps := [.constIRI (ex "title")], objectMaps := [.term (.ref "$.Title.Value")]
              graphMaps := [(TermMap.ref "$.ID").withTermType .blankNode] } ] }] } {}
    d.dflt = [T img116 (I rdfType) (I (ex "Image"))] ∧
    d.named = [(.bnode "116", [T img116 (I (ex "title")) (S "View from 15th Floor")])] := by
  decide +kernel

/-! ## §13 n-ary Cartesian product -/

/-- §13 "if A = {1, 2}, B = {a, b, c}, and C = {Z}, then the n-ary Cartesian product of A, B and
    C is {(1, a, Z), (1, b, Z), (1, c, Z), (2, a, Z), (2, b, Z), (2, c, Z)}". -/
theorem cartesian_example :
    cartesian [["1", "2"], ["a", "b", "c"], ["Z"]] =
      [["1", "a", "Z"], ["1", "b", "Z"], ["1", "c", "Z"], ["2", "a", "Z"], ["2", "b", "Z"],
       ["2", "c", "Z"]] := by
  decide

/-! ## §6 / §8.4.2 triples maps without logical source; fresh blank nodes -/

/-- §6 note: a triples map whose term maps are all constant needs no logical source;
    §8.4.2: a blank-node term map without expression generates a fresh blank node. -/
theorem no_logical_source :
    (outputDataset env1 { triplesMaps :=
      [{ name := "C", subjectMap := { tm := .blank, classes := [ex "Thing"] } }] } {}).dflt =
      [T (.bnode "C.0.s0") (I rdfType) (I (ex "Thing"))] := by
  decide +kernel

/-- §12 note: the output dataset never contains an empty named graph (here: Example 19). -/
example : (outputDataset env1 mapping2 {}).NoEmptyNamed := outputDataset_noEmptyNamed _ _ _

end Owl2Verify.SemWeb.Full.Rml.CoreExamples
