import Owl2Verify.SemWeb.Full.Rml.Toy

/-!
  Owl2Verify.SemWeb.Full.Rml.Cc

  Part 10: RML-CC, Collections and Containers in RML (Draft Community Group Report 25 February
  2025).  The gather-map syntax is in `Syntax.lean` (`Gather`, `GatherMember`), its evaluation in
  `Eval.lean` (`genGather`), merging and rendering in `Output.lean` (`mergeColls`, `renderColl`,
  `illFormedNodes`).  This file checks the examples of §3.4, §4, §5.3, §6 and §7.
  Collections are compared through their members (`readList`), since the blank nodes of the
  printed Turtle collections are anonymous.
-/

namespace Owl2Verify.SemWeb.Full.Rml.CcExamples

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy

def ex (l : String) : String := "http://example.com/ns/" ++ l
def o (l : String) : Term := .iri ("http://example.org/" ++ l)

/-- The objects of `(s, p)` read as RDF collections. -/
def listsOf (g : Graph) (s : Term) (p : String) : List (List Term) :=
  (g.filterMap fun t => if t.s = s ∧ t.p = .iri p then some t.o else none).map (readListG g 100)
where
  readListG (g : Graph) : Nat → Term → List Term
    | 0, _ => []
    | n + 1, x =>
      if x = .iri (rdf "nil") then []
      else match (g.find? (fun t => t.s = x ∧ t.p = .iri (rdf "first"))),
                 (g.find? (fun t => t.s = x ∧ t.p = .iri (rdf "rest"))) with
        | some f, some r => f.o :: readListG g n r.o
        | _, _ => []

/-- The members `rdf:_1, rdf:_2, ...` of a container node, in order. -/
def containerMembers (g : Graph) (h : Term) : List Term :=
  ((List.range 20).filterMap fun i =>
    (g.find? (fun t => t.s = h ∧ t.p = .iri (rdf ("_" ++ toString (i + 1))))).map (·.o))

def strs (l : List String) : List Term := l.map S

/-! ## §4.1 Running example -/

def running (ids : List (String × List String)) : List It :=
  ids.map fun (i, vs) => [("id", [.str i]), ("values.*", vs.map .str)]

def env (data : List It) : Env It JV := mkEnv [("data.json", data)]

def dataLS : LogicalSource := jsonSource "data.json" "$.*"

/-- The running example's triples map with one predicate-object map `ex:with` whose object map
    is the given gather map. -/
def tmWith (om : TermMap) (subj : TermMap := .tpl "{id}") : TriplesMap :=
  { name := "TM", logicalSource := some dataLS, subjectMap := { tm := subj }
    predicateObjectMaps := [ { predicateMaps := [.constIRI (ex "with")], objectMaps := [.term om] } ] }

def gatherMap (e : Expr) (ms : List TermMap) (k : GatherAs) (s : Strategy := .append)
    (allowEmpty : Bool := false) : TermMap :=
  (TermMap.ofExpr e).withGather (.mk (ms.map .termMap) k s allowEmpty)

def abc : List It := running [("a", ["1", "2", "3"]), ("b", ["4", "5", "6"]), ("c", ["7", "8", "9"])]

def outOf (data : List It) (tms : List TriplesMap) (typeContainers : Bool := false) : Graph :=
  (outputDataset (env data) { triplesMaps := tms } { typeContainers }).dflt

/-- §4.2 "each iteration yields a new (unique) blank node that is the head of the collection":
    `:a ex:with ("1" "2" "3")`, ...; the collections are well-formed (§3.4). -/
theorem cc_4_2 :
    let g := outOf abc [tmWith (gatherMap .none [.ref "values.*"] .list)]
    listsOf g (o "a") (ex "with") = [strs ["1", "2", "3"]] ∧
    listsOf g (o "b") (ex "with") = [strs ["4", "5", "6"]] ∧
    listsOf g (o "c") (ex "with") = [strs ["7", "8", "9"]] ∧
    illFormedNodes g = [] := by
  decide +kernel

/-- §4.3 named collection: `:a ex:with :lista . :lista rdf:first "1" ; rdf:rest ("2" "3") .` -/
theorem cc_4_3 :
    let g := outOf abc [tmWith (gatherMap (.template "list{id}") [.ref "values.*"] .list)]
    T (o "a") (I (ex "with")) (o "lista") ∈ g ∧
    listsOf g (o "a") (ex "with") = [strs ["1", "2", "3"]] ∧
    T (o "lista") (I (rdf "first")) (S "1") ∈ g := by
  decide +kernel

/-! ## §5.3 strategies -/

def abIt : List It := [[("id", [.str "myid"]), ("a.*", [.str "1", .str "2", .str "3"]), ("b.*", [.str "4", .str "5"])]]

/-- §5.3.1 `rml:append`: `("1" "2" "3" "4" "5")`. -/
theorem cc_append :
    listsOf (outOf abIt [tmWith (gatherMap .none [.ref "a.*", .ref "b.*"] .list)]) (o "myid") (ex "with") =
      [strs ["1", "2", "3", "4", "5"]] := by
  decide +kernel

/-- §5.3.2 `rml:cartesianProduct`: "3*2 = 6 lists" `("1" "4") ("1" "5") ("2" "4") ("2" "5")
    ("3" "4") ("3" "5")` (also the unnamed case of §6.3.2). -/
theorem cc_cartesian :
    listsOf (outOf abIt [tmWith (gatherMap .none [.ref "a.*", .ref "b.*"] .list .cartesianProduct)])
      (o "myid") (ex "with") =
      [strs ["1", "4"], strs ["1", "5"], strs ["2", "4"], strs ["2", "5"], strs ["3", "4"], strs ["3", "5"]] := by
  decide +kernel

/-! ## §6.2, §6.3 named collections and containers -/

/-- §6.2 named `rdf:Seq`: `:seqa rdf:_1 "1" ; rdf:_2 "2" , rdf:_3 "3" .` (no `rdf:type` triple is
    printed). -/
theorem cc_6_2 :
    let g := outOf abc [tmWith (gatherMap (.template "seq{id}") [.ref "values.*"] .seq)]
    T (o "a") (I (ex "with")) (o "seqa") ∈ g ∧
    containerMembers g (o "seqa") = strs ["1", "2", "3"] ∧
    containerMembers g (o "seqc") = strs ["7", "8", "9"] ∧
    T (o "seqa") (I rdfType) (I (rdf "Seq")) ∉ g := by
  decide +kernel

def aba : List It := running [("a", ["1", "2", "3"]), ("b", ["4", "5", "6"]), ("a", ["7", "8", "9"])]

/-- §6.3.1 unnamed: `:a ex:with ("1" "2" "3"), ("7" "8" "9")`. -/
theorem cc_6_3_1_unnamed :
    listsOf (outOf aba [tmWith (gatherMap .none [.ref "values.*"] .list)]) (o "a") (ex "with") =
      [strs ["1", "2", "3"], strs ["7", "8", "9"]] := by
  decide +kernel

/-- §6.3.1 named: "the processor must concatenate the two collections related to id "a"":
    `:lista rdf:first "1" ; rdf:rest ("2" "3" "7" "8" "9")`, well-formed. -/
theorem cc_6_3_1_named :
    let g := outOf aba [tmWith (gatherMap (.template "list{id}") [.ref "values.*"] .list)]
    listsOf g (o "a") (ex "with") = [strs ["1", "2", "3", "7", "8", "9"]] ∧
    listsOf g (o "b") (ex "with") = [strs ["4", "5", "6"]] ∧
    illFormedNodes g = [] := by
  decide +kernel

/-- §6.3.2 named Cartesian product: `("1" "4" "1" "5" "2" "4" "2" "5" "3" "4" "3" "5")`. -/
theorem cc_6_3_2 :
    listsOf (outOf abIt [tmWith (gatherMap (.template "list{id}") [.ref "a.*", .ref "b.*"] .list .cartesianProduct)])
      (o "myid") (ex "with") =
      [strs ["1", "4", "1", "5", "2", "4", "2", "5", "3", "4", "3", "5"]] := by
  decide +kernel

def mixed : List It :=
  [ [("id", [.str "a"]), ("values1.*", [.str "1"]), ("values2.*", [.str "a", .str "b"])],
    [("id", [.str "b"]), ("values1.*", [.str "3", .str "4"]), ("values2.*", [.str "c", .str "d"])],
    [("id", [.str "a"]), ("values1.*", [.str "5", .str "6"]), ("values2.*", [.str "e"])] ]

/-- §6.3.3 append: `:lista rdf:first "1" ; rdf:rest ("a" "b" "5" "6" "e")`,
    `:listb rdf:first "3" ; rdf:rest ("4" "c" "d")`; Cartesian product:
    `("1" "a" "1" "b" "5" "e" "6" "e")` and `("3" "c" "3" "d" "4" "c" "4" "d")`. -/
theorem cc_6_3_3 :
    let gA := outOf mixed [tmWith (gatherMap (.template "list{id}") [.ref "values1.*", .ref "values2.*"] .list)]
    let gC := outOf mixed [tmWith (gatherMap (.template "list{id}") [.ref "values1.*", .ref "values2.*"] .list .cartesianProduct)]
    listsOf gA (o "a") (ex "with") = [strs ["1", "a", "b", "5", "6", "e"]] ∧
    listsOf gA (o "b") (ex "with") = [strs ["3", "4", "c", "d"]] ∧
    listsOf gC (o "a") (ex "with") = [strs ["1", "a", "1", "b", "5", "e", "6", "e"]] ∧
    listsOf gC (o "b") (ex "with") = [strs ["3", "c", "3", "d", "4", "c", "4", "d"]] := by
  decide +kernel

/-! ## §7 Examples -/

def abcd : List It := abc ++ running [("d", [])]

/-- §7.1: by default no collection for `"id": "d"`; with `rml:allowEmptyListAndContainer true`,
    `:d ex:with ()`; named and empty: still `:d ex:with ()` ("MUST replace each IRI or blank node
    that is an empty list with rdf:nil"). -/
theorem cc_7_1 :
    let g0 := outOf abcd [tmWith (gatherMap .none [.ref "values.*"] .list)]
    let g1 := outOf abcd [tmWith (gatherMap .none [.ref "values.*"] .list .append true)]
    let g2 := outOf abcd [tmWith (gatherMap (.template "list{id}") [.ref "values.*"] .list .append true)]
    listsOf g0 (o "d") (ex "with") = [] ∧
    T (o "d") (I (ex "with")) (I (rdf "nil")) ∈ g1 ∧
    T (o "d") (I (ex "with")) (I (rdf "nil")) ∈ g2 ∧
    T (o "c") (I (ex "with")) (o "listc") ∈ g2 := by
  decide +kernel

/-! ### §7.2 relational data -/

def authors : List It :=
  [ [("ID", [.num 1]), ("TITLE", [.null]), ("FNAME", [.str "Mary"]), ("LNAME", [.str "Shelley"]), ("BOOKID", [.num 1])],
    [("ID", [.num 2]), ("TITLE", [.str "Sir"]), ("FNAME", [.str "Terry"]), ("LNAME", [.str "Pratchett"]), ("BOOKID", [.num 2])],
    [("ID", [.num 3]), ("TITLE", [.null]), ("FNAME", [.str "Stephen"]), ("LNAME", [.str "Baxter"]), ("BOOKID", [.num 2])],
    [("ID", [.num 4]), ("TITLE", [.null]), ("FNAME", [.null]), ("LNAME", [.null]), ("BOOKID", [.null])] ]

def books : List It :=
  [ [("ID", [.num 1]), ("TITLE", [.str "Frankenstein"])], [("ID", [.num 2]), ("TITLE", [.str "The Long Earth"])] ]

def envRel : Env It JV := mkEnv [("AUTHOR", authors), ("BOOK", books)]

/-- `rml:logicalTable [ rml:tableName "T" ]` of §7.2 (R2RML-style; RML-IO uses
    `rml:SQL2008Table`, Observation 21). -/
def tableLS (t : String) : LogicalSource :=
  { source := { access := .other t [] }, referenceFormulation := some .sql2008Table, iterator := some t }

def authorTM (withBag : Bool) : TriplesMap :=
  { name := "AuthorTM", logicalSource := some (tableLS "AUTHOR")
    subjectMap := { tm := .tpl "/person{ID}" }
    predicateObjectMaps := if withBag then
      [ { predicateMaps := [.constIRI (ex "name")]
          objectMaps := [.term (((TermMap.ref "ID").withTermType .blankNode).withGather
            (.mk [.termMap (.ref "TITLE"), .termMap (.ref "FNAME"), .termMap (.ref "LNAME")] .bag .append false))] } ]
      else [] }

/-- The subjects `/person{ID}` are relative IRIs starting with "/"; concatenation with the base IRI
    `http://example.org/` (§2.2) gives `http://example.org//person1`, not `:person1`
    (Observation 19). -/
def person (n : String) : Term := I ("http://example.org//person" ++ n)

/-- §7.2 bags: `:person1 ex:name [ a rdf:Bag; rdf:_1 "Mary"; rdf:_2 "Shelley" ]`, `:person2` with
    three members, `:person3` with two, and none for the fourth (all-NULL) record. -/
theorem cc_7_2 :
    let g := (outputDataset envRel { triplesMaps := [authorTM true] } { typeContainers := true }).dflt
    T (person "1") (I (ex "name")) (.bnode "1") ∈ g ∧
    containerMembers g (.bnode "1") = strs ["Mary", "Shelley"] ∧
    containerMembers g (.bnode "2") = strs ["Sir", "Terry", "Pratchett"] ∧
    containerMembers g (.bnode "3") = strs ["Stephen", "Baxter"] ∧
    T (.bnode "1") (I rdfType) (I (rdf "Bag")) ∈ g ∧
    g.all (fun t => t.s ≠ person "4") = true := by
  decide +kernel

def bookTM : TriplesMap :=
  { name := "BookTM", logicalSource := some (tableLS "BOOK")
    subjectMap := { tm := .tpl "/book{ID}" }
    predicateObjectMaps :=
      [ { predicateMaps := [.constIRI (ex "writtenBy")]
          objectMaps := [.term (((TermMap.ref "ID").withTermType .blankNode).withGather
            (.mk [.refObjectMap "AuthorTM" [.mk (.ref "ID") (.ref "BOOKID")]] .list .append false))] } ] }

/-- §7.3 referencing object map inside a gather map: `:book1 ex:writtenby ( :person1 )`,
    `:book2 ex:writtenby ( :person2 :person3 )` (with the author triples map without its bag
    predicate-object map). -/
theorem cc_7_3 :
    let g := (outputDataset envRel { triplesMaps := [bookTM, authorTM false] } {}).dflt
    listsOf g (I "http://example.org//book1") (ex "writtenBy") = [[person "1"]] ∧
    listsOf g (I "http://example.org//book2") (ex "writtenBy") = [[person "2", person "3"]] := by
  decide +kernel

/-- §7.3 continues §7.2: with the bag predicate-object map present, the list head of `:book1`
    (blank node "1", from `rml:reference "ID"`) and the bag of `:person1` (also blank node "1")
    share one blank node identifier in one graph, so §6.3 concatenates them into one record: the
    list of `:book1` becomes `( :person1 "Mary" "Shelley" )` and `:person1 ex:name` points to
    that list instead of a bag (Observation 20). -/
theorem cc_7_3_collision :
    let g := (outputDataset envRel { triplesMaps := [bookTM, authorTM true] } {}).dflt
    listsOf g (I "http://example.org//book1") (ex "writtenBy") = [[person "1", S "Mary", S "Shelley"]] ∧
    listsOf g (person "1") (ex "name") = [[person "1", S "Mary", S "Shelley"]] ∧
    containerMembers g (.bnode "1") = [] := by
  decide +kernel

/-- §7.4 gather map in a subject map: `:seqa rdf:_1 "1" ; rdf:_2 "2" ; rdf:_3 "3" .`
    `:seqa prov:wasDerivedFrom <data.json> .` -/
theorem cc_7_4 :
    let prov := "http://www.w3.org/ns/prov#wasDerivedFrom"
    let tm : TriplesMap :=
      { name := "TM", logicalSource := some dataLS
        subjectMap := { tm := gatherMap (.template "seq{id}") [.ref "values.*"] .seq }
        predicateObjectMaps := [ { predicateMaps := [.constIRI prov], objectMaps := [.term (.constIRI (ex "data.json"))] } ] }
    let g := outOf abc [tm]
    T (o "seqa") (I prov) (I (ex "data.json")) ∈ g ∧
    containerMembers g (o "seqa") = strs ["1", "2", "3"] ∧
    containerMembers g (o "seqb") = strs ["4", "5", "6"] := by
  decide +kernel

/-! ## §3.4 the RMLCCV -/

/-- §3.4 "ex:illformedList rdf:first 1 ; rdf:rest (2 3) ; rdf:first 4 ; rdf:rest (5 6)" and
    "ex:illformedContainer rdf:_1 1 ; rdf:_2 2 ; rdf:_3 3 ; rdf:_1 4" are reported. -/
theorem rmlccv_examples :
    let l := I "http://example.org/illformedList"
    let c := I "http://example.org/illformedContainer"
    illFormedNodes
      [ T l (I (rdf "first")) (N "1"), T l (I (rdf "rest")) (.bnode "l1"),
        T l (I (rdf "first")) (N "4"), T l (I (rdf "rest")) (.bnode "l2") ] = [l] ∧
    illFormedNodes
      [ T c (I (rdf "_1")) (N "1"), T c (I (rdf "_2")) (N "2"), T c (I (rdf "_3")) (N "3"),
        T c (I (rdf "_1")) (N "4") ] = [c] := by
  decide

/-- §5.2.1 "The range of rml:gather is a non-empty list": an empty gather list violates a MUST. -/
theorem empty_gather_invalid :
    mappingErrors toySyntax { triplesMaps := [tmWith ((TermMap.ofExpr .none).withGather (.mk [] .list .append false))] } =
      ["CC §5.2.1 empty rml:gather list"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rml.CcExamples
