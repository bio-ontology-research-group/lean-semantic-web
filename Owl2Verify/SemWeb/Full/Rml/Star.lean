import Owl2Verify.SemWeb.Full.Rml.Toy

/-!
  Owl2Verify.SemWeb.Full.Rml.Star

  Part 12: RML-star (Draft Community Group Report 10 May 2023).  Quoted triples are the
  `Term.quoted` constructor (`Rdf.lean`); star maps are `Expr.quoted` (`Syntax.lean`), evaluated by
  `genStar` (`Eval.lean`); asserted / non-asserted triples maps are `Assertion`, and
  `assertedMaps` (`Output.lean`) drops the non-asserted ones from the output dataset; the MUST
  conditions are in `mappingErrors`.  This file states the §4 summary table and checks the
  examples of §4–§6.  Secondary module: the RML-star text is older (May 2023) than RML-Core and
  refers to it as "RML-core"; it is translated against the current RML-Core model.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-- star §3.1 "This vocabulary involves three classes (rml:StarMap, rml:AssertedTriplesMap and
    rml:NonAssertedTriplesMap), and one object property (rml:quotedTriplesMap)"; superclasses:
    StarMap ⊑ owl:Thing, AssertedTriplesMap ⊑ TriplesMap, NonAssertedTriplesMap ⊑ TriplesMap;
    `rml:quotedTriplesMap` has domain StarMap and range AssertedTriplesMap ∪ NonAssertedTriplesMap. -/
def starSuperclass : List (String × String) :=
  [ (rml "StarMap", "http://www.w3.org/2002/07/owl#Thing"),
    (rml "AssertedTriplesMap", rml "TriplesMap"), (rml "NonAssertedTriplesMap", rml "TriplesMap") ]

/-- star §4 table: (asserted?, quoted?) ↦ how to obtain it: "Asserted & Quoted:
    rml:AssertedTriplesMap with rml:StarMap; Asserted & Not quoted: rml:AssertedTriplesMap without
    rml:StarMap; Not asserted & Quoted: rml:NonAssertedTriplesMap with rml:StarMap; Not asserted &
    Not quoted: -". -/
def starTable (asserted quoted : Bool) : Option (Assertion × Bool) :=
  match asserted, quoted with
  | true, true => some (.asserted, true)
  | true, false => some (.asserted, false)
  | false, true => some (.nonAsserted, true)
  | false, false => none

/-- A triples map is quoted by some star map of the mapping. -/
def isQuoted (M : Mapping) (n : String) : Bool :=
  M.triplesMaps.any fun t =>
    (t.subjectMap.tm :: (t.predicateObjectMaps.map fun p =>
      p.objectMaps.filterMap fun | .term o => some o | .ref .. => none).flatten).any
      fun tm => match tm.expr with | .quoted q _ => q = n | _ => false

/-- star §4 "It can be used within Subject or Object Maps": star maps in predicate maps or graph
    maps are reported (names of the triples maps containing them). -/
def starMapsMisplaced (M : Mapping) : List String :=
  M.triplesMaps.filterMap fun t =>
    let isStar (tm : TermMap) : Bool := match tm.expr with | .quoted .. => true | _ => false
    let others : List TermMap :=
      t.subjectMap.graphMaps ++
      (t.predicateObjectMaps.map fun p => p.predicateMaps ++ p.graphMaps).flatten
    if others.any isStar then some t.name else none

/-- The cell of the §4 table a triples map realises. -/
def starCell (M : Mapping) (t : TriplesMap) : Bool × Bool :=
  (t.assertion ≠ .nonAsserted, isQuoted M t.name)

end Owl2Verify.SemWeb.Full.Rml

namespace Owl2Verify.SemWeb.Full.Rml.StarExamples

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy

def ec (l : String) : Term := I ("http://example.com/" ++ l)
def exo (l : String) : String := "http://example.org/" ++ l

def src (k : String) : LogicalSource := { source := { access := .other k [] }, referenceFormulation := some .csv }

def row (kvs : List (String × String)) : It := kvs.map fun (k, v) => (k, [.str v])

def confidence : List It :=
  [ row [("entity", "Alice"), ("class", "Person"), ("confidence", "0.8")],
    row [("entity", "Bobby"), ("class", "Dog"), ("confidence", "0.6")] ]

def typeTM (name : String) (a : Assertion) (ls : String) (subjRef : String := "entity") : TriplesMap :=
  { name, logicalSource := some (src ls), assertion := a
    subjectMap := { tm := .tpl ("http://example.com/{" ++ subjRef ++ "}") }
    predicateObjectMaps := [ { predicateMaps := [.constIRI rdfType], objectMaps := [.term (.tpl "http://example.com/{class}")] } ] }

def confTM (ls : String) (joins : List JoinCondition := []) : TriplesMap :=
  { name := "outerTriplesMap", logicalSource := some (src ls), assertion := .asserted
    subjectMap := { tm := .ofExpr (.quoted "innerTriplesMap" joins) }
    predicateObjectMaps := [ { predicateMaps := [.constIRI (exo "confidence")], objectMaps := [.term (.ref "confidence")] } ] }

def q (s p o : Term) : Term := .quoted s p o
def ty (e c : String) : Term := q (ec e) (I rdfType) (ec c)

/-- star §4 first example: the "type" triples are asserted and quoted:
    `ex:Alice a ex:Person . ex:Bobby a ex:Dog . << ex:Alice a ex:Person >> ex:confidence 0.8 .
    << ex:Bobby a ex:Dog >> ex:confidence 0.6 .` (IRIs as the templates generate them,
    `http://example.com/...`, and CSV values as strings: Observation 25). -/
theorem star_4_asserted :
    let env := mkEnv [("ex:ConfidenceSource", confidence)]
    let m : Mapping := { triplesMaps := [typeTM "innerTriplesMap" .asserted "ex:ConfidenceSource", confTM "ex:ConfidenceSource"] }
    sameTriples (outputDataset env m {}).dflt
      [ T (ec "Alice") (I rdfType) (ec "Person"), T (ec "Bobby") (I rdfType) (ec "Dog"),
        T (ty "Alice" "Person") (I (exo "confidence")) (S "0.8"),
        T (ty "Bobby" "Dog") (I (exo "confidence")) (S "0.6") ] = true ∧
    mappingErrors toySyntax m = [] := by
  decide +kernel

/-- star §4 second example: a star map in object position:
    `ex:Alice ex:has_pet << ex:Bobby a ex:Dog >> . ex:Steve ex:has_pet << ex:Pumpkin a ex:Cat >> .` -/
theorem star_4_object :
    let pets := [ row [("entity", "Alice"), ("pet", "Bobby"), ("class", "Dog")],
                  row [("entity", "Steve"), ("pet", "Pumpkin"), ("class", "Cat")] ]
    let env := mkEnv [("ex:ConfidenceSource", pets)]
    let outer : TriplesMap :=
      { name := "outerTriplesMap", logicalSource := some (src "ex:ConfidenceSource"), assertion := .asserted
        subjectMap := { tm := .tpl "http://example.com/{entity}" }
        predicateObjectMaps := [ { predicateMaps := [.constIRI (exo "has_pet")],
                                   objectMaps := [.term (.ofExpr (.quoted "innerTriplesMap" []))] } ] }
    sameTriples (outputDataset env { triplesMaps :=
      [typeTM "innerTriplesMap" .asserted "ex:ConfidenceSource" "pet", outer] } {}).dflt
      [ T (ec "Bobby") (I rdfType) (ec "Dog"), T (ec "Pumpkin") (I rdfType) (ec "Cat"),
        T (ec "Alice") (I (exo "has_pet")) (ty "Bobby" "Dog"),
        T (ec "Steve") (I (exo "has_pet")) (ty "Pumpkin" "Cat") ] = true := by
  decide +kernel

/-- star §4 third example: with `rml:NonAssertedTriplesMap` the "type" triples are only quoted. -/
theorem star_4_nonasserted :
    let env := mkEnv [("ex:ConfidenceSource", confidence)]
    let m : Mapping := { triplesMaps := [typeTM "innerTriplesMap" .nonAsserted "ex:ConfidenceSource", confTM "ex:ConfidenceSource"] }
    (outputDataset env m {}).dflt =
      [ T (ty "Alice" "Person") (I (exo "confidence")) (S "0.8"),
        T (ty "Bobby" "Dog") (I (exo "confidence")) (S "0.6") ] ∧
    starCell m (typeTM "innerTriplesMap" .nonAsserted "ex:ConfidenceSource") = (false, true) ∧
    starTable false true = some (.nonAsserted, true) := by
  decide +kernel

/-- star §4 "the use of rml:NonAssertedTriplesMap without rml:StarMap is not allowed". -/
theorem nonasserted_must_be_quoted :
    mappingErrors toySyntax { triplesMaps := [typeTM "lonely" .nonAsserted "ex:ConfidenceSource"] } =
      ["star §4 non-asserted triples map lonely is not quoted"] := by
  decide +kernel

def classes : List It := [ row [("entity", "Alice"), ("class", "Person")], row [("entity", "Bobby"), ("class", "Dog")] ]
def confs : List It := [ row [("entity", "Alice"), ("confidence", "0.8")], row [("entity", "Bobby"), ("confidence", "0.6")] ]

/-- star §5: quoted triples from another logical source, joined on `entity`; without the join
    condition the mapping is invalid ("the star map must have at least one join condition"). -/
theorem star_5_join :
    let env := mkEnv [("ex:ClassesSource", classes), ("ex:ConfidencesSource", confs)]
    let m : Mapping := { triplesMaps := [typeTM "innerTriplesMap" .nonAsserted "ex:ClassesSource",
                                         confTM "ex:ConfidencesSource" [.mk (.ref "entity") (.ref "entity")]] }
    (outputDataset env m {}).dflt =
      [ T (ty "Alice" "Person") (I (exo "confidence")) (S "0.8"),
        T (ty "Bobby" "Dog") (I (exo "confidence")) (S "0.6") ] ∧
    mappingErrors toySyntax m = [] ∧
    mappingErrors toySyntax { triplesMaps := [typeTM "innerTriplesMap" .nonAsserted "ex:ClassesSource",
                                              confTM "ex:ConfidencesSource"] } =
      ["star §5 join condition required for star map in outerTriplesMap"] := by
  decide +kernel

/-- star §5.1: the quoted triples map itself uses a referencing object map with a join. -/
theorem star_5_1 :
    let env := mkEnv [("ex:ClassesSource", classes), ("ex:ConfidencesSource", confs)]
    let classTM : TriplesMap :=
      { name := "classTriplesMap", logicalSource := some (src "ex:ClassesSource"), assertion := .asserted
        subjectMap := { tm := .tpl "http://example.com/{class}" } }
    let inner : TriplesMap :=
      { name := "innerTriplesMap", logicalSource := some (src "ex:ConfidencesSource"), assertion := .nonAsserted
        subjectMap := { tm := .tpl "http://example.com/{entity}" }
        predicateObjectMaps := [ { predicateMaps := [.constIRI rdfType],
                                   objectMaps := [.ref "classTriplesMap" [.mk (.ref "entity") (.ref "entity")]] } ] }
    (outputDataset env { triplesMaps := [classTM, inner, confTM "ex:ConfidencesSource"] } {}).dflt =
      [ T (ty "Alice" "Person") (I (exo "confidence")) (S "0.8"),
        T (ty "Bobby" "Dog") (I (exo "confidence")) (S "0.6") ] := by
  decide +kernel

def predictions : List It :=
  [ row [("entity", "Alice"), ("class", "Person"), ("confidence", "0.8"), ("predictor", "alpha")],
    row [("entity", "Alice"), ("class", "Giraffe"), ("confidence", "1.0"), ("predictor", "alpha")],
    row [("entity", "Bobby"), ("class", "Dog"), ("confidence", "0.6"), ("predictor", "alpha")],
    row [("entity", "Bobby"), ("class", "Giraffe"), ("confidence", "1.0"), ("predictor", "beta")] ]

/-- star §6 deeply nested quoted triples.  The second row of the input has predictor `alpha`; the
    printed output gives `ex:beta` for `<< << ex:Alice a ex:Giraffe >> ex:confidence 1.0 >>`
    (Observation 26).  The translation produces `alpha` for that row. -/
theorem star_6_nested :
    let env := mkEnv [("ex:PredictionsSource", predictions)]
    let middle : TriplesMap :=
      { confTM "ex:PredictionsSource" with name := "middleTriplesMap", assertion := .nonAsserted }
    let outer : TriplesMap :=
      { name := "outerTriplesMap", logicalSource := some (src "ex:PredictionsSource"), assertion := .asserted
        subjectMap := { tm := .ofExpr (.quoted "middleTriplesMap" []) }
        predicateObjectMaps := [ { predicateMaps := [.constIRI (exo "predictedBy")],
                                   objectMaps := [.term (.tpl "http://example.com/{predictor}")] } ] }
    let d := (outputDataset env { triplesMaps :=
      [typeTM "innerTriplesMap" .nonAsserted "ex:PredictionsSource", middle, outer] } {}).dflt
    let nest (e c conf : String) := q (ty e c) (I (exo "confidence")) (S conf)
    d = [ T (nest "Alice" "Person" "0.8") (I (exo "predictedBy")) (ec "alpha"),
          T (nest "Alice" "Giraffe" "1.0") (I (exo "predictedBy")) (ec "alpha"),
          T (nest "Bobby" "Dog" "0.6") (I (exo "predictedBy")) (ec "alpha"),
          T (nest "Bobby" "Giraffe" "1.0") (I (exo "predictedBy")) (ec "beta") ] ∧
    T (nest "Alice" "Giraffe" "1.0") (I (exo "predictedBy")) (ec "beta") ∉ d := by
  decide +kernel

/-- RML-Core term maps never generate quoted triples: only star maps do.  On the Example 2
    mapping of RML-Core (no star maps) every generated term is a plain RDF 1.1 term. -/
theorem core_output_plain :
    let env := mkEnv [("ex:ConfidenceSource", confidence)]
    (outputDataset env { triplesMaps := [typeTM "t" .plain "ex:ConfidenceSource"] } {}).dflt.all
      (fun t => t.s.isPlainRdf && t.o.isPlainRdf) = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rml.StarExamples

namespace Owl2Verify.SemWeb.Full.Rml.StarExamples

open Owl2Verify.SemWeb.Full.Rml

/-- star §4: a star map in a predicate map is misplaced; in a subject map it is not. -/
theorem star_position :
    starMapsMisplaced { triplesMaps := [
      { name := "a", subjectMap := { tm := .ofExpr (.quoted "b" []) } },
      { name := "c", subjectMap := { tm := .ofExpr (.constant (.iri "http://x/s")) },
        predicateObjectMaps := [{ predicateMaps := [.ofExpr (.quoted "b" [])],
                                  objectMaps := [] }] }] } = ["c"] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Rml.StarExamples
