import Owl2Verify.SemWeb.Full.ShaclFull.Report

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Examples

  Validation of the translation against the document's own worked examples (Sec. 1.4, 2,
  4, 5, 6, Appendix A, 3.4.3), each checked by `decide` on the executable validator, plus
  the headline findings of the earlier fragment audit (`audit/semweb/shacl.md`, SHACL-1 to
  SHACL-4) restated against this full model.

  Turtle is transcribed by hand into triples; blank nodes get explicit labels.  Where an
  example needs a regular-expression engine (sh:pattern) a small matcher for the fragment
  `^ $ . \d {n}` with flag "i" is supplied as the `regex` parameter; it is a test oracle,
  not an implementation of XPath regular expressions.
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull.Examples

open Owl2Verify.SemWeb.Full.ShaclFull

/-! ## Helpers -/

def b (s : String) : Term := .bnode s
def tr (s p o : Term) : Triple := ⟨s, p, o⟩
def a (s o : Term) : Triple := ⟨s, rdf "type", o⟩

/-- An RDF collection with blank list nodes `name0, name1, ...`: head node and triples. -/
def mkList (name : String) (xs : List Term) : Term × Graph :=
  let n := xs.length
  let node (i : Nat) : Term := if i < n then b (name ++ toString i) else rdf "nil"
  (node 0, (List.range n).flatMap (fun i =>
    [tr (node i) (rdf "first") (xs.getD i (rdf "nil")), tr (node i) (rdf "rest") (node (i + 1))]))

/-- `s p (x1 ... xn)` -/
def withList (s p : Term) (name : String) (xs : List Term) : Graph :=
  let l := mkList name xs
  tr s p l.1 :: l.2

/-! ### A regular-expression test oracle for the fragment ^ $ . \d {n}, flag i -/

inductive RAtom where
  | ch (c : Char)
  | digit
  | any

def parseRe : Nat → List Char → List (RAtom × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, cs =>
    let (atom, rest) : RAtom × List Char := match cs with
      | '\\' :: 'd' :: r => (.digit, r)
      | '.' :: r => (.any, r)
      | c :: r => (.ch c, r)
      | [] => (.any, [])
    match rest with
    | '{' :: d :: '}' :: r => (atom, d.toNat - 48) :: parseRe f r
    | r => (atom, 1) :: parseRe f r

def atomOk (ci : Bool) : RAtom → Char → Bool
  | .ch c, x => if ci then c.toLower = x.toLower else c = x
  | .digit, x => isDigit x
  | .any, _ => true

def matchAtoms (ci : Bool) : Nat → List (RAtom × Nat) → List Char → Option (List Char)
  | 0, _, _ => none
  | _ + 1, [], cs => some cs
  | f + 1, (_, 0) :: rest, cs => matchAtoms ci f rest cs
  | f + 1, (x, k + 1) :: rest, c :: cs => if atomOk ci x c then matchAtoms ci f ((x, k) :: rest) cs else none
  | _ + 1, (_, _ + 1) :: _, [] => none

/-- `regex(text, pattern, flags)` for the fragment. -/
def testRegex (text pat : String) (flags : Option String) : Bool :=
  let ci := flags = some "i"
  let ps := pat.toList
  let (startAnch, ps) := match ps with | '^' :: r => (true, r) | r => (false, r)
  let (endAnch, ps) := if ps.getLast? = some '$' then (true, ps.dropLast) else (false, ps)
  let atoms := parseRe (ps.length + 1) ps
  let tryAt (cs : List Char) : Bool := match matchAtoms ci ((atoms.map (·.2 + 1)).sum + cs.length + 1) atoms cs with
    | some rest => !endAnch || rest.isEmpty
    | none => false
  let cs := text.toList
  if startAnch then tryAt cs else (List.range (cs.length + 1)).any (fun i => tryAt (cs.drop i))

/-- Parameters used by the Core examples. -/
def P0 : Params := { regex := testRegex }

/-- Results as (focus node, component local name, value) triples, or a failure marker. -/
def summary (o : Outcome ValidationReport) : Option (List (Term × Term × Option Term)) :=
  match o with
  | .ok r => some (r.results.map (fun x => (x.focusNode, x.sourceConstraintComponent, x.value)))
  | .error _ => none

def isFailure (o : Outcome ValidationReport) : Bool :=
  match o with
  | .ok _ => false
  | .error _ => true

def conformsOK (o : Outcome ValidationReport) : Bool :=
  match o with
  | .ok r => r.conforms
  | .error _ => false

/-! ## 1.4 SHACL Example -/

def ex14Data : Graph :=
  [ a (ex "Alice") (ex "Person"), tr (ex "Alice") (ex "ssn") (strLit "987-65-432A"),
    a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "ssn") (strLit "123-45-6789"),
    tr (ex "Bob") (ex "ssn") (strLit "124-35-6789"),
    a (ex "Calvin") (ex "Person"), tr (ex "Calvin") (ex "birthDate") (typedLit "1971-07-07" (xsd "date")),
    tr (ex "Calvin") (ex "worksFor") (ex "UntypedCompany") ]

def ex14Shapes : Graph :=
  [ a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
    tr (ex "PersonShape") (sh "property") (b "b1"),
    tr (b "b1") (sh "path") (ex "ssn"), tr (b "b1") (sh "maxCount") (intLit 1),
    tr (b "b1") (sh "datatype") (.iri (xsd "string")),
    tr (b "b1") (sh "pattern") (strLit "^\\d{3}-\\d{2}-\\d{4}$"),
    tr (ex "PersonShape") (sh "property") (b "b2"),
    tr (b "b2") (sh "path") (ex "worksFor"), tr (b "b2") (sh "class") (ex "Company"),
    tr (b "b2") (sh "nodeKind") (sh "IRI"),
    tr (ex "PersonShape") (sh "closed") trueT ] ++
  withList (ex "PersonShape") (sh "ignoredProperties") "ig" [rdf "type"]

/-- 1.4: the validation report of the document's first example has exactly the four results
    shown there (regex on ex:Alice, maxCount on ex:Bob, class on ex:Calvin, closed on
    ex:Calvin with value "1971-07-07"^^xsd:date), in this order. -/
theorem ex14_report :
    summary (validate P0 ex14Data ex14Shapes) = some
      [ (ex "Alice", sh "PatternConstraintComponent", some (strLit "987-65-432A")),
        (ex "Bob", sh "MaxCountConstraintComponent", none),
        (ex "Calvin", sh "ClassConstraintComponent", some (ex "UntypedCompany")),
        (ex "Calvin", sh "ClosedConstraintComponent", some (typedLit "1971-07-07" (xsd "date"))) ] := by
  decide +kernel


/-- Result keys: (focus node, component, value). -/
def keys (o : Outcome ValidationReport) : Option (List (Term × Term × Option Term)) := summary o

/-- The results, as a set of (focus, component, value), are exactly `expected` (and there are
    as many results as listed). -/
def resultsAre (o : Outcome ValidationReport) (expected : List (Term × Term × Option Term)) : Bool :=
  match summary o with
  | some ks => ks.length == expected.length && setEq ks expected
  | none => false

/-- Single node shape `s` with node targets and the given extra triples. -/
def targets (s : Term) (ns : List Term) : Graph := ns.map (fun n => tr s (sh "targetNode") n)

/-! ## 2.1.3 Targets -/

def tgtData : Graph := [a (ex "Alice") (ex "Person"), a (ex "Bob") (ex "Person"), a (ex "NewYork") (ex "Place")]

/-- 2.1.3.1 "only ex:Alice is the target of the provided shape". -/
theorem ex_targetNode :
    targetOf [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetNode") (ex "Alice")]
      tgtData (ex "PersonShape") = [ex "Alice"] := by decide +kernel

/-- 2.1.3.2 "only ex:Alice and ex:Bob are focus nodes". -/
theorem ex_targetClass :
    setEq (targetOf [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person")]
      tgtData (ex "PersonShape")) [ex "Alice", ex "Bob"] = true := by decide +kernel

/-- 2.1.3.2 "In the following example, the selected focus node is only ex:Who." -/
theorem ex_targetClass_subclass :
    targetOf [a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person")]
      [tr (ex "Doctor") (rdfs "subClassOf") (ex "Person"), a (ex "Who") (ex "Doctor"),
       a (ex "House") (ex "Nephrologist")] (ex "PersonShape") = [ex "Who"] := by decide +kernel

/-- 2.1.3.3 "ex:Alice is a focus node, because it is a SHACL instance of ex:Person which is
    both a class and a shape in the shapes graph." -/
theorem ex_implicitTarget :
    targetOf [a (ex "Person") (rdfs "Class"), a (ex "Person") (sh "NodeShape")]
      [a (ex "Alice") (ex "Person"), a (ex "NewYork") (ex "Place")] (ex "Person") = [ex "Alice"] := by
  decide +kernel

def knowsData : Graph := [tr (ex "Alice") (ex "knows") (ex "Bob"), tr (ex "Bob") (ex "livesIn") (ex "NewYork")]

/-- 2.1.3.4 "only ex:Alice is validated against the given shape". -/
theorem ex_targetSubjectsOf :
    targetOf [tr (ex "S") (sh "targetSubjectsOf") (ex "knows")] knowsData (ex "S") = [ex "Alice"] := by
  decide +kernel

/-- 2.1.3.5 "only ex:Bob is validated against the given shape". -/
theorem ex_targetObjectsOf :
    targetOf [tr (ex "S") (sh "targetObjectsOf") (ex "knows")] knowsData (ex "S") = [ex "Bob"] := by
  decide +kernel

/-! ## 2.1.4 severity, 2.1.5 messages -/

def sevShapes : Graph :=
  [ a (ex "MyShape") (sh "NodeShape"), tr (ex "MyShape") (sh "targetNode") (ex "MyInstance"),
    tr (ex "MyShape") (sh "property") (b "b1"), tr (b "b1") (sh "path") (ex "myProperty"),
    tr (b "b1") (sh "minCount") (intLit 1), tr (b "b1") (sh "datatype") (.iri (xsd "string")),
    tr (b "b1") (sh "severity") (sh "Warning"),
    tr (ex "MyShape") (sh "property") (b "b2"), tr (b "b2") (sh "path") (ex "myProperty"),
    tr (b "b2") (sh "maxLength") (intLit 10),
    tr (b "b2") (sh "message") (langLit "Too many characters" "en"),
    tr (b "b2") (sh "message") (langLit "Zu viele Zeichen" "de") ]

def sevData : Graph := [tr (ex "MyInstance") (ex "myProperty") (typedLit "http://toomanycharacters" (xsd "anyURI"))]

/-- Full results (all properties) of an outcome. -/
def fullResults (o : Outcome ValidationReport) : Option (List ValidationResult) :=
  match o with
  | .ok r => some r.results
  | .error _ => none

/-- 2.1.4 example report: a sh:Warning result from sh:datatype on _:b1 and a sh:Violation from
    sh:maxLength on _:b2 carrying both messages (2.1.5). -/
theorem ex_severity :
    fullResults (validate P0 sevData sevShapes) = some
      [ { focusNode := ex "MyInstance", resultPath := some (ex "myProperty"),
          value := some (typedLit "http://toomanycharacters" (xsd "anyURI")), sourceShape := b "b1",
          sourceConstraintComponent := sh "DatatypeConstraintComponent", resultSeverity := sh "Warning" },
        { focusNode := ex "MyInstance", resultPath := some (ex "myProperty"),
          value := some (typedLit "http://toomanycharacters" (xsd "anyURI")), sourceShape := b "b2",
          sourceConstraintComponent := sh "MaxLengthConstraintComponent", resultSeverity := sh "Violation",
          resultMessage := [langLit "Too many characters" "en", langLit "Zu viele Zeichen" "de"] } ] := by
  decide +kernel

/-! ## 2.1.6 deactivation -/

/-- 2.1.6 "With the following data, no constraint violation will be reported even though the
    instance does not have any value for ex:name." -/
theorem ex_deactivated :
    conformsOK (validate P0 [a (ex "JohnDoe") (ex "Person")]
      [ a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
        tr (ex "PersonShape") (sh "property") (ex "PersonShape-name"),
        a (ex "PersonShape-name") (sh "PropertyShape"), tr (ex "PersonShape-name") (sh "path") (ex "name"),
        tr (ex "PersonShape-name") (sh "minCount") (intLit 1),
        tr (ex "PersonShape-name") (sh "deactivated") trueT ]) = true := by decide +kernel

/-- Same graph without the deactivation: one sh:minCount result. -/
theorem ex_not_deactivated :
    resultsAre (validate P0 [a (ex "JohnDoe") (ex "Person")]
      [ a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
        tr (ex "PersonShape") (sh "property") (ex "PersonShape-name"),
        a (ex "PersonShape-name") (sh "PropertyShape"), tr (ex "PersonShape-name") (sh "path") (ex "name"),
        tr (ex "PersonShape-name") (sh "minCount") (intLit 1) ])
      [(ex "JohnDoe", sh "MinCountConstraintComponent", none)] = true := by decide +kernel

/-! ## 2.3.1 SHACL property paths -/

def pathGraph : Graph :=
  [tr (b "inv") (sh "inversePath") (ex "parent")] ++
  (mkList "sq" [ex "parent", ex "firstName"]).2 ++
  (mkList "tc" [rdf "type", b "zm"]).2 ++ [tr (b "zm") (sh "zeroOrMorePath") (rdfs "subClassOf")] ++
  withList (b "alt") (sh "alternativePath") "al" [ex "father", ex "mother"] ++
  -- not well-formed: a blank node whose mapping references itself (path-non-recursive)
  [tr (b "loop") (sh "inversePath") (b "loop")] ++
  -- not well-formed: subject of two path triples (no rule is satisfied)
  [tr (b "two") (sh "inversePath") (ex "p"), tr (b "two") (sh "zeroOrMorePath") (ex "p")] ++
  -- not well-formed: a one-member list
  (mkList "one" [ex "p"]).2

/-- 2.3.1 the document's table of SHACL property paths and their SPARQL equivalents. -/
theorem ex_paths :
    pathOf pathGraph (ex "parent") = some (.pred (ex "parent")) ∧
    pathOf pathGraph (b "inv") = some (.inv (.pred (ex "parent"))) ∧
    pathOf pathGraph (b "sq0") = some (.seq (.pred (ex "parent")) (.pred (ex "firstName"))) ∧
    pathOf pathGraph (b "tc0") = some (.seq (.pred (rdf "type")) (.zeroOrMore (.pred (rdfs "subClassOf")))) ∧
    pathOf pathGraph (b "alt") = some (.alt (.pred (ex "father")) (.pred (ex "mother"))) := by
  decide +kernel

/-- SPARQL surface syntax of the sequence example: "ex:parent/ex:firstName". -/
theorem ex_path_sparql :
    (SPath.seq (.pred (ex "parent")) (.pred (ex "firstName"))).toSparql =
      "(<http://example.com/ns#parent>/<http://example.com/ns#firstName>)" := by decide +kernel

/-- 2.3.1 non-well-formed paths: self-reference, two path triples, a one-member list. -/
theorem ex_paths_illformed :
    wfPath pathGraph (b "loop") = false ∧ wfPath pathGraph (b "two") = false ∧
    wfPath pathGraph (b "one0") = false := by decide +kernel

/-- 2.3.1 equivalent paths: the same SPARQL path from different graphs. -/
theorem ex_equivalent_paths :
    equivalentPaths pathGraph (b "sq0") ((mkList "x" [ex "parent", ex "firstName"]).2) (b "x0") = true := by
  decide +kernel

/-! ## 3.4.3 recursion -/

def recSG : Graph := [tr (ex "S") (sh "targetNode") (ex "a"), tr (ex "S") (sh "node") (ex "S")]

/-- 3.4.3 `ex:S sh:node ex:S` is a recursive shape; this processor reports a failure. -/
theorem ex_recursive : isRecursiveShape recSG (ex "S") = true ∧ isFailure (validate P0 [] recSG) = true := by
  decide +kernel

/-- With recursion allowed, the unfolding runs out of fuel and the result is also a failure
    (3.4.1 "report a failure if it detects a loop"). -/
theorem ex_recursive_fuel : isFailure (validate { P0 with failOnRecursion := false } [] recSG) = true := by
  decide +kernel

/-! ## Sec. 4 examples -/

/-- 4.1.1 sh:class: ex:Carol's address is not a SHACL instance of ex:PostalAddress. -/
theorem ex_class :
    resultsAre (validate P0
      [a (ex "Alice") (ex "Person"), tr (ex "Bob") (ex "address") (b "ba"), a (b "ba") (ex "PostalAddress"),
       tr (b "ba") (ex "city") (ex "Berlin"), tr (ex "Carol") (ex "address") (b "ca"), tr (b "ca") (ex "city") (ex "Cairo")]
      (targets (ex "ClassExampleShape") [ex "Bob", ex "Alice", ex "Carol"] ++
       [a (ex "ClassExampleShape") (sh "NodeShape"), tr (ex "ClassExampleShape") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "address"), tr (b "p") (sh "class") (ex "PostalAddress")]))
      [(ex "Carol", sh "ClassConstraintComponent", some (b "ca"))] = true := by decide +kernel

/-- 4.1.2 sh:datatype: "twenty two" (xsd:string) and "23"^^xsd:int do not match xsd:integer. -/
theorem ex_datatype :
    resultsAre (validate P0
      [tr (ex "Alice") (ex "age") (intLit 23), tr (ex "Bob") (ex "age") (strLit "twenty two"),
       tr (ex "Carol") (ex "age") (typedLit "23" (xsd "int"))]
      (targets (ex "D") [ex "Alice", ex "Bob", ex "Carol"] ++
       [tr (ex "D") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "age"),
        tr (b "p") (sh "datatype") (.iri (xsd "integer"))]))
      [(ex "Bob", sh "DatatypeConstraintComponent", some (strLit "twenty two")),
       (ex "Carol", sh "DatatypeConstraintComponent", some (typedLit "23" (xsd "int")))] = true := by
  decide +kernel

/-- 4.1.3 sh:nodeKind with sh:targetObjectsOf ex:knows: the literal "Bob" is not an IRI. -/
theorem ex_nodeKind :
    resultsAre (validate P0 [tr (ex "Bob") (ex "knows") (ex "Alice"), tr (ex "Alice") (ex "knows") (strLit "Bob")]
      [a (ex "N") (sh "NodeShape"), tr (ex "N") (sh "targetObjectsOf") (ex "knows"), tr (ex "N") (sh "nodeKind") (sh "IRI")])
      [(strLit "Bob", sh "NodeKindConstraintComponent", some (strLit "Bob"))] = true := by decide +kernel

/-- 4.2.1 sh:minCount: ex:Bob has no ex:name. -/
theorem ex_minCount :
    resultsAre (validate P0 [tr (ex "Alice") (ex "name") (strLit "Alice"), tr (ex "Bob") (ex "givenName") (langLit "Bob" "en")]
      (targets (ex "M") [ex "Alice", ex "Bob"] ++
       [a (ex "M") (sh "PropertyShape"), tr (ex "M") (sh "path") (ex "name"), tr (ex "M") (sh "minCount") (intLit 1)]))
      [(ex "Bob", sh "MinCountConstraintComponent", none)] = true := by decide +kernel

/-- 4.2.2 sh:maxCount: the example data conforms. -/
theorem ex_maxCount :
    conformsOK (validate P0 [tr (ex "Bob") (ex "birthDate") (strLit "May 5th 1990")]
      (targets (ex "M") [ex "Bob"] ++ [tr (ex "M") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "birthDate"),
        tr (b "p") (sh "maxCount") (intLit 1)])) = true := by decide +kernel

/-- 4.3 value ranges: 220 > 150; "twenty one" cannot be compared, so both range constraints
    report it ("If the comparison cannot be performed, then there is a validation result"). -/
theorem ex_range :
    resultsAre (validate P0
      [tr (ex "Bob") (ex "age") (intLit 23), tr (ex "Alice") (ex "age") (intLit 220),
       tr (ex "Ted") (ex "age") (strLit "twenty one")]
      (targets (ex "R") [ex "Bob", ex "Alice", ex "Ted"] ++
       [tr (ex "R") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "age"),
        tr (b "p") (sh "minInclusive") (intLit 0), tr (b "p") (sh "maxInclusive") (intLit 150)]))
      [(ex "Alice", sh "MaxInclusiveConstraintComponent", some (intLit 220)),
       (ex "Ted", sh "MinInclusiveConstraintComponent", some (strLit "twenty one")),
       (ex "Ted", sh "MaxInclusiveConstraintComponent", some (strLit "twenty one"))] = true := by decide +kernel

/-- 4.3.1 / 4.3.3 exclusive bounds: 0 < 1 < 3 holds, 3 < 3 fails. -/
theorem ex_exclusive :
    resultsAre (validate P0 [tr (ex "x") (ex "v") (intLit 1), tr (ex "x") (ex "v") (intLit 3)]
      (targets (ex "R") [ex "x"] ++ [tr (ex "R") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "v"),
        tr (b "p") (sh "minExclusive") (intLit 0), tr (b "p") (sh "maxExclusive") (intLit 3)]))
      [(ex "x", sh "MaxExclusiveConstraintComponent", some (intLit 3))] = true := by decide +kernel

/-- 4.4.1 / 4.4.2 string length: "1234567890ABC" is longer than 10. -/
theorem ex_length :
    resultsAre (validate P0 [tr (ex "Bob") (ex "password") (strLit "123456789"),
        tr (ex "Alice") (ex "password") (strLit "1234567890ABC")]
      (targets (ex "Pw") [ex "Bob", ex "Alice"] ++ [tr (ex "Pw") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "password"), tr (b "p") (sh "minLength") (intLit 8),
        tr (b "p") (sh "maxLength") (intLit 10)]))
      [(ex "Alice", sh "MaxLengthConstraintComponent", some (strLit "1234567890ABC"))] = true := by
  decide +kernel

/-- 4.4.3 sh:pattern "^B" with flag "i": only "C103" fails. -/
theorem ex_pattern :
    resultsAre (validate P0 [tr (ex "Bob") (ex "bCode") (strLit "b101"), tr (ex "Alice") (ex "bCode") (strLit "B102"),
        tr (ex "Carol") (ex "bCode") (strLit "C103")]
      (targets (ex "Pt") [ex "Bob", ex "Alice", ex "Carol"] ++ [tr (ex "Pt") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "bCode"), tr (b "p") (sh "pattern") (strLit "^B"),
        tr (b "p") (sh "flags") (strLit "i")]))
      [(ex "Carol", sh "PatternConstraintComponent", some (strLit "C103"))] = true := by decide +kernel

/-- 4.4.4 sh:languageIn ("en" "mi"): "ex:Berg will lead to constraint violations for all of
    its labels"; "Hill"@en-NZ matches the range "en". -/
theorem ex_languageIn :
    resultsAre (validate P0
      [tr (ex "Mountain") (ex "prefLabel") (langLit "Mountain" "en"),
       tr (ex "Mountain") (ex "prefLabel") (langLit "Hill" "en-NZ"),
       tr (ex "Mountain") (ex "prefLabel") (langLit "Maunga" "mi"),
       tr (ex "Berg") (ex "prefLabel") (strLit "Berg"), tr (ex "Berg") (ex "prefLabel") (langLit "Berg" "de"),
       tr (ex "Berg") (ex "prefLabel") (ex "BergLabel")]
      (targets (ex "NZ") [ex "Mountain", ex "Berg"] ++ [tr (ex "NZ") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "prefLabel")] ++
        withList (b "p") (sh "languageIn") "li" [strLit "en", strLit "mi"]))
      [(ex "Berg", sh "LanguageInConstraintComponent", some (strLit "Berg")),
       (ex "Berg", sh "LanguageInConstraintComponent", some (langLit "Berg" "de")),
       (ex "Berg", sh "LanguageInConstraintComponent", some (ex "BergLabel"))] = true := by decide +kernel

/-- 4.4.5 sh:uniqueLang: ex:Bob uses "en" twice. -/
theorem ex_uniqueLang :
    resultsAre (validate P0
      [tr (ex "Alice") (ex "label") (strLit "Alice"), tr (ex "Alice") (ex "label") (langLit "Alice" "en"),
       tr (ex "Alice") (ex "label") (langLit "Alice" "fr"),
       tr (ex "Bob") (ex "label") (langLit "Bob" "en"), tr (ex "Bob") (ex "label") (langLit "Bobby" "en")]
      (targets (ex "U") [ex "Alice", ex "Bob"] ++ [tr (ex "U") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "label"), tr (b "p") (sh "uniqueLang") trueT]))
      [(ex "Bob", sh "UniqueLangConstraintComponent", none)] = true := by decide +kernel

/-- 4.5.1 sh:equals: the example conforms; 4.5.2 sh:disjoint: ex:Germany shares "Germany". -/
theorem ex_equals_disjoint :
    conformsOK (validate P0 [tr (ex "Bob") (ex "firstName") (strLit "Bob"), tr (ex "Bob") (ex "givenName") (strLit "Bob")]
      (targets (ex "E") [ex "Bob"] ++ [tr (ex "E") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "firstName"),
        tr (b "p") (sh "equals") (ex "givenName")])) = true ∧
    resultsAre (validate P0
      [tr (ex "USA") (ex "prefLabel") (strLit "USA"), tr (ex "USA") (ex "altLabel") (strLit "United States"),
       tr (ex "Germany") (ex "prefLabel") (strLit "Germany"), tr (ex "Germany") (ex "altLabel") (strLit "Germany")]
      (targets (ex "Dj") [ex "USA", ex "Germany"] ++ [tr (ex "Dj") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "prefLabel"), tr (b "p") (sh "disjoint") (ex "altLabel")]))
      [(ex "Germany", sh "DisjointConstraintComponent", some (strLit "Germany"))] = true := by decide +kernel

/-- 4.5.1 sh:equals in both directions: one result per unmatched value on either side. -/
theorem ex_equals_both :
    resultsAre (validate P0 [tr (ex "Bob") (ex "firstName") (strLit "Bob"), tr (ex "Bob") (ex "givenName") (strLit "Robert")]
      (targets (ex "E") [ex "Bob"] ++ [tr (ex "E") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "firstName"),
        tr (b "p") (sh "equals") (ex "givenName")]))
      [(ex "Bob", sh "EqualsConstraintComponent", some (strLit "Bob")),
       (ex "Bob", sh "EqualsConstraintComponent", some (strLit "Robert"))] = true := by decide +kernel

/-- 4.5.3 / 4.5.4 sh:lessThan and sh:lessThanOrEquals (no data in the document; integers). -/
theorem ex_lessThan :
    resultsAre (validate P0 [tr (ex "x") (ex "start") (intLit 5), tr (ex "x") (ex "end") (intLit 5)]
      (targets (ex "L") [ex "x"] ++ [tr (ex "L") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "start"),
        tr (b "p") (sh "lessThan") (ex "end"), tr (ex "L") (sh "property") (b "q"),
        tr (b "q") (sh "path") (ex "start"), tr (b "q") (sh "lessThanOrEquals") (ex "end")]))
      [(ex "x", sh "LessThanConstraintComponent", some (intLit 5))] = true := by decide +kernel

/-- 4.6.1 sh:not: ex:InvalidInstance1 conforms to the negated shape. -/
theorem ex_not :
    resultsAre (validate P0 [tr (ex "InvalidInstance1") (ex "property") (strLit "Some value")]
      (targets (ex "NotS") [ex "InvalidInstance1"] ++ [a (ex "NotS") (sh "NodeShape"), tr (ex "NotS") (sh "not") (b "n"),
        a (b "n") (sh "PropertyShape"), tr (b "n") (sh "path") (ex "property"), tr (b "n") (sh "minCount") (intLit 1)]))
      [(ex "InvalidInstance1", sh "NotConstraintComponent", some (ex "InvalidInstance1"))] = true := by decide +kernel

/-- 4.6.2 sh:and: ex:InvalidInstance has two values. -/
theorem ex_and :
    resultsAre (validate P0 [tr (ex "ValidInstance") (ex "property") (strLit "One"),
        tr (ex "InvalidInstance") (ex "property") (strLit "One"), tr (ex "InvalidInstance") (ex "property") (strLit "Two")]
      ([a (ex "SuperShape") (sh "NodeShape"), tr (ex "SuperShape") (sh "property") (b "sp"),
        tr (b "sp") (sh "path") (ex "property"), tr (b "sp") (sh "minCount") (intLit 1),
        a (ex "ExampleAndShape") (sh "NodeShape")] ++
       targets (ex "ExampleAndShape") [ex "ValidInstance", ex "InvalidInstance"] ++
       withList (ex "ExampleAndShape") (sh "and") "and" [ex "SuperShape", b "mx"] ++
       [tr (b "mx") (sh "path") (ex "property"), tr (b "mx") (sh "maxCount") (intLit 1)]))
      [(ex "InvalidInstance", sh "AndConstraintComponent", some (ex "InvalidInstance"))] = true := by decide +kernel

/-- 4.6.3 sh:or: ex:Bob has an ex:firstName. -/
theorem ex_or :
    conformsOK (validate P0 [tr (ex "Bob") (ex "firstName") (strLit "Robert")]
      (targets (ex "O") [ex "Bob"] ++ withList (ex "O") (sh "or") "or" [b "o1", b "o2"] ++
       [tr (b "o1") (sh "path") (ex "firstName"), tr (b "o1") (sh "minCount") (intLit 1),
        tr (b "o2") (sh "path") (ex "givenName"), tr (b "o2") (sh "minCount") (intLit 1)])) = true := by
  decide +kernel

/-- 4.6.4 sh:xone: ex:Dory has both a full name and first/last names. -/
theorem ex_xone :
    resultsAre (validate P0
      [a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "firstName") (strLit "Robert"), tr (ex "Bob") (ex "lastName") (strLit "Coin"),
       a (ex "Carla") (ex "Person"), tr (ex "Carla") (ex "fullName") (strLit "Carla Miller"),
       a (ex "Dory") (ex "Person"), tr (ex "Dory") (ex "firstName") (strLit "Dory"),
       tr (ex "Dory") (ex "lastName") (strLit "Dunce"), tr (ex "Dory") (ex "fullName") (strLit "Dory Dunce")]
      ([a (ex "X") (sh "NodeShape"), tr (ex "X") (sh "targetClass") (ex "Person")] ++
       withList (ex "X") (sh "xone") "xo" [b "x1", b "x2"] ++
       [tr (b "x1") (sh "property") (b "f"), tr (b "f") (sh "path") (ex "fullName"), tr (b "f") (sh "minCount") (intLit 1),
        tr (b "x2") (sh "property") (b "g"), tr (b "g") (sh "path") (ex "firstName"), tr (b "g") (sh "minCount") (intLit 1),
        tr (b "x2") (sh "property") (b "h"), tr (b "h") (sh "path") (ex "lastName"), tr (b "h") (sh "minCount") (intLit 1)]))
      [(ex "Dory", sh "XoneConstraintComponent", some (ex "Dory"))] = true := by decide +kernel

def nodeShapes : Graph :=
  [ a (ex "AddressShape") (sh "NodeShape"), tr (ex "AddressShape") (sh "property") (b "pc"),
    tr (b "pc") (sh "path") (ex "postalCode"), tr (b "pc") (sh "datatype") (.iri (xsd "string")),
    tr (b "pc") (sh "maxCount") (intLit 1),
    a (ex "PersonShape") (sh "NodeShape"), tr (ex "PersonShape") (sh "targetClass") (ex "Person"),
    tr (ex "PersonShape") (sh "property") (b "b1"), tr (b "b1") (sh "path") (ex "address"),
    tr (b "b1") (sh "minCount") (intLit 1), tr (b "b1") (sh "node") (ex "AddressShape") ]

def nodeData : Graph :=
  [ a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "address") (ex "BobsAddress"),
    tr (ex "BobsAddress") (ex "postalCode") (strLit "1234"),
    a (ex "Reto") (ex "Person"), tr (ex "Reto") (ex "address") (ex "RetosAddress"),
    tr (ex "RetosAddress") (ex "postalCode") (intLit 5678) ]

/-- 4.7.1 sh:node: the document's report (focus ex:Reto, path ex:address, value
    ex:RetosAddress, source shape _:b1, sh:NodeConstraintComponent, sh:Violation). -/
theorem ex_node :
    fullResults (validate P0 nodeData nodeShapes) = some
      [ { focusNode := ex "Reto", resultPath := some (ex "address"), value := some (ex "RetosAddress"),
          sourceShape := b "b1", sourceConstraintComponent := sh "NodeConstraintComponent",
          resultSeverity := sh "Violation" } ] := by decide +kernel

/-- 3.6.1 the results graph of the sh:node example contains the report node with
    sh:conforms false and the result's mandatory properties. -/
theorem ex_node_graph :
    (match validate P0 nodeData nodeShapes with
     | .ok r =>
       let g := reportGraph nodeShapes r
       decide (tr (b "report") (rdf "type") (sh "ValidationReport") ∈ g) &&
       decide (tr (b "report") (sh "conforms") falseT ∈ g) &&
       decide (tr (b "result0") (sh "focusNode") (ex "Reto") ∈ g) &&
       decide (tr (b "result0") (sh "sourceConstraintComponent") (sh "NodeConstraintComponent") ∈ g)
     | .error _ => false) = true := by decide +kernel

/-- 4.7.3 sh:qualifiedValueShape: the document's example conforms (one parent is female). -/
theorem ex_qualified :
    conformsOK (validate P0
      [tr (ex "V") (ex "parent") (ex "John"), tr (ex "V") (ex "parent") (ex "Jane"),
       tr (ex "John") (ex "gender") (ex "male"), tr (ex "Jane") (ex "gender") (ex "female")]
      (targets (ex "Q") [ex "V"] ++ [tr (ex "Q") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "parent"),
        tr (b "p") (sh "minCount") (intLit 2), tr (b "p") (sh "maxCount") (intLit 2),
        tr (b "p") (sh "qualifiedValueShape") (b "q"), tr (b "q") (sh "path") (ex "gender"),
        tr (b "q") (sh "hasValue") (ex "female"), tr (b "p") (sh "qualifiedMinCount") (intLit 1)])) = true := by
  decide +kernel

def handShapes : Graph :=
  [ a (ex "HandShape") (sh "NodeShape"), tr (ex "HandShape") (sh "targetClass") (ex "Hand"),
    tr (ex "HandShape") (sh "property") (b "d"), tr (b "d") (sh "path") (ex "digit"), tr (b "d") (sh "maxCount") (intLit 5),
    tr (ex "HandShape") (sh "property") (b "t"), tr (b "t") (sh "path") (ex "digit"),
    tr (b "t") (sh "qualifiedValueShape") (b "tq"), tr (b "tq") (sh "class") (ex "Thumb"),
    tr (b "t") (sh "qualifiedValueShapesDisjoint") trueT,
    tr (b "t") (sh "qualifiedMinCount") (intLit 1), tr (b "t") (sh "qualifiedMaxCount") (intLit 1),
    tr (ex "HandShape") (sh "property") (b "f"), tr (b "f") (sh "path") (ex "digit"),
    tr (b "f") (sh "qualifiedValueShape") (b "fq"), tr (b "fq") (sh "class") (ex "Finger"),
    tr (b "f") (sh "qualifiedValueShapesDisjoint") trueT,
    tr (b "f") (sh "qualifiedMinCount") (intLit 4), tr (b "f") (sh "qualifiedMaxCount") (intLit 4) ]

def hand (h : String) (thumbs fingers both : List String) : Graph :=
  a (ex h) (ex "Hand") ::
  (thumbs ++ fingers ++ both).map (fun d => tr (ex h) (ex "digit") (ex d)) ++
  thumbs.map (fun d => a (ex d) (ex "Thumb")) ++ fingers.map (fun d => a (ex d) (ex "Finger")) ++
  both.flatMap (fun d => [a (ex d) (ex "Thumb"), a (ex d) (ex "Finger")])

/-- 4.7.3 sibling shapes of the hand example: the thumb and finger shapes are siblings. -/
theorem ex_siblings : siblingShapes handShapes (b "t") = [b "fq"] ∧ siblingShapes handShapes (b "f") = [b "tq"] := by
  decide +kernel

/-- 4.7.3 the hand example: one thumb and four fingers conform; a digit that is both a thumb
    and a finger is counted for neither, so both qualified minimum counts fail. -/
theorem ex_hand :
    conformsOK (validate P0 (hand "H1" ["t1"] ["f1", "f2", "f3", "f4"] []) handShapes) = true ∧
    resultsAre (validate P0 (hand "H2" [] ["f1", "f2", "f3"] ["tf"]) handShapes)
      [(ex "H2", sh "QualifiedMinCountConstraintComponent", none),
       (ex "H2", sh "QualifiedMinCountConstraintComponent", none)] = true := by decide +kernel

/-- 4.8.1 sh:closed with sh:ignoredProperties (rdf:type): ex:Bob's ex:middleInitial, with the
    predicate as sh:resultPath. -/
theorem ex_closed :
    fullResults (validate P0
      [tr (ex "Alice") (ex "firstName") (strLit "Alice"), tr (ex "Bob") (ex "firstName") (strLit "Bob"),
       tr (ex "Bob") (ex "middleInitial") (strLit "J")]
      ([a (ex "C") (sh "NodeShape"), tr (ex "C") (sh "closed") trueT] ++ targets (ex "C") [ex "Alice", ex "Bob"] ++
       withList (ex "C") (sh "ignoredProperties") "ig" [rdf "type"] ++
       [tr (ex "C") (sh "property") (b "p1"), tr (b "p1") (sh "path") (ex "firstName"),
        tr (ex "C") (sh "property") (b "p2"), tr (b "p2") (sh "path") (ex "lastName")])) = some
      [ { focusNode := ex "Bob", resultPath := some (ex "middleInitial"), value := some (strLit "J"),
          sourceShape := ex "C", sourceConstraintComponent := sh "ClosedConstraintComponent",
          resultSeverity := sh "Violation" } ] := by decide +kernel

/-- 4.8.2 sh:hasValue and 4.8.3 sh:in: the document's examples conform; a value outside the
    list does not. -/
theorem ex_hasValue_in :
    conformsOK (validate P0 [tr (ex "Alice") (ex "alumniOf") (ex "Harvard"), tr (ex "Alice") (ex "alumniOf") (ex "Stanford")]
      (targets (ex "SG") [ex "Alice"] ++ [tr (ex "SG") (sh "property") (b "p"),
        tr (b "p") (sh "path") (ex "alumniOf"), tr (b "p") (sh "hasValue") (ex "Stanford")])) = true ∧
    conformsOK (validate P0 [tr (ex "RainbowPony") (ex "color") (ex "Pink")]
      (targets (ex "I") [ex "RainbowPony"] ++ [tr (ex "I") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "color")] ++
       withList (b "p") (sh "in") "in" [ex "Pink", ex "Purple"])) = true ∧
    resultsAre (validate P0 [tr (ex "RainbowPony") (ex "color") (ex "Green")]
      (targets (ex "I") [ex "RainbowPony"] ++ [tr (ex "I") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "color")] ++
       withList (b "p") (sh "in") "in" [ex "Pink", ex "Purple"]))
      [(ex "RainbowPony", sh "InConstraintComponent", some (ex "Green"))] = true := by decide +kernel

/-! ## Appendix B syntax rules -/

/-- The 1.4 example shapes graph is well-formed. -/
theorem ex14_wellFormed : wellFormed P0 ex14Shapes = true := by decide +kernel

/-- 2.1 "shapes that have literals as values for sh:targetClass are ill-formed". -/
theorem ex_illformed_targetClass :
    decide (("targetClass-nodeKind", ex "S") ∈ syntaxViolations P0 [tr (ex "S") (sh "targetClass") (strLit "Person")]) = true := by
  decide +kernel

/-- 2.1.1 "Shapes that have more than one value for any of the parameters of such components
    are ill-formed"; spreading the patterns over two property shapes is well-formed. -/
theorem ex_multiple_parameters :
    decide (("multiple-parameters", b "p") ∈ syntaxViolations P0
      [tr (ex "S") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "name"),
       tr (b "p") (sh "pattern") (strLit "^Start"), tr (b "p") (sh "pattern") (strLit "End$")]) = true ∧
    wellFormed P0 [a (ex "M") (sh "NodeShape"), tr (ex "M") (sh "property") (b "p"), tr (b "p") (sh "path") (ex "name"),
       tr (b "p") (sh "pattern") (strLit "^Start"), tr (b "p") (sh "flags") (strLit "i"),
       tr (ex "M") (sh "property") (b "q"), tr (b "q") (sh "path") (ex "name"),
       tr (b "q") (sh "pattern") (strLit "End$")] = true := by decide +kernel

/-- 4.2.1 minCount-scope, and its propagation through not-node ("The values of sh:not in a
    shape must be well-formed shapes"). -/
theorem ex_illformed_scope :
    let g := [tr (ex "N") (sh "minCount") (intLit 1), tr (ex "T") (sh "not") (ex "N")]
    decide (("minCount-scope", ex "N") ∈ syntaxViolations P0 g) = true ∧
    decide (("not-node", ex "T") ∈ syntaxViolations P0 g) = true := by decide +kernel

/-- 3.4.2 the validator produces a failure on an ill-formed shapes graph. -/
theorem ex_illformed_failure :
    isFailure (validate P0 [] [tr (ex "S") (sh "targetClass") (strLit "Person")]) = true := by decide +kernel

/-! ## Appendix A pre-binding -/

/-- Appendix A: Replace on a basic graph pattern joins it with Table(μ). -/
theorem ex_replace_bgp (μ : Solution) (tps : List TriplePattern) :
    replaceP μ (.bgp tps) = .join (.bgp tps) (.table [μ]) := rfl

/-- Appendix A restrictions: MINUS and VALUES are refused, AS ?this is refused. -/
theorem ex_prebinding_restrictions :
    (prebindingViolations { form := .ask, pattern := .minus (.bgp []) (.bgp []) } ["this"]).length = 1 ∧
    (prebindingViolations { form := .ask, pattern := .values [] } ["this"]).length = 1 ∧
    (prebindingViolations { form := .ask, pattern := .extend (.bgp []) "this" (.const trueT) } ["this"]).length = 1 ∧
    (prebindingViolations { form := .ask, pattern := .extend (.bgp []) "path" (.const trueT) } ["this"]).length = 0 := by
  decide +kernel

/-- 5.2 PATH-position: ?PATH as an object is ill-formed. -/
theorem ex_path_position :
    pathPositionOK (Query.mk (.select false ["this"]) (.bgp [⟨.var "this", .var "PATH", .var "value"⟩])) = true ∧
    pathPositionOK (Query.mk (.select false ["this"]) (.bgp [⟨.var "this", .term (ex "p"), .var "PATH"⟩])) = false := by
  decide +kernel


end Owl2Verify.SemWeb.Full.ShaclFull.Examples
