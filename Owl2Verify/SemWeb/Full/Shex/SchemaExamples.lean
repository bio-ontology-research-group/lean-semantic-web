import Owl2Verify.SemWeb.Full.Shex.Examples

/-!
  Owl2Verify.SemWeb.Full.Shex.SchemaExamples

  Part 5 of the ShEx 2.1 translation: the examples of Sec. 5.5 (matches, inverse triple
  constraints, triple expression references), 5.6 (imports), 5.7 (reference and negation
  requirements), 5.8 (semantic actions), 5.9 (annotations) and 5.10 (validation examples),
  checks of the declarative definitions against the executable ones, and the observations.
-/

namespace Owl2Verify.SemWeb.Full.Shex

/-- Two typings have the same members on the universe nodes(G) × Shapes(Sch). -/
def sameTyping (G : Graph) (Sch : Schema) (a b : Typing) : Bool :=
  (typingUniverse G Sch).all (fun q => inTyping a q.1 q.2 == inTyping b q.1 q.2)

/-! ## Observations on Sec. 5.4 -/

namespace Obs54
open Sec54

/-- Observation 1 (Sec. 5.4.4): word for word, "for "minlength" constraints, v >= len"
    rejects the 20-character IRI and accepts "Bob" for MINLENGTH 10 — the opposite of String
    Facets example 1 (issue1 pass, issue2 fail). -/
theorem minlength_text_contradicts_example :
    stringFacetLiteral exParams (.iri "http://a.example/bob") (.minlength 10) = false ∧
    stringFacetLiteral exParams (.str "Bob") (.minlength 10) = true := by decide +kernel

/-- Observation 1 (cont.): likewise "for "maxlength" constraints, v <= len" accepts a string
    longer than the maximum. -/
theorem maxlength_text_reversed :
    stringFacetLiteral exParams (.str "abcdef") (.maxlength 3) = true ∧
    stringFacetSatisfies exParams (.str "abcdef") (.maxlength 3) = false := by decide +kernel

/-- Observation 2 (Sec. 5.4.5): word for word, "for "totaldigits" constraints, v is less than
    or equals the number of digits" makes TOTALDIGITS 3 accept 12345 and reject 12, the
    reverse of XML Schema's totalDigits. -/
theorem totaldigits_text_reversed :
    numericFacetLiteral baseParams (.typed "12345" xsd_integer) (.totaldigits 3) = true ∧
    numericFacetLiteral baseParams (.typed "12" xsd_integer) (.totaldigits 3) = false := by
  decide +kernel

/-- Observation 3 (Sec. 5.4.6): word for word, the stem-range rule asks "nodeIn(n, st)" of
    the stem *string* st, which by nodeIn's first bullet is "n = s"; then Values Constraint
    example 2's issue5 (<mailto:sales-835@a.example>, said to pass) would fail. -/
theorem stemRange_text_contradicts_example :
    valuesSatisfies (.iri "mailto:sales-835@a.example") v2Values = true ∧
    v2Values.any (valueSetValueMatchesLiteral (.iri "mailto:sales-835@a.example")) = false := by
  decide +kernel

end Obs54

/-! ## Sec. 5.5.2 matches examples -/

namespace Sec552

/-- Cardinality {2,3} on a triple constraint (the rule illustrated with OneOf {2,3}). -/
def nameTC : TripleExpr := tcE (foaf "name") none (some 2) (some 3)
def bob : Term := aN "bob"
def names (k : Nat) : List Triple := (List.range k).map (fun i => ⟨bob, foaf "name", .str (toString i)⟩)
def cG (k : Nat) : Graph := names k
def cctx (k : Nat) : MCtx Int := mctx exParams (cG k) (schemaOf []) [] F bob
example : (List.range 5).map (fun k => matchesB (cctx k) F nameTC (names k)) =
    [false, false, true, true, false] := by decide +kernel

/-- EachOf example: givenName . ; familyName . matched by a partition. -/
def gfG : Graph := [⟨bob, foaf "givenName", .str "Bob"⟩, ⟨bob, foaf "familyName", .str "Smith"⟩]
def gfE : TripleExpr := eachE [tcE (foaf "givenName"), tcE (foaf "familyName")]
example : matchesB (mctx exParams gfG (schemaOf []) [] F bob) F gfE gfG = true := by decide +kernel
example : matchesB (mctx exParams gfG (schemaOf []) [] F bob) F gfE (gfG.take 1) = false := by
  decide +kernel

/-- Inverse triple constraint example: ^dc:author @<IssueShape>. -/
def dcAuthor : IRI := "http://purl.org/dc/elements/1.1/author"
def invSch : Schema := schemaOf
  [shapeE (some (exL "IssueShape")) none,
   shapeE (some (exL "AuthorShape")) (some (tcE dcAuthor (some (.ref (exL "IssueShape"))) none none (some true)))]
def invG : Graph := [⟨instN "Issue1", dcAuthor, aN "alice"⟩, ⟨aN "bob", dcAuthor, instN "Issue1"⟩]
/-- alice is the object of an author triple whose subject has IssueShape (pass); bob has no
    incoming author triple (fail). -/
example : statuses exParams invG invSch F
    [(aN "alice", .label (exL "AuthorShape")), (aN "bob", .label (exL "AuthorShape"))] =
    [.pass, .fail] := by decide +kernel

/-- Observation 8 (cont.): "matchables be the triples in outs whose predicate appears in a
    TripleConstraint" counts inverse constraints too, so a node that is the object of one
    dc:author triple and the subject of another fails `{ ^dc:author @<IssueShape> }`: the
    outgoing triple is a matchable, matches no constraint, and is not in EXTRA. -/
theorem inverse_predicate_makes_outgoing_matchable :
    statuses exParams (⟨instN "Issue1", dcAuthor, aN "carol"⟩ :: ⟨aN "carol", dcAuthor, aN "x"⟩ :: invG)
      invSch F [(aN "carol", .label (exL "AuthorShape"))] = [.fail] := by decide +kernel

/-- Triple expression reference example (end of 5.5.2). -/
def nameExpr : TripleExpr := tcE (foaf "name") none none none none (some (exL "nameExpr"))
def terSch : Schema := schemaOf
  [shapeE (some (exL "EmployeeShape")) (some (eachE [.ref (exL "nameExpr"),
      tcE (exI "empID") (some (ncE { datatype := some xsd_integer }))])),
   shapeE (some (exL "PersonShape")) (some nameExpr)]
def terG : Graph := [⟨aN "emp1", foaf "name", .str "Alice"⟩,
  ⟨aN "emp1", exI "empID", .typed "7" xsd_integer⟩, ⟨aN "emp2", foaf "name", .str "Bob"⟩]
example : statuses exParams terG terSch F
    [(aN "emp1", .label (exL "EmployeeShape")), (aN "emp2", .label (exL "EmployeeShape")),
     (aN "emp1", .label (exL "PersonShape"))] = [.pass, .fail, .pass] := by decide +kernel
example : tripleRefRequirement terSch F = true := by decide +kernel

end Sec552

/-! ## Sec. 5.6 Imports -/

namespace Sec56

def s1I : IRI := "http://schema.example/schema1"
def s2I : IRI := "http://schema.example/schema2"
def s3I : IRI := "http://schema.example/schema3"
def sl (s : String) : Label := .iri ("http://schema.example/schema1#" ++ s)

/-- Import example 1. -/
def ex1schema1 : Schema := { imports := [s2I], shapes := [shapeE (some (exL "EmployeeShape"))
  (some (eachE [.ref (exL "nameExpr"), tcE (exI "empID") (some (ncE { datatype := some xsd_integer }))]))] }
def ex1schema2 : Schema := schemaOf [shapeE (some (exL "PersonShape")) (some Sec552.nameExpr)]
def res1 : Resolver := fun i => if i == s2I then some ex1schema2 else none
example : importError res1 none F ex1schema1 = false := by decide +kernel
/-- "schema2's <nameExpr> is referenced in schema1's <EmployeeShape>" -/
example : statuses exParams Sec552.terG (ex1schema1.withImports res1 none F) F
    [(aN "emp1", .label (exL "EmployeeShape")), (aN "emp2", .label (exL "EmployeeShape"))] =
    [.pass, .fail] := by decide +kernel

/-- Import example 2: circular imports. -/
def ex2s1 : Schema := { imports := [s2I, s3I], shapes := [shapeE (some (sl "S1"))
  (some (tcE (exI "p1") (some (.ref (sl "S2")))))] }
def ex2s2 : Schema := { imports := [s3I], shapes := [shapeE (some (sl "S2"))
  (some (tcE (exI "p2") (some (.ref (sl "S3")))))] }
def ex2s3 : Schema := { imports := [s1I], shapes := [shapeE (some (sl "S3"))
  (some (tcE (exI "p3") (some (.ref (sl "S1"))) (some 0)))] }
def res2 : Resolver := fun i =>
  if i == s1I then some ex2s1 else if i == s2I then some ex2s2 else if i == s3I then some ex2s3 else none
example : importClosure res2 (some s1I) F [s2I, s3I] = [s2I, s3I] := by decide +kernel
example : importError res2 (some s1I) F ex2s1 = false := by decide +kernel
example : ((ex2s1.withImports res2 (some s1I) F).shapes.filterMap ShapeExpr.id) =
    [sl "S1", sl "S2", sl "S3"] := by decide +kernel

/-- Import example 3: "schema1 has no start even though it imports a schema with a start". -/
def ex3s1 : Schema := { imports := [s2I], shapes := [shapeE (some (sl "S1"))
  (some (tcE (exI "p1") (some (.ref (sl "S2")))))] }
def ex3s2 : Schema := { start := some (.ref (sl "S2")), shapes := [shapeE (some (sl "S2"))
  (some (tcE (exI "p2")))] }
def res3 : Resolver := fun i => if i == s2I then some ex3s2 else none
example : (ex3s1.withImports res3 none F).start.isNone = true := by decide +kernel
example : importError res3 none F ex3s1 = false := by decide +kernel

/-- Import example 4: erroneous import, for each of the three stated reasons. -/
def ex4s1 : Schema := ex3s1
def actA1 : SemAct := { name := "http://schema.example/schema1#A1" }
def ex4s2 : Schema where
  startActs := [actA1]
  shapes := [shapeE (some (sl "S1")) (some (tcE (exI "p1") (some (.ref (sl "S2"))))),
             shapeE (some (sl "S2")) (some (tcE (exI "p2") (some (.ref (sl "S3")))))]
def res4 : Resolver := fun i => if i == s2I then some ex4s2 else none
example : importError res4 none F ex4s1 = true := by decide +kernel
/-- "<...#S1> has conflicting definitions" -/
example : (let ls := ex4s1.definedLabels ++ ex4s2.definedLabels; (dedupL ls).length != ls.length) = true := by
  decide +kernel
/-- "an included schema has a start directive" [the example's schema2 has startActs] -/
example : ex4s2.startActs.isEmpty = false := by decide +kernel
/-- "the reference to <...#S3> is not resolvable after imports" -/
example : shapeRefsResolve (ex4s1.withImports res4 none F) = false := by decide +kernel

end Sec56

/-! ## Sec. 5.7.2 and 5.7.3 reference requirements -/

namespace Sec57

def personShape : ShapeExpr := shapeE (some (exL "PersonShape")) (some (tcE (foaf "name")))

/-- 5.7.2 "Following are two valid shapeExprRefs" -/
def valid1 : Schema := schemaOf [personShape, .shapeAnd (some (exL "EmployeeShape"))
  [.ref (exL "PersonShape"), shapeE none (some (tcE (exI "employeeNumber")))]]
def valid2 : Schema := schemaOf [personShape, shapeE (some (exL "EmployeeShape"))
  (some (tcE (exI "dependent") (some (.ref (exL "PersonShape"))) (some 0) (some (-1))))]
example : shapeRefRequirement valid1 F = true ∧ shapeRefRequirement valid2 F = true := by
  decide +kernel

/-- 5.7.2 "This shapeExprRef is invalid because there is no corresponding shape expression"
    (in ShExJ the reference sits in a Shape's `expression`, so it is a tripleExprRef;
    Observation 10). -/
def invalidMissing : Schema := schemaOf [shapeE (some (exL "S1")) (some (.ref (exL "MissingShapeExpr")))]
example : tripleRefRequirement invalidMissing F = false := by decide +kernel

/-- 5.7.2 "invalid because the referenced object is a triple expression instead of a shape
    expression" -/
def invalidTE : Schema := schemaOf
  [shapeE (some (exL "CustomerShape")) (some (tcE (exI "discount") none none none none (some (exL "discountExpr")))),
   shapeE (some (exL "EmployeeShape")) (some (tcE (exI "contactFor") (some (.ref (exL "discountExpr")))))]
example : shapeRefsResolve invalidTE = false := by decide +kernel

/-- 5.7.2 "These shapeExprRefs are invalid because they recursively refer to each other." -/
def invalidCycle : Schema := schemaOf
  [.shapeAnd (some (exL "PersonShape")) [.ref (exL "EmployeeShape"), shapeE none (some (tcE (foaf "name")))],
   .shapeAnd (some (exL "EmployeeShape")) [.ref (exL "PersonShape"), shapeE none (some (tcE (exI "employeeNumber")))]]
example : shapeRefsResolve invalidCycle = true ∧ noShapeSelfRef invalidCycle F = false := by
  decide +kernel

/-- 5.7.3 "Following is a valid triple expression reference" -/
def tvalid : Schema := schemaOf
  [shapeE (some (exL "PersonShape")) (some (tcE (foaf "name") none none none none (some (exL "nameExpr")))),
   shapeE (some (exL "EmployeeShape")) (some (eachE [.ref (exL "nameExpr"), tcE (exI "employeeNumber")]))]
example : tripleRefRequirement tvalid F = true := by decide +kernel

/-- 5.7.3 "invalid because there is no corresponding triple expression" -/
def tmissing : Schema := schemaOf [shapeE (some (exL "S1")) (some (.ref (exL "missingTripleExpr")))]
example : tripleRefRequirement tmissing F = false := by decide +kernel

/-- 5.7.3 "invalid because the referenced object is a shape expression instead of a triple
    expression" (the elided `[ … ]` of CustomerShape filled with two empty shapes). -/
def tshape : Schema := schemaOf
  [.shapeAnd (some (exL "CustomerShape")) [shapeE none none, shapeE none none],
   shapeE (some (exL "PreferredCustomerShape")) (some (eachE [.ref (exL "CustomerShape"), tcE (exI "discount")]))]
example : tripleRefRequirement tshape F = false := by decide +kernel

/-- A triple expression reference cycle violates 5.7.3. -/
def tcycle : Schema := schemaOf
  [shapeE (some (exL "S")) (some (.eachOf (some (exL "e")) [.ref (exL "e"), tcE (exI "p")] none none [] []))]
example : tripleRefsResolve tcycle = true ∧ noTripleSelfRef tcycle F = false := by decide +kernel

end Sec57

/-! ## Sec. 5.7.4 Negation requirement examples -/

namespace Sec574

def ref (s : String) : ShapeExpr := .ref (exL s)
def notR (s : String) : ShapeExpr := .shapeNot none (ref s)
def sh (id : String) (p : String) (v : Option ShapeExpr) (extra : List IRI := []) : ShapeExpr :=
  shapeE (some (exL id)) (some (tcE (exI p) v)) extra
def emptyU : ShapeExpr := shapeE (some (exL "U")) none

/-- "This negated self-reference violates the negation requirement." -/
def a : Schema := schemaOf [sh "S" "p" (some (notR "S"))]
/-- "This indirect self-reference does not violate the negation requirement." -/
def b : Schema := schemaOf [sh "US" "Up" (some (notR "UT")), sh "UT" "Uq" (some (ref "US"))]
/-- "This negated, indirect self-reference violates the negation requirement." -/
def c : Schema := schemaOf [sh "S" "p" (some (notR "T")), sh "T" "q" (some (ref "S"))]
/-- "This is a direct, negated self-reference of the shape with id ex:T and violates" -/
def d : Schema := schemaOf [sh "T" "p" (some (ref "S")),
  .shapeAnd (some (exL "S")) [notR "T", ref "U"], emptyU]
/-- "This doubly-negated self-reference of ex:T does not violate the negation requirement." -/
def e : Schema := schemaOf [sh "T" "p" (some (ref "S")),
  .shapeNot (some (exL "S")) (.shapeAnd none [notR "T", ref "U"]), emptyU]
/-- "There is a cycle of negated references between ... ex:T and ... ex:U, so the negation
    requirement is violated." -/
def f : Schema := schemaOf [sh "T" "p" (some (notR "S")), sh "U" "q" (some (ref "S")),
  .shapeAnd (some (exL "S")) [notR "T", ref "U"]]
/-- "This satisfies the negation requirement, as ex:U does not refer to ex:T" -/
def g : Schema := schemaOf [sh "T" "p" (some (notR "S")), sh "U" "q" none,
  .shapeAnd (some (exL "S")) [notR "T", ref "U"]]
/-- "This self-reference on a predicate designated as extra violates the negation
    requirement" -/
def h : Schema := schemaOf [sh "S" "p" (some (ref "S")) [exI "p"]]
/-- "The same shape with a negated self-reference still violates the negation requirement" -/
def i : Schema := schemaOf [sh "S" "p" (some (notR "S")) [exI "p"]]

/-- The verdicts the definition gives for the nine examples of Sec. 5.7.4. -/
theorem negation_examples :
    [a, b, c, d, e, f, g, h, i].map (negationRequirement · F) =
      [false, false, false, false, true, false, true, false, false] := by decide +kernel

/-- Observation 5: the second example (US/UT, said not to violate) and the third (S/T, said
    to violate) have the same structure — a shape with a negated reference to a second shape
    that refers back — and the definition rejects both.  The text's verdict on the second
    example contradicts the definition. -/
theorem indirect_examples_same_verdict :
    negationRequirement b F = false ∧ negationRequirement c F = false ∧
    depEdges b F = [(0, 1, true), (1, 0, false)] ∧ depEdges c F = [(0, 1, true), (1, 0, false)] := by
  decide +kernel

/-- The earlier audit's reading (audit/semweb/shacl.md): EXTRA predicates give negative edges. -/
theorem extra_gives_negative_edge : depEdges h F = [(0, 0, true)] := by decide +kernel

/-- Observation 9: the "doubly-negated" example, presented as a schema that satisfies the
    negation requirement, has a reference to a ShapeNot, so it breaks Sec. 5.7.2 read word
    for word ("the corresponding shape expression MUST be a Shape"). -/
theorem shapeRef_must_be_shape_contradicts_examples :
    negationRequirement e F = true ∧ shapeRefsTargetShapes e = false ∧
    shapeRefsTargetShapes g = false ∧ shapeRefRequirement e F = true := by decide +kernel

/-- Stratification of example g: two Shapes (T, U) in two strongly connected components; the
    computed stratum function is a stratification. -/
example : numStrata g F = 2 ∧ computeStratification g F = [2, 1] ∧
    isStratification g F (fun v => (computeStratification g F).getD v 0) = true := by
  decide +kernel

/-- Observation 11: a stratification as defined in Sec. 5.2 also exists for a schema that
    violates the negation requirement (example a has one SCC, stratum 1), so the sentence
    "The existence of a stratification for every schema is guaranteed by the negation
    requirement" does not describe what the requirement is for. -/
theorem stratification_exists_without_negation_requirement :
    negationRequirement a F = false ∧ isStratification a F (fun _ => 1) = true := by
  decide +kernel

end Sec574

/-! ## Sec. 5.8 Semantic actions, Sec. 5.9 Annotations -/

namespace Sec58

def testExt : IRI := "http://shex.io/extensions/Test/"
def p1 : IRI := "http://a.example/p1"
def s1Shape (acts : List SemAct) : Schema := schemaOf
  [shapeE (some (exL "S1")) (some (.tripleConstraint none none p1 none (some 1) (some (-1)) acts []))]
def acts : List SemAct := [{ name := testExt, code := some " print(s) " },
  { name := testExt, code := some " print(o) " }]
def G : Graph := [⟨aN "n1", p1, aN "o1"⟩, ⟨aN "n2", p1, .str "a"⟩, ⟨aN "n2", p1, .str "b"⟩,
  ⟨aN "n3", "http://a.example/p2", aN "o2"⟩]
def ism : FixedShapeMap := [(aN "n1", .label (exL "S1")), (aN "n2", .label (exL "S1")),
  (aN "n3", .label (exL "S1"))]
/-- Semantic Actions example 1, with actions that succeed (printing is outside the model). -/
example : statuses exParams G (s1Shape acts) F ism = [.pass, .pass, .fail] := by decide +kernel
/-- With an implementation whose actions fail, the same triple expression fails. -/
example : statuses { exParams with semActsSatisfied := fun l => l.isEmpty } G (s1Shape acts) F ism =
    [.fail, .fail, .fail] := by decide +kernel

end Sec58

namespace Sec59

def ann : List Annotation :=
  [{ predicate := "http://www.w3.org/2000/01/rdf-schema#comment",
     object := .literal { value := "Represents reported software issues." } },
   { predicate := "http://www.w3.org/2000/01/rdf-schema#label",
     object := .literal { value := "software issue" } }]
def schemaA (a : List Annotation) : Schema := schemaOf
  [shapeE (some (exL "IssueShape")) (some (.tripleConstraint none none (exI "status") none none none [] a))]
def G : Graph := [⟨aN "i1", exI "status", .str "open"⟩, ⟨aN "i2", exI "other", .str "x"⟩]
def ism : FixedShapeMap := [(aN "i1", .label (exL "IssueShape")), (aN "i2", .label (exL "IssueShape"))]
/-- "Annotations do not affect whether a node conforms to some shape" (on the example). -/
example : statuses exParams G (schemaA ann) F ism = statuses exParams G (schemaA []) F ism ∧
    statuses exParams G (schemaA ann) F ism = [.pass, .fail] := by decide +kernel

end Sec59

/-! ## Sec. 5.10 Validation examples -/

namespace Sec5101

/-- "30"^^xsd:integer satisfies IntConstraint (a labelled NodeConstraint). -/
def intSch : Schema := schemaOf [ncE { id := some (exL "IntConstraint"), datatype := some xsd_integer }]
example : statuses exParams [] intSch F [(.typed "30" xsd_integer, .label (exL "IntConstraint"))] =
    [.pass] := by decide +kernel

def alice : Term := aN "Alice"
def t1 : Triple := ⟨alice, exI "shoeSize", .typed "30" xsd_integer⟩
def tc1 : TripleExpr := tcE (exI "shoeSize")
def S1 : Shape := shapeS (some (exL "UserShape")) (some tc1)
def sch1 : Schema := schemaOf [.shape S1]
example : statuses exParams [t1] sch1 F [(alice, .label (exL "UserShape"))] = [.pass] := by
  decide +kernel

/-- The declarative matchesShape holds with matched = [t1], remainder = Ø, as in the trace. -/
theorem userShape_declarative : matchesShapeP exParams [t1] sch1 [] F alice S1 := by
  refine ⟨[t1], [], by simp [neigh, t1], ?_, by decide +kernel⟩
  show matchesP (mctx exParams [t1] sch1 [] F alice) F tc1 [t1]
  simp only [matchesP, tc1, tcE, matchesStepP, cardP, Option.getD]
  refine ⟨by decide +kernel, ?_⟩
  simp only [and_self, ite_true]
  exact ⟨t1, rfl, by decide +kernel⟩

/-- Second example: EXTRA rdf:type, a value set, arcs in and unrelated triples. -/
def tcT : TripleExpr := tcE rdf_type (some (ncE { values := some [.objectValue (.iri (exI "Teacher"))] }))
def S2 : Shape := shapeS (some (exL "UserShape")) (some tcT) [rdf_type]
def sch2 : Schema := schemaOf [.shape S2]
def u2 : Triple := ⟨alice, rdf_type, .iri (exI "Teacher")⟩
def u3 : Triple := ⟨alice, rdf_type, .iri (exI "Person")⟩
def u4 : Triple := ⟨aN "SomeHat", exI "owner", alice⟩
def u5 : Triple := ⟨aN "TheMoon", exI "madeOf", aN "GreenCheese"⟩
def G2 : Graph := [t1, u2, u3, u4, u5]
example : statuses exParams G2 sch2 F [(alice, .label (exL "UserShape"))] = [.pass] := by
  decide +kernel
/-- The trace: neigh = [t1..t4]; with matched = [t2] the remainder is [t1, t3, t4] (the trace
    omits t4), outs = [t1, t3], matchables = [t3], unmatchables = [t1]. -/
example : neigh G2 alice = [t1, u2, u3, u4] ∧ outsOf G2 alice [t1, u3, u4] = [t1, u3] ∧
    matchablesOf sch2 F (some tcT) [t1, u3] = [u3] ∧
    unmatchablesOf [t1, u3] [u3] = [t1] := by decide +kernel
/-- Without EXTRA the matchable t3 is not permitted. -/
example : statuses exParams G2 (schemaOf [shapeE (some (exL "UserShape")) (some tcT)]) F
    [(alice, .label (exL "UserShape"))] = [.fail] := by decide +kernel

end Sec5101

namespace Sec5102

def alice : Term := aN "Alice"
def lit : Option ShapeExpr := some (ncE { nodeKind := some .literal })
def te1 : TripleExpr := oneE [tcE (foaf "name") lit,
  eachE [tcE (foaf "givenName") lit (some 1) (some (-1)), tcE (foaf "familyName") lit]]
def userShape (extra : List IRI := []) (closed : Option Bool := none) : Schema :=
  schemaOf [shapeE (some (exL "UserShape")) (some te1) extra closed]
def t1 : Triple := ⟨alice, foaf "givenName", .str "Alice"⟩
def t2 : Triple := ⟨alice, foaf "givenName", .str "Malsenior"⟩
def t3 : Triple := ⟨alice, foaf "familyName", .str "Walker"⟩
def t4 : Triple := ⟨alice, foaf "mbox", .iri "mailto:alice@example.com"⟩
def t5 : Triple := ⟨aN "Bob", foaf "knows", alice⟩
def t6 : Triple := ⟨aN "Bob", foaf "mbox", .iri "mailto:bob@example.com"⟩
def t7 : Triple := ⟨alice, foaf "name", .str "Alice Malsenior Walker"⟩
def ism : FixedShapeMap := [(alice, .label (exL "UserShape"))]
def G1 : Graph := [t1, t2, t3, t4, t5, t6]
def G2 : Graph := [t4, t5, t6, t7]
def G3 : Graph := [t3, t4, t5, t6, t7]

example : statuses exParams G1 (userShape) F ism = [.pass] := by decide +kernel
example : statuses exParams G2 (userShape) F ism = [.pass] := by decide +kernel
/-- "Any mixure of foaf:name with foaf:givenName or foaf:familyName will fail" -/
example : statuses exParams G3 (userShape) F ism = [.fail] := by decide +kernel
/-- "Closing S1 would also cause a validation failure if unmatchables were not empty":
    with CLOSED the second graph fails (its unmatchable is t4, an arc out). -/
example : statuses exParams G2 (userShape [] (some true)) F ism = [.fail] := by decide +kernel
/-- The trace's "outs = [t4] ... unmatchables = [t5]" cannot both hold: t5 is an arc in. -/
example : outsOf G2 alice [t4, t5] = [t4] ∧ unmatchablesOf [t4] [] = [t4] := by decide +kernel

/-- Observation 12: "Adding a foaf:familyName to S1's extra would allow this graph to satisfy
    the schema" — under the definition it does not: the remaining familyName triple t3 is a
    matchable that matches the triple constraint on foaf:familyName, which the second
    condition of matchesShape forbids whatever EXTRA says. -/
theorem extra_familyName_still_fails :
    statuses exParams G3 (userShape [foaf "familyName"]) F ism = [.fail] := by decide +kernel

end Sec5102

namespace Sec5103

def issue1 : Term := instN "Issue1"
def tester2 : Term := instN "Tester2"
def sch : Schema := schemaOf
  [shapeE (some (exL "IssueShape")) (some (tcE (exI "reproducedBy") (some (.ref (exL "TesterShape"))))),
   shapeE (some (exL "TesterShape")) (some (tcE (exI "role")
     (some (ncE { values := some [.objectValue (.iri (exI "testingRole"))] }))))]
def G : Graph := [⟨issue1, exI "reproducedBy", tester2⟩, ⟨tester2, exI "role", .iri (exI "testingRole")⟩]
example : statuses exParams G sch F
    [(issue1, .label (exL "IssueShape")), (tester2, .label (exL "TesterShape")),
     (instN "Testgrammer23", .label (exL "ProgrammerShape"))] = [.pass, .pass, .fail] := by
  decide +kernel
/-- Two strata (TesterShape below IssueShape) and the gfp algorithm agrees with the literal
    "union of all correct typings" definition, computed by brute force over all 64 typings. -/
example : numStrata sch F = 2 ∧ computeStratification sch F = [2, 1] ∧
    sameTyping G sch (completeTypingOnBrute exParams G sch F (stratumOf sch F) 2)
      (completeTypingB exParams G sch F) = true := by decide +kernel
/-- The complete typing is correct. -/
example : correctTypingB exParams G sch F (completeTypingB exParams G sch F) = true := by
  decide +kernel

end Sec5103

namespace Sec5104

def i (k : String) : Term := instN ("Issue" ++ k)
def sch : Schema := schemaOf [shapeE (some (exL "IssueShape"))
  (some (tcE (exI "related") (some (.ref (exL "IssueShape"))) (some 0) (some (-1))))]
def t1 : Triple := ⟨i "1", exI "related", i "2"⟩
def t2 : Triple := ⟨i "2", exI "related", i "3"⟩
def t3 : Triple := ⟨i "3", exI "related", i "1"⟩
def G : Graph := [t1, t2, t3]
example : statuses exParams G sch F
    [(i "1", .label (exL "IssueShape")), (i "2", .label (exL "IssueShape")),
     (i "3", .label (exL "IssueShape"))] = [.pass, .pass, .pass] := by decide +kernel
/-- Brute force over all 8 typings agrees with the greatest fixed point. -/
example : sameTyping G sch (completeTypingOnBrute exParams G sch F (stratumOf sch F) 1)
    (completeTypingB exParams G sch F) = true := by decide +kernel
/-- The trace's "neigh(G, inst:Issue1) = [t1]" omits the arc in t3. -/
example : neigh G (i "1") = [t1, t3] := by decide +kernel

end Sec5104

namespace Sec5105

def s : Term := aN "s"
def nc (vs : List String) : Option ShapeExpr :=
  some (ncE { values := some (vs.map (fun v => .objectValue (.literal { value := v }))) })
def sch : Schema := schemaOf [shapeE (some (exL "TestResultsShape")) (some (eachE
  [tcE (exI "val") (nc ["a", "b", "c"]) (some 1) (some (-1)),
   tcE (exI "val") (nc ["b", "c", "d"]) (some 1) (some (-1))]))]
def G1 : Graph := ["a", "b", "c", "d"].map (fun v => ⟨s, exI "val", .str v⟩)
def G2 : Graph := ["a", "b", "c"].map (fun v => ⟨s, exI "val", .str v⟩)
def G3 : Graph := ["a", "e"].map (fun v => ⟨s, exI "val", .str v⟩)
example : [G1, G2, G3].map (fun G => statuses exParams G sch F [(s, .label (exL "TestResultsShape"))]) =
    [[.pass], [.pass], [.fail]] := by decide +kernel

end Sec5105

namespace Sec5106

def issue1 : Term := instN "Issue1"
def sch : Schema := schemaOf
  [shapeE (some (exL "IssueShape")) (some (eachE
     [tcE (exI "reproducedBy") (some (.ref (exL "TesterShape"))),
      tcE (exI "reproducedBy") (some (.ref (exL "ProgrammerShape")))])),
   shapeE (some (exL "TesterShape")) (some (tcE (exI "role")
     (some (ncE { values := some [.objectValue (.iri (exI "testingRole"))] })))),
   shapeE (some (exL "ProgrammerShape")) (some (tcE (exI "department")
     (some (ncE { values := some [.objectValue (.iri (exI "ProgrammingDepartment"))] }))))]
def G : Graph := [⟨issue1, exI "reproducedBy", instN "Tester2"⟩,
  ⟨issue1, exI "reproducedBy", instN "Testgrammer23"⟩,
  ⟨instN "Tester2", exI "role", .iri (exI "testingRole")⟩,
  ⟨instN "Testgrammer23", exI "role", .iri (exI "testingRole")⟩,
  ⟨instN "Testgrammer23", exI "department", .iri (exI "ProgrammingDepartment")⟩]
example : statuses exParams G sch F [(issue1, .label (exL "IssueShape"))] = [.pass] := by
  decide +kernel
/-- Sec. 5.2 Note: "completeTyping(G, Sch) is the same for all these stratifications" — two
    different stratifications (TesterShape, ProgrammerShape in strata 1/1 or 2/1, IssueShape
    above) give the same typing on this example. -/
example :
    let σ1 : Shape → Nat := stratumOf sch F
    let σ2 : Shape → Nat := fun s => match shapeIdx sch.allShapes s with
      | some 0 => 3 | some 1 => 2 | some 2 => 1 | _ => 0
    isStratification sch F (fun v => [3, 2, 1].getD v 0) = true ∧
    isStratification sch F (fun v => (computeStratification sch F).getD v 0) = true ∧
    computeStratification sch F = [2, 1, 1] ∧
    sameTyping G sch (completeTypingOnGfp exParams G sch F σ1 3)
      (completeTypingOnGfp exParams G sch F σ2 3) = true := by decide +kernel

end Sec5106

namespace Sec5107

def s : Term := aN "s"
def sch : Schema := schemaOf [shapeE (some (exL "TestResultsShape")) (some (eachE
  [tcE (exI "p1") (some (ncE { values := some [.objectValue (.literal { value := "a" }),
      .objectValue (.literal { value := "b" })] })) (some 1) (some (-1)),
   tcE (exI "p2") none (some 0) (some 0)]))]
def t1 : Triple := ⟨s, exI "p1", .str "a"⟩
def t2 : Triple := ⟨s, exI "p2", .typed "5" xsd_integer⟩
example : statuses exParams [t1] sch F [(s, .label (exL "TestResultsShape"))] = [.pass] := by
  decide +kernel
/-- "every partition fails, either because matchables is non-empty or because the maximum
    cardinality on tc2 is exceeded" -/
example : statuses exParams [t1, t2] sch F [(s, .label (exL "TestResultsShape"))] = [.fail] := by
  decide +kernel

/-- Declarative check of the trace "matches cardinality ([], tc2, m)": the EachOf matches
    [t1] with the partition [[t1], []], and tc2 {0,0} matches the empty set with zero
    blocks. -/
theorem eachOf_declarative :
    matchesP (mctx exParams [t1] sch [] F s) F
      (eachE [tcE (exI "p1") (some (ncE { values := some [.objectValue (.literal { value := "a" }),
        .objectValue (.literal { value := "b" })] })) (some 1) (some (-1)),
       tcE (exI "p2") none (some 0) (some 0)]) [t1] := by
  simp only [matchesP, eachE, matchesStepP, cardP, Option.getD]
  refine ⟨by decide +kernel, ?_⟩
  simp only [and_self, ite_true]
  refine ⟨[[t1], []], rfl, by simp, ?_⟩
  simp only [matchesEachP, tcE, matchesStepP, cardP, Option.getD]
  refine ⟨⟨by decide +kernel, ?_⟩, ⟨by decide +kernel, ?_⟩, trivial⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    refine ⟨[[t1]], by simp, by decide, by decide, ?_⟩
    intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨t1, rfl, by decide +kernel⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    exact ⟨[], by simp, by decide, by decide, by simp⟩

end Sec5107

/-! ## Sec. 5.7.1 read literally -/

namespace Sec571

/-- Observation 13: 5.7.1 passes the ShapeMap m as the typing of satisfies, so a node
    conforms to a Shape just by being listed in m.  Here the empty graph "conforms" to
    IssueShape {ex:state IRI} at <issue1>, while isValid (completeTyping) says fail. -/
theorem conformsLiteral_accepts_empty_graph :
    conformsLiteral exParams [] Sec54.nkSch F [(Sec54.issue "1", .label (exL "IssueShape"))] ∧
    statuses exParams [] Sec54.nkSch F [(Sec54.issue "1", .label (exL "IssueShape"))] = [.fail] := by
  refine ⟨conformsLiteral_vacuous _ _ _ _ _ (by decide +kernel) ?_, by decide +kernel⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  subst hp
  exact ⟨_, rfl⟩

/-- Sec. 5.2 "a typing is a set of pairs (n, s) where n is a node in G": a node absent from
    the graph never satisfies a Shape, not even the empty shape `{ }`. -/
example : statuses exParams [] (schemaOf [shapeE (some (exL "Any")) none]) F
    [(aN "nowhere", .label (exL "Any"))] = [.fail] := by decide +kernel

end Sec571

/-! ## Appendix A terminals -/

namespace AppA
open Terminal
example : isLANGTAG "en-US" = true ∧ isLANGTAG "en-" = false ∧ isLANGTAG "1en" = false := by
  decide +kernel
example : isINTEGER "-12" = true ∧ isINTEGER "1.2" = false := by decide +kernel
example : isDECIMAL "1.25" = true ∧ isDECIMAL ".5" = true ∧ isDECIMAL "1." = false := by decide +kernel
example : isDOUBLE "1.0e5" = true ∧ isDOUBLE ".5E-3" = true ∧ isDOUBLE "15e2" = true ∧
    isDOUBLE "1.5" = false := by decide +kernel
example : isBNODE "_:genUser218" = true ∧ isBNODE "_:a." = false ∧ isBNODE "b1" = false := by
  decide +kernel
example : isIRIREF "http://schema.example/#IssueShape" = true := by decide +kernel
/-- Observation 14: the IRIREF terminal of Appendix A admits no '?', '=', '~', '+', ',' or
    ';', so ordinary IRIs with a query string are not ShExJ IRIREFs. -/
theorem iriref_excludes_query : isIRIREF "http://a.example/s?x=1" = false := by decide +kernel
end AppA

/-! ## Well-formedness (Sec. 2.2) and Shape semActs -/

namespace WF
/-- The valid schemas of 5.7.2 are well-formed ShExJ. -/
example : Sec57.valid1.wf = true ∧ Sec57.valid2.wf = true ∧ Sec5106.sch.wf = true := by
  decide +kernel
/-- "Nested shapes are not permitted to have ids." -/
def nestedId : Schema :=
  schemaOf [shapeE (some (exL "A")) (some (tcE (exI "p") (some (shapeE (some (exL "B")) none))))]
example : nestedId.wf = false := by
  decide +kernel
/-- "every shapeExpr nested in a schema's shapes must have an id" -/
example : (schemaOf [shapeE none none]).wf = false := by decide +kernel
/-- `shapeExprs:[shapeExpr{2,}]` -/
example : (schemaOf [.shapeAnd (some (exL "A")) [shapeE none none]]).wf = false := by decide +kernel

/-- Observation 15: a Shape's own `semActs` (listed in Sec. 5.8 among the places semantic
    actions appear) are never evaluated by matchesShape; only triple expression semActs and
    the schema's startActs (5.7.1) are.  A failing action on a Shape changes nothing. -/
def actX : SemAct := { name := exI "act" }
theorem shape_semActs_inert :
    statuses { exParams with semActsSatisfied := fun l => l.isEmpty } [⟨aN "n", exI "p", aN "o"⟩]
      (schemaOf [.shape (.mk (some (exL "S")) none [] (some (tcE (exI "p"))) [actX] [])]) F
      [(aN "n", .label (exL "S"))] = [.pass] := by decide +kernel
end WF

end Owl2Verify.SemWeb.Full.Shex
