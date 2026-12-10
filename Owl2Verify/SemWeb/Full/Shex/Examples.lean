import Owl2Verify.SemWeb.Full.Shex.Validation

/-!
  Owl2Verify.SemWeb.Full.Shex.Examples

  Part 4 of the ShEx 2.1 translation: validation.
  * general lemmas the text states or relies on (Sec. 5.3.2 And/Or/Not/reference behaviour,
    reflexivity of the structural Shape equality, independence of 5.7.1 from the graph);
  * concrete parameter instances (integers and strings built in; xsd:date and one regular
    expression supplied as clearly labelled example oracles);
  * the document's examples, Sec. 3 through Sec. 5.10, checked with `decide`;
  * the observations (places where the text, read literally, disagrees with its own
    examples), stated as theorems.
-/

namespace Owl2Verify.SemWeb.Full.Shex

/-! ## General lemmas -/

mutual
theorem ShapeExpr.beq_refl : (x : ShapeExpr) → ShapeExpr.beq x x = true
  | .shapeOr i xs => by simp [ShapeExpr.beq, ShapeExpr.beqL_refl xs]
  | .shapeAnd i xs => by simp [ShapeExpr.beq, ShapeExpr.beqL_refl xs]
  | .shapeNot i x => by simp [ShapeExpr.beq, ShapeExpr.beq_refl x]
  | .nodeConstraint _ => by simp [ShapeExpr.beq]
  | .shape s => by simp [ShapeExpr.beq, Shape.beq_refl s]
  | .shapeExternal _ => by simp [ShapeExpr.beq]
  | .ref _ => by simp [ShapeExpr.beq]
theorem ShapeExpr.beqL_refl : (xs : List ShapeExpr) → ShapeExpr.beqL xs xs = true
  | [] => by simp [ShapeExpr.beqL]
  | x :: xs => by simp [ShapeExpr.beqL, ShapeExpr.beq_refl x, ShapeExpr.beqL_refl xs]
theorem ShapeExpr.beqO_refl : (x : Option ShapeExpr) → ShapeExpr.beqO x x = true
  | none => by simp [ShapeExpr.beqO]
  | some x => by simp [ShapeExpr.beqO, ShapeExpr.beq_refl x]
theorem Shape.beq_refl : (s : Shape) → Shape.beq s s = true
  | .mk i c x e s a => by simp [Shape.beq, TripleExpr.beqO_refl e]
theorem TripleExpr.beq_refl : (x : TripleExpr) → TripleExpr.beq x x = true
  | .eachOf i xs mi ma s a => by simp [TripleExpr.beq, TripleExpr.beqL_refl xs]
  | .oneOf i xs mi ma s a => by simp [TripleExpr.beq, TripleExpr.beqL_refl xs]
  | .tripleConstraint i inv p v mi ma s a => by simp [TripleExpr.beq, ShapeExpr.beqO_refl v]
  | .ref _ => by simp [TripleExpr.beq]
theorem TripleExpr.beqL_refl : (xs : List TripleExpr) → TripleExpr.beqL xs xs = true
  | [] => by simp [TripleExpr.beqL]
  | x :: xs => by simp [TripleExpr.beqL, TripleExpr.beq_refl x, TripleExpr.beqL_refl xs]
theorem TripleExpr.beqO_refl : (x : Option TripleExpr) → TripleExpr.beqO x x = true
  | none => by simp [TripleExpr.beqO]
  | some x => by simp [TripleExpr.beqO, TripleExpr.beq_refl x]
end

section SatisfiesLemmas
variable {ν : Type} (P : Params ν) (Sch : Schema) (t : Typing) (f : Nat) (n : Term)

/-- Sec. 5.3.2 "se is a ShapeAnd and for every shape expression se2 in se.shapeExprs,
    satisfies(n, se2, G, Sch, t)" (binary case). -/
theorem satisfies_and (i : Option Label) (a b : ShapeExpr) :
    satisfies P Sch t (f + 1) n (.shapeAnd i [a, b]) =
      (satisfies P Sch t (f + 1) n a && satisfies P Sch t (f + 1) n b) := by
  simp [satisfies, satStep, satStepAnd]

/-- Sec. 5.3.2 ShapeOr (ternary case, as in the text's example). -/
theorem satisfies_or (i : Option Label) (a b c : ShapeExpr) :
    satisfies P Sch t (f + 1) n (.shapeOr i [a, b, c]) =
      (satisfies P Sch t (f + 1) n a || satisfies P Sch t (f + 1) n b ||
        satisfies P Sch t (f + 1) n c) := by
  simp [satisfies, satStep, satStepOr, Bool.or_assoc]

/-- Sec. 5.3.2 ShapeNot is notSatisfies. -/
theorem satisfies_not (i : Option Label) (a : ShapeExpr) :
    satisfies P Sch t (f + 1) n (.shapeNot i a) = notSatisfies P Sch t (f + 1) n a := by
  simp [satisfies, satStep, notSatisfies]

/-- Sec. 5.3.2 a shapeExprRef satisfies iff its definition does (one unit of fuel spent). -/
theorem satisfies_ref (l : Label) (se2 : ShapeExpr) (h : shapeExprWithId Sch l = some se2) :
    satisfies P Sch t (f + 1) n (.ref l) = satisfies P Sch t f n se2 := by
  simp [satisfies, satStep, h]

/-- Sec. 5.3.2 a Shape is satisfied exactly when the pair is in the typing. -/
theorem satisfies_shape (s : Shape) :
    satisfies P Sch t (f + 1) n (.shape s) = inTyping t n s := by
  simp [satisfies, satStep]

/-- The worked consequences listed in Sec. 5.3.2: given satisfies(SE1), satisfies(SE2) and
    notSatisfies(SE3), ShapeAnd [SE1, SE2] and ShapeOr [SE1, SE2, SE3] are satisfied and
    ShapeNot (ShapeOr [SE1, ShapeAnd [SE2, SE3]]) is not. -/
theorem sec532_example (se1 se2 se3 : ShapeExpr)
    (h1 : satisfies P Sch t (f + 1) n se1 = true) (h2 : satisfies P Sch t (f + 1) n se2 = true)
    (_h3 : notSatisfies P Sch t (f + 1) n se3 = true) :
    satisfies P Sch t (f + 1) n (.shapeAnd none [se1, se2]) = true ∧
    satisfies P Sch t (f + 1) n (.shapeOr none [se1, se2, se3]) = true ∧
    notSatisfies P Sch t (f + 1) n
      (.shapeNot none (.shapeOr none [se1, .shapeAnd none [se2, se3]])) = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [satisfies_and]; simp [h1, h2]
  · rw [satisfies_or]; simp [h1]
  · simp only [notSatisfies, satisfies, satStep, satStepOr, satStepAnd] at *
    simp [h1]

end SatisfiesLemmas

/-- Sec. 5.7.1 read literally does not depend on the graph at all (the typing passed to
    satisfies is the ShapeMap itself). -/
theorem conformsLiteral_graph_independent {ν : Type} (P : Params ν) (G G' : Graph)
    (Sch : Schema) (fuel : Nat) (m : FixedShapeMap) :
    conformsLiteral P G Sch fuel m ↔ conformsLiteral P G' Sch fuel m := Iff.rfl

/-- Sec. 5.7.1 read literally is vacuous: if the start actions succeed and every label of the
    ShapeMap names a Shape, every graph conforms. -/
theorem conformsLiteral_vacuous {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema)
    (fuel : Nat) (m : FixedShapeMap) (hacts : P.semActsSatisfied Sch.startActs = true)
    (hshape : ∀ p ∈ m, ∃ s, selectShapeExpr Sch p.2 = some (.shape s)) :
    conformsLiteral P G Sch (fuel + 1) m := by
  refine ⟨hacts, ?_⟩
  intro p hp
  obtain ⟨s, hs⟩ := hshape p hp
  refine ⟨.shape s, hs, ?_⟩
  rw [satisfies_shape]
  simp only [inTyping, List.any_eq_true]
  refine ⟨(p.1, s), ?_, by simp [Shape.beq_refl]⟩
  simp only [typingOfMap, List.mem_filterMap]
  exact ⟨p, hp, by simp [hs]⟩

/-! ## Parameter instances -/

/-- Integer datatypes of XML Schema derived from xsd:integer (and xsd:integer itself). -/
def intDerived : List IRI :=
  ["integer", "nonPositiveInteger", "negativeInteger", "long", "int", "short", "byte",
   "nonNegativeInteger", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
   "positiveInteger"].map (xsdNs ++ ·)

/-- Digits to a natural number. -/
def digitsVal : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind (fun a =>
      if c.isDigit then some (a * 10 + (c.toNat - 48)) else none)) (some 0)

/-- XSD integer lexical space `[+-]?[0-9]+`. -/
def parseIntL : List Char → Option Int
  | '-' :: ds => (digitsVal ds).map (fun v => -(v : Int))
  | '+' :: ds => (digitsVal ds).map (fun v => (v : Int))
  | ds => (digitsVal ds).map (fun v => (v : Int))

/-- Value-space bounds of the integer-derived datatypes. -/
def intInRange (dt : IRI) (v : Int) : Bool :=
  let b (lo hi : Int) := decide (lo ≤ v) && decide (v ≤ hi)
  if dt == xsdNs ++ "byte" then b (-128) 127
  else if dt == xsdNs ++ "short" then b (-32768) 32767
  else if dt == xsdNs ++ "int" then b (-2147483648) 2147483647
  else if dt == xsdNs ++ "long" then b (-9223372036854775808) 9223372036854775807
  else if dt == xsdNs ++ "unsignedByte" then b 0 255
  else if dt == xsdNs ++ "unsignedShort" then b 0 65535
  else if dt == xsdNs ++ "unsignedInt" then b 0 4294967295
  else if dt == xsdNs ++ "unsignedLong" then b 0 18446744073709551615
  else if dt == xsdNs ++ "nonNegativeInteger" then decide (0 ≤ v)
  else if dt == xsdNs ++ "positiveInteger" then decide (0 < v)
  else if dt == xsdNs ++ "nonPositiveInteger" then decide (v ≤ 0)
  else if dt == xsdNs ++ "negativeInteger" then decide (v < 0)
  else true

/-- Numeric value of an integer-typed literal. -/
def intValue : Term → Option Int
  | .literal lex dt _ =>
    if intDerived.contains dt then
      match parseIntL lex.toList with
      | some v => if intInRange dt v then some v else none
      | none => none
    else none
  | _ => none

/-- Number of decimal digits of a natural number (canonical form; 0 has one digit). -/
def numDigits (k : Nat) : Nat := (Nat.toDigits 10 k).length

/-- Built-in lexical checks: integer-derived types, xsd:string, xsd:boolean.  Other datatypes
    are not checked by this instance (they are left to `Params.validLexical`). -/
def baseValidLexical (dt : IRI) (lex : String) : Bool :=
  if intDerived.contains dt then (intValue (.literal lex dt none)).isSome
  else if dt == xsdNs ++ "boolean" then ["true", "false", "1", "0"].contains lex
  else true

/-- The base parameter instance: integers and strings built in, semantic actions succeed,
    ShapeExternal fails, no regular expression matches. -/
def baseParams : Params Int where
  semActsSatisfied _ := true
  external _ _ := false
  regexMatches _ _ _ := false
  testedDatatype d := sparqlOperandDatatypes.contains d
  validLexical := baseValidLexical
  numValue := intValue
  litValue
    | .integer i => some i
    | _ => none
  le a b := decide (a ≤ b)
  lt a b := decide (a < b)
  totalDigits n := (intValue n).map (fun v => numDigits v.natAbs)
  fractionDigits n := (intValue n).map (fun _ => 0)

theorem baseParams_assumptions : baseParams.Assumptions := by
  intro d hd
  simp only [baseParams]
  exact List.elem_eq_true_of_mem hd

/-- Example oracle (extension, Sec. 5.4.3 "ShEx extensions MAY add support for other
    datatypes"): xsd:date lexical form `YYYY-MM-DD` with month 01–12 and day 01–31. -/
def dateLexOk (lex : String) : Bool :=
  match lex.toList with
  | [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] =>
    [y1, y2, y3, y4, m1, m2, d1, d2].all Char.isDigit &&
    (match digitsVal [m1, m2], digitsVal [d1, d2] with
     | some m, some d => decide (1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ 31)
     | _, _ => false)
  | _ => false

/-- Example oracle for the one regular expression of String Facets example 2:
    fn:matches(lex, "genuser[0-9]+", "i") — an unanchored, case-insensitive search for
    "genuser" followed by a digit.  Not a regular-expression engine. -/
def genuserSearch : List Char → Bool
  | [] => false
  | c :: cs =>
    (match (c :: cs).map lowerAscii with
     | 'g' :: 'e' :: 'n' :: 'u' :: 's' :: 'e' :: 'r' :: d :: _ => d.isDigit
     | _ => false) || genuserSearch cs

def exampleRegex (pat : String) (flags : Option String) (lex : String) : Bool :=
  pat == "genuser[0-9]+" && flags == some "i" && genuserSearch lex.toList

/-- The parameters used for the document's examples. -/
def exParams : Params Int :=
  { baseParams with
    testedDatatype := fun d => sparqlOperandDatatypes.contains d || d == xsd_date
    validLexical := fun d lex => if d == xsd_date then dateLexOk lex else baseValidLexical d lex
    regexMatches := exampleRegex }

/-! ## Builders for the examples -/

def exNs : String := "http://schema.example/#"
def instNs : String := "http://inst.example/#"
def foafNs : String := "http://xmlns.com/foaf/0.1/"
/-- `ex:` IRIs. -/
def exI (s : String) : IRI := exNs ++ s
def exL (s : String) : Label := .iri (exI s)
def foaf (s : String) : IRI := foafNs ++ s
/-- `<http://a.example/...>` nodes. -/
def aN (s : String) : Term := .iri ("http://a.example/" ++ s)
def instN (s : String) : Term := .iri (instNs ++ s)

def tcE (p : IRI) (v : Option ShapeExpr := none) (mi ma : Option Int := none)
    (inv : Option Bool := none) (id : Option Label := none) : TripleExpr :=
  .tripleConstraint id inv p v mi ma [] []
def shapeS (id : Option Label) (e : Option TripleExpr) (extra : List IRI := [])
    (closed : Option Bool := none) : Shape := .mk id closed extra e [] []
def shapeE (id : Option Label) (e : Option TripleExpr) (extra : List IRI := [])
    (closed : Option Bool := none) : ShapeExpr := .shape (shapeS id e extra closed)
def ncE (nc : NodeConstraint) : ShapeExpr := .nodeConstraint nc
def eachE (es : List TripleExpr) : TripleExpr := .eachOf none es none none [] []
def oneE (es : List TripleExpr) : TripleExpr := .oneOf none es none none [] []
def schemaOf (ses : List ShapeExpr) : Schema := { shapes := ses }

/-- The pass/fail column of a result ShapeMap. -/
def statuses {ν : Type} (P : Params ν) (G : Graph) (Sch : Schema) (fuel : Nat)
    (ism : FixedShapeMap) : List Status :=
  (validate P G Sch fuel ism).map (·.result)

/-- The fuel used throughout the examples (more than the number of labels plus one). -/
abbrev F : Nat := 6

/-! ## Sec. 3 Terminology example -/

namespace Sec3
def issue1 : Term := instN "Issue1"
def user2 : Term := .bnode "User2"
def t1 : Triple := ⟨issue1, exI "state", .iri (exI "unassigned")⟩
def t2 : Triple := ⟨issue1, exI "reportedBy", user2⟩
def t3 : Triple := ⟨user2, foaf "name", .str "Bob Smith"⟩
def t4 : Triple := ⟨user2, foaf "mbox", .iri "mailto:bob@example.org"⟩
def G : Graph := [t1, t2, t3, t4]
/-- "There are two arcs out of _:User2" -/
example : arcsOut G user2 = [t3, t4] := by decide +kernel
/-- "There is one arc into _:User2" -/
example : arcsIn G user2 = [t2] := by decide +kernel
/-- "There are three arcs in the neighbourhood of _:User2" -/
example : neigh G user2 = [t2, t3, t4] := by decide +kernel
example : predicates G user2 = [exI "reportedBy", foaf "name", foaf "mbox"] := by decide +kernel
example : predicatesOut G user2 = [foaf "name", foaf "mbox"] := by decide +kernel
end Sec3

/-! ## Sec. 5.4 Node constraint examples -/

namespace Sec54
def issue (k : String) : Term := .iri ("http://a.example/issue" ++ k)
def oneTC (label : String) (p : IRI) (nc : NodeConstraint) : Schema :=
  schemaOf [shapeE (some (exL label)) (some (tcE p (some (ncE nc))))]
def ism (label : String) (ns : List Term) : FixedShapeMap := ns.map (fun n => (n, .label (exL label)))

/-- Node Kind example 1 (5.4.2): issue1 pass, issue2 fail (cardinality), issue3 fail. -/
def nkSch := oneTC "IssueShape" (exI "state") { nodeKind := some .iri }
def nkG : Graph := [⟨issue "1", exI "state", .iri (exI "HunkyDory")⟩,
  ⟨issue "2", exI "taste", .iri (exI "GoodEnough")⟩, ⟨issue "3", exI "state", .str "just fine"⟩]
example : statuses exParams nkG nkSch F (ism "IssueShape" [issue "1", issue "2", issue "3"]) =
    [.pass, .fail, .fail] := by decide +kernel

/-- Datatype example 1 (5.4.3): xsd:date (checked only with the example xsd:date oracle). -/
def dt1Sch := oneTC "IssueShape" (exI "submittedOn") { datatype := some xsd_date }
def dt1G : Graph := [⟨issue "1", exI "submittedOn", .typed "2016-07-08" xsd_date⟩,
  ⟨issue "2", exI "submittedOn", .typed "2016-07-08T01:23:45Z" xsd_dateTime⟩,
  ⟨issue "3", exI "submittedOn", .typed "2016-07" xsd_date⟩]
example : statuses exParams dt1G dt1Sch F (ism "IssueShape" [issue "1", issue "2", issue "3"]) =
    [.pass, .fail, .fail] := by decide +kernel

/-- Datatype example 2 (5.4.3): rdf:langString. -/
def dt2Sch := oneTC "IssueShape" "http://www.w3.org/2000/01/rdf-schema#label"
  { datatype := some rdf_langString }
def dt2G : Graph := [⟨issue "3", "http://www.w3.org/2000/01/rdf-schema#label",
    .langStr "emits dense black smoke" "en"⟩,
  ⟨issue "4", "http://www.w3.org/2000/01/rdf-schema#label", .str "unexpected odor"⟩]
example : statuses exParams dt2G dt2Sch F (ism "IssueShape" [issue "3", issue "4"]) =
    [.pass, .fail] := by decide +kernel

/-- String Facets example 1 (5.4.4): MINLENGTH 10. -/
def sf1Sch := oneTC "IssueShape" (exI "submittedBy") { xsFacets := [.minlength 10] }
def sf1G : Graph := [⟨issue "1", exI "submittedBy", .iri "http://a.example/bob"⟩,
  ⟨issue "2", exI "submittedBy", .str "Bob"⟩]
example : lenOf (.iri "http://a.example/bob") = 20 := by decide +kernel
example : statuses exParams sf1G sf1Sch F (ism "IssueShape" [issue "1", issue "2"]) =
    [.pass, .fail] := by decide +kernel

/-- String Facets example 2 (5.4.4): /genuser[0-9]+/i on blank node identifiers. -/
def sf2Sch := oneTC "IssueShape" (exI "submittedBy")
  { xsFacets := [.pattern "genuser[0-9]+" (some "i")] }
def sf2G : Graph := [⟨issue "6", exI "submittedBy", .bnode "genUser218"⟩,
  ⟨issue "7", exI "submittedBy", .bnode "genContact817"⟩]
example : statuses exParams sf2G sf2Sch F (ism "IssueShape" [issue "6", issue "7"]) =
    [.pass, .fail] := by decide +kernel

/-- Numeric Facets example 1 (5.4.5): MININCLUSIVE 1 (`2^^xsd:byte` read as "2"^^xsd:byte). -/
def nf1Sch := oneTC "IssueShape" (exI "confirmations")
  { xsFacets := [.mininclusive (.integer 1)] }
def nf1G : Graph := [⟨issue "1", exI "confirmations", .typed "1" xsd_integer⟩,
  ⟨issue "2", exI "confirmations", .typed "2" xsd_byte⟩,
  ⟨issue "3", exI "confirmations", .typed "0" xsd_integer⟩,
  ⟨issue "4", exI "confirmations", .typed "ii" (exI "romanNumeral")⟩]
example : statuses exParams nf1G nf1Sch F
    (ism "IssueShape" [issue "1", issue "2", issue "3", issue "4"]) =
    [.pass, .pass, .fail, .fail] := by decide +kernel

/-- Values Constraint example 1 (5.4.6). -/
def v1Sch := oneTC "NoActionIssueShape" (exI "state")
  { values := some [.objectValue (.iri (exI "Resolved")), .objectValue (.iri (exI "Rejected"))] }
def v1G : Graph := [⟨issue "1", exI "state", .iri (exI "Resolved")⟩,
  ⟨issue "2", exI "state", .iri (exI "Unresolved")⟩]
example : statuses exParams v1G v1Sch F (ism "NoActionIssueShape" [issue "1", issue "2"]) =
    [.pass, .fail] := by decide +kernel

/-- Values Constraint example 2 (5.4.6): "N/A", an IRI stem, and a stem range with two stem
    exclusions. -/
def v2Values : List ValueSetValue :=
  [.objectValue (.literal { value := "N/A" }), .iriStem "mailto:engineering-",
   .iriStemRange (.stem "mailto:sales-") [.stem "mailto:sales-contacts", .stem "mailto:sales-interns"]]
def v2Sch := oneTC "EmployeeShape" (foaf "mbox") { values := some v2Values }
def v2G : Graph := [⟨issue "3", foaf "mbox", .str "N/A"⟩,
  ⟨issue "4", foaf "mbox", .iri "mailto:engineering-2112@a.example"⟩,
  ⟨issue "5", foaf "mbox", .iri "mailto:sales-835@a.example"⟩,
  ⟨issue "6", foaf "mbox", .str "missing"⟩,
  ⟨issue "7", foaf "mbox", .iri "mailto:sales-contacts-999@a.example"⟩]
example : statuses exParams v2G v2Sch F
    (ism "EmployeeShape" [issue "3", issue "4", issue "5", issue "6", issue "7"]) =
    [.pass, .pass, .pass, .fail, .fail] := by decide +kernel

/-- Values Constraint example 3 (5.4.6): a wildcard stem range; the literal 123 passes. -/
def v3Sch := oneTC "EmployeeShape" (foaf "mbox")
  { values := some [.iriStemRange .wildcard [.stem "mailto:engineering-", .stem "mailto:sales-"]] }
def v3G : Graph := [⟨issue "8", foaf "mbox", .typed "123" xsd_integer⟩,
  ⟨issue "9", foaf "mbox", .iri "mailto:core-engineering-2112@a.example"⟩,
  ⟨issue "10", foaf "mbox", .iri "mailto:engineering-2112@a.example"⟩]
example : statuses exParams v3G v3Sch F (ism "EmployeeShape" [issue "8", issue "9", issue "10"]) =
    [.pass, .pass, .fail] := by decide +kernel

/-- Language tags and stems (5.4.6, RFC 4647 basic filtering). -/
example : valueSetValueMatches (.langStr "chat" "en-US") (.languageStem "en") = true := by decide +kernel
example : valueSetValueMatches (.langStr "chat" "eng") (.languageStem "en") = false := by decide +kernel
example : valueSetValueMatches (.langStr "chat" "fr") (.languageStemRange .wildcard [.value "en"]) = true := by decide +kernel
example : valueSetValueMatches (.langStr "chat" "en") (.languageStemRange .wildcard [.value "en"]) = false := by decide +kernel
example : valueSetValueMatches (.langStr "chat" "en") (.language "en") = true := by decide +kernel
example : valueSetValueMatches (.str "chat") (.literalStemRange (.stem "ch") [.value "chat"]) = false := by decide +kernel
example : valueSetValueMatches (.str "chit") (.literalStemRange (.stem "ch") [.value "chat"]) = true := by decide +kernel

/-- Numeric totaldigits / fractiondigits on integers (intended reading). -/
example : numericFacetSatisfies baseParams (.typed "123" xsd_integer) (.totaldigits 3) = true := by decide +kernel
example : numericFacetSatisfies baseParams (.typed "1234" xsd_integer) (.totaldigits 3) = false := by decide +kernel
example : numericFacetSatisfies baseParams (.typed "1234" xsd_integer) (.fractiondigits 0) = true := by decide +kernel
/-- "totaldigits and fractiondigits constraints on values not derived from xsd:decimal fail" -/
example : numericFacetSatisfies baseParams (.str "12") (.totaldigits 5) = false := by decide +kernel
/-- Range of derived integer types: 300 is not an xsd:byte, so a byte-typed "300" fails a
    datatype constraint xsd:byte. -/
example : datatypeSatisfies baseParams (.typed "300" xsd_byte) xsd_byte = false := by decide +kernel

end Sec54

end Owl2Verify.SemWeb.Full.Shex
