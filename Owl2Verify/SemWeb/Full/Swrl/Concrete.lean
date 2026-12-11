import Owl2Verify.SemWeb.Full.Swrl.Core

/-!
  Owl2Verify.SemWeb.Full.Swrl.Concrete
  Complete Lean translation, part 3 of 3, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Section 5 (XML concrete syntax), Section 6 (RDF concrete syntax) and the
  examples of Sections 5.1 and 6.1, as DATA TYPES only (with the evident
  translation to the abstract syntax of Section 2, which the specification
  describes only through its examples).  The element and property names are
  those of the text, of swrlx.xsd, swrl.owl and swrl.rdf (all linked from the
  text and saved with the sources).  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-! ## 5 XML concrete syntax -/

/-- Section 5: `owlx:description`, `owlx:datarange` and `owlx:DataValue` come
  from the OWL XML Presentation Syntax [OWL XML], which is another
  specification.  They are taken in their abstract-syntax form (PARAMETER:
  delegated). -/
abbrev XDescription := Description
/-- `owlx:datarange` (delegated, see `XDescription`). -/
abbrev XDataRange := DataRange
/-- `owlx:DataValue` (delegated, see `XDescription`): the element with its
  optional `owlx:datatype` attribute and its text. -/
abbrev XDataValue := DataLiteral

/-- `swrlx:iObject`: `( owlx:Individual[ID] | ruleml:var[ID] )`. -/
inductive XIObject where
  | individual (name : String)
  | var (name : String)
  deriving DecidableEq, Repr

/-- `swrlx:dObject`: `( owlx:DataValue | ruleml:var[ID] )`. -/
inductive XDObject where
  | dataValue (v : XDataValue)
  | var (name : String)
  deriving DecidableEq, Repr

/-- Model group `swrlx:atom`:
  `(swrlx:classAtom | swrlx:datarangeAtom | swrlx:individualPropertyAtom |
    swrlx:datavaluedPropertyAtom | swrlx:sameIndividualAtom |
    swrlx:differentIndividualsAtom | swrlx:builtinAtom)`.
  `classAtom`: `( owlx:description, swrlx:iObject )`; `datarangeAtom`:
  `( owlx:datarange, swrlx:dObject )`; `individualPropertyAtom` has the
  attribute `swrlx:property` and `( swrlx:iObject, swrlx:iObject )`;
  `datavaluedPropertyAtom`: attribute and `( swrlx:iObject, swrlx:dObject )`;
  `sameIndividualAtom`, `differentIndividualsAtom`: `( swrlx:iObject* )`;
  `builtinAtom`: attribute `swrlx:builtin` and `( swrlx:dObject* )`. -/
inductive XAtom where
  | classAtom (d : XDescription) (x : XIObject)
  | datarangeAtom (r : XDataRange) (z : XDObject)
  | individualPropertyAtom (property : String) (x y : XIObject)
  | datavaluedPropertyAtom (property : String) (x : XIObject) (z : XDObject)
  | sameIndividualAtom (xs : List XIObject)
  | differentIndividualsAtom (xs : List XIObject)
  | builtinAtom (builtin : String) (args : List XDObject)
  deriving Repr

/-- `owlx:Annotation` (content is not interpreted). -/
abbrev XAnnotation := Annotation

/-- `element ruleml:imp[axiom]`: `( _rlab?, owlx:Annotation*, _body, _head )`,
  where `_rlab` has the required attribute `ruleml:href`, and `_body`, `_head`
  are `( swrlx:atom* )`. -/
structure XImp where
  rlab : Option String
  annotations : List XAnnotation
  body : List XAtom
  head : List XAtom
  deriving Repr

/-- The children of `swrlx:Ontology`:
  `( owlx:VersionInfo | ... | owlx:Annotation | owlx:Class[axiom] | ... |
     owlx:Individual[axiom] | ... | ruleml:imp[axiom] | ruleml:var[axiom] )*`.
  `var` is `ruleml:var[axiom]` (a variable declaration `<ruleml:var>xsd:string</ruleml:var>`),
  `imp` is `ruleml:imp[axiom]`.  The OWL XML elements are carried by their
  abstract-syntax meaning (`owlx`, delegated to [OWL XML]) or, for the header
  elements (`owlx:VersionInfo`, `owlx:PriorVersion`,
  `owlx:BackwardCompatibleWith`, `owlx:IncompatibleWith`, `owlx:Imports`,
  `owlx:Annotation`, declarations), as opaque `header` data. -/
inductive XOntologyItem where
  | header (element : String) (content : String)
  | owlx (a : OwlAxiom)
  | owlxAxioms (as : List OwlAxiom)
  | imp (i : XImp)
  | var (name : String)
  deriving Repr

/-- `element Ontology`: `<swrlx:Ontology swrlx:name = xsd:anyURI>`. -/
structure XOntology where
  name : Option String
  items : List XOntologyItem
  deriving Repr

/-- Translation of an XML i-object to the abstract syntax: `ruleml:var` in an
  `iObject` position is an `I-variable`, `owlx:Individual` an individual ID. -/
def XIObject.toIObject : XIObject → IObject
  | .individual n => .indiv n
  | .var n => .var ⟨n⟩

/-- Translation of an XML d-object: `ruleml:var` in a `dObject` position is a
  `D-variable`. -/
def XDObject.toDObject : XDObject → DObject
  | .dataValue v => .lit v
  | .var n => .var ⟨n⟩

/-- All unordered pairs `(x_i, x_j)` with `i < j`. -/
def pairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ pairs xs

/-- Consecutive pairs `(x_1,x_2), (x_2,x_3), ...`. -/
def consecutive : List α → List (α × α)
  | x :: y :: rest => (x, y) :: consecutive (y :: rest)
  | _ => []

/-- Translation of an XML atom to atoms of the abstract syntax.  The abstract
  syntax has binary `sameAs`/`differentFrom` only, while `sameIndividualAtom`
  and `differentIndividualsAtom` have `( swrlx:iObject* )`: a chain of
  `sameAs`, resp. all pairs of `differentFrom` (the OWL meaning of
  `SameIndividual`/`DifferentIndividuals`).  An atom with one argument is
  trivially true and is rendered by `owl:Thing(x)`; with no argument there is
  no atom (`none`; see Observations). -/
def XAtom.toAtoms : XAtom → Option (List Atom)
  | .classAtom d x => some [.description d x.toIObject]
  | .datarangeAtom r z => some [.dataRange r z.toDObject]
  | .individualPropertyAtom p x y =>
      some [.individualvaluedProperty p x.toIObject y.toIObject]
  | .datavaluedPropertyAtom p x z => some [.datavaluedProperty p x.toIObject z.toDObject]
  | .sameIndividualAtom xs =>
      match xs.map XIObject.toIObject with
      | [] => none
      | [x] => some [.description (.named owlThing) x]
      | l => some ((consecutive l).map (fun (a, b) => .sameAs a b))
  | .differentIndividualsAtom xs =>
      match xs.map XIObject.toIObject with
      | [] => none
      | [x] => some [.description (.named owlThing) x]
      | l => some ((pairs l).map (fun (a, b) => .differentFrom a b))
  | .builtinAtom r args => some [.builtIn r (args.map XDObject.toDObject)]

/-- Translation of a list of XML atoms (`_body` or `_head`). -/
def XAtom.listToAtoms (as : List XAtom) : Option (List Atom) :=
  (as.mapM XAtom.toAtoms).map (fun l => l.foldr (· ++ ·) [])

/-- Translation of `ruleml:imp` to the abstract syntax
  `Implies([ URIreference ] { annotation } antecedent consequent)`. -/
def XImp.toRule (i : XImp) : Option Rule := do
  let a ← XAtom.listToAtoms i.body
  let c ← XAtom.listToAtoms i.head
  pure ⟨i.rlab, i.annotations, a, c⟩

/-- The rules of an XML ontology, in order (`var` axioms and OWL elements
  have no counterpart as rules). -/
def XOntology.rules (o : XOntology) : List (Option Rule) :=
  o.items.filterMap (fun | .imp i => some i.toRule | _ => none)

/-! ### 5.1 Rule examples in XML concrete syntax -/

private def xv (n : String) : XIObject := .var n
private def xd (n : String) : XDObject := .var n

/-- Example 5-1: `<ruleml:var>x1</ruleml:var>`. -/
def ex5_1 : XOntologyItem := .var "x1"

/-- Example 5-2 (first class atom): `Person(x1)`. -/
def ex5_2a : XAtom := .classAtom (.named "Person") (xv "x1")
/-- Example 5-2 (second class atom): Person and (hasParent some Physician), x2. -/
def ex5_2b : XAtom :=
  .classAtom (.intersectionOf [.named "Person", .objSomeValuesFrom "hasParent" (.named "Physician")])
    (xv "x2")

/-- Example 5-3: `xsd:int(x1)` and `oneOf(5, 10)(x2)`. -/
def ex5_3a : XAtom := .datarangeAtom (.datatype (xsdNS ++ "int")) (xd "x1")
def ex5_3b : XAtom :=
  .datarangeAtom (.oneOf [.typed "5" (xsdNS ++ "int"), .typed "10" (xsdNS ++ "int")]) (xd "x2")

/-- Example 5-4: `hasParent(x1, John)` and `grade(x1, 4)`. -/
def ex5_4a : XAtom := .individualPropertyAtom "hasParent" (xv "x1") (.individual "John")
def ex5_4b : XAtom :=
  .datavaluedPropertyAtom "grade" (xv "x1") (.dataValue (.typed "4" (xsdNS ++ "int")))

/-- Example 5-5: `sameIndividualAtom` over x1, x2, Clinton, Bill_Clinton. -/
def ex5_5 : XAtom :=
  .sameIndividualAtom [xv "x1", xv "x2", .individual "Clinton", .individual "Bill_Clinton"]

/-- Example 5.1-1. -/
def ex5_1_1 : XImp where
  rlab := some "#example1"
  annotations := []
  body := [.individualPropertyAtom "hasParent" (xv "x1") (xv "x2"),
           .individualPropertyAtom "hasBrother" (xv "x2") (xv "x3")]
  head := [.individualPropertyAtom "hasUncle" (xv "x1") (xv "x3")]

/-- Example 5.1-2. -/
def ex5_1_2 : XImp where
  rlab := some "#example2"
  annotations := []
  body := [.individualPropertyAtom "hasParent" (xv "x1") (xv "x2"),
           .individualPropertyAtom "hasSibling" (xv "x2") (xv "x3"),
           .individualPropertyAtom "hasSex" (xv "x3") (.individual "#male")]
  head := [.individualPropertyAtom "hasUncle" (xv "x1") (xv "x3")]

/-- Example 5.1-3 (the entities `&ulan;`, `&aat;`, `&aatulan;`, `&vra;` are
  written as prefixes `ulan:`, ...; the abbreviation is not expanded). -/
def ex5_1_3 : XImp where
  rlab := none
  annotations := []
  body := [.classAtom (.named "ulan:Artist") (xv "x"),
           .classAtom (.named "aat:Style") (xv "y"),
           .individualPropertyAtom "aatulan:artistStyle" (xv "x") (xv "y"),
           .individualPropertyAtom "vra:creator" (xv "x") (xv "z")]
  head := [.individualPropertyAtom "vra:style/period" (xv "z") (xv "y")]

/-- Example 5.1-4, first rule: same-location locations have the same latitude
  and longitude. -/
def ex5_1_4a : XImp where
  rlab := none
  annotations := []
  body := [.classAtom (.named "map:Location") (xv "maploc"),
           .individualPropertyAtom "sameLocation" (xv "loc") (xv "maploc"),
           .datavaluedPropertyAtom "latitude" (xv "loc") (xd "lat"),
           .datavaluedPropertyAtom "longitude" (xv "loc") (xd "lon")]
  head := [.datavaluedPropertyAtom "map:latitude" (xv "maploc") (xd "lat"),
           .datavaluedPropertyAtom "map:longitude" (xv "maploc") (xd "lon")]

/-- The class description in the head of the second rule of Example 5.1-4 and
  of Example 6.1-3: `sameLocation some (map:Location and (map:isLocationOf some
  (map:Point and (map:isObjectOf some oneOf(#layer)))))`. -/
def airportHeadDescription : Description :=
  .objSomeValuesFrom "sameLocation"
    (.intersectionOf [.named "map:Location",
      .objSomeValuesFrom "map:isLocationOf"
        (.intersectionOf [.named "map:Point",
          .objSomeValuesFrom "map:isObjectOf" (.oneOf ["#layer"])])])

/-- Example 5.1-4, second rule (an airport has a location that is the
  sameLocation of some map location of a map point on the layer). -/
def ex5_1_4b : XImp where
  rlab := none
  annotations := []
  body := [.classAtom (.named "airport-ont:Airport") (xv "airport"),
           .individualPropertyAtom "location" (xv "airport") (xv "loc"),
           .datavaluedPropertyAtom "latitude" (xv "loc") (xd "lat"),
           .datavaluedPropertyAtom "longitude" (xv "loc") (xd "lon")]
  head := [.classAtom airportHeadDescription (xv "loc")]

/-- Example 5.1-4, third rule (underlying object and label of the map point). -/
def ex5_1_4c : XImp where
  rlab := none
  annotations := []
  body := [.classAtom (.named "airport-ont:Airport") (xv "airport"),
           .individualPropertyAtom "location" (xv "airport") (xv "loc"),
           .individualPropertyAtom "sameLocation" (xv "loc") (xv "maploc"),
           .individualPropertyAtom "map:location" (xv "point") (xv "maploc"),
           .datavaluedPropertyAtom "airport-ont:name" (xv "airport") (xd "name")]
  head := [.individualPropertyAtom "map:underlyingObject" (xv "point") (xv "airport"),
           .datavaluedPropertyAtom "map:label" (xv "point") (xd "name")]

/-- Example 5.1-5 (unit conversion; the built-in atom is in the HEAD). -/
def ex5_1_5 : XImp where
  rlab := some "#convertLength"
  annotations := [⟨"owlx:Documentation", "ex2:lengthInInches = ex1:lengthInFeet * 12"⟩]
  body := [.datavaluedPropertyAtom "ex1:#lengthInFeet" (xv "instance") (xd "feet")]
  head := [.builtinAtom Builtin.multiply.uri
             [xd "inches", xd "feet", .dataValue (.typed "12" (xsdNS ++ "#int"))],
           .datavaluedPropertyAtom "ex2:#lengthInInches" (xv "instance") (xd "inches")]

/-- Example 5.1-6 (gold customers get a discount). -/
def ex5_1_6 : XImp where
  rlab := some "#goldDiscount"
  annotations := [⟨"owlx:Documentation", "Gold customers get a 10% discount on purchases of $500 or more"⟩]
  body := [.individualPropertyAtom "ex:#hasStatus" (xv "customer") (.individual "ex:#gold"),
           .datavaluedPropertyAtom "ex:#hasTotalPurchase" (xv "customer") (xd "total"),
           .builtinAtom Builtin.greaterThanOrEqual.uri
             [xd "total", .dataValue (.typed "500" (xsdNS ++ "int"))]]
  head := [.datavaluedPropertyAtom "ex:#hasDiscount" (xv "customer")
             (.dataValue (.typed "10" (xsdNS ++ "int")))]

/-- Example 5.1-1 translates to Example 4.1-1 (the XML rule only adds the
  name `#example1`). -/
theorem ex5_1_1_is_4_1_1 : ex5_1_1.toRule = some { ex4_1_1 with name := some "#example1" } := rfl

/-- Example 5-5: the n-ary `sameIndividualAtom` becomes a chain of `sameAs`. -/
example : ex5_5.toAtoms = some
    [.sameAs (.var ⟨"x1"⟩) (.var ⟨"x2"⟩), .sameAs (.var ⟨"x2"⟩) (.indiv "Clinton"),
     .sameAs (.indiv "Clinton") (.indiv "Bill_Clinton")] := rfl

/-- All of the translated XML example rules exist. -/
theorem xml_examples_translate :
    (ex5_1_1.toRule.isSome && ex5_1_2.toRule.isSome && ex5_1_3.toRule.isSome &&
     ex5_1_4a.toRule.isSome && ex5_1_4b.toRule.isSome && ex5_1_4c.toRule.isSome &&
     ex5_1_5.toRule.isSome && ex5_1_6.toRule.isSome) = true := rfl

/-- Example 5.1-5 violates the safety condition of Section 2.1 ("only variables
  that occur in the antecedent of a rule may occur in the consequent"): the
  variable `inches` occurs only in the consequent. -/
theorem ex5_1_5_not_safe : ∃ r, ex5_1_5.toRule = some r ∧ ¬ r.Safe :=
  ⟨_, rfl, by decide⟩

/-- Examples 5.1-1 to 5.1-4 and 5.1-6 are safe. -/
theorem xml_examples_safe : ∀ i ∈ [ex5_1_1, ex5_1_2, ex5_1_3, ex5_1_4a, ex5_1_4b, ex5_1_4c, ex5_1_6],
    ∃ r, i.toRule = some r ∧ r.Safe := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact ⟨_, rfl, by decide⟩

/-- Examples 4.1-3 (abstract syntax) and 5.1-3 (XML) are given as the same rule
  in the text, but they are different rules: the abstract-syntax version has
  `creator(z, x)` and the XML version `creator(x, z)` (Observations). -/
theorem ex4_1_3_ne_5_1_3 : ∃ r, ex5_1_3.toRule = some r ∧
    ex4_1_3.antecedent.getLast? ≠ r.antecedent.getLast? := by
  refine ⟨_, rfl, ?_⟩
  intro h
  simp [ex4_1_3, iv, XAtom.toAtoms, XIObject.toIObject, ex5_1_3, XImp.toRule,
    XAtom.listToAtoms] at h

/-! ## 6 RDF concrete syntax -/

/-- Section 6, `swrl.owl`: an argument that "can be a Literal or Resource"
  (`swrl:argument2`, `swrl:arguments` list members). -/
inductive RdfArg where
  | resource (uri : String)
  | literal (l : DataLiteral)
  deriving DecidableEq, Repr

/-- The atom classes of `swrl.owl` (`swrl:ClassAtom` with `swrl:classPredicate`
  and `swrl:argument1`; `swrl:DataRangeAtom` with `swrl:dataRange` and
  `swrl:argument1`; `swrl:IndividualPropertyAtom` and
  `swrl:DatavaluedPropertyAtom` with `swrl:propertyPredicate`, `swrl:argument1`,
  `swrl:argument2`; `swrl:SameIndividualAtom`, `swrl:DifferentIndividualsAtom`
  with `swrl:argument1`, `swrl:argument2`; `swrl:BuiltinAtom` with
  `swrl:builtin` and the list `swrl:arguments`).  The class expression of
  `classPredicate` is the OWL RDF/XML syntax (delegated), taken in
  abstract-syntax form. -/
inductive RdfAtom where
  | classAtom (classPredicate : Description) (argument1 : String)
  | dataRangeAtom (dataRange : DataRange) (argument1 : RdfArg)
  | individualPropertyAtom (propertyPredicate : String) (argument1 argument2 : String)
  | datavaluedPropertyAtom (propertyPredicate : String) (argument1 : String) (argument2 : RdfArg)
  | sameIndividualAtom (argument1 argument2 : String)
  | differentIndividualsAtom (argument1 argument2 : String)
  | builtinAtom (builtin : String) (arguments : List RdfArg)
  deriving Repr

/-- `ruleml:Imp` (`swrl:Imp` in `swrl.owl`): `ruleml:body` and `ruleml:head`
  are RDF collections of atoms (`rdf:parseType="Collection"`; `swrl:AtomList`). -/
structure RdfImp where
  body : List RdfAtom
  head : List RdfAtom
  deriving Repr

/-- An RDF document of the examples: the `swrl:Variable` declarations (by
  resource URI) and the rules. -/
structure RdfDocument where
  variables : List String
  imps : List RdfImp
  deriving Repr

/-- The name of a variable resource `#x1` is `x1` (the `rdf:ID` of the
  `swrl:Variable`). -/
def varName (u : String) : String :=
  String.ofList (match u.toList with | '#' :: r => r | l => l)

/-- An argument resource is an i-variable if declared as `swrl:Variable`,
  otherwise an individual. -/
def RdfDocument.iobj (d : RdfDocument) (u : String) : IObject :=
  if u ∈ d.variables then .var ⟨varName u⟩ else .indiv u

/-- A data argument is a d-variable (a declared variable resource) or a
  literal; a non-variable resource is not a data value (`none`). -/
def RdfDocument.dobj (d : RdfDocument) : RdfArg → Option DObject
  | .literal l => some (.lit l)
  | .resource u => if u ∈ d.variables then some (.var ⟨varName u⟩) else none

/-- Translation of an RDF atom to the abstract syntax. -/
def RdfDocument.atom (d : RdfDocument) : RdfAtom → Option Atom
  | .classAtom c a => some (.description c (d.iobj a))
  | .dataRangeAtom r a => (d.dobj a).map (.dataRange r)
  | .individualPropertyAtom p a b => some (.individualvaluedProperty p (d.iobj a) (d.iobj b))
  | .datavaluedPropertyAtom p a b => (d.dobj b).map (.datavaluedProperty p (d.iobj a))
  | .sameIndividualAtom a b => some (.sameAs (d.iobj a) (d.iobj b))
  | .differentIndividualsAtom a b => some (.differentFrom (d.iobj a) (d.iobj b))
  | .builtinAtom r args => (args.mapM d.dobj).map (.builtIn r)

/-- Translation of `ruleml:Imp` to a rule (no name, no annotations in the RDF
  examples). -/
def RdfDocument.rule (d : RdfDocument) (i : RdfImp) : Option Rule := do
  let a ← i.body.mapM d.atom
  let c ← i.head.mapM d.atom
  pure ⟨none, [], a, c⟩

/-! ### 6.1 Rule examples in RDF concrete syntax -/

/-- Example 6.1-1 (a repetition of Example 5.1-2; the entity `&eg;` is taken to
  be empty). -/
def ex6_1_1 : RdfDocument where
  variables := ["#x1", "#x2", "#x3"]
  imps := [{ body := [.individualPropertyAtom "hasParent" "#x1" "#x2",
                      .individualPropertyAtom "hasSibling" "#x2" "#x3",
                      .individualPropertyAtom "hasSex" "#x3" "#male"],
             head := [.individualPropertyAtom "hasUncle" "#x1" "#x3"] }]

/-- Example 6.1-2 (a repetition of Example 5.1-3). -/
def ex6_1_2 : RdfDocument where
  variables := ["#x", "#y", "#z"]
  imps := [{ body := [.classAtom (.named "ulan:Artist") "#x",
                      .classAtom (.named "aat:Style") "#y",
                      .individualPropertyAtom "aatulan:artistStyle" "#x" "#y",
                      .individualPropertyAtom "vra:creator" "#x" "#z"],
             head := [.individualPropertyAtom "vra:style/period" "#z" "#y"] }]

/-- Example 6.1-3 (the complex rule of Example 5.1-4). -/
def ex6_1_3 : RdfDocument where
  variables := ["#airport", "#loc", "#name", "#lat", "#lon"]
  imps := [{ body := [.classAtom (.named "airport-ont:Airport") "#airport",
                      .individualPropertyAtom "#location" "#airport" "#loc",
                      .datavaluedPropertyAtom "#latitude" "#loc" (.resource "#lat"),
                      .datavaluedPropertyAtom "#longitude" "#loc" (.resource "#lon")],
             head := [.classAtom airportHeadDescription "#airport"] }]

/-- Example 6.1-1 is Example 5.1-2 (up to the rule name). -/
theorem ex6_1_1_is_5_1_2 :
    (ex5_1_2.toRule).map (fun r => (r.antecedent, r.consequent)) =
    (ex6_1_1.imps.head?.bind ex6_1_1.rule).map (fun r => (r.antecedent, r.consequent)) := rfl

/-- Example 6.1-2 is Example 5.1-3 (up to the rule name). -/
theorem ex6_1_2_is_5_1_3 :
    (ex5_1_3.toRule).map (fun r => (r.antecedent, r.consequent)) =
    (ex6_1_2.imps.head?.bind ex6_1_2.rule).map (fun r => (r.antecedent, r.consequent)) := rfl

/-- Example 6.1-3 is announced as "a repetition of the complex rule from
  Example 5.1-4", but its head applies the description to `#airport`, while the
  XML rule (the second rule of Example 5.1-4) applies it to `loc`: the two
  rules have different consequents (Observations). -/
theorem ex6_1_3_ne_5_1_4b :
    ∃ r r', ex5_1_4b.toRule = some r ∧ ex6_1_3.imps.head?.bind ex6_1_3.rule = some r' ∧
      r.consequent.map Atom.ivars ≠ r'.consequent.map Atom.ivars := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  decide

/-! ### Built-in atoms of the examples, semantically -/

/-- A model whose resources are the integers, whose literals denote their
  integer values (`standardLex`) and whose datatype map is the canonical one
  for the Section 8 built-ins. -/
@[reducible] def intModel (E : External) : Interp where
  R := Int
  LV := fun _ => True
  EC := fun _ _ => True
  ER := fun _ _ _ => False
  L := fun l => match standardLex l with | some (.int n) => n | _ => 0
  S := fun _ => 0
  D := swrlbMap E (fun n => some (Value.int n))

/-- The literal `"500"^^xsd:int` denotes the integer 500. -/
theorem lit500 : standardLex (.typed "500" (xsdNS ++ "int")) = some (.int 500) := by rfl

/-- Equality of integer values. -/
theorem Value.int_beq (a b : Int) : (Value.int a == Value.int b) = decide (a = b) := by
  show Value.beq _ _ = _
  simp only [Value.beq]
  cases h : decide (a = b) <;> simp_all

/-- In `intModel` the built-in atom of Example 5.1-6,
  `swrlb:greaterThanOrEqual(?total, 500)`, holds under a binding iff
  `500 ≤ total`. -/
theorem intModel_discount_atom (E : External) (B : Binding (intModel E)) :
    B.SatAtom (.builtIn Builtin.greaterThanOrEqual.uri
        [dv "total", .lit (.typed "500" (xsdNS ++ "int"))]) ↔ 500 ≤ B.dvar ⟨"total"⟩ := by
  have hI : (intModel E).ImplementsSwrlb E (fun n => some (Value.int n)) :=
    swrlbMap_implements _ E _ rfl
  rw [Binding.satAtom_builtIn_swrlb B E _ hI]
  have key : ∀ a : Int, builtinRel E .greaterThanOrEqual [.int a, .int 500] ↔ 500 ≤ a := by
    intro a
    simp [builtinRel, builtinConcrete, builtinCoreO_ge_int]
  simp [Binding.L, dv, lit500, key]

end Owl2Verify.SemWeb.Full.Swrl
