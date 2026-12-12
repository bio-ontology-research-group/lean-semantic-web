import Owl2Verify.SemWeb.Full.Swrl.Concrete

/-!
  Owl2Verify.SemWeb.Full.Swrl.RdfSyntax
  Complete Lean translation (completion pass), part 5, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Section 6 (RDF concrete syntax) at the level of RDF graphs: the vocabulary of
  `swrl.owl` (the OWL ontology linked from Section 6: every class, property and
  restriction), a reader that turns a graph into the rules it describes (the
  translation to the abstract syntax, which the text does not state), and the
  examples 6.1-1 to 6.1-3 written as the RDF graphs that the RDF/XML of the text
  denotes (`rdf:parseType="Collection"` is expanded to `rdf:first`/`rdf:rest`).
  RDF/XML parsing itself, the XSLT of the OWL XML Presentation Syntax and the full
  OWL RDF mapping of class expressions are other specifications; the class
  expressions the examples need are read here.  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-! ## RDF graphs -/

/-- A node of an RDF graph (RDF Concepts): a URI reference, a blank node, a literal. -/
inductive RTerm where
  | uri (u : String)
  | blank (b : String)
  | lit (l : DataLiteral)
  deriving DecidableEq, Repr

/-- An RDF triple; the predicate is always a URI reference. -/
structure Triple where
  s : RTerm
  p : String
  o : RTerm
  deriving DecidableEq, Repr

/-- An RDF graph, as a list of triples (the order is only used to list subjects
  in document order). -/
abbrev Graph := List Triple

/-- The namespaces of the vocabulary used by Section 6 (`swrl.owl`: the entity `ruleml`
  is bound to the swrl namespace there, so `ruleml:Imp` is `swrl:Imp`; Observations). -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
def owlNS : String := "http://www.w3.org/2002/07/owl#"
def swrlNS : String := "http://www.w3.org/2003/11/swrl#"

/-- Section 2, the namespace table ("Namespace name | Namespace"): the four prefixes the
  document uses, with the namespace names this module defines for them. -/
def section2Namespaces : List (String × String) :=
  [("rdf", rdfNS), ("rdfs", rdfsNS), ("xsd", xsdNS), ("owl", owlNS)]

/-- The table of Section 2, transcribed from the document. -/
example : section2Namespaces =
    [("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"),
     ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
     ("xsd", "http://www.w3.org/2001/XMLSchema#"),
     ("owl", "http://www.w3.org/2002/07/owl#")] := by decide

/-- `owl:Thing` (used by the semantics, `Core.lean`) is in the owl namespace of the table. -/
example : owlThing = owlNS ++ "Thing" := by decide

def rdfType : String := rdfNS ++ "type"
def rdfFirst : String := rdfNS ++ "first"
def rdfRest : String := rdfNS ++ "rest"
def rdfNil : String := rdfNS ++ "nil"
def rdfList : String := rdfNS ++ "List"

/-! ## `swrl.owl` as data -/

/-- A restriction of `swrl.owl`: `owl:onProperty` with `owl:allValuesFrom`,
  `owl:cardinality` or `owl:maxCardinality`. -/
structure RdfRestriction where
  onProperty : String
  allValuesFrom : Option String
  cardinality : Option Nat
  maxCardinality : Option Nat
  deriving Repr

/-- A class of `swrl.owl`: its name, its `rdfs:subClassOf` named superclasses and its
  restrictions. -/
structure RdfClassDecl where
  name : String
  superClasses : List String
  restrictions : List RdfRestriction
  deriving Repr

private def allv (p c : String) : RdfRestriction := ⟨p, some c, none, none⟩
private def card1 (p : String) : RdfRestriction := ⟨p, none, some 1, none⟩
private def max1 (p : String) : RdfRestriction := ⟨p, none, none, some 1⟩

/-- The classes of `swrl.owl` (Section 6, linked file), in the order of the file:
  `Imp`, `Variable`, `Atom`, `AtomList`, `ClassAtom`, `IndividualPropertyAtom`,
  `DatavaluedPropertyAtom`, `SameIndividualAtom`, `DifferentIndividualsAtom`,
  `BuiltinAtom`, `Builtin`, `DataRangeAtom`, with all their restrictions. -/
def swrlOwlClasses : List RdfClassDecl :=
  [ ⟨swrlNS ++ "Imp", [],
      [allv (swrlNS ++ "head") (swrlNS ++ "AtomList"), max1 (swrlNS ++ "head"),
       allv (swrlNS ++ "body") (swrlNS ++ "AtomList"), max1 (swrlNS ++ "body")]⟩,
    ⟨swrlNS ++ "Variable", [], []⟩,
    ⟨swrlNS ++ "Atom", [], []⟩,
    ⟨swrlNS ++ "AtomList", [rdfList],
      [allv rdfFirst (swrlNS ++ "Atom"), card1 rdfFirst,
       allv rdfRest (swrlNS ++ "AtomList"), card1 rdfRest]⟩,
    ⟨swrlNS ++ "ClassAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "classPredicate") (rdfsNS ++ "Class"), card1 (swrlNS ++ "classPredicate"),
       allv (swrlNS ++ "argument1") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument1")]⟩,
    ⟨swrlNS ++ "IndividualPropertyAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "propertyPredicate") (owlNS ++ "ObjectProperty"),
       card1 (swrlNS ++ "propertyPredicate"),
       allv (swrlNS ++ "argument1") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument1"),
       allv (swrlNS ++ "argument2") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument2")]⟩,
    ⟨swrlNS ++ "DatavaluedPropertyAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "propertyPredicate") (owlNS ++ "DatatypeProperty"),
       card1 (swrlNS ++ "propertyPredicate"),
       allv (swrlNS ++ "argument1") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument1"),
       allv (swrlNS ++ "argument2") (rdfsNS ++ "Literal"), card1 (swrlNS ++ "argument2")]⟩,
    ⟨swrlNS ++ "SameIndividualAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "argument1") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument1"),
       allv (swrlNS ++ "argument2") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument2")]⟩,
    ⟨swrlNS ++ "DifferentIndividualsAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "argument1") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument1"),
       allv (swrlNS ++ "argument2") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument2")]⟩,
    ⟨swrlNS ++ "BuiltinAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "builtin") (swrlNS ++ "Builtin"), card1 (swrlNS ++ "builtin"),
       allv (swrlNS ++ "arguments") rdfList, card1 (swrlNS ++ "arguments")]⟩,
    ⟨swrlNS ++ "Builtin", [], []⟩,
    ⟨swrlNS ++ "DataRangeAtom", [swrlNS ++ "Atom"],
      [allv (swrlNS ++ "dataRange") (owlNS ++ "DataRange"), card1 (swrlNS ++ "dataRange"),
       allv (swrlNS ++ "argument1") (owlNS ++ "Thing"), card1 (swrlNS ++ "argument1")]⟩ ]

/-- The object properties of `swrl.owl` (`owl:ObjectProperty`): `head`, `body`,
  `argument1`, `classPredicate`, `propertyPredicate`, `builtin`, `arguments`,
  `dataRange`; `swrl:argument2` is only an `rdf:Property` ("can be a Literal or Resource"). -/
def swrlOwlObjectProperties : List String :=
  ["head", "body", "argument1", "classPredicate", "propertyPredicate", "builtin", "arguments",
   "dataRange"].map (swrlNS ++ ·)

/-- `<swrl:AtomList rdf:about="&rdf;#nil"/>`: the empty list is an `swrl:AtomList`. -/
def swrlOwlIndividuals : List (String × String) := [(rdfNil, swrlNS ++ "AtomList")]

/-! ## Reading a graph -/

namespace Graph

/-- All objects of triples `(s, p, _)`. -/
def objs (g : Graph) (s : RTerm) (p : String) : List RTerm :=
  (g.filter (fun t => t.s == s && t.p == p)).map (·.o)

/-- The single object, if there is exactly one. -/
def single? (g : Graph) (s : RTerm) (p : String) : Option RTerm :=
  match g.objs s p with
  | [o] => some o
  | _ => none

/-- The classes `s` is explicitly typed with. -/
def typesOf (g : Graph) (s : RTerm) : List String :=
  (g.objs s rdfType).filterMap (fun | .uri u => some u | _ => none)

def isA (g : Graph) (s : RTerm) (c : String) : Bool := (g.typesOf s).contains c

/-- The RDF collection starting at `t`: `rdf:first`/`rdf:rest` triples up to `rdf:nil`
  (with fuel; modelling note). -/
def readList (g : Graph) : Nat → RTerm → Option (List RTerm)
  | 0, _ => none
  | fuel + 1, t =>
    if t == .uri rdfNil then some []
    else match g.single? t rdfFirst, g.single? t rdfRest with
      | some x, some r => (g.readList fuel r).map (x :: ·)
      | _, _ => none

end Graph

/-- The URI of a resource argument. -/
def RTerm.toUri? : RTerm → Option String
  | .uri u => some u
  | _ => none

/-- The OWL RDF mapping of the class expressions of the examples (the OWL RDF/XML
  syntax is another specification): a URI is a class name; a blank node typed
  `owl:Class` with `owl:intersectionOf`, `owl:unionOf` (a list), `owl:complementOf`
  or `owl:oneOf` (a list of individuals); a blank node typed `owl:Restriction` with
  `owl:onProperty` and `owl:someValuesFrom`, `owl:allValuesFrom` or `owl:hasValue`.
  Restrictions are read as object property restrictions (telling object from datatype
  restrictions needs the property declarations of the whole document). -/
def Graph.readDescription (g : Graph) : Nat → RTerm → Option Description
  | 0, _ => none
  | fuel + 1, t =>
    match t with
    | .lit _ => none
    | .uri u => some (.named u)
    | .blank _ =>
      if g.isA t (owlNS ++ "Restriction") then
        match g.single? t (owlNS ++ "onProperty") with
        | some (.uri p) =>
          match g.single? t (owlNS ++ "someValuesFrom"), g.single? t (owlNS ++ "allValuesFrom"),
              g.single? t (owlNS ++ "hasValue") with
          | some v, none, none => (g.readDescription fuel v).map (.objSomeValuesFrom p)
          | none, some v, none => (g.readDescription fuel v).map (.objAllValuesFrom p)
          | none, none, some (.uri i) => some (.objHasValue p i)
          | _, _, _ => none
        | _ => none
      else if g.isA t (owlNS ++ "Class") then
        match g.single? t (owlNS ++ "intersectionOf"), g.single? t (owlNS ++ "unionOf"),
            g.single? t (owlNS ++ "complementOf"), g.single? t (owlNS ++ "oneOf") with
        | some l, none, none, none =>
          (g.readList 64 l).bind (fun xs => (xs.mapM (g.readDescription fuel)).map .intersectionOf)
        | none, some l, none, none =>
          (g.readList 64 l).bind (fun xs => (xs.mapM (g.readDescription fuel)).map .unionOf)
        | none, none, some c, none => (g.readDescription fuel c).map .complementOf
        | none, none, none, some l =>
          (g.readList 64 l).bind (fun xs =>
            (xs.mapM (fun (t : RTerm) => t.toUri?)).map .oneOf)
        | _, _, _, _ => none
      else none

/-- A data range: a datatype URI, or a blank node typed `owl:DataRange` with `owl:oneOf`
  a list of literals. -/
def Graph.readDataRange (g : Graph) (t : RTerm) : Option DataRange :=
  match t with
  | .uri u => some (.datatype u)
  | .blank _ =>
    if g.isA t (owlNS ++ "DataRange") then
      match g.single? t (owlNS ++ "oneOf") with
      | some l => (g.readList 64 l).bind (fun xs =>
          (xs.mapM (fun (t : RTerm) => match t with | .lit v => some v | _ => none)).map .oneOf)
      | none => none
    else none
  | .lit _ => none

/-- An argument that is a resource (URI) or a literal. -/
def RTerm.toArg? : RTerm → Option RdfArg
  | .uri u => some (.resource u)
  | .lit l => some (.literal l)
  | .blank _ => none

/-- One atom, by its `rdf:type` among the atom classes of `swrl.owl` and the properties
  of that class; each required property has exactly one value (the `owl:cardinality 1`
  of `swrl.owl`, read as a requirement on the graph). -/
def Graph.readAtom (g : Graph) (a : RTerm) : Option RdfAtom :=
  let sw (n : String) : String := swrlNS ++ n
  if g.isA a (sw "ClassAtom") then
    match g.single? a (sw "classPredicate"), (g.single? a (sw "argument1")).bind RTerm.toUri? with
    | some c, some x => (g.readDescription 64 c).map (fun d => .classAtom d x)
    | _, _ => none
  else if g.isA a (sw "IndividualPropertyAtom") then
    match (g.single? a (sw "propertyPredicate")).bind RTerm.toUri?,
        (g.single? a (sw "argument1")).bind RTerm.toUri?,
        (g.single? a (sw "argument2")).bind RTerm.toUri? with
    | some p, some x, some y => some (.individualPropertyAtom p x y)
    | _, _, _ => none
  else if g.isA a (sw "DatavaluedPropertyAtom") then
    match (g.single? a (sw "propertyPredicate")).bind RTerm.toUri?,
        (g.single? a (sw "argument1")).bind RTerm.toUri?,
        (g.single? a (sw "argument2")).bind RTerm.toArg? with
    | some p, some x, some z => some (.datavaluedPropertyAtom p x z)
    | _, _, _ => none
  else if g.isA a (sw "SameIndividualAtom") then
    match (g.single? a (sw "argument1")).bind RTerm.toUri?,
        (g.single? a (sw "argument2")).bind RTerm.toUri? with
    | some x, some y => some (.sameIndividualAtom x y)
    | _, _ => none
  else if g.isA a (sw "DifferentIndividualsAtom") then
    match (g.single? a (sw "argument1")).bind RTerm.toUri?,
        (g.single? a (sw "argument2")).bind RTerm.toUri? with
    | some x, some y => some (.differentIndividualsAtom x y)
    | _, _ => none
  else if g.isA a (sw "DataRangeAtom") then
    match (g.single? a (sw "dataRange")).bind g.readDataRange,
        (g.single? a (sw "argument1")).bind RTerm.toArg? with
    | some r, some z => some (.dataRangeAtom r z)
    | _, _ => none
  else if g.isA a (sw "BuiltinAtom") then
    match (g.single? a (sw "builtin")).bind RTerm.toUri?, g.single? a (sw "arguments") with
    | some b, some l => (g.readList 64 l).bind (fun xs => (xs.mapM RTerm.toArg?).map (.builtinAtom b))
    | _, _ => none
  else none

/-- `swrl:body` or `swrl:head`: at most one value (`owl:maxCardinality 1`), an `swrl:AtomList`;
  absent means the empty list. -/
def Graph.readAtomList (g : Graph) (imp : RTerm) (p : String) : Option (List RdfAtom) :=
  match g.objs imp p with
  | [] => some []
  | [l] => (g.readList 64 l).bind (fun xs => xs.mapM g.readAtom)
  | _ => none

/-- The rules of a graph: every node typed `swrl:Imp`, in document order. -/
def Graph.imps (g : Graph) : Option (List RdfImp) :=
  let subjects := (g.filter (fun t => t.p == rdfType && t.o == .uri (swrlNS ++ "Imp"))).map (·.s)
  subjects.mapM (fun i => do
    let b ← g.readAtomList i (swrlNS ++ "body")
    let h ← g.readAtomList i (swrlNS ++ "head")
    pure ⟨b, h⟩)

/-- The `swrl:Variable` declarations of a graph, in document order. -/
def Graph.variables (g : Graph) : List String :=
  (g.filter (fun t => t.p == rdfType && t.o == .uri (swrlNS ++ "Variable"))).filterMap
    (fun t => t.s.toUri?)

/-- The translation of a rule graph to the RDF document model of `Concrete.lean`, and from there to
  the abstract syntax (`RdfDocument.rule`). -/
def Graph.toDocument (g : Graph) : Option RdfDocument :=
  (g.imps).map (fun is => ⟨g.variables, is⟩)

/-! ## Well-formedness against `swrl.owl` -/

/-- Kinds that a graph can decide without OWL reasoning: `owl:Thing` is any non-literal,
  `rdfs:Literal` a literal, the list classes the empty list or a node with `rdf:first`; the
  other classes (`rdfs:Class`, `owl:ObjectProperty`, `owl:DatatypeProperty`, `owl:DataRange`,
  `swrl:Builtin`, `swrl:Atom`) can only be established by the typing of the whole document
  (OWL entailment, a PARAMETER): any non-literal is accepted for them. -/
def Graph.kindOk (strict : Bool) (g : Graph) (v : RTerm) (cls : String) : Bool :=
  if cls == rdfsNS ++ "Literal" then
    (match v with | .lit _ => true | _ => !strict && g.isA v (swrlNS ++ "Variable"))
  else if cls == rdfList || cls == swrlNS ++ "AtomList" then
    v == .uri rdfNil || !(g.objs v rdfFirst).isEmpty
  else (match v with | .lit _ => false | _ => true)

/-- The restrictions that apply to `s` through its explicit types and their named
  superclasses in `swrl.owl`. -/
def Graph.restrictionsOf (g : Graph) (s : RTerm) : List RdfRestriction :=
  let direct := g.typesOf s
  let all := direct ++ (swrlOwlClasses.filter (fun c => direct.contains c.name)).flatMap
    (·.superClasses)
  (swrlOwlClasses.filter (fun c => all.contains c.name)).flatMap (·.restrictions)

/-- Does the graph meet the restrictions of `swrl.owl` for the nodes that are typed with its
  classes?  Cardinality restrictions are read as requirements (the number of values), the
  `owl:allValuesFrom` restrictions through `kindOk`.  Strictly, `swrl:argument2` of a
  `swrl:DatavaluedPropertyAtom` must be an `rdfs:Literal`, which a variable of Example 6.1-3 is
  not (`strict = true`; Observations); with `strict = false` a node typed `swrl:Variable` is
  accepted there. -/
def Graph.WellFormed (strict : Bool) (g : Graph) : Bool :=
  g.all (fun t =>
    if t.p == rdfType then
      (g.restrictionsOf t.s).all (fun r =>
        let vs := g.objs t.s r.onProperty
        (match r.cardinality with | some n => vs.length == n | none => true) &&
        (match r.maxCardinality with | some n => decide (vs.length ≤ n) | none => true) &&
        (match r.allValuesFrom with | some c => vs.all (fun v => g.kindOk strict v c) | none => true))
    else true)

/-! ## Examples 6.1-1 to 6.1-3 as RDF graphs -/

private def u (x : String) : RTerm := .uri x
private def bl (x : String) : RTerm := .blank x
private def sw (n : String) : String := swrlNS ++ n
private def tp (s : RTerm) (c : String) : Triple := ⟨s, rdfType, u c⟩

/-- An RDF collection (`rdf:parseType="Collection"`) with blank nodes `name0`, `name1`, ...:
  its first node and its triples. -/
def mkList (name : String) (items : List RTerm) : RTerm × List Triple :=
  match items with
  | [] => (u rdfNil, [])
  | _ =>
    let ns := (List.range items.length).map (fun i => bl (name ++ toString i))
    let nexts := ns.drop 1 ++ [u rdfNil]
    (ns.head?.getD (u rdfNil), ((ns.zip items).zip nexts).flatMap (fun ((n, x), r) => [⟨n, rdfFirst, x⟩, ⟨n, rdfRest, r⟩]))

private def varT (x : String) : Triple := tp (u x) (sw "Variable")

/-- An atom node with its triples. -/
private def ipaT (id p a1 a2 : String) : RTerm × List Triple :=
  (bl id, [tp (bl id) (sw "IndividualPropertyAtom"), ⟨bl id, sw "propertyPredicate", u p⟩,
    ⟨bl id, sw "argument1", u a1⟩, ⟨bl id, sw "argument2", u a2⟩])
private def dpaT (id p a1 a2 : String) : RTerm × List Triple :=
  (bl id, [tp (bl id) (sw "DatavaluedPropertyAtom"), ⟨bl id, sw "propertyPredicate", u p⟩,
    ⟨bl id, sw "argument1", u a1⟩, ⟨bl id, sw "argument2", u a2⟩])
private def claT (id : String) (c : RTerm) (a1 : String) (extra : List Triple) : RTerm × List Triple :=
  (bl id, [tp (bl id) (sw "ClassAtom"), ⟨bl id, sw "classPredicate", c⟩, ⟨bl id, sw "argument1", u a1⟩]
    ++ extra)

/-- An `swrl:Imp` node with its body and head collections. -/
private def impT (id : String) (body head : List (RTerm × List Triple)) : List Triple :=
  let (bh, bt) := mkList (id ++ "b") (body.map (·.1))
  let (hh, ht) := mkList (id ++ "h") (head.map (·.1))
  [tp (bl id) (sw "Imp"), ⟨bl id, sw "body", bh⟩, ⟨bl id, sw "head", hh⟩] ++ bt ++ ht
    ++ body.flatMap (·.2) ++ head.flatMap (·.2)

/-- Example 6.1-1 as a graph. -/
def g6_1_1 : Graph :=
  [varT "#x1", varT "#x2", varT "#x3"] ++
  impT "imp"
    [ipaT "a1" "hasParent" "#x1" "#x2", ipaT "a2" "hasSibling" "#x2" "#x3",
     ipaT "a3" "hasSex" "#x3" "#male"]
    [ipaT "a4" "hasUncle" "#x1" "#x3"]

/-- Example 6.1-2 as a graph. -/
def g6_1_2 : Graph :=
  [varT "#x", varT "#y", varT "#z"] ++
  impT "imp"
    [claT "a1" (u "ulan:Artist") "#x" [], claT "a2" (u "aat:Style") "#y" [],
     ipaT "a3" "aatulan:artistStyle" "#x" "#y", ipaT "a4" "vra:creator" "#x" "#z"]
    [ipaT "a5" "vra:style/period" "#z" "#y"]

/-- The class expression of the head of Example 6.1-3 as the RDF triples of the OWL
  RDF mapping (`owl:Restriction`, `owl:intersectionOf`, `owl:oneOf`; the `owl:Item` of
  the text is a typed node for the individual `#layer`: Observations). -/
def airportHeadTriples : List Triple :=
  let (oneOfList, oneOfT) := mkList "oo" [u "#layer"]
  let (inter2, inter2T) := mkList "i2" [u "map:Point", bl "r3"]
  let (inter1, inter1T) := mkList "i1" [u "map:Location", bl "r2"]
  [tp (bl "r1") (owlNS ++ "Restriction"), ⟨bl "r1", owlNS ++ "onProperty", u "sameLocation"⟩,
   ⟨bl "r1", owlNS ++ "someValuesFrom", bl "c1"⟩,
   tp (bl "c1") (owlNS ++ "Class"), ⟨bl "c1", owlNS ++ "intersectionOf", inter1⟩,
   tp (bl "r2") (owlNS ++ "Restriction"), ⟨bl "r2", owlNS ++ "onProperty", u "map:isLocationOf"⟩,
   ⟨bl "r2", owlNS ++ "someValuesFrom", bl "c2"⟩,
   tp (bl "c2") (owlNS ++ "Class"), ⟨bl "c2", owlNS ++ "intersectionOf", inter2⟩,
   tp (bl "r3") (owlNS ++ "Restriction"), ⟨bl "r3", owlNS ++ "onProperty", u "map:isObjectOf"⟩,
   ⟨bl "r3", owlNS ++ "someValuesFrom", bl "c3"⟩,
   tp (bl "c3") (owlNS ++ "Class"), ⟨bl "c3", owlNS ++ "oneOf", oneOfList⟩,
   tp (u "#layer") (owlNS ++ "Item")] ++ oneOfT ++ inter2T ++ inter1T

/-- Example 6.1-3 as a graph. -/
def g6_1_3 : Graph :=
  [varT "#airport", varT "#loc", varT "#name", varT "#lat", varT "#lon"] ++
  impT "imp"
    [claT "a1" (u "airport-ont:Airport") "#airport" [],
     ipaT "a2" "#location" "#airport" "#loc",
     (bl "a3", [tp (bl "a3") (sw "DatavaluedPropertyAtom"), ⟨bl "a3", sw "propertyPredicate", u "#latitude"⟩,
       ⟨bl "a3", sw "argument1", u "#loc"⟩, ⟨bl "a3", sw "argument2", u "#lat"⟩]),
     (bl "a4", [tp (bl "a4") (sw "DatavaluedPropertyAtom"), ⟨bl "a4", sw "propertyPredicate", u "#longitude"⟩,
       ⟨bl "a4", sw "argument1", u "#loc"⟩, ⟨bl "a4", sw "argument2", u "#lon"⟩])]
    [claT "a5" (bl "r1") "#airport" airportHeadTriples]

/-- The graph of Example 6.1-1 describes the rule document `ex6_1_1` of `Concrete.lean`. -/
theorem g6_1_1_reads : (g6_1_1.toDocument).map (fun d => (d.variables, d.imps.map (fun i => (i.body, i.head))))
    = some (ex6_1_1.variables, ex6_1_1.imps.map (fun i => (i.body, i.head))) := rfl

/-- The graph of Example 6.1-2 describes `ex6_1_2`. -/
theorem g6_1_2_reads : (g6_1_2.toDocument).map (fun d => (d.variables, d.imps.map (fun i => (i.body, i.head))))
    = some (ex6_1_2.variables, ex6_1_2.imps.map (fun i => (i.body, i.head))) := rfl

/-- The graph of Example 6.1-3 describes `ex6_1_3`, including the class expression of its head. -/
theorem g6_1_3_reads : (g6_1_3.toDocument).map (fun d => (d.variables, d.imps.map (fun i => (i.body, i.head))))
    = some (ex6_1_3.variables, ex6_1_3.imps.map (fun i => (i.body, i.head))) := rfl

/-- The three example graphs meet the restrictions of `swrl.owl` when a `swrl:Variable` is accepted as
  the second argument of a datavalued property atom; read strictly (`rdfs:Literal`), Example 6.1-3
  does not, because its datavalued atoms have variables there (a defect of `swrl.owl` or of the
  example; Observations).  Examples 6.1-1 and 6.1-2 have no such atom and are well formed either way. -/
theorem examples_wellFormed :
    Graph.WellFormed false g6_1_1 = true ∧ Graph.WellFormed false g6_1_2 = true ∧
    Graph.WellFormed false g6_1_3 = true ∧
    Graph.WellFormed true g6_1_1 = true ∧ Graph.WellFormed true g6_1_2 = true ∧
    Graph.WellFormed true g6_1_3 = false := by decide

/-- A rule graph without its required `swrl:argument1` is not well formed, and one with two
  `swrl:head` values is not well formed (`owl:maxCardinality 1`). -/
theorem illFormed_graphs :
    Graph.WellFormed false (g6_1_1.filter (fun t => !(t.s == .blank "a1" && t.p == sw "argument1"))) = false ∧
    Graph.WellFormed false (g6_1_1 ++ [⟨.blank "imp", sw "head", .uri rdfNil⟩]) = false := by decide

/-- Section 6: the graph of a rule gives, through the abstract syntax, the same rule as the XML syntax
  (Example 6.1-1 is Example 5.1-2). -/
theorem g6_1_1_is_5_1_2 :
    (g6_1_1.toDocument.bind (fun d => d.imps.head?.bind d.rule)).map (fun r => (r.antecedent, r.consequent))
    = (ex5_1_2.toRule).map (fun r => (r.antecedent, r.consequent)) := rfl

end Owl2Verify.SemWeb.Full.Swrl
