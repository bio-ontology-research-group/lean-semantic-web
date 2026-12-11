import Owl2Verify.SemWeb.Full.Swrl.Concrete

/-!
  Owl2Verify.SemWeb.Full.Swrl.XmlSyntax
  Complete Lean translation (completion pass), part 4, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Section 5 (XML concrete syntax) as a recogniser and translator on XML trees:
  the content models of the element declarations of Section 5 and of
  `swrlx.xsd` (element names, namespaces, order and number of children, required
  attributes), the part of the OWL XML Presentation Syntax that the examples and
  the descriptions of rules need (`owlx:Class`, `IntersectionOf`, `UnionOf`,
  `ComplementOf`, `OneOf`, `ObjectRestriction`, `DataRestriction`, `Datatype`,
  `DataValue`, `Individual`, `SubClassOf`, ...), and all XML examples of Sections
  5 and 5.1 written out as trees, including the background ontology of
  Example 5.1-4.  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-! ## XML trees -/

/-- XML element and text nodes (namespace-resolved names; an attribute is
  `(namespace, local name, value)`, with the empty namespace for unqualified
  attributes).  Modelling note: XML parsing (character data, entities, DTD) is not
  modelled; the examples are given as trees. -/
inductive XNode where
  | elem (ns : String) (name : String) (attrs : List (String × String × String))
      (children : List XNode)
  | text (s : String)

/-- The namespace `http://www.w3.org/2003/11/swrlx` (Section 5). -/
def swrlxNS : String := "http://www.w3.org/2003/11/swrlx"
/-- The namespace `http://www.w3.org/2003/11/ruleml` (Section 5). -/
def rulemlNS : String := "http://www.w3.org/2003/11/ruleml"
/-- The namespace `http://www.w3.org/2003/05/owl-xml` (Section 5). -/
def owlxNS : String := "http://www.w3.org/2003/05/owl-xml"

/-- The children of an element (none for text). -/
def XNode.children : XNode → List XNode
  | .elem _ _ _ cs => cs
  | .text _ => []

/-- Is this an element with the given namespace and local name? -/
def XNode.is (n : XNode) (ns name : String) : Bool :=
  match n with
  | .elem ns' name' _ _ => ns == ns' && name == name'
  | .text _ => false

/-- The local name of an element (empty for text). -/
def XNode.localName : XNode → String
  | .elem _ name _ _ => name
  | .text _ => ""

/-- The value of an attribute. -/
def XNode.attr? (n : XNode) (ns name : String) : Option String :=
  match n with
  | .elem _ _ attrs _ =>
    (attrs.find? (fun a => a.1 == ns && a.2.1 == name)).map (fun a => a.2.2)
  | .text _ => none

/-- The character data of an element: its text children, concatenated. -/
def XNode.textContent (n : XNode) : String :=
  String.join (n.children.filterMap (fun | .text s => some s | _ => none))

/-- Does the element have no child at all? -/
def XNode.isEmptyElem (n : XNode) : Bool := n.children.isEmpty

/-- Element builders used by the examples. -/
def sw (name : String) (attrs : List (String × String × String)) (cs : List XNode) : XNode :=
  .elem swrlxNS name attrs cs
def rm (name : String) (attrs : List (String × String × String)) (cs : List XNode) : XNode :=
  .elem rulemlNS name attrs cs
def ow (name : String) (attrs : List (String × String × String)) (cs : List XNode) : XNode :=
  .elem owlxNS name attrs cs
def owA (name val : String) : String × String × String := (owlxNS, name, val)
def swA (name val : String) : String × String × String := (swrlxNS, name, val)

/-- `<ruleml:var>name</ruleml:var>`. -/
def rvar (n : String) : XNode := rm "var" [] [.text n]
/-- `<owlx:Individual owlx:name="n"/>`. -/
def oind (n : String) : XNode := ow "Individual" [owA "name" n] []
/-- `<owlx:Class owlx:name="n"/>`. -/
def ocls (n : String) : XNode := ow "Class" [owA "name" n] []
/-- `<owlx:DataValue owlx:datatype="dt">v</owlx:DataValue>`. -/
def odv (dt v : String) : XNode := ow "DataValue" [owA "datatype" dt] [.text v]

/-- The two readings of the XML syntax that Section 5 and `swrlx.xsd` give
  (Observations): the text names `swrlx:differentIndividualsAtom` and allows
  `( swrlx:dObject* )` in a built-in atom, the schema names
  `swrlx:differentIndividualAtom`, requires at least one `dObject` in a built-in
  atom, and uses the attribute `owlx:name` on the ontology where the text has
  `swrlx:name`. -/
inductive Dialect where
  | text
  | xsd
  deriving DecidableEq, Repr

/-! ## The part of the OWL XML Presentation Syntax that rules use -/

/-- The name of a class, property or individual: attribute `owlx:name`. -/
def XNode.owlName? (n : XNode) : Option String := n.attr? owlxNS "name"

/-- `owlx:DataValue`: optional `owlx:datatype`, character data (the XML schema of
  OWL XML has `owlx:lang` for plain literals; not needed here). -/
def parseDataValue? (n : XNode) : Option DataLiteral :=
  if n.is owlxNS "DataValue" then
    match n.attr? owlxNS "datatype" with
    | some dt => some (.typed n.textContent dt)
    | none => some (.plain n.textContent none)
  else none

/-- `owlx:datarange`: `owlx:Datatype` with `owlx:name`, or `owlx:OneOf` of data values. -/
def parseDataRange? (n : XNode) : Option DataRange :=
  if n.is owlxNS "Datatype" then (n.owlName?).map .datatype
  else if n.is owlxNS "OneOf" then (n.children.mapM parseDataValue?).map .oneOf
  else none

/-- A restriction's value part (`owlx:someValuesFrom`, `owlx:allValuesFrom`): the
  class, resp. datatype, is given by an attribute or by one nested element. -/
def restrictionClass? (parse : XNode → Option Description) (v : XNode) :
    Option Description :=
  match v.attr? owlxNS "class" with
  | some c => some (.named c)
  | none => match v.children with
    | [d] => parse d
    | _ => none

/-- `owlx:description` (with depth fuel; modelling note): named classes, boolean
  combinations, enumerations and restrictions on a single property. -/
def parseDescription? : Nat → XNode → Option Description
  | 0, _ => none
  | fuel + 1, n =>
    if n.is owlxNS "Class" then (n.owlName?).map .named
    else if n.is owlxNS "IntersectionOf" then
      (n.children.mapM (parseDescription? fuel)).map .intersectionOf
    else if n.is owlxNS "UnionOf" then
      (n.children.mapM (parseDescription? fuel)).map .unionOf
    else if n.is owlxNS "ComplementOf" then
      match n.children with
      | [d] => (parseDescription? fuel d).map .complementOf
      | _ => none
    else if n.is owlxNS "OneOf" then
      (n.children.mapM (fun (c : XNode) => if c.is owlxNS "Individual" then c.owlName? else none)).map .oneOf
    else if n.is owlxNS "ObjectRestriction" then
      match n.owlName?, n.attr? owlxNS "property" with
      | _, some p =>
        match n.children with
        | [v] =>
          if v.is owlxNS "someValuesFrom" then
            (restrictionClass? (fun d => parseDescription? fuel d) v).map (.objSomeValuesFrom p)
          else if v.is owlxNS "allValuesFrom" then
            (restrictionClass? (fun d => parseDescription? fuel d) v).map (.objAllValuesFrom p)
          else if v.is owlxNS "hasValue" then
            (v.owlName?).map (.objHasValue p)
          else if v.is owlxNS "minCardinality" then
            (parseNat? v.textContent.toList).map (.objMinCardinality p)
          else if v.is owlxNS "maxCardinality" then
            (parseNat? v.textContent.toList).map (.objMaxCardinality p)
          else if v.is owlxNS "cardinality" then
            (parseNat? v.textContent.toList).map (.objCardinality p)
          else none
        | _ => none
      | _, none => none
    else if n.is owlxNS "DataRestriction" then
      match n.attr? owlxNS "property" with
      | some p =>
        match n.children with
        | [v] =>
          let range : Option DataRange :=
            match v.attr? owlxNS "datatype" with
            | some dt => some (.datatype dt)
            | none => match v.children with
              | [r] => parseDataRange? r
              | _ => none
          if v.is owlxNS "someValuesFrom" then range.map (.dataSomeValuesFrom p)
          else if v.is owlxNS "allValuesFrom" then range.map (.dataAllValuesFrom p)
          else if v.is owlxNS "minCardinality" then
            (parseNat? v.textContent.toList).map (.dataMinCardinality p)
          else if v.is owlxNS "maxCardinality" then
            (parseNat? v.textContent.toList).map (.dataMaxCardinality p)
          else if v.is owlxNS "cardinality" then
            (parseNat? v.textContent.toList).map (.dataCardinality p)
          else none
        | _ => none
      | none => none
    else none

/-- Depth bound for descriptions (modelling note). -/
def descDepth : Nat := 40

/-! ## Section 5: elements of `swrlx.xsd` -/

/-- `swrlx:iObject`: `( owlx:Individual[ID] | ruleml:var[ID] )`: an individual with
  its name, or a variable reference whose character data is the variable's ID. -/
def parseIObject? (n : XNode) : Option XIObject :=
  if n.is owlxNS "Individual" then (n.owlName?).map .individual
  else if n.is rulemlNS "var" then some (.var n.textContent)
  else none

/-- `swrlx:dObject`: `( owlx:DataValue | ruleml:var[ID] )`. -/
def parseDObject? (n : XNode) : Option XDObject :=
  if n.is rulemlNS "var" then some (.var n.textContent)
  else (parseDataValue? n).map .dataValue

/-- The element declarations of `swrlx:atom` (Section 5, `swrlx.xsd`).  Each atom
  element has its own content model: `classAtom` `( owlx:description, swrlx:iObject )`;
  `datarangeAtom` `( owlx:datarange, swrlx:dObject )`; `individualPropertyAtom`
  with the required attribute `swrlx:property` and two `iObject`s;
  `datavaluedPropertyAtom` with it and `( iObject, dObject )`; `sameIndividualAtom`
  and `differentIndividualsAtom` `( swrlx:iObject* )`; `builtinAtom` with the
  required attribute `swrlx:builtin` and `( swrlx:dObject* )` (`+` in the schema). -/
def parseAtom? (d : Dialect) (n : XNode) : Option XAtom :=
  if !(n.is swrlxNS "classAtom" || n.is swrlxNS "datarangeAtom"
      || n.is swrlxNS "individualPropertyAtom" || n.is swrlxNS "datavaluedPropertyAtom"
      || n.is swrlxNS "sameIndividualAtom"
      || n.is swrlxNS (if d == .text then "differentIndividualsAtom" else "differentIndividualAtom")
      || n.is swrlxNS "builtinAtom") then none
  else
  match n.localName, n.children with
  | "classAtom", [c, x] =>
    match parseDescription? descDepth c, parseIObject? x with
    | some de, some xo => some (.classAtom de xo)
    | _, _ => none
  | "datarangeAtom", [r, z] =>
    match parseDataRange? r, parseDObject? z with
    | some ra, some zo => some (.datarangeAtom ra zo)
    | _, _ => none
  | "individualPropertyAtom", [x, y] =>
    match n.attr? swrlxNS "property", parseIObject? x, parseIObject? y with
    | some p, some xo, some yo => some (.individualPropertyAtom p xo yo)
    | _, _, _ => none
  | "datavaluedPropertyAtom", [x, z] =>
    match n.attr? swrlxNS "property", parseIObject? x, parseDObject? z with
    | some p, some xo, some zo => some (.datavaluedPropertyAtom p xo zo)
    | _, _, _ => none
  | "sameIndividualAtom", cs => (cs.mapM parseIObject?).map .sameIndividualAtom
  | "differentIndividualsAtom", cs => (cs.mapM parseIObject?).map .differentIndividualsAtom
  | "differentIndividualAtom", cs => (cs.mapM parseIObject?).map .differentIndividualsAtom
  | "builtinAtom", cs =>
    match n.attr? swrlxNS "builtin" with
    | some b =>
      if d == .xsd && cs.isEmpty then none
      else (cs.mapM parseDObject?).map (.builtinAtom b)
    | none => none
  | _, _ => none

/-- `ruleml:_body`, `ruleml:_head`: `( swrlx:atom* )`, no attributes required. -/
def parseAtomList? (d : Dialect) (name : String) (n : XNode) : Option (List XAtom) :=
  if n.is rulemlNS name then n.children.mapM (parseAtom? d) else none

/-- `owlx:Annotation`: its content is one annotation element such as
  `owlx:Documentation` (property is the element name with prefix, value its text). -/
def parseAnnotation? (n : XNode) : Option XAnnotation :=
  if n.is owlxNS "Annotation" then
    match n.children with
    | [c] => some ⟨"owlx:" ++ c.localName, c.textContent⟩
    | _ => none
  else none

/-- `element ruleml:imp[axiom]`: `Content: ( _rlab?, owlx:Annotation*, _body, _head )`,
  with `ruleml:_rlab` having the required attribute `ruleml:href` and no content. -/
def parseImp? (d : Dialect) (n : XNode) : Option XImp :=
  if !(n.is rulemlNS "imp") then none else
  let (rlab, r1) : Option (Option String) × List XNode :=
    match n.children with
    | c :: r =>
      if c.is rulemlNS "_rlab" then
        (if c.isEmptyElem then ((c.attr? rulemlNS "href").map some, r) else (none, r))
      else (some none, n.children)
    | [] => (some none, [])
  match rlab with
  | none => none
  | some rl =>
    let anns := r1.takeWhile (fun c => c.is owlxNS "Annotation")
    let r2 := r1.drop anns.length
    match anns.mapM parseAnnotation?, r2 with
    | some as, [b, h] =>
      match parseAtomList? d "_body" b, parseAtomList? d "_head" h with
      | some bs, some hs => some ⟨rl, as, bs, hs⟩
      | _, _ => none
    | _, _ => none

/-- The OWL XML elements of the content of `swrlx:Ontology` that are only carried
  by name: the header elements and the class, property and individual
  declarations of the list in Section 5. -/
def ontologyHeaderNames : List String :=
  ["VersionInfo", "PriorVersion", "BackwardCompatibleWith", "IncompatibleWith", "Imports",
   "Annotation", "Class", "EnumeratedClass", "EquivalentClasses", "DisjointClasses",
   "DatatypeProperty", "ObjectProperty", "SubPropertyOf", "EquivalentProperties",
   "Individual", "SameIndividual", "DifferentIndividuals"]

/-- Facts of an `owlx:Individual` with a name: `owlx:type` (class), `owlx:DataPropertyValue`
  (one data value) and `owlx:ObjectPropertyValue` (one named individual).  An anonymous
  individual nested in a value has no counterpart in the abstract syntax used here
  (`none`). -/
def parseIndividualFacts? (n : XNode) : Option (List OwlAxiom) := do
  let i ← n.owlName?
  let fs ← n.children.mapM (fun c =>
    if c.is owlxNS "type" then
      (c.owlName?).map (fun cl => OwlAxiom.individualType i (.named cl))
    else if c.is owlxNS "DataPropertyValue" then
      match c.attr? owlxNS "property", c.children with
      | some p, [v] => (parseDataValue? v).map (OwlAxiom.individualDataValue i p)
      | _, _ => none
    else if c.is owlxNS "ObjectPropertyValue" then
      match c.attr? owlxNS "property", c.children with
      | some p, [v] =>
        if v.is owlxNS "Individual" then (v.owlName?).map (OwlAxiom.individualObjectValue i p)
        else none
      | _, _ => none
    else none)
  pure fs

/-- One child of `swrlx:Ontology` (the `Content:` list of Section 5): a `ruleml:imp`,
  a `ruleml:var` axiom, `owlx:SubClassOf` (with `owlx:sub` and `owlx:super`, read as an
  OWL axiom), an individual with facts, or another listed OWL XML element (by name). -/
def parseOntologyItem? (d : Dialect) (n : XNode) : Option XOntologyItem :=
  if n.is rulemlNS "imp" then (parseImp? d n).map .imp
  else if n.is rulemlNS "var" then some (.var n.textContent)
  else if n.is owlxNS "SubClassOf" then
    match n.children with
    | [s, p] =>
      if s.is owlxNS "sub" && p.is owlxNS "super" then
        match s.children, p.children with
        | [sd], [pd] =>
          match parseDescription? descDepth sd, parseDescription? descDepth pd with
          | some a, some b => some (.owlx (.subClassOf a b))
          | _, _ => none
        | _, _ => none
      else none
    | _ => none
  else if n.is owlxNS "Individual" then
    match parseIndividualFacts? n with
    | some fs => some (.owlxAxioms fs)
    | none => some (.header "owlx:Individual" (n.owlName?.getD ""))
  else
    match n with
    | .elem ns name _ _ =>
      if ns == owlxNS && ontologyHeaderNames.contains name then
        some (.header ("owlx:" ++ name) (n.owlName?.getD n.textContent))
      else none
    | .text _ => none

/-- `element Ontology`: `<swrlx:Ontology swrlx:name = xsd:anyURI>` with a sequence
  of the listed elements; the name attribute is `swrlx:name` in the text and
  `owlx:name` in the schema (Observations). -/
def parseOntology? (d : Dialect) (n : XNode) : Option XOntology :=
  if !(n.is swrlxNS "Ontology") then none
  else
    (n.children.mapM (parseOntologyItem? d)).map
      (fun items => ⟨(match d with
        | .text => n.attr? swrlxNS "name"
        | .xsd => n.attr? owlxNS "name"), items⟩)

/-! ## Examples of Sections 5 and 5.1 as XML trees -/

/-- Example 5-1. -/
def xml5_1 : XNode := rvar "x1"

/-- Example 5-2. -/
def xml5_2a : XNode := sw "classAtom" [] [ocls "Person", rvar "x1"]
def xml5_2b : XNode :=
  sw "classAtom" []
    [ow "IntersectionOf" []
      [ocls "Person",
       ow "ObjectRestriction" [owA "property" "hasParent"]
         [ow "someValuesFrom" [owA "class" "Physician"] []]],
     rvar "x2"]

/-- Example 5-3. -/
def xml5_3a : XNode :=
  sw "datarangeAtom" [] [ow "Datatype" [owA "name" (xsdNS ++ "int")] [], rvar "x1"]
def xml5_3b : XNode :=
  sw "datarangeAtom" []
    [ow "OneOf" [] [odv (xsdNS ++ "int") "5", odv (xsdNS ++ "int") "10"], rvar "x2"]

/-- Example 5-4. -/
def xml5_4a : XNode :=
  sw "individualPropertyAtom" [swA "property" "hasParent"] [rvar "x1", oind "John"]
def xml5_4b : XNode :=
  sw "datavaluedPropertyAtom" [swA "property" "grade"] [rvar "x1", odv (xsdNS ++ "int") "4"]

/-- Example 5-5. -/
def xml5_5 : XNode :=
  sw "sameIndividualAtom" [] [rvar "x1", rvar "x2", oind "Clinton", oind "Bill_Clinton"]

private def ipa (p : String) (x y : XNode) : XNode := sw "individualPropertyAtom" [swA "property" p] [x, y]
private def dpa (p : String) (x y : XNode) : XNode := sw "datavaluedPropertyAtom" [swA "property" p] [x, y]
private def cla (c : XNode) (x : XNode) : XNode := sw "classAtom" [] [c, x]
private def rlab (h : String) : XNode := rm "_rlab" [(rulemlNS, "href", h)] []
private def body (as : List XNode) : XNode := rm "_body" [] as
private def head (as : List XNode) : XNode := rm "_head" [] as

/-- Example 5.1-1. -/
def xml5_1_1 : XNode :=
  rm "imp" [] [rlab "#example1",
    body [ipa "hasParent" (rvar "x1") (rvar "x2"), ipa "hasBrother" (rvar "x2") (rvar "x3")],
    head [ipa "hasUncle" (rvar "x1") (rvar "x3")]]

/-- Example 5.1-2. -/
def xml5_1_2 : XNode :=
  rm "imp" [] [rlab "#example2",
    body [ipa "hasParent" (rvar "x1") (rvar "x2"), ipa "hasSibling" (rvar "x2") (rvar "x3"),
          ipa "hasSex" (rvar "x3") (oind "#male")],
    head [ipa "hasUncle" (rvar "x1") (rvar "x3")]]

/-- Example 5.1-3 (the entities `&ulan;`, `&aat;`, `&aatulan;`, `&vra;` written as
  prefixes, as in `Concrete.lean`). -/
def xml5_1_3 : XNode :=
  rm "imp" [] [
    body [cla (ocls "ulan:Artist") (rvar "x"), cla (ocls "aat:Style") (rvar "y"),
          ipa "aatulan:artistStyle" (rvar "x") (rvar "y"), ipa "vra:creator" (rvar "x") (rvar "z")],
    head [ipa "vra:style/period" (rvar "z") (rvar "y")]]

/-- Example 5.1-4: the first rule (same location, same latitude and longitude). -/
def xml5_1_4a : XNode :=
  rm "imp" [] [
    body [cla (ocls "map:Location") (rvar "maploc"),
          ipa "sameLocation" (rvar "loc") (rvar "maploc"),
          dpa "latitude" (rvar "loc") (rvar "lat"), dpa "longitude" (rvar "loc") (rvar "lon")],
    head [dpa "map:latitude" (rvar "maploc") (rvar "lat"),
          dpa "map:longitude" (rvar "maploc") (rvar "lon")]]

/-- Example 5.1-4: the second rule (existential in the head). -/
def xml5_1_4b : XNode :=
  rm "imp" [] [
    body [cla (ocls "airport-ont:Airport") (rvar "airport"),
          ipa "location" (rvar "airport") (rvar "loc"),
          dpa "latitude" (rvar "loc") (rvar "lat"), dpa "longitude" (rvar "loc") (rvar "lon")],
    head [cla
      (ow "ObjectRestriction" [owA "property" "sameLocation"]
        [ow "someValuesFrom" []
          [ow "IntersectionOf" []
            [ocls "map:Location",
             ow "ObjectRestriction" [owA "property" "map:isLocationOf"]
               [ow "someValuesFrom" []
                 [ow "IntersectionOf" []
                   [ocls "map:Point",
                    ow "ObjectRestriction" [owA "property" "map:isObjectOf"]
                      [ow "someValuesFrom" [] [ow "OneOf" [] [oind "#layer"]]]]]]]]])
      (rvar "loc")]]

/-- Example 5.1-4: the third rule (underlying object and label). -/
def xml5_1_4c : XNode :=
  rm "imp" [] [
    body [cla (ocls "airport-ont:Airport") (rvar "airport"),
          ipa "location" (rvar "airport") (rvar "loc"),
          ipa "sameLocation" (rvar "loc") (rvar "maploc"),
          ipa "map:location" (rvar "point") (rvar "maploc"),
          dpa "airport-ont:name" (rvar "airport") (rvar "name")],
    head [ipa "map:underlyingObject" (rvar "point") (rvar "airport"),
          dpa "map:label" (rvar "point") (rvar "name")]]

/-- Example 5.1-4: the background knowledge about airports and maps (the elements
  between the rules). -/
def xml5_1_4_background1 : List XNode :=
  [ow "DatatypeProperty" [owA "name" "latitude"] [],
   ow "DatatypeProperty" [owA "name" "longitude"] [],
   ow "SubClassOf" []
     [ow "sub" [] [ocls "Location"],
      ow "super" [] [ow "IntersectionOf" []
        [ow "DataRestriction" [owA "property" "latitude"]
           [ow "allValuesFrom" [owA "datatype" (xsdNS ++ "double")] []],
         ow "DataRestriction" [owA "property" "longitude"]
           [ow "allValuesFrom" [owA "datatype" (xsdNS ++ "double")] []]]]],
   ow "Individual" [owA "name" "airport:GEG"]
     [ow "type" [owA "name" "airport-ont:Airport"] [],
      ow "DataPropertyValue" [owA "property" "airport-ont:name"]
        [odv (xsdNS ++ "string") "Spokane Intl"],
      ow "ObjectPropertyValue" [owA "property" "location"]
        [ow "Individual" []
          [ow "DataPropertyValue" [owA "property" "latitude"]
             [ow "DataValue" [] [.text "47.6197"]],
           ow "DataPropertyValue" [owA "property" "longitude"]
             [ow "DataValue" [] [.text "-117.5336"]]]]],
   ow "Individual" [owA "name" "layer"] [ow "type" [owA "name" "map:DrawingLayer"] []],
   ow "Individual" [owA "name" "map"]
     [ow "type" [owA "name" "map:Map"] [],
      ow "DataPropertyValue" [owA "property" "map:name"] [odv (xsdNS ++ "string") "Airports"],
      ow "ObjectPropertyValue" [owA "property" "map:layer"] [oind "layer"]],
   ow "SubClassOf" []
     [ow "sub" [] [ocls "map:Location"],
      ow "super" [] [ow "IntersectionOf" []
        [ow "DataRestriction" [owA "property" "map:latitude"]
           [ow "someValuesFrom" [owA "datatype" (xsdNS ++ "double")] []],
         ow "DataRestriction" [owA "property" "map:latitude"]
           [ow "allValuesFrom" [owA "datatype" (xsdNS ++ "double")] []],
         ow "DataRestriction" [owA "property" "map:longitude"]
           [ow "someValuesFrom" [owA "datatype" (xsdNS ++ "double")] []],
         ow "DataRestriction" [owA "property" "map:longitude"]
           [ow "allValuesFrom" [owA "datatype" (xsdNS ++ "double")] []]]]]]

/-- Example 5.1-4: the property declarations between the second and third rule. -/
def xml5_1_4_background2 : List XNode :=
  [ow "ObjectProperty" [owA "name" "map:location", owA "inverseOf" "map:isLocationOf"] [],
   ow "ObjectProperty" [owA "name" "map:object", owA "inverseOf" "map:isObjectOf"] []]

/-- Example 5.1-4 as a whole, placed in an ontology element (the text shows the
  elements without a root). -/
def xml5_1_4 : XNode :=
  sw "Ontology" []
    (xml5_1_4_background1 ++ [xml5_1_4a] ++ xml5_1_4_background2 ++ [xml5_1_4b, xml5_1_4c])

/-- Example 5.1-5 (the built-in atom in the head; `&swrlb;#multiply` and `&xsd;#int` written
  as in `Concrete.lean`). -/
def xml5_1_5 : XNode :=
  rm "imp" [] [rlab "#convertLength",
    ow "Annotation" [] [ow "Documentation" [] [.text "ex2:lengthInInches = ex1:lengthInFeet * 12"]],
    body [dpa "ex1:#lengthInFeet" (rvar "instance") (rvar "feet")],
    head [sw "builtinAtom" [swA "builtin" Builtin.multiply.uri]
            [rvar "inches", rvar "feet", odv (xsdNS ++ "#int") "12"],
          dpa "ex2:#lengthInInches" (rvar "instance") (rvar "inches")]]

/-- Example 5.1-6. -/
def xml5_1_6 : XNode :=
  rm "imp" [] [rlab "#goldDiscount",
    ow "Annotation" []
      [ow "Documentation" [] [.text "Gold customers get a 10% discount on purchases of $500 or more"]],
    body [ipa "ex:#hasStatus" (rvar "customer") (oind "ex:#gold"),
          dpa "ex:#hasTotalPurchase" (rvar "customer") (rvar "total"),
          sw "builtinAtom" [swA "builtin" Builtin.greaterThanOrEqual.uri]
            [rvar "total", odv (xsdNS ++ "int") "500"]],
    head [dpa "ex:#hasDiscount" (rvar "customer") (odv (xsdNS ++ "int") "10")]]

/-! ## Checks: the trees are valid and mean what `Concrete.lean` says -/

/-- Example 5-1 is a variable declaration. -/
theorem xml5_1_ok : (parseOntologyItem? .text xml5_1).isSome = true := by decide

/-- Examples 5-2 to 5-5 give the atoms transcribed in `Concrete.lean`. -/
theorem xml5_atoms :
    (parseAtom? .text xml5_2a).map XAtom.toAtoms = some ex5_2a.toAtoms ∧
    (parseAtom? .text xml5_2b).map XAtom.toAtoms = some ex5_2b.toAtoms ∧
    (parseAtom? .text xml5_3a).map XAtom.toAtoms = some ex5_3a.toAtoms ∧
    (parseAtom? .text xml5_3b).map XAtom.toAtoms = some ex5_3b.toAtoms ∧
    (parseAtom? .text xml5_4a).map XAtom.toAtoms = some ex5_4a.toAtoms ∧
    (parseAtom? .text xml5_4b).map XAtom.toAtoms = some ex5_4b.toAtoms ∧
    (parseAtom? .text xml5_5).map XAtom.toAtoms = some ex5_5.toAtoms := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Examples 5.1-1 to 5.1-6 (the rules) give the rules transcribed in `Concrete.lean`. -/
theorem xml5_1_rules :
    (parseImp? .text xml5_1_1).map XImp.toRule = some ex5_1_1.toRule ∧
    (parseImp? .text xml5_1_2).map XImp.toRule = some ex5_1_2.toRule ∧
    (parseImp? .text xml5_1_3).map XImp.toRule = some ex5_1_3.toRule ∧
    (parseImp? .text xml5_1_4a).map XImp.toRule = some ex5_1_4a.toRule ∧
    (parseImp? .text xml5_1_4b).map XImp.toRule = some ex5_1_4b.toRule ∧
    (parseImp? .text xml5_1_4c).map XImp.toRule = some ex5_1_4c.toRule ∧
    (parseImp? .text xml5_1_5).map XImp.toRule = some ex5_1_5.toRule ∧
    (parseImp? .text xml5_1_6).map XImp.toRule = some ex5_1_6.toRule := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Example 5.1-4 as an ontology: valid, with 12 items (the three rules; two `SubClassOf` axioms
  read as OWL axioms; the individuals `layer` and `map` read as OWL facts; the individual
  `airport:GEG`, whose object property value is an anonymous individual with no counterpart
  in the abstract syntax, and the property declarations carried by name). -/
theorem xml5_1_4_ontology :
    ((parseOntology? .text xml5_1_4).map (fun o => o.items.length)) = some 12 ∧
    ((parseOntology? .text xml5_1_4).map (fun o => o.rules.length)) = some 3 ∧
    ((parseOntology? .text xml5_1_4).map (fun o => o.rules.all Option.isSome)) = some true := by
  refine ⟨rfl, rfl, rfl⟩

/-- Section 5, `swrlx.xsd` against the text: a `differentIndividualsAtom` is not valid under
  the schema's name `differentIndividualAtom`, and a `builtinAtom` without arguments is valid
  under the text and not under the schema (Observations). -/
theorem xml_dialects :
    (parseAtom? .text (sw "differentIndividualsAtom" [] [rvar "x", rvar "y"])).isSome = true ∧
    (parseAtom? .xsd (sw "differentIndividualsAtom" [] [rvar "x", rvar "y"])).isSome = false ∧
    (parseAtom? .xsd (sw "differentIndividualAtom" [] [rvar "x", rvar "y"])).isSome = true ∧
    (parseAtom? .text (sw "builtinAtom" [swA "builtin" Builtin.empty.uri] [])).isSome = true ∧
    (parseAtom? .xsd (sw "builtinAtom" [swA "builtin" Builtin.empty.uri] [])).isSome = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Content models: a property atom needs its required attribute and exactly two objects;
  a class atom needs its two parts; `_head` before `_body` is not an `imp`. -/
theorem xml_invalid :
    (parseAtom? .text (sw "individualPropertyAtom" [] [rvar "x", rvar "y"])).isSome = false ∧
    (parseAtom? .text (sw "individualPropertyAtom" [swA "property" "p"] [rvar "x"])).isSome = false ∧
    (parseAtom? .text (sw "classAtom" [] [rvar "x"])).isSome = false ∧
    (parseAtom? .text (sw "classAtom" [] [rvar "x", ocls "C"])).isSome = false ∧
    (parseImp? .text (rm "imp" [] [head [], body []])).isSome = false ∧
    (parseImp? .text (rm "imp" [] [body [], head []])).isSome = true ∧
    (parseImp? .text (rm "imp" [] [rm "_rlab" [] [], body [], head []])).isSome = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Owl2Verify.SemWeb.Full.Swrl
