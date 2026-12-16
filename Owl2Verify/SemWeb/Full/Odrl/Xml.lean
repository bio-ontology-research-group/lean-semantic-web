import Owl2Verify.SemWeb.Full.Odrl.Examples2

/-!
# ODRL Vocabulary and Expression 2.2, section 5.3: the XML encoding (non-normative)

VOC 5.3 ("This section is non-normative") describes how ODRL policies are written in XML: the
elements and their attributes, the "sets of attributes" each element MUST use, the elements a
Permission, Prohibition and Duty contain, XML linking with `id` / `idref`, and Logical
Constraints that refer to policy-level constraints by `#id`.  This file transcribes it:

* `XNode`: an XML element tree (element name, attributes, children; text content).  Parsing XML
  text is the XML specification and is not modelled: documents are given as trees.  Namespace
  prefixes are resolved by hand: ODRL elements are written by their local name (`Policy`,
  `permission`, ...), Dublin Core elements as `dc:creator`, `dc:issued`.
* `xmlAttrSetsOk`, `xmlIdrefsBare`, `xmlContentOk`: the "MUST be used as defined by one of the
  sets of attributes", "the referring element must have no other content", and the
  REQUIRED child elements.
* `xmlResolve`: XML linking ("Any of these element that has been identified using the id
  attribute can then be referred to by an element with the same name using the idref
  attribute").
* `xmlToPolicy`: the translation of an XML policy to the information model (`Policy`), so that
  the rest of the translation (expansion, validity, evaluation) applies.
* The three XML examples of VOC 5.3, with checks.

Modelling notes: the recursive functions take a `fuel` bound on the nesting depth (`xmlFuel` =
32; ODRL documents nest at most six levels: Policy, rule, duty, consequence, action,
refinement).  A `rightOperand` attribute value is read as an IRI when it starts with `http://`
or `https://`, otherwise as a literal (VOC 5.3 says only "string or IRI").  Full IRIs of the
ODRL and Creative Commons namespaces are written as the prefixed names `odrl:` and `cc:` used by
the rest of the translation.
-/

namespace Owl2Verify.SemWeb.Full.Odrl

/-! ## XML trees -/

/-- An XML node: an element with its attributes (in document order) and children, or text. -/
inductive XNode where
  | elem (name : String) (attrs : List (String × String)) (children : List XNode)
  | text (s : String)
  deriving Repr, Inhabited

/-- The element name (empty for text). -/
def XNode.name : XNode → String
  | .elem n _ _ => n
  | .text _ => ""

/-- The attributes of an element. -/
def XNode.attrs : XNode → List (String × String)
  | .elem _ a _ => a
  | .text _ => []

/-- The children of an element. -/
def XNode.children : XNode → List XNode
  | .elem _ _ c => c
  | .text _ => []

/-- The value of an attribute. -/
def XNode.attr? (x : XNode) (k : String) : Option String :=
  (x.attrs.find? (fun p => p.1 == k)).map (·.2)

/-- The attribute is present. -/
def XNode.has (x : XNode) (k : String) : Bool := (x.attr? k).isSome

/-- Child elements of a given name. -/
def XNode.childrenNamed (x : XNode) (n : String) : List XNode :=
  x.children.filter (fun c => c.name == n)

/-- The text content of an element (concatenated text children). -/
def XNode.textContent (x : XNode) : String :=
  x.children.foldl (fun acc c => match c with
    | .text s => acc ++ s
    | _ => acc) ""

/-- Nesting bound of the recursive functions (modelling note). -/
def xmlFuel : Nat := 32

/-! ## Strings (kernel-reducible helpers) -/

/-- Strip a prefix from a character list. -/
def dropPrefix? : List Char → List Char → Option (List Char)
  | [], s => some s
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then dropPrefix? ps cs else none

/-- Split a character list at spaces, dropping empty pieces ("space separated list"). -/
def splitSpacesAux : List Char → List Char → List String
  | [], cur => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | c :: cs, cur =>
    if c == ' ' then (if cur.isEmpty then splitSpacesAux cs [] else String.ofList cur.reverse :: splitSpacesAux cs [])
    else splitSpacesAux cs (c :: cur)

/-- The space-separated items of an attribute value. -/
def splitSpaces (s : String) : List String := splitSpacesAux s.toList []

/-- The ODRL namespace (VOC 2.1). -/
def odrlNsIri : String := "http://www.w3.org/ns/odrl/2/"
/-- The Creative Commons namespace as used by the vocabulary's identifiers. -/
def ccNsIri : String := "http://creativecommons.org/ns#"

/-- Write a full ODRL or Creative Commons IRI as the prefixed name used in this translation. -/
def compactIri (s : String) : String :=
  match dropPrefix? odrlNsIri.toList s.toList with
  | some r => "odrl:" ++ String.ofList r
  | none => match dropPrefix? ccNsIri.toList s.toList with
    | some r => "cc:" ++ String.ofList r
    | none => s

/-- A `rightOperand` attribute value: an IRI when it starts with `http://` or `https://`,
otherwise a literal (with the `dataType` attribute, if any). -/
def xmlValue (dt : Option String) (s : String) : Value :=
  if (dropPrefix? "http://".toList s.toList).isSome || (dropPrefix? "https://".toList s.toList).isSome
  then .iri (compactIri s) else .lit s (dt.map compactIri)

/-- A local identifier `C1` (attribute `id`) as an IRI: the fragment `#C1` resolved against the
base `base` (the policy's uid; modelling choice, the XML text gives local identifiers no IRI). -/
def localIri (base id : String) : String := base ++ "#" ++ id

/-- A reference `#C1` to a locally identified constraint, resolved against the base. -/
def hashRef (base s : String) : String :=
  match s.toList with
  | '#' :: r => localIri base (String.ofList r)
  | _ => s

/-! ## Attribute sets (VOC 5.3 "MUST be used as defined by one of the sets of attributes") -/

/-- The attributes of `x` are among `allowed` and include all of `required`. -/
def attrSet (x : XNode) (required allowed : List String) : Bool :=
  required.all x.has && x.attrs.all (fun p => allowed.contains p.1)

/-- The four logical operands (IM 2.5.2); a `constraint` element whose `name` is one of them is a
Logical Constraint ("name - an IRI for the leftOperand or logical operand (for Logical
Constraints)"). -/
def xmlLogicalNames : List String := ["odrl:or", "odrl:xone", "odrl:and", "odrl:andSequence"]

/-- The element is a Logical Constraint element. -/
def XNode.isLogical (x : XNode) : Bool :=
  (x.attr? "name").any (fun n => xmlLogicalNames.contains (compactIri n))

/-- VOC 5.3, element by element:

* Policy: "uid - an IRI (REQUIRED)", "type -an IRI (REQUIRED)", conflict, inheritFrom, profile;
* asset: "1. uid (REQUIRED), relation (REQUIRED), type (OPTIONAL), id (OPTIONAL), or 2. idref
  (REQUIRED)";
* party: "1. uid (REQUIRED), function (REQUIRED), type (OPTIONAL), id (OPTIONAL), or 2. idref
  (REQUIRED)";
* duty (also `remedy`, `consequence`, `obligation`, which hold Duty elements): "1. uid
  (OPTIONAL), or 2. id (REQUIRED), or 3. idref (REQUIRED)";
* action: "1. name (REQUIRED), id (OPTIONAL), or 2. idref (REQUIRED)";
* constraint and refinement: "1. name (REQUIRED), operator (REQUIRED), rightOperand and/or
  rightOperandReference (REQUIRED), dataType (OPTIONAL), unit (OPTIONAL), status (OPTIONAL), id
  (OPTIONAL), or 2. idref (REQUIRED)";
* Logical Constraint: "1. name (REQUIRED), rightOperand (REQUIRED)" (with `id` allowed, as for
  every constraint element).

Note that `partOf` and `source`, listed among the asset and party attributes, belong to no set
(Observation 17).  Permission and Prohibition elements have no attributes; other elements
(Dublin Core) are not constrained. -/
def XNode.attrSetOk (x : XNode) : Bool :=
  match x with
  | .text _ => true
  | .elem n _ _ =>
    if n == "Policy" then attrSet x ["uid", "type"] ["uid", "type", "conflict", "inheritFrom", "profile"]
    else if n == "asset" then
      attrSet x ["uid", "relation"] ["uid", "relation", "type", "id"] || attrSet x ["idref"] ["idref"]
    else if n == "party" then
      attrSet x ["uid", "function"] ["uid", "function", "type", "id"] || attrSet x ["idref"] ["idref"]
    else if n == "duty" || n == "remedy" || n == "consequence" || n == "obligation" then
      attrSet x [] ["uid"] || attrSet x ["id"] ["id"] || attrSet x ["idref"] ["idref"]
    else if n == "action" then attrSet x ["name"] ["name", "id"] || attrSet x ["idref"] ["idref"]
    else if n == "constraint" || n == "refinement" then
      (if x.isLogical then attrSet x ["name", "rightOperand"] ["name", "rightOperand", "id"]
       else (x.has "rightOperand" || x.has "rightOperandReference")
         && attrSet x ["name", "operator"] ["name", "operator", "rightOperand",
              "rightOperandReference", "dataType", "unit", "status", "id"])
      || attrSet x ["idref"] ["idref"]
    else if n == "permission" || n == "prohibition" then x.attrs.isEmpty
    else true

/-- Every element of a tree satisfies `p` (fuel-bounded). -/
def XNode.allElems (p : XNode → Bool) : Nat → XNode → Bool
  | 0, _ => true
  | fuel + 1, x => p x && x.children.all (XNode.allElems p fuel)

/-- All elements use one of their attribute sets. -/
def xmlAttrSetsOk (x : XNode) : Bool := XNode.allElems XNode.attrSetOk xmlFuel x

/-- VOC 5.3 XML Linking: "the referring element must have no other content"; and "the use of
the uid and id attribute for the same Duty element is not permitted". -/
def xmlIdrefsBare (x : XNode) : Bool :=
  XNode.allElems (fun y => (!y.has "idref" || (y.attrs.length == 1 && y.children.isEmpty))
    && !(y.has "uid" && y.has "id" && (y.name == "duty" || y.name == "remedy" || y.name == "consequence")))
    xmlFuel x

/-! ## XML linking -/

/-- The elements carrying an `id` attribute, with their identifier (fuel-bounded). -/
def XNode.ids : Nat → XNode → List (String × XNode)
  | 0, _ => []
  | fuel + 1, x =>
    (match x.attr? "id" with
     | some i => [(i, x)]
     | none => []) ++ x.children.flatMap (XNode.ids fuel)

/-- Replace every element with an `idref` by the element of the same name it refers to
("Any of these element that has been identified using the id attribute can then be referred to
by an element with the same name using the idref attribute").  A dangling reference is kept. -/
def XNode.resolveWith (ids : List (String × XNode)) : Nat → XNode → XNode
  | 0, x => x
  | fuel + 1, x =>
    match x with
    | .text s => .text s
    | .elem n as cs =>
      match (as.find? (fun p => p.1 == "idref")).map (·.2) with
      | some r =>
        match ids.find? (fun p => p.1 == r && p.2.name == n) with
        | some (_, y) => XNode.resolveWith ids fuel y
        | none => x
      | none => .elem n as (cs.map (XNode.resolveWith ids fuel))

/-- XML linking resolved over a whole document. -/
def xmlResolve (x : XNode) : XNode := XNode.resolveWith (XNode.ids xmlFuel x) xmlFuel x

/-! ## Required content (VOC 5.3) -/

/-- The child elements a rule element may contain: "The Permission element contains the
following elements: asset (REQUIRED), action (REQUIRED), constraint, party, duty"; Prohibition:
"asset (REQUIRED), action (REQUIRED), constraint, party, remedy"; Duty: "action (REQUIRED),
constraint, asset, party, consequence". -/
def ruleChildren (n : String) : List String :=
  if n == "permission" then ["asset", "action", "constraint", "party", "duty"]
  else if n == "prohibition" then ["asset", "action", "constraint", "party", "remedy"]
  else ["action", "constraint", "asset", "party", "consequence"]

/-- A rule element is a permission, prohibition, or one of the Duty elements. -/
def isRuleElem (n : String) : Bool :=
  ["permission", "prohibition", "obligation", "duty", "remedy", "consequence"].contains n

/-- Required content of the rule elements of a resolved document.  "The Policy element MAY
contain the following policy-level elements that apply to all Rules (see ODRL Rule
Composition): asset, party, and/or action", so a top-level Permission or Prohibition without its
own asset (action) is complete when the Policy has one. -/
def XNode.ruleContentOk (polAsset polAction : Bool) : Nat → XNode → Bool
  | 0, _ => true
  | fuel + 1, x =>
    let n := x.name
    let here :=
      if !isRuleElem n then true
      else
        x.children.all (fun c => match c with
          | .text _ => true
          | .elem m _ _ => (ruleChildren n).contains m)
        && (!(x.childrenNamed "action").isEmpty || (polAction && (n == "permission" || n == "prohibition" || n == "obligation")))
        && (n != "permission" && n != "prohibition" || !(x.childrenNamed "asset").isEmpty || polAsset)
    here && x.children.all (XNode.ruleContentOk polAsset polAction fuel)

/-- The content requirements of a document, checked after XML linking is resolved. -/
def xmlContentOk (x : XNode) : Bool :=
  let y := xmlResolve x
  y.name == "Policy"
  && XNode.ruleContentOk (!(y.childrenNamed "asset").isEmpty) (!(y.childrenNamed "action").isEmpty) xmlFuel y

/-- A well-formed ODRL XML document in the sense of VOC 5.3. -/
def xmlWellFormed (x : XNode) : Bool := xmlAttrSetsOk x && xmlIdrefsBare x && xmlContentOk x

/-! ## Translation to the information model -/

/-- A `constraint` or `refinement` element as a Constraint.  Logical Constraint: the `name` is
the operand, the `rightOperand` the space-separated `#id` references ("The Logical Constraint
... can then refer to these Constraints using its #id ..."; "ODRL XML processing systems MUST
detect the use of #id in the rightOperand in Logical Constraints"; Observation 18).  Constraint: "The Constraint
name attribute is called leftOperand in the ODRL Information Model"; set values are space
separated ("space separated list for set values").  The local `id` becomes the constraint's
`uid`, resolved against `base` (`localIri`). -/
def xmlConstraint (base : String) (x : XNode) : Constraint :=
  if x.isLogical then
    .logical { uid := (x.attr? "id").map (localIri base), operand := (x.attr? "name").map compactIri,
               values := ((x.attr? "rightOperand").map splitSpaces).getD [] |>.map (hashRef base) }
  else
    let op := (x.attr? "operator").map compactIri
    let dt := x.attr? "dataType"
    let setOp := op.any (fun o => (CoreOp.ofIri o).any CoreOp.setBased)
    .atom { uid := (x.attr? "id").map (localIri base), leftOperand := (x.attr? "name").map compactIri, operator := op,
            rightOperand := (x.attr? "rightOperand").map (fun s =>
              if setOp then .many ((splitSpaces s).map (xmlValue dt)) else .one (xmlValue dt s)),
            rightOperandReference := (x.attr? "rightOperandReference").map (fun s =>
              if setOp then .many ((splitSpaces s).map compactIri) else .one (compactIri s)),
            dataType := dt.map compactIri, unit := x.attr? "unit", status := x.attr? "status" }

/-- The refinements (children `refinement`) of an element. -/
def xmlRefinements (base : String) (x : XNode) : List CRef :=
  (x.childrenNamed "refinement").map (fun c => .inline (xmlConstraint base c))

/-- An `asset` or `party` element as an Entity ("The Asset class is a single asset element to
represent both the Asset uid and how it is related to the Rule"). -/
def xmlEntity (base : String) (x : XNode) : Entity :=
  { uid := x.attr? "uid", partOf := ((x.attr? "partOf").map (fun s => [s])).getD [],
    source := x.attr? "source", refinement := xmlRefinements base x,
    collection := (x.attr? "source").isSome || !(x.childrenNamed "refinement").isEmpty }

/-- An `action` element. -/
def xmlAction (base : String) (x : XNode) : ActionExpr :=
  { name := compactIri ((x.attr? "name").getD ""), refinement := xmlRefinements base x }

/-- The asset relations of an element's `asset` children. -/
def xmlRelations (base : String) (x : XNode) : List (IRI × Asset) :=
  (x.childrenNamed "asset").map (fun a => (compactIri ((a.attr? "relation").getD ""), xmlEntity base a))

/-- The party functions of an element's `party` children. -/
def xmlFunctions (base : String) (x : XNode) : List (IRI × Party) :=
  (x.childrenNamed "party").map (fun a => (compactIri ((a.attr? "function").getD ""), xmlEntity base a))

/-- The kind of a rule element ("the Rule class is not represented in the XML encoding, only the
child classes; Permission, Prohibition, and Duty"). -/
def xmlKind (n : String) : RuleKind :=
  if n == "permission" then .permission else if n == "prohibition" then .prohibition else .duty

/-- The link property of a linked Duty element. -/
def xmlLinkProp (n : String) : IRI :=
  if n == "remedy" then "odrl:remedy" else if n == "consequence" then "odrl:consequence"
  else "odrl:duty"

/-- A rule element (resolved document) as a Rule, with its linked Duties (fuel-bounded). -/
def xmlRule (base : String) : Nat → XNode → Rule
  | 0, x => .node { kind := xmlKind x.name } []
  | fuel + 1, x =>
    .node { kind := xmlKind x.name, uid := x.attr? "uid",
            actions := (x.childrenNamed "action").map (xmlAction base),
            relations := xmlRelations base x, functions := xmlFunctions base x,
            constraints := (x.childrenNamed "constraint").map (fun c => .inline (xmlConstraint base c)) }
      ((x.children.filter (fun c => c.name == "duty" || c.name == "remedy" || c.name == "consequence")).map
        (fun c => (xmlLinkProp c.name, xmlRule base fuel c)))

/-- The Policy subclass named by the `type` attribute ("The type attribute is used to express the
ODRL Policy subclass"). -/
def xmlPolicyType (s : String) : PolicyType :=
  let t := compactIri s
  if t == "odrl:Policy" then .policy else if t == "odrl:Set" then .set
  else if t == "odrl:Offer" then .offer else if t == "odrl:Agreement" then .agreement
  else if t == "odrl:Assertion" then .assertion else if t == "odrl:Privacy" then .privacy
  else if t == "odrl:Request" then .request else if t == "odrl:Ticket" then .ticket
  else .other t

/-- A Policy element (after XML linking) as a Policy: attributes uid, type, conflict, inheritFrom,
profile; rule elements; policy-level asset, party and action elements (shared properties, IM
2.7.1); policy-level constraint elements ("Constraints referenced by either another constraint
element or Logical Constraint within a Rule. Note that these Constraints are not to be
interpreted as a direct constraint of all Rules"), which form the constraint store; Dublin Core
`dc:creator` and `dc:issued`. -/
def xmlToPolicy (x0 : XNode) : Policy :=
  let x := xmlResolve x0
  let base := (x.attr? "uid").getD ""
  let rules (n : String) := (x.childrenNamed n).map (xmlRule base xmlFuel)
  { ptype := ((x.attr? "type").map xmlPolicyType).getD .policy,
    uid := x.attr? "uid",
    profile := (x.attr? "profile").toList,
    inheritFrom := (x.attr? "inheritFrom").toList,
    conflict := ((x.attr? "conflict").map compactIri).toList,
    permission := rules "permission", prohibition := rules "prohibition",
    obligation := rules "obligation",
    actions := (x.childrenNamed "action").map (xmlAction base),
    relations := xmlRelations base x, functions := xmlFunctions base x,
    constraintStore := (x.childrenNamed "constraint").map (xmlConstraint base),
    metadata := { creator := (x.childrenNamed "dc:creator").map XNode.textContent,
                  issued := ((x.childrenNamed "dc:issued").head?).map XNode.textContent } }

/-! ## The examples of VOC 5.3 -/

/-- Element helper. -/
def xe (n : String) (as : List (String × String)) (cs : List XNode := []) : XNode := .elem n as cs

/-- VOC 5.3 Example 1: an Agreement with policy-level asset and parties and two permissions. -/
def xmlEx1 : XNode :=
  xe "Policy" [("type", "http://www.w3.org/ns/odrl/2/Agreement"),
               ("uid", "http://example.com/policy:9001"),
               ("profile", "http://example.com/odrl:profile:10X")]
    [xe "dc:creator" [] [.text "Acme Enterprises"],
     xe "dc:issued" [] [.text "2017-01-01T12:00"],
     xe "asset" [("uid", "http://example.com/music:4545"), ("relation", "http://www.w3.org/ns/odrl/2/target")],
     xe "party" [("uid", "http://example.com/sony"), ("function", "http://www.w3.org/ns/odrl/2/assigner")],
     xe "party" [("uid", "http://example.com/billie"), ("function", "http://www.w3.org/ns/odrl/2/assignee")],
     xe "permission" []
       [xe "action" [("name", "http://www.w3.org/ns/odrl/2/play")],
        xe "duty" [] [xe "action" [("name", "http://www.w3.org/ns/odrl/2/acceptTracking")]]],
     xe "permission" []
       [xe "action" [("name", "http://www.w3.org/ns/odrl/2/distribute")],
        xe "constraint" [("name", "http://www.w3.org/ns/odrl/2/spatial"),
                         ("operator", "http://www.w3.org/ns/odrl/2/eq"),
                         ("rightOperand", "http://vocab.getty.edu/tgn/1000080")],
        xe "duty" []
          [xe "action" [("name", "http://www.w3.org/ns/odrl/2/compensate")]
             [xe "refinement" [("name", "http://www.w3.org/ns/odrl/2/payAmount"),
                               ("operator", "http://www.w3.org/ns/odrl/2/eq"),
                               ("rightOperand", "5000.00"),
                               ("unit", "http://dbpedia.org/resource/Euro")]]]]]

/-- VOC 5.3 Example 2: XML linking; the prohibition refers to the permission's asset, action and
parties by `idref`, with its own constraint. -/
def xmlEx2 : XNode :=
  xe "Policy" [("type", "http://www.w3.org/ns/odrl/2/Set"),
               ("uid", "http://example.com/policy:Z1XZ"),
               ("profile", "http://example.com/odrl:profile:10X")]
    [xe "permission" []
       [xe "asset" [("id", "as1"), ("uid", "http://example.com/music:1234908"),
                    ("relation", "http://www.w3.org/ns/odrl/2/target")],
        xe "action" [("id", "ac1"), ("name", "http://www.w3.org/ns/odrl/2/play")],
        xe "constraint" [("id", "c1"), ("name", "http://www.w3.org/ns/odrl/2/spatial"),
                         ("operator", "http://www.w3.org/ns/odrl/2/eq"),
                         ("rightOperand", "http://www.itu.int/tML/tML-ISO-3166:it")],
        xe "party" [("id", "p1"), ("uid", "http://example.com/sony:10"),
                    ("function", "http://www.w3.org/ns/odrl/2/assigner")],
        xe "party" [("id", "p2"), ("uid", "http://example.com/billie:888"),
                    ("function", "http://www.w3.org/ns/odrl/2/assignee")]],
     xe "prohibition" []
       [xe "asset" [("idref", "as1")],
        xe "action" [("idref", "ac1")],
        xe "constraint" [("name", "http://www.w3.org/ns/odrl/2/spatial"),
                         ("operator", "http://www.w3.org/ns/odrl/2/eq"),
                         ("rightOperand", "http://www.itu.int/tML/tML-ISO-3166:fr")],
        xe "party" [("idref", "p1")],
        xe "party" [("idref", "p2")]]]

/-- VOC 5.3 Example 3: a Logical Constraint (`xone`) referring to the policy-level constraints C1
and C2.  The example prints the two constraints after `</o:Policy>` and a "..."; they are placed
inside the Policy element, as the text says ("Constraint objects can be expressed at the Policy
level and locally identified with the id attribute"). -/
def xmlEx3 : XNode :=
  xe "Policy" [("type", "http://www.w3.org/ns/odrl/2/Offer"),
               ("uid", "http://example.com/policy:9001"),
               ("profile", "http://example.com/odrl:profile:10X")]
    [xe "party" [("uid", "http://example.com/billie"), ("function", "http://www.w3.org/ns/odrl/2/assignee")],
     xe "permission" []
       [xe "asset" [("uid", "http://example.com/music:4545"), ("relation", "http://www.w3.org/ns/odrl/2/target")],
        xe "action" [("name", "http://www.w3.org/ns/odrl/2/distribute")],
        xe "constraint" [("name", "http://www.w3.org/ns/odrl/2/xone"), ("rightOperand", "#C1 #C2")]],
     xe "constraint" [("id", "C1"), ("name", "http://www.w3.org/ns/odrl/2/spatial"),
                      ("operator", "http://www.w3.org/ns/odrl/2/eq"),
                      ("rightOperand", "http://vocab.getty.edu/tgn/1000080")],
     xe "constraint" [("id", "C2"), ("name", "http://www.w3.org/ns/odrl/2/spatial"),
                      ("operator", "http://www.w3.org/ns/odrl/2/eq"),
                      ("rightOperand", "http://vocab.getty.edu/tgn/1000090")]]

end Owl2Verify.SemWeb.Full.Odrl

namespace Owl2Verify.SemWeb.Full.Odrl.Examples

open Owl2Verify.SemWeb.Full.Odrl

/-- The three XML examples use their attribute sets, bare `idref`s and the required content. -/
theorem xml_examples_wellFormed :
    xmlWellFormed xmlEx1 = true ∧ xmlWellFormed xmlEx2 = true ∧ xmlWellFormed xmlEx3 = true := by
  decide +kernel

/-- Violations are detected: an asset with an extra attribute besides `idref`; a Duty with both
`uid` and `id`; a Policy without `uid`; a permission without action (and no policy-level
action); a constraint with neither right operand attribute.  The same document without these
faults is accepted. -/
theorem xml_violations_detected :
    xmlWellFormed (xe "Policy" [("uid", "u"), ("type", "t")]
      [xe "permission" [] [xe "asset" [("idref", "a"), ("uid", "x")], xe "action" [("name", "n")]]]) = false
    ∧ xmlWellFormed (xe "Policy" [("uid", "u"), ("type", "t")]
      [xe "permission" [] [xe "asset" [("uid", "x"), ("relation", "r")], xe "action" [("name", "n")],
        xe "duty" [("uid", "d"), ("id", "d1")] [xe "action" [("name", "m")]]]]) = false
    ∧ xmlWellFormed (xe "Policy" [("type", "t")]
      [xe "permission" [] [xe "asset" [("uid", "x"), ("relation", "r")], xe "action" [("name", "n")]]]) = false
    ∧ xmlWellFormed (xe "Policy" [("uid", "u"), ("type", "t")]
      [xe "permission" [] [xe "asset" [("uid", "x"), ("relation", "r")]]]) = false
    ∧ xmlWellFormed (xe "Policy" [("uid", "u"), ("type", "t")]
      [xe "permission" [] [xe "asset" [("uid", "x"), ("relation", "r")], xe "action" [("name", "n")],
        xe "constraint" [("name", "l"), ("operator", "o")]]]) = false
    ∧ xmlWellFormed (xe "Policy" [("uid", "u"), ("type", "t")]
      [xe "permission" [] [xe "asset" [("uid", "x"), ("relation", "r")], xe "action" [("name", "n")]]]) = true := by
  decide +kernel

/-- Example 1 translated and expanded (IM 2.7, 2.7.1). -/
def xmlQ1 : Policy := (xmlToPolicy xmlEx1).expand []
/-- Example 2 translated and expanded. -/
def xmlQ2 : Policy := (xmlToPolicy xmlEx2).expand []
/-- Example 3 translated and expanded. -/
def xmlQ3 : Policy := (xmlToPolicy xmlEx3).expand []
/-- The permission of Example 2. -/
def xmlPerm2 : Rule := xmlQ2.permission.headD (perm [] [])
/-- The prohibition of Example 2. -/
def xmlProh2 : Rule := xmlQ2.prohibition.headD (proh [] [])
/-- The permission of Example 3. -/
def xmlPerm3 : Rule := xmlQ3.permission.headD (perm [] [])
/-- A world in which the place of use (left operand `spatial`) is `c`. -/
def wSpatial (c : String) : World := { w0 with leftValue := lv .rule "odrl:spatial" [.iri c] }
/-- Playing the music of Example 2 by its assignee. -/
def evPlayZ1XZ : Event :=
  { action := "odrl:play", target := some "http://example.com/music:1234908",
    actor := some "http://example.com/billie:888" }

/-- VOC 5.3 Example 1 "the target asset and assigner and assignee parties are defined at the
policy-level, and hence, are applied to both permission rules": the translated policy is an
Agreement with two permissions; after expansion (IM 2.7.1) both have the target, the assigner and
the assignee, the first the duty to accept tracking, the second the compensation duty. -/
theorem xml_ex1_translation :
    (xmlToPolicy xmlEx1).ptype = .agreement
    ∧ (xmlToPolicy xmlEx1).metadata.creator = ["Acme Enterprises"]
    ∧ xmlQ1.permission.length = 2
    ∧ xmlQ1.permission.all (fun r =>
        r.core.relations == [("odrl:target", Entity.ofUid "http://example.com/music:4545")]
        && listEquiv (r.core.functions.map (·.1)) ["odrl:assigner", "odrl:assignee"])
    ∧ (xmlQ1.permission.map (fun r => r.core.actions.map (·.name)))
        = [["odrl:play"], ["odrl:distribute"]]
    ∧ (xmlQ1.permission.map (fun r => (r.linked "odrl:duty").map (fun d => d.core.actions.map (·.name))))
        = [[["odrl:acceptTracking"]], [["odrl:compensate"]]] := by
  decide +kernel

/-- VOC 5.3 Example 1: the only violated MUST is the non-normative VOC 4.5 rule that a
`payAmount` right operand be an `xsd:decimal` (the XML example gives no `dataType`), so the
policy conforms to the normative text. -/
theorem xml_ex1_validity :
    (xmlToPolicy xmlEx1).mustViolations exCfg [] = [Req.rightOperandType]
    ∧ (xmlToPolicy xmlEx1).normativeValidB exCfg [] = true := by
  decide +kernel

/-- The asset relations of a rule, as (relation, uid) pairs. -/
def relUids (r : Rule) : List (IRI × Option IRI) := r.core.relations.map (fun p => (p.1, p.2.uid))
/-- The party functions of a rule, as (function, uid) pairs. -/
def fnUids (r : Rule) : List (IRI × Option IRI) := r.core.functions.map (fun p => (p.1, p.2.uid))
/-- The single right operand values of a rule's atomic inline constraints. -/
def rightVals (r : Rule) : List Value :=
  r.core.constraints.flatMap (fun c => match c with
    | .inline (.atom a) => (a.rightOperand.map RightVal.values).getD []
    | _ => [])

/-- VOC 5.3 Example 2 "the Prohibition refers to elements defined in the Permission, except for
the Constraint element": after XML linking the prohibition has the permission's asset, action and
parties, and its own constraint (France instead of Italy). -/
theorem xml_ex2_linking :
    relUids xmlProh2 = [("odrl:target", some "http://example.com/music:1234908")]
    ∧ relUids xmlPerm2 = [("odrl:target", some "http://example.com/music:1234908")]
    ∧ xmlProh2.core.actions.map (·.name) = ["odrl:play"]
    ∧ xmlPerm2.core.actions.map (·.name) = ["odrl:play"]
    ∧ fnUids xmlProh2 = [("odrl:assigner", some "http://example.com/sony:10"),
                          ("odrl:assignee", some "http://example.com/billie:888")]
    ∧ fnUids xmlPerm2 = [("odrl:assigner", some "http://example.com/sony:10"),
                          ("odrl:assignee", some "http://example.com/billie:888")]
    ∧ rightVals xmlPerm2 = [.iri "http://www.itu.int/tML/tML-ISO-3166:it"]
    ∧ rightVals xmlProh2 = [.iri "http://www.itu.int/tML/tML-ISO-3166:fr"] := by
  decide +kernel

/-- VOC 5.3 Example 2: the translated Set has no violated MUST. -/
theorem xml_ex2_valid : (xmlToPolicy xmlEx2).validB exCfg [] = true := by
  decide +kernel

/-- VOC 5.3 Example 2 "In this case, the assignee can play the music asset in Italy but not in
France": in Italy the permission allows playing and the prohibition does not apply, in France the
reverse. -/
theorem xml_ex2_italy_not_france :
    (wSpatial "http://www.itu.int/tML/tML-ISO-3166:it").permits [] xmlPerm2 evPlayZ1XZ = true
    ∧ (wSpatial "http://www.itu.int/tML/tML-ISO-3166:it").prohibits [] xmlProh2 evPlayZ1XZ = false
    ∧ (wSpatial "http://www.itu.int/tML/tML-ISO-3166:fr").permits [] xmlPerm2 evPlayZ1XZ = false
    ∧ (wSpatial "http://www.itu.int/tML/tML-ISO-3166:fr").prohibits [] xmlProh2 evPlayZ1XZ = true := by
  decide +kernel

/-- VOC 5.3 Example 3: the Logical Constraint is an `xone` over the store constraints `C1`, `C2`
(local identifiers resolved against the policy uid). -/
theorem xml_ex3_logical :
    xmlPerm3.core.constraints = [.inline (.logical { operand := some "odrl:xone", values := ["http://example.com/policy:9001#C1", "http://example.com/policy:9001#C2"] })]
    ∧ xmlQ3.constraintStore.map Constraint.uid
        = [some "http://example.com/policy:9001#C1", some "http://example.com/policy:9001#C2"] := by
  decide +kernel

/-- VOC 5.3 Example 3: the permission is active in each of the two places and not elsewhere. -/
theorem xml_ex3_active :
    (wSpatial "http://vocab.getty.edu/tgn/1000080").active xmlQ3.constraintStore xmlPerm3 = true
    ∧ (wSpatial "http://vocab.getty.edu/tgn/1000090").active xmlQ3.constraintStore xmlPerm3 = true
    ∧ (wSpatial "http://vocab.getty.edu/tgn/7000000").active xmlQ3.constraintStore xmlPerm3 = false := by
  decide +kernel

/-- VOC 5.3 Example 3 is an Offer with an assignee and no assigner, so it violates IM 2.1.2 "An
ODRL Policy of subclass Offer: MUST have one assigner property value" (Observation 20), and
nothing else. -/
theorem xml_ex3_offer_without_assigner :
    (xmlToPolicy xmlEx3).mustViolations exCfg [] = [Req.offerAssigner] := by
  decide +kernel

/-- VOC 5 "Implementations of ODRL expressions must be serialised using the UTF-8 character
encoding": a serialisation is the byte sequence of a document, and it conforms exactly when it is
well-formed UTF-8 (the delegated Unicode encoding is `ByteArray.validateUTF8`). -/
def Utf8Serialised (bytes : ByteArray) : Prop := ByteArray.validateUTF8 bytes = true

/-- The UTF-8 serialisation of a document text (an ODRL expression written as JSON-LD, RDF or
XML text) conforms. -/
def serialiseUtf8 (document : String) : ByteArray := document.toUTF8

/-- A text with non-ASCII characters (the context's `odrl:` document, `é`) serialises to UTF-8
that conforms; a lone byte `0xFF` does not. -/
theorem utf8_serialisation_checks :
    Utf8Serialised (serialiseUtf8 "{\"@context\": \"http://www.w3.org/ns/odrl.jsonld\", \"uid\": \"caf\u00e9\"}")
    ∧ ¬ Utf8Serialised (ByteArray.mk #[0xFF]) := by
  unfold Utf8Serialised serialiseUtf8
  constructor <;> decide +kernel

end Owl2Verify.SemWeb.Full.Odrl.Examples
