import LeanSemanticWeb.Specs.LabOp.Tables
/-!
  LeanSemanticWeb.Specs.LabOp.Imports

  §3 "SBOL Imports: Identifiers, Primitive Types, and Classes", the parts that need the class
  tables:

  * §3.6 the SBOL classes Identified, TopLevel and Component, §3.7 the PROV-O classes Activity,
    Association and Agent, §3.8 om:Measure, as class descriptions in the same form as §4 and §5;
  * §3.4 LabOP types: most specific type, disjointness, redundant types;
  * §3.5 object closure and the four rules of document composition;
  * §3.6.1 and §3.6.2 the rules on `displayId` and `hasNamespace`.
-/

namespace LeanSemanticWeb.Specs.LabOp

def cIdentified : ClassId := ⟨.sbol, lcs% "Identified"⟩
def cTopLevel : ClassId := ⟨.sbol, lcs% "TopLevel"⟩
def cActivity : ClassId := ⟨.prov, lcs% "Activity"⟩

def pDisplayId : PropId := ⟨.sbol, lcs% "displayId"⟩
def pHasNamespace : PropId := ⟨.sbol, lcs% "hasNamespace"⟩
def pStartedAtTime : PropId := ⟨.prov, lcs% "startedAtTime"⟩
def pEndedAtTime : PropId := ⟨.prov, lcs% "endedAtTime"⟩
/-- §3.7.1 "An prov:Activity MAY have one or more type properties". The text prints the name
without a namespace here and as "prov:type" in §5.3; SBOL 3 defines it as `sbol:type`. The
SBOL reading is used ("the SBOL specification should be held correct", §3). -/
def pActivityType : PropId := ⟨.sbol, lcs% "type"⟩

/-- §3.6.1 `sbol:Identified`: "the Identified class includes the following properties:
displayId, name, description, prov:wasDerivedFrom, and prov:wasGeneratedBy"; the list below it
adds hasMeasure. -/
def sbolIdentified : ClassSpec where
  id := cIdentified
  sec := lcs% "3.6.1"
  parent := none
  specializations := []
  props := [
    ⟨pDisplayId, .optional, .value, .prim .string⟩,
    ⟨⟨.sbol, lcs% "name"⟩, .optional, .value, .prim .string⟩,
    ⟨⟨.sbol, lcs% "description"⟩, .optional, .value, .prim .string⟩,
    ⟨⟨.prov, lcs% "wasDerivedFrom"⟩, .zeroOrMore, .value, .uri⟩,
    ⟨⟨.prov, lcs% "wasGeneratedBy"⟩, .zeroOrMore, .value, .uri⟩,
    ⟨⟨.sbol, lcs% "hasMeasure"⟩, .zeroOrMore, .reference, .cls ⟨.om, lcs% "Measure"⟩⟩ ]

/-- §3.6.2 `sbol:TopLevel`: "The hasNamespace property is REQUIRED and MUST contain a single
URI"; "The hasAttachment property MAY have any number of URIs". -/
def sbolTopLevel : ClassSpec where
  id := cTopLevel
  sec := lcs% "3.6.2"
  parent := some cIdentified
  specializations := []
  props := [
    ⟨pHasNamespace, .required, .value, .uri⟩,
    ⟨⟨.sbol, lcs% "hasAttachment"⟩, .zeroOrMore, .reference, .cls ⟨.sbol, lcs% "Attachment"⟩⟩ ]

/-- §3.6.3 `sbol:Component`. The section does not name its parent; SBOL 3 makes it a TopLevel.
"The type property MUST have one or more URIs"; the other properties "MAY have any number of
URIs", hasInterface is OPTIONAL with one. -/
def sbolComponent : ClassSpec where
  id := ⟨.sbol, lcs% "Component"⟩
  sec := lcs% "3.6.3"
  parent := some cTopLevel
  specializations := []
  props := [
    ⟨⟨.sbol, lcs% "type"⟩, .oneOrMore, .value, .uri⟩,
    ⟨⟨.sbol, lcs% "hasFeature"⟩, .zeroOrMore, .reference, .cls ⟨.sbol, lcs% "Feature"⟩⟩,
    ⟨⟨.sbol, lcs% "role"⟩, .zeroOrMore, .value, .uri⟩,
    ⟨⟨.sbol, lcs% "hasSequence"⟩, .zeroOrMore, .reference, .cls ⟨.sbol, lcs% "Sequence"⟩⟩,
    ⟨⟨.sbol, lcs% "hasConstraint"⟩, .zeroOrMore, .reference, .cls ⟨.sbol, lcs% "Constraint"⟩⟩,
    ⟨⟨.sbol, lcs% "hasInteraction"⟩, .zeroOrMore, .reference, .cls ⟨.sbol, lcs% "Interaction"⟩⟩,
    ⟨⟨.sbol, lcs% "hasInterface"⟩, .optional, .reference, .cls ⟨.sbol, lcs% "Interface"⟩⟩,
    ⟨⟨.sbol, lcs% "hasModel"⟩, .zeroOrMore, .reference, .cls ⟨.sbol, lcs% "Model"⟩⟩ ]

/-- §3.7.1 `prov:Activity`. The section does not name its parent; SBOL 3 makes it a TopLevel.
"MAY have one or more type properties, each of type URI"; startedAtTime and endedAtTime are
OPTIONAL DateTime values; "MAY have one or more qualifiedAssociation properties". -/
def provActivity : ClassSpec where
  id := cActivity
  sec := lcs% "3.7.1"
  parent := some cTopLevel
  specializations := []
  props := [
    ⟨pActivityType, .zeroOrMore, .value, .uri⟩,
    ⟨pStartedAtTime, .optional, .value, .dateTime⟩,
    ⟨pEndedAtTime, .optional, .value, .dateTime⟩,
    ⟨⟨.prov, lcs% "qualifiedAssociation"⟩, .zeroOrMore, .reference, .cls ⟨.prov, lcs% "Association"⟩⟩ ]

/-- §3.7.2 `prov:Association`: "The agent property is REQUIRED and MUST contain a URI that
refers to an Agent object"; "MAY have one or more hadRole properties, each of type URI". -/
def provAssociation : ClassSpec where
  id := ⟨.prov, lcs% "Association"⟩
  sec := lcs% "3.7.2"
  parent := some cIdentified
  specializations := []
  props := [
    ⟨⟨.prov, lcs% "agent"⟩, .required, .reference, .cls ⟨.prov, lcs% "Agent"⟩⟩,
    ⟨⟨.prov, lcs% "hadRole"⟩, .zeroOrMore, .value, .uri⟩ ]

/-- §3.7.3 `prov:Agent`: no property stated. -/
def provAgent : ClassSpec where
  id := ⟨.prov, lcs% "Agent"⟩
  sec := lcs% "3.7.3"
  parent := some cTopLevel
  specializations := []
  props := []

/-- §3.8.1 `om:Measure`: "The hasNumericalValue property is REQUIRED and MUST contain a single
float"; "The hasUnit property is REQUIRED and MUST contain a URI that refers to a om:Unit";
"The type property MAY contain any number of URIs". -/
def omMeasure : ClassSpec where
  id := ⟨.om, lcs% "Measure"⟩
  sec := lcs% "3.8.1"
  parent := some cIdentified
  specializations := []
  props := [
    ⟨⟨.om, lcs% "hasNumericalValue"⟩, .required, .value, .prim .float⟩,
    ⟨⟨.om, lcs% "hasUnit"⟩, .required, .value, .uri⟩,
    ⟨⟨.sbol, lcs% "type"⟩, .zeroOrMore, .value, .uri⟩ ]

/-- §3.6 to §3.8: the imported classes. -/
def importedClasses : List ClassSpec :=
  [sbolIdentified, sbolTopLevel, sbolComponent, provActivity, provAssociation, provAgent, omMeasure]

/-- All class descriptions of the specification. -/
def allClasses : List ClassSpec := importedClasses ++ umlClasses ++ labopClasses

/-- §3.7.1 "The startedAtTime property is OPTIONAL … If this property is present, then the
endedAtTime property is REQUIRED." -/
def activityTimesOk (o : Obj) : Bool :=
  (o.values pStartedAtTime).isEmpty || !(o.values pEndedAtTime).isEmpty

/-! ## §3.4 LabOP types -/

/-- The classes that the text calls abstract: §3.6.1 "the Identified abstract class", §3.6.2
"TopLevel is an abstract class", §4.7 "ActivityNode is an abstract class", §4.7.3 "An
ExecutableNode is an abstract class", §4.7.3.1 "A CallAction is an abstract class", §4.8 "An
ActivityEdge is an abstract class". (§2.2 says that the diagrams show abstract classes with
italicised names; the diagram sources set no italics.) -/
def abstractInText : List ClassId :=
  [cIdentified, cTopLevel, ⟨.uml, lcs% "ActivityNode"⟩, ⟨.uml, lcs% "ExecutableNode"⟩,
   ⟨.uml, lcs% "CallAction"⟩, ⟨.uml, lcs% "ActivityEdge"⟩]

/-- §3.4 "LabOP does not use multiple inheritance: all LabOP classes are disjoint except with
respect to their abstract parent classes", read literally: two different classes are disjoint
unless one is an abstract class from which the other is derived. "The same rules apply to the
UML namespace, the SBOL namespace, and all unions thereof." -/
def disjointLiteral (c d : ClassId) : Bool :=
  decide (c ≠ d) &&
  !((ancestors allClasses c).contains d && abstractInText.contains d) &&
  !((ancestors allClasses d).contains c && abstractInText.contains c)

/-- §3.4 the reading that the example supports ("a Protocol would have this rdfType and not also
include rdfTypes for classes that it inherits from, such as uml:Activity"): two classes are
disjoint unless one is derived from the other. -/
def disjointIntended (c d : ClassId) : Bool :=
  !(isA allClasses c d) && !(isA allClasses d c)

/-- §3.4 "an object MUST NOT be given two rdfType properties referring to disjoint classes". -/
def typesOk (disjoint : ClassId → ClassId → Bool) (o : Obj) : Bool :=
  o.types.all fun c => o.types.all fun d => !disjoint c d

/-- §3.4 "All LabOP objects are given the most specific rdfType … that defines the type of the
object": some type of the object is derived from all its other types. -/
def hasMostSpecificType (o : Obj) : Bool :=
  o.types.any fun c => o.types.all fun d => isA allClasses c d

/-- §3.4 "An object MAY have redundant rdfType properties for its parent types, but this is NOT
RECOMMENDED": the types that are ancestors of another type of the object. -/
def redundantTypes (o : Obj) : List ClassId :=
  o.types.filter fun d => o.types.any fun c => (ancestors allClasses c).contains d

/-- §3.4 "properties in the LabOP namespace should only be used by objects with a LabOP
rdfType". -/
def labopPropsOnLabopObjects (o : Obj) : Bool :=
  !(o.props.any fun pv => decide (pv.1.ns = .labop)) || o.types.any fun c => decide (c.ns = .labop)

/-- §3.2 "The LabOP namespace MUST NOT be used for any entities or properties not defined in this
specification": every class and property of an object that lies in the LabOP namespace is one
of those described. -/
def labopNamespaceUseOk (o : Obj) : Bool :=
  (o.types.all fun c => decide (c.ns ≠ .labop) || (specOf allClasses c).isSome) &&
  (o.props.all fun pv => decide (pv.1.ns ≠ .labop) ||
    (allStatements allClasses).any fun cp => decide (cp.2.id = pv.1))

/-! ## §3.6.1, §3.6.2 displayId and hasNamespace -/

/-- §3.6.1 "its string value MUST be composed of only alphanumeric or underscore characters and
MUST NOT begin with a digit." Alphanumeric is taken as ASCII letters and digits. The empty
string satisfies the sentence. -/
def validDisplayId (s : Str) : Bool :=
  s.all (fun c => c.isAlphanum || c == '_') &&
  (match s with | c :: _ => !c.isDigit | [] => true)

/-- §3.1 "Whenever a TopLevel object's URI is a URL (e.g., following the conventions of HTTP(S)
rather than a UUID)": taken as starting with `http://` or `https://`. -/
def isUrl (u : URI) : Bool := (lcs% "http://").isPrefixOf u || (lcs% "https://").isPrefixOf u

/-- §3.6.1 "The displayId property is an OPTIONAL identifier … (and REQUIRED for objects with URL
identifiers)", with the rule on its characters. -/
def displayIdOk (o : Obj) : Bool :=
  (!isUrl o.uri || (o.values pDisplayId).length == 1) &&
  (o.values pDisplayId).all fun v => match v with
    | .lit _ s => validDisplayId s
    | .ref _ => false

/-- §3.6.2 "If the URI for the TopLevel object is a URL, then the URI of the hasNamespace property
MUST prefix match that URL." -/
def namespaceOk (o : Obj) : Bool :=
  !isUrl o.uri || (o.values pHasNamespace).all fun v => match v with
    | .ref ns => ns.isPrefixOf o.uri
    | .lit _ _ => false

/-- §3.6.2 "TopLevel objects are never nested inside of any other object as a child object":
whether a class is derived from `sbol:TopLevel`. -/
def isTopLevelClass (c : ClassId) : Bool := isA allClasses c cTopLevel

/-- §3.6.2 "The TopLevel classes defined in LabOP are Protocol and Primitive." -/
def topLevelClassesStated : List ClassId := [⟨.labop, lcs% "Protocol"⟩, ⟨.labop, lcs% "Primitive"⟩]

/-! ## §3.5 Object closure and document composition -/

/-- §3.5 "any statement of the form 'X predicate Y' that is not present can be assumed to be
false": whether the document holds the statement. -/
def Doc.holds (d : Doc) (x : URI) (p : PropId) (y : Value) : Bool :=
  d.any fun o => decide (o.uri = x) && o.props.contains (p, y)

/-- The objects a given object refers to through owning (composite) properties. Which
properties own their value is an input: §2.2 leaves it to the diagrams. -/
def childUris (owns : PropId → Bool) (o : Obj) : List URI :=
  o.props.filterMap fun pv => match pv.2 with
    | .ref u => if owns pv.1 then some u else none
    | .lit _ _ => none

/-- §3.5 "any document containing an object also contains all of its child objects". -/
def childrenPresent (owns : PropId → Bool) (d : Doc) : Bool :=
  d.all fun o => (childUris owns o).all fun u => (d.lookup u).isSome

/-- §2.2 "it is REQUIRED that the value of each composite aggregation property is a unique LabOP
object (that is, not the value for more than one such property)". -/
def childrenUnique (owns : PropId → Bool) (d : Doc) : Bool :=
  decide ((d.flatMap (childUris owns)).Nodup)

/-- §3.1 rule 3 for a document: every child has the URL `[parent]/[displayId]`. -/
def childUrlsOk (owns : PropId → Bool) (d : Doc) : Bool :=
  d.all fun o => (childUris owns o).all fun u =>
    match d.lookup u with
    | some c => (c.values pDisplayId).any fun v => match v with
        | .lit _ s => decide (u = childUrl o.uri s)
        | .ref _ => false
    | none => true

/-- An object and all objects below it (fuel: the size of the document). -/
def subtreeAux (owns : PropId → Bool) (d : Doc) : Nat → URI → List URI
  | 0, u => [u]
  | n + 1, u =>
    match d.lookup u with
    | some o => u :: (childUris owns o).flatMap (subtreeAux owns d n)
    | none => [u]

/-- §3.5 rule 1 "Any subset of TopLevel objects in a valid LabOP document is also a valid LabOP
document": the document made of the chosen TopLevel objects and everything below them. -/
def subDocument (owns : PropId → Bool) (d : Doc) (tops : List URI) : Doc :=
  let keep := tops.flatMap (subtreeAux owns d d.length)
  d.filter fun o => keep.contains o.uri

/-- §3.5 rule 1 as a property of a notion of validity. -/
def SubsetClosed (owns : PropId → Bool) (valid : Doc → Prop) : Prop :=
  ∀ d tops, valid d → valid (subDocument owns d tops)

/-- §3.5 rule 2 "Any disjoint set of TopLevel objects from different LabOP documents MAY be
composed to form a new LabOP document. The result is not guaranteed to be valid". -/
def compose (d₁ d₂ : Doc) : Option Doc :=
  if d₁.all (fun o => (d₂.lookup o.uri).isNone) then some (d₁ ++ d₂) else none

/-- §3.5 rules 3 and 4: "equivalent sets of property assertions". -/
def sameAssertions (a b : Obj) : Bool :=
  a.props.all (b.props.contains ·) && b.props.all (a.props.contains ·) &&
  a.types.all (b.types.contains ·) && b.types.all (a.types.contains ·)

/-- §3.5 rule 3 "If two TopLevel objects in different LabOP documents have the same identity and
both they and their child objects contain equivalent sets of property assertions, then they MAY
be treated as identical and freely merged" (for the object itself; children are compared the
same way). -/
def mayMerge (a b : Obj) : Bool := decide (a.uri = b.uri) && sameAssertions a b

/-- §3.5 rule 4 "If two TopLevel objects in different LabOP documents have the same identity but
different property values, then they MUST be considered different (possibly conflicting)
versions". -/
def differentVersions (a b : Obj) : Bool := decide (a.uri = b.uri) && !sameAssertions a b

end LeanSemanticWeb.Specs.LabOp
