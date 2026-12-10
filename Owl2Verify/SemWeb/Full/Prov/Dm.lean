/-!
  Owl2Verify.SemWeb.Full.Prov.Dm

  PROV-DM: The PROV Data Model, W3C Recommendation 30 April 2013
  (https://www.w3.org/TR/2013/REC-prov-dm-20130430/), complete translation of the normative
  Section 5 (types and relations of all six components, further elements: identifiers,
  attributes, values, namespaces, qualified names) and Appendix A (cross references to PROV-O
  and PROV-N), as an abstract syntax with a well-formedness check for every MUST stated in
  prose.  Core Lean 4 only.

  Modelling notes (see audit/semweb/coverage/prov.md):
  * Values (§5.7.3) are kept as lexical form + datatype + optional language tag; their
    interpretation is "outside the scope of PROV" and is not modelled.  Time instants are
    xsd:dateTime lexical forms (strings); lexical validity is a parameter (`TimeLexicalOk`).
  * "OPTIONAL set of attribute-value pairs": an absent attribute list is the empty list
    (PROV-CONSTRAINTS Definition 2 says exactly this).  Consequently, in the "at least one of
    them MUST be present" conditions an attribute list counts as present iff it is non-empty.
-/

namespace Owl2Verify.SemWeb.Full.Prov.Dm

/-! ## §5.7.5 Qualified Name, §5.7.4 Namespace Declaration -/

/-- §5.7.5 "A qualified name is a name subject to namespace interpretation. It consists of a
namespace, denoted by an optional prefix, and a local name." -/
structure QualifiedName where
  pfx : Option String
  localName : String
deriving DecidableEq, Repr

/-- Shorthand for a prefixed qualified name `p:l`. -/
def qn (p l : String) : QualifiedName := ⟨some p, l⟩

/-- PROV-N-like rendering `p:l` (or `l` without prefix); used for qualified-name values. -/
def QualifiedName.render (q : QualifiedName) : String :=
  match q.pfx with
  | some p => p ++ ":" ++ q.localName
  | none => q.localName

/-- §5.7.4 "A namespace declaration consists of a binding between a prefix and a namespace."
A namespace "is identified by an IRI"; IRIs are kept as strings (their syntax, RFC 3987, is
delegated). -/
structure NamespaceDecl where
  pfx : String
  iri : String
deriving DecidableEq, Repr

/-- §5.7.4 the namespace declarations in scope, with the optional "default namespace
declaration" ("Every un-prefixed qualified name refers to default namespace declaration"). -/
structure Namespaces where
  decls : List NamespaceDecl
  default : Option String
deriving DecidableEq, Repr

/-- §5.7.4 "The PROV namespace is identified by the IRI http://www.w3.org/ns/prov#." -/
def provNamespaceIRI : String := "http://www.w3.org/ns/prov#"

/-- Lookup of a prefix in the declarations (first binding wins). -/
def Namespaces.lookup (env : Namespaces) (p : String) : Option String :=
  (env.decls.find? (fun d => d.pfx == p)).map (·.iri)

/-- §5.7.5 "a qualified name can be mapped into an IRI by concatenating the IRI associated
with the prefix and the local part"; "In the absence of prefix, the qualified name refers to
the default namespace."  `none` = the prefix (or default namespace) is not declared. -/
def QualifiedName.toIRI (env : Namespaces) (q : QualifiedName) : Option String :=
  match q.pfx with
  | some p => (env.lookup p).map (· ++ q.localName)
  | none => env.default.map (· ++ q.localName)

/-- §5.7.5 "If a prefix occurs in a qualified name, it refers to a namespace declared in a
namespace declaration.  In the absence of prefix, the qualified name refers to the default
namespace." As a well-formedness condition: the name resolves. -/
def QualifiedName.resolves (env : Namespaces) (q : QualifiedName) : Bool :=
  (q.toIRI env).isSome

/-! ## §5.7.1 Identifier, §5.7.2 Attribute, §5.7.3 Value -/

/-- §5.7.1 "An identifier is a qualified name." -/
abbrev Identifier := QualifiedName

/-- §5.7.2 "An attribute is a qualified name." -/
abbrev Attribute := QualifiedName

/-- §5.7.3 "A value is a constant such as a string, number, time, qualified name, IRI, and
encoded binary data, whose interpretation is outside the scope of PROV."  Each value carries
its datatype ("Each kind of such values is called a datatype"); a language tag is allowed for
strings (Example 48 uses `"Voiture 01"@fr`).  Interpretation: not modelled (out of scope by
the document's own words). -/
structure Value where
  lexical : String
  datatype : QualifiedName
  lang : Option String
deriving DecidableEq, Repr

/-- xsd:string, the datatype of a plain string value such as `"abc"` (Example 54). -/
def xsdString : QualifiedName := qn "xsd" "string"
/-- prov:QUALIFIED_NAME (Example 54, "a value of type prov:QUALIFIED_NAME"). -/
def provQualifiedNameDT : QualifiedName := qn "prov" "QUALIFIED_NAME"
/-- xsd:dateTime: "PROV time instants are defined according to xsd:dateTime". -/
def xsdDateTime : QualifiedName := qn "xsd" "dateTime"

/-- A string value `"s"` (no language tag). -/
def Value.str (s : String) : Value := ⟨s, xsdString, none⟩
/-- A language-tagged string value `"s"@l`. -/
def Value.langStr (s l : String) : Value := ⟨s, xsdString, some l⟩
/-- A qualified-name value `'p:l'` (Example 54 "convenience notation"). -/
def Value.qname (q : QualifiedName) : Value := ⟨q.render, provQualifiedNameDT, none⟩
/-- A typed value `"lex" %% dt`. -/
def Value.typed (lex : String) (dt : QualifiedName) : Value := ⟨lex, dt, none⟩

/-- §5.7.3 "PROV time instants are defined according to xsd:dateTime [XMLSCHEMA11-2]."  The
lexical form is kept; whether a string is a valid xsd:dateTime is delegated to XML Schema
and appears only as the parameter `TimeLexicalOk`. -/
abbrev Time := String

/-- An attribute-value pair `(attr, val)`. -/
abbrev AttrPair := Attribute × Value
/-- "a set of attribute-value pairs ((attr1, val1), ...)"; kept as a list, compared as a set
where the document says so (PROV-CONSTRAINTS §7.1). -/
abbrev Attrs := List AttrPair

/-! ## §5.1 Component 1: Entities and Activities -/

/-- §5.1.1 "An entity, written entity(id, [attr1=val1, ...]) in PROV-N, has: id: an identifier
for an entity; attributes: an OPTIONAL set of attribute-value pairs". -/
structure Entity where
  id : Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.2 "An activity, written activity(id, st, et, [attr1=val1, ...]) in PROV-N, has: id;
startTime: an OPTIONAL time (st); endTime: an OPTIONAL time (et); attributes: an OPTIONAL set". -/
structure Activity where
  id : Identifier
  startTime : Option Time
  endTime : Option Time
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.3 "Generation, written wasGeneratedBy(id; e, a, t, attrs) in PROV-N, has: id: an
OPTIONAL identifier; entity: an identifier (e); activity: an OPTIONAL identifier (a); time: an
OPTIONAL 'generation time' (t); attributes: an OPTIONAL set (attrs)". -/
structure Generation where
  id : Option Identifier
  entity : Identifier
  activity : Option Identifier
  time : Option Time
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.4 "Usage, written used(id; a, e, t, attrs) in PROV-N, has: id: an OPTIONAL identifier;
activity: an identifier (a); entity: an OPTIONAL identifier (e); time: an OPTIONAL 'usage time';
attributes: an OPTIONAL set". -/
structure Usage where
  id : Option Identifier
  activity : Identifier
  entity : Option Identifier
  time : Option Time
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.5 "A communication, written as wasInformedBy(id; a2, a1, attrs) in PROV-N, has: id: an
OPTIONAL identifier; informed: the identifier (a2); informant: the identifier (a1);
attributes: an OPTIONAL set". -/
structure Communication where
  id : Option Identifier
  informed : Identifier
  informant : Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.6 "An activity start, written wasStartedBy(id; a2, e, a1, t, attrs) in PROV-N, has:
id: OPTIONAL; activity: an identifier (a2); trigger: an OPTIONAL identifier (e); starter: an
OPTIONAL identifier (a1); time: the OPTIONAL time (t); attributes: an OPTIONAL set". -/
structure Start where
  id : Option Identifier
  activity : Identifier
  trigger : Option Identifier
  starter : Option Identifier
  time : Option Time
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.7 "An activity end, written wasEndedBy(id; a2, e, a1, t, attrs) in PROV-N, has: id;
activity (a2); trigger: OPTIONAL (e); ender: OPTIONAL (a1); time: OPTIONAL; attributes". -/
structure End where
  id : Option Identifier
  activity : Identifier
  trigger : Option Identifier
  ender : Option Identifier
  time : Option Time
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.1.8 "Invalidation, written wasInvalidatedBy(id; e, a, t, attrs) in PROV-N, has: id:
OPTIONAL; entity: an identifier; activity: an OPTIONAL identifier; time: an OPTIONAL
'invalidation time'; attributes: an OPTIONAL set". -/
structure Invalidation where
  id : Option Identifier
  entity : Identifier
  activity : Option Identifier
  time : Option Time
  attributes : Attrs
deriving DecidableEq, Repr

/-! ## §5.2 Component 2: Derivations -/

/-- §5.2.1 "A derivation, written wasDerivedFrom(id; e2, e1, a, g2, u1, attrs) in PROV-N, has:
id: OPTIONAL; generatedEntity (e2); usedEntity (e1); activity: OPTIONAL (a); generation:
OPTIONAL (g2); usage: OPTIONAL (u1); attributes: OPTIONAL". -/
structure Derivation where
  id : Option Identifier
  generatedEntity : Identifier
  usedEntity : Identifier
  activity : Option Identifier
  generation : Option Identifier
  usage : Option Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-! ## §5.3 Component 3: Agents, Responsibility, and Influence -/

/-- §5.3.1 "An agent, written agent(id, [attr1=val1, ...]) in PROV-N, has: id: an identifier
for an agent; attributes: a set of attribute-value pairs". -/
structure Agent where
  id : Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.3.2 "An attribution relation, written wasAttributedTo(id; e, ag, attrs) in PROV-N, has:
id: OPTIONAL; entity: an entity identifier (e); agent: the identifier (ag); attributes:
OPTIONAL". -/
structure Attribution where
  id : Option Identifier
  entity : Identifier
  agent : Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.3.3 "An association, written wasAssociatedWith(id; a, ag, pl, attrs) in PROV-N, has:
id: OPTIONAL; activity: an identifier (a); agent: an OPTIONAL identifier (ag); plan: an
OPTIONAL identifier (pl); attributes: OPTIONAL". -/
structure Association where
  id : Option Identifier
  activity : Identifier
  agent : Option Identifier
  plan : Option Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.3.4 "A delegation link, written actedOnBehalfOf(id; ag2, ag1, a, attrs) in PROV-N, has:
id: OPTIONAL; delegate: an identifier (ag2); responsible: an identifier (ag1); activity: an
OPTIONAL identifier (a); attributes: OPTIONAL". -/
structure Delegation where
  id : Option Identifier
  delegate : Identifier
  responsible : Identifier
  activity : Option Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-- §5.3.5 "An Influence relation, written wasInfluencedBy(id; o2, o1, attrs) in PROV-N, has:
id: OPTIONAL; influencee: an identifier (o2); influencer: an identifier (o1); attributes:
OPTIONAL". -/
structure Influence where
  id : Option Identifier
  influencee : Identifier
  influencer : Identifier
  attributes : Attrs
deriving DecidableEq, Repr

/-! ## §5.5 Component 5: Alternate Entities, §5.6 Component 6: Collections -/

/-- §5.5.1 "A specialization relation, written specializationOf(infra, supra) in PROV-N, has:
specificEntity (infra); generalEntity (supra)."  "A specialization is not ... an influence,
and therefore does not have an id and attributes." -/
structure Specialization where
  specificEntity : Identifier
  generalEntity : Identifier
deriving DecidableEq, Repr

/-- §5.5.2 "An alternate relation, written alternateOf(e1, e2) in PROV-N, has: alternate1 (e1);
alternate2 (e2)."  No id, no attributes. -/
structure Alternate where
  alternate1 : Identifier
  alternate2 : Identifier
deriving DecidableEq, Repr

/-- §5.6.2 "A membership relation, written hadMember(c, e), has: collection (c); entity (e)."
No id, no attributes. -/
structure Membership where
  collection : Identifier
  entity : Identifier
deriving DecidableEq, Repr

/-- A PROV-DM description (one of the types or relations of Table 6 other than the bundle
constructor, which is a document-level construct). -/
inductive Statement where
  | entity (x : Entity)
  | activity (x : Activity)
  | generation (x : Generation)
  | usage (x : Usage)
  | communication (x : Communication)
  | start (x : Start)
  | «end» (x : End)
  | invalidation (x : Invalidation)
  | derivation (x : Derivation)
  | agent (x : Agent)
  | attribution (x : Attribution)
  | association (x : Association)
  | delegation (x : Delegation)
  | influence (x : Influence)
  | specialization (x : Specialization)
  | alternate (x : Alternate)
  | membership (x : Membership)
deriving DecidableEq, Repr

/-! ## §5.4 Component 4: Bundles -/

/-- §5.4.1 "A bundle constructor allows the content and the name of a bundle to be specified;
it is written bundle id description_1 ... description_n endBundle and consists of: id: an
identifier for the bundle; descriptions: a set of provenance descriptions". -/
structure BundleConstructor where
  id : Identifier
  descriptions : List Statement
deriving DecidableEq, Repr

/-- A PROV document: namespace declarations, toplevel descriptions and bundles
(PROV-CONSTRAINTS §7.2 models it as `(I0,[b1=I1,...,bn=In])`; PROV-DM itself does not define
"document", it is taken from PROV-N/PROV-CONSTRAINTS). -/
structure Document where
  namespaces : Namespaces
  statements : List Statement
  bundles : List BundleConstructor
deriving DecidableEq, Repr

/-! ## Table 6 / Table 9: the PROV-DM types and relations, predefined types -/

/-- Table 6: "a complete index of all the types and relations of PROV-DM". -/
inductive Concept where
  | entity | activity | generation | usage | communication | start | «end» | invalidation
  | derivation | revision | quotation | primarySource
  | agent | attribution | association | delegation | plan | person | organization
  | softwareAgent | influence
  | bundleConstructor | bundleType
  | alternate | specialization
  | collection | emptyCollection | membership
deriving DecidableEq, Repr

/-- Table 6 "Component" column and §2.3 Table 3: the six components. -/
inductive Component where
  | entitiesActivities | derivations | agentsResponsibilityInfluence | bundles | alternate
  | collections
deriving DecidableEq, Repr

/-- Table 6: component of each concept. -/
def Concept.component : Concept → Component
  | .entity | .activity | .generation | .usage | .communication | .start | .end
  | .invalidation => .entitiesActivities
  | .derivation | .revision | .quotation | .primarySource => .derivations
  | .agent | .attribution | .association | .delegation | .plan | .person | .organization
  | .softwareAgent | .influence => .agentsResponsibilityInfluence
  | .bundleConstructor | .bundleType => .bundles
  | .alternate | .specialization => .alternate
  | .collection | .emptyCollection | .membership => .collections

/-- Table 6 bold entries: the core structures of §2.1 (Entity, Activity, Agent, Generation,
Usage, Communication, Derivation, Attribution, Association, Delegation). -/
def Concept.isCore : Concept → Bool
  | .entity | .activity | .agent | .generation | .usage | .communication | .derivation
  | .attribution | .association | .delegation => true
  | _ => false

/-- §2.3 Table 3 "only the first three [components] contain core structures". -/
theorem core_only_in_first_three (c : Concept) (h : c.isCore = true) :
    c.component = .entitiesActivities ∨ c.component = .derivations ∨
    c.component = .agentsResponsibilityInfluence := by
  cases c <;> simp_all [Concept.isCore, Concept.component]

/-- Table 9 "PROV-DM Predefined Types", with the "Core concept" column. -/
inductive PredefinedType where
  | bundle | collection | emptyCollection | organization | person | plan | primarySource
  | quotation | revision | softwareAgent
deriving DecidableEq, Repr

/-- Table 9 core concept column: the kind of construct a predefined type applies to. -/
inductive CoreConcept where
  | entity | agent | derivation
deriving DecidableEq, Repr

/-- Table 9 rows. -/
def PredefinedType.coreConcept : PredefinedType → CoreConcept
  | .bundle | .collection | .emptyCollection | .plan => .entity
  | .organization | .person | .softwareAgent => .agent
  | .primarySource | .quotation | .revision => .derivation

/-- The qualified name `prov:X` denoting a predefined type. -/
def PredefinedType.qname : PredefinedType → QualifiedName
  | .bundle => qn "prov" "Bundle"
  | .collection => qn "prov" "Collection"
  | .emptyCollection => qn "prov" "EmptyCollection"
  | .organization => qn "prov" "Organization"
  | .person => qn "prov" "Person"
  | .plan => qn "prov" "Plan"
  | .primarySource => qn "prov" "PrimarySource"
  | .quotation => qn "prov" "Quotation"
  | .revision => qn "prov" "Revision"
  | .softwareAgent => qn "prov" "SoftwareAgent"

def PredefinedType.all : List PredefinedType :=
  [.bundle, .collection, .emptyCollection, .organization, .person, .plan, .primarySource,
   .quotation, .revision, .softwareAgent]

/-! ## §5.7.2 Attributes and Table 8 -/

/-- The constructs that carry an attribute list (Table 8 "Allowed In"). -/
inductive Construct where
  | entity | activity | generation | usage | communication | start | «end» | invalidation
  | derivation | agent | attribution | association | delegation | influence
deriving DecidableEq, Repr

def Construct.all : List Construct :=
  [.entity, .activity, .generation, .usage, .communication, .start, .end, .invalidation,
   .derivation, .agent, .attribution, .association, .delegation, .influence]

/-- Table 8: the five attributes pre-defined in the PROV namespace. -/
inductive ReservedAttribute where
  | label | location | role | type | value
deriving DecidableEq, Repr

def ReservedAttribute.qname : ReservedAttribute → QualifiedName
  | .label => qn "prov" "label"
  | .location => qn "prov" "location"
  | .role => qn "prov" "role"
  | .type => qn "prov" "type"
  | .value => qn "prov" "value"

/-- Recognise a reserved attribute by its qualified name (prefix `prov`).  Modelling note:
recognition is by the literal prefix `prov`; a document binding another prefix to the PROV
namespace would need IRI resolution first (`QualifiedName.toIRI`). -/
def reservedOf (q : QualifiedName) : Option ReservedAttribute :=
  if q = qn "prov" "label" then some .label
  else if q = qn "prov" "location" then some .location
  else if q = qn "prov" "role" then some .role
  else if q = qn "prov" "type" then some .type
  else if q = qn "prov" "value" then some .value
  else none

/-- Table 8 "Allowed In" column:
prov:label any construct; prov:location Entity, Activity, Agent, Usage, Generation,
Invalidation, Start, and End; prov:role Usage, Generation, Invalidation, Association, Start,
and End; prov:type any construct; prov:value Entity. -/
def allowedIn : ReservedAttribute → Construct → Bool
  | .label, _ => true
  | .location, c => [Construct.entity, .activity, .agent, .usage, .generation, .invalidation,
      .start, .end].contains c
  | .role, c => [Construct.usage, .generation, .invalidation, .association, .start,
      .end].contains c
  | .type, _ => true
  | .value, c => c == .entity

/-- §5.7.2.1 "The value associated with the attribute prov:label MUST be a string."
Reading: datatype xsd:string, with or without a language tag (Example 48 uses tagged
strings). -/
def Value.isString (v : Value) : Bool := v.datatype == xsdString

/-! ## Table 4 (relations at a glance) -/

/-- Table 4: the subject/object kind of a binary relation. -/
inductive ObjKind where
  | entity | activity | agent
deriving DecidableEq, Repr

/-- Table 4 row: relation, subject, object, and the R/T/L letters ("'R' and 'L' ... indicate
that attributes prov:role and prov:location are permitted ... 'T' indicates an OPTIONAL time
is also permitted"). -/
structure Table4Row where
  rel : Concept
  subject : ObjKind
  object : ObjKind
  R : Bool
  T : Bool
  L : Bool
deriving DecidableEq, Repr

/-- Table 4, transcribed cell by cell (all relations except wasInfluencedBy). -/
def table4 : List Table4Row :=
  [ ⟨.derivation, .entity, .entity, false, false, false⟩,
    ⟨.revision, .entity, .entity, false, false, false⟩,
    ⟨.quotation, .entity, .entity, false, false, false⟩,
    ⟨.primarySource, .entity, .entity, false, false, false⟩,
    ⟨.alternate, .entity, .entity, false, false, false⟩,
    ⟨.specialization, .entity, .entity, false, false, false⟩,
    ⟨.membership, .entity, .entity, false, false, false⟩,
    ⟨.generation, .entity, .activity, true, true, true⟩,
    ⟨.invalidation, .entity, .activity, true, true, true⟩,
    ⟨.attribution, .entity, .agent, false, false, false⟩,
    ⟨.usage, .activity, .entity, true, true, true⟩,
    ⟨.start, .activity, .entity, true, true, true⟩,
    ⟨.end, .activity, .entity, true, true, true⟩,
    ⟨.communication, .activity, .activity, false, false, false⟩,
    ⟨.association, .activity, .agent, true, false, false⟩,
    ⟨.delegation, .agent, .agent, false, false, false⟩ ]

/-- Map a relation concept of Table 4 to the construct whose attributes Table 8 governs. -/
def Concept.construct? : Concept → Option Construct
  | .generation => some .generation | .usage => some .usage
  | .communication => some .communication | .start => some .start | .end => some .end
  | .invalidation => some .invalidation | .derivation => some .derivation
  | .attribution => some .attribution | .association => some .association
  | .delegation => some .delegation | .influence => some .influence
  | .entity => some .entity | .activity => some .activity | .agent => some .agent
  | _ => none

/-- Consistency of Table 4's R/L letters with Table 8's "Allowed In" column, for every row of
Table 4 that corresponds to a construct with attributes.  Checked by `decide`. -/
theorem table4_agrees_table8 :
    table4.all (fun r => match r.rel.construct? with
      | some c => r.R == allowedIn .role c && r.L == allowedIn .location c
      | none => true) = true := by decide

/-- Table 4 'T' letters agree with the relations that have a time field in §5.1 (Generation,
Usage, Start, End, Invalidation). -/
def Concept.hasTime : Concept → Bool
  | .generation | .usage | .start | .end | .invalidation => true
  | _ => false

theorem table4_T_agrees : table4.all (fun r => r.T == r.rel.hasTime) = true := by decide

/-! ## Statement accessors -/

def Statement.construct? : Statement → Option Construct
  | .entity _ => some .entity | .activity _ => some .activity
  | .generation _ => some .generation | .usage _ => some .usage
  | .communication _ => some .communication | .start _ => some .start
  | .end _ => some .end | .invalidation _ => some .invalidation
  | .derivation _ => some .derivation | .agent _ => some .agent
  | .attribution _ => some .attribution | .association _ => some .association
  | .delegation _ => some .delegation | .influence _ => some .influence
  | .specialization _ | .alternate _ | .membership _ => none

def Statement.attributes : Statement → Attrs
  | .entity x => x.attributes | .activity x => x.attributes
  | .generation x => x.attributes | .usage x => x.attributes
  | .communication x => x.attributes | .start x => x.attributes
  | .end x => x.attributes | .invalidation x => x.attributes
  | .derivation x => x.attributes | .agent x => x.attributes
  | .attribution x => x.attributes | .association x => x.attributes
  | .delegation x => x.attributes | .influence x => x.attributes
  | .specialization _ | .alternate _ | .membership _ => []

/-- All qualified names occurring in a statement (identifiers and attribute names; qualified
name values included). -/
def Statement.qnames (s : Statement) : List QualifiedName :=
  let ids : List QualifiedName := match s with
    | .entity x => [x.id] | .activity x => [x.id]
    | .generation x => x.id.toList ++ [x.entity] ++ x.activity.toList
    | .usage x => x.id.toList ++ [x.activity] ++ x.entity.toList
    | .communication x => x.id.toList ++ [x.informed, x.informant]
    | .start x => x.id.toList ++ [x.activity] ++ x.trigger.toList ++ x.starter.toList
    | .end x => x.id.toList ++ [x.activity] ++ x.trigger.toList ++ x.ender.toList
    | .invalidation x => x.id.toList ++ [x.entity] ++ x.activity.toList
    | .derivation x => x.id.toList ++ [x.generatedEntity, x.usedEntity] ++ x.activity.toList
        ++ x.generation.toList ++ x.usage.toList
    | .agent x => [x.id]
    | .attribution x => x.id.toList ++ [x.entity, x.agent]
    | .association x => x.id.toList ++ [x.activity] ++ x.agent.toList ++ x.plan.toList
    | .delegation x => x.id.toList ++ [x.delegate, x.responsible] ++ x.activity.toList
    | .influence x => x.id.toList ++ [x.influencee, x.influencer]
    | .specialization x => [x.specificEntity, x.generalEntity]
    | .alternate x => [x.alternate1, x.alternate2]
    | .membership x => [x.collection, x.entity]
  ids ++ s.attributes.map (·.1) ++ s.attributes.map (fun p => p.2.datatype)

/-! ## Well-formedness: every MUST of Section 5 -/

/-- §5.1.3/5.1.4/5.1.6/5.1.7/5.1.8/5.3.3 "While each of id, ... and attributes is OPTIONAL, at
least one of them MUST be present."  (Attribute list present = non-empty; see module note.) -/
def Statement.atLeastOnePresent : Statement → Bool
  | .generation x => x.id.isSome || x.activity.isSome || x.time.isSome || !x.attributes.isEmpty
  | .usage x => x.id.isSome || x.entity.isSome || x.time.isSome || !x.attributes.isEmpty
  | .start x => x.id.isSome || x.trigger.isSome || x.starter.isSome || x.time.isSome
      || !x.attributes.isEmpty
  | .end x => x.id.isSome || x.trigger.isSome || x.ender.isSome || x.time.isSome
      || !x.attributes.isEmpty
  | .invalidation x => x.id.isSome || x.activity.isSome || x.time.isSome
      || !x.attributes.isEmpty
  | .association x => x.id.isSome || x.agent.isSome || x.plan.isSome || !x.attributes.isEmpty
  | _ => true

/-- Table 8 "Allowed In": every reserved attribute used in a construct is allowed there. -/
def Statement.reservedAttrsAllowed (s : Statement) : Bool :=
  match s.construct? with
  | none => true
  | some c => s.attributes.all (fun p => match reservedOf p.1 with
      | some r => allowedIn r c
      | none => true)

/-- §5.7.2.1 "The value associated with the attribute prov:label MUST be a string." -/
def Statement.labelsAreStrings (s : Statement) : Bool :=
  s.attributes.all (fun p => reservedOf p.1 != some .label || p.2.isString)

/-- §5.7.2.5 "The attribute prov:value MAY occur at most once in a set of attribute-value
pairs." -/
def Statement.valueAtMostOnce (s : Statement) : Bool :=
  (s.attributes.filter (fun p => reservedOf p.1 == some .value)).length ≤ 1

/-- Well-formedness of a single description: all MUST conditions of Section 5 that concern a
single statement. -/
def Statement.wf (s : Statement) : Bool :=
  s.atLeastOnePresent && s.reservedAttrsAllowed && s.labelsAreStrings && s.valueAtMostOnce

/-- Parameter for the lexical space of xsd:dateTime (delegated to XML Schema 1.1 Part 2). -/
abbrev TimeLexicalOk := Time → Bool

/-- The times of a statement. -/
def Statement.times : Statement → List Time
  | .activity x => x.startTime.toList ++ x.endTime.toList
  | .generation x => x.time.toList | .usage x => x.time.toList
  | .start x => x.time.toList | .end x => x.time.toList
  | .invalidation x => x.time.toList
  | _ => []

/-- §5.7.3 "PROV time instants are defined according to xsd:dateTime": every time is a valid
xsd:dateTime lexical form (relative to the parameter). -/
def Statement.timesOk (ok : TimeLexicalOk) (s : Statement) : Bool := s.times.all ok

/-- Pairwise distinctness of a list (decidable). -/
def allDistinct {α} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allDistinct xs

/-- Document well-formedness: every statement well-formed (toplevel and bundles); §5.4.1 "A
bundle's identifier id identifies a unique set of descriptions" (bundle identifiers are
distinct); §5.7.5 every prefixed qualified name refers to a declared namespace; time values
satisfy the delegated xsd:dateTime check.  Bundles do not nest (the bundle constructor contains
descriptions, not bundles). -/
def Document.wf (ok : TimeLexicalOk) (d : Document) : Bool :=
  let all := d.statements ++ d.bundles.flatMap (·.descriptions)
  all.all (fun s => s.wf && s.timesOk ok && (s.qnames.all (·.resolves d.namespaces)))
  && allDistinct (d.bundles.map (·.id))
  && d.bundles.all (fun b => b.id.resolves d.namespaces)

/-! ## §5.7.1 identity of objects and relations -/

/-- §5.7.1 "Two entities (resp. activities, agents) are equal if they have the same
identifier." -/
def Entity.sameAs (x y : Entity) : Prop := x.id = y.id
def Activity.sameAs (x y : Activity) : Prop := x.id = y.id
def Agent.sameAs (x y : Agent) : Prop := x.id = y.id

/-- §5.7.1 "Two generations (resp. usages, communications, etc.) are equal if they have the
same identifier."  Only meaningful when both carry an identifier. -/
def Generation.sameAs (x y : Generation) : Prop := x.id.isSome ∧ x.id = y.id

/-! ## §5.3.5 Table 7: mapping relations to influence -/

/-- Table 7 "Mapping Relations to Influence": the influencee and influencer of each of the ten
relations that are influences (Usage, Start, End, Generation, Invalidation, Communication,
Derivation, Attribution, Association, Delegation).  "A usage, start, end, generation,
invalidation, communication, derivation, attribution, association, and delegation is also an
influence."  `none` when the relation is not an influence or a required field is absent
(Start/End with no trigger; Usage with no entity; Generation/Invalidation with no activity;
Association with no agent). -/
def Statement.toInfluence : Statement → Option Influence
  | .generation x => x.activity.map (fun a => ⟨x.id, x.entity, a, x.attributes⟩)
  | .usage x => x.entity.map (fun e => ⟨x.id, x.activity, e, x.attributes⟩)
  | .communication x => some ⟨x.id, x.informed, x.informant, x.attributes⟩
  | .start x => x.trigger.map (fun e => ⟨x.id, x.activity, e, x.attributes⟩)
  | .end x => x.trigger.map (fun e => ⟨x.id, x.activity, e, x.attributes⟩)
  | .invalidation x => x.activity.map (fun a => ⟨x.id, x.entity, a, x.attributes⟩)
  | .derivation x => some ⟨x.id, x.generatedEntity, x.usedEntity, x.attributes⟩
  | .attribution x => some ⟨x.id, x.entity, x.agent, x.attributes⟩
  | .association x => x.agent.map (fun ag => ⟨x.id, x.activity, ag, x.attributes⟩)
  | .delegation x => some ⟨x.id, x.delegate, x.responsible, x.attributes⟩
  | .influence x => some x
  | _ => none

/-- §5.5.1/5.5.2/5.6.2 "is not, as defined here, also an influence": specialization,
alternate and membership never map to an influence; neither do entity/activity/agent. -/
theorem not_influences (s : Statement)
    (h : (∃ x, s = .specialization x) ∨ (∃ x, s = .alternate x) ∨ (∃ x, s = .membership x)) :
    s.toInfluence = none := by
  rcases h with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rfl

/-! ## Subtypes via prov:type (§5.2.2-5.2.4, §5.3.1, §5.3.3, §5.4.2, §5.6.1, §6) -/

/-- The prov:type values of a statement. -/
def Statement.types (s : Statement) : List Value :=
  (s.attributes.filter (fun p => reservedOf p.1 == some .type)).map (·.2)

/-- "The type of a revision relation is denoted by: prov:Revision" (and the other predefined
types of Table 9): a statement has predefined type `t` iff one of its prov:type values is the
qualified name of `t`. -/
def Statement.hasType (s : Statement) (t : PredefinedType) : Bool :=
  s.types.contains (Value.qname t.qname)

/-- Table 9 "Core concept" applied to statements: a predefined type is used on a construct of
its core concept (a revision is a derivation; a plan is an entity; a person is an agent ...).
The document says these types are "valid values for the prov:type attribute"; it does not
forbid them elsewhere, so this is a SHOULD-level check, not part of `Statement.wf`. -/
def Statement.typesMatchCore (s : Statement) : Bool :=
  PredefinedType.all.all (fun t => !s.hasType t || match t.coreConcept, s with
    | .entity, .entity _ => true
    | .agent, .agent _ => true
    | .derivation, .derivation _ => true
    | _, _ => false)

/-- §5.4.2 "A bundle description is of the form entity(id, [ prov:type='prov:Bundle', attr1=val1,
...] )". -/
def Statement.isBundleDescription (s : Statement) : Bool :=
  match s with
  | .entity _ => s.hasType .bundle
  | _ => false

/-! ## Appendix A, Table 10: cross references to PROV-O and PROV-N -/

/-- Table 10 row: PROV-DM concept, PROV-O terms (local names in the prov namespace), PROV-N
production (or "type X"). -/
structure Table10Row where
  concept : Concept
  provO : List String
  provN : String
deriving DecidableEq, Repr

/-- Table 10 "Cross-References to PROV-O and PROV-N", every row. -/
def table10 : List Table10Row :=
  [ ⟨.entity, ["Entity"], "entityExpression"⟩,
    ⟨.activity, ["Activity"], "activityExpression"⟩,
    ⟨.generation, ["wasGeneratedBy", "Generation"], "generationExpression"⟩,
    ⟨.usage, ["used", "Usage"], "usageExpression"⟩,
    ⟨.communication, ["wasInformedBy", "Communication"], "communicationExpression"⟩,
    ⟨.start, ["wasStartedBy", "Start"], "startExpression"⟩,
    ⟨.end, ["wasEndedBy", "End"], "endExpression"⟩,
    ⟨.invalidation, ["wasInvalidatedBy", "Invalidation"], "invalidationExpression"⟩,
    ⟨.derivation, ["wasDerivedFrom", "Derivation"], "derivationExpression"⟩,
    ⟨.revision, ["wasRevisionOf", "Revision"], "type Revision"⟩,
    ⟨.quotation, ["wasQuotedFrom", "Quotation"], "type Quotation"⟩,
    ⟨.primarySource, ["hadPrimarySource", "PrimarySource"], "type PrimarySource"⟩,
    ⟨.agent, ["Agent"], "agentExpression"⟩,
    ⟨.attribution, ["wasAttributedTo", "Attribution"], "attributionExpression"⟩,
    ⟨.association, ["wasAssociatedWith", "Association"], "associationExpression"⟩,
    ⟨.delegation, ["actedOnBehalfOf", "Delegation"], "delegationExpression"⟩,
    ⟨.plan, ["Plan"], "type Plan"⟩,
    ⟨.person, ["Person"], "type Person"⟩,
    ⟨.organization, ["Organization"], "type Organization"⟩,
    ⟨.softwareAgent, ["SoftwareAgent"], "type SoftwareAgent"⟩,
    ⟨.influence, ["wasInfluencedBy", "Influence"], "influenceExpression"⟩,
    ⟨.bundleConstructor, [], "bundle"⟩,  -- PROV-O column reads "bundle description"
    ⟨.bundleType, ["Bundle"], "type Bundle"⟩,
    ⟨.alternate, ["alternateOf"], "alternateExpression"⟩,
    ⟨.specialization, ["specializationOf"], "specializationExpression"⟩,
    ⟨.collection, ["Collection"], "type Collection"⟩,
    ⟨.emptyCollection, ["EmptyCollection"], "type EmptyCollection"⟩,
    ⟨.membership, ["hadMember"], "membershipExpression"⟩ ]

def Concept.all : List Concept :=
  [.entity, .activity, .generation, .usage, .communication, .start, .end, .invalidation,
   .derivation, .revision, .quotation, .primarySource, .agent, .attribution, .association,
   .delegation, .plan, .person, .organization, .softwareAgent, .influence,
   .bundleConstructor, .bundleType, .alternate, .specialization, .collection,
   .emptyCollection, .membership]

/-- Table 10 covers every concept of Table 6 exactly once. -/
theorem table10_complete : (table10.map (·.concept)) = Concept.all := by decide

/-! ## Examples of Section 5 (informative), checked for well-formedness -/

namespace Examples

def s (x : String) : Value := .str x
def ptype (t : QualifiedName) : AttrPair := (qn "prov" "type", .qname t)
def ex (l : String) : QualifiedName := qn "ex" l

/-- Example 17: `entity(tr:WD-prov-dm-20111215, [ prov:type="document", ex:version="2" ])`. -/
def ex17 : Statement := .entity ⟨qn "tr" "WD-prov-dm-20111215",
  [(qn "prov" "type", s "document"), (ex "version", s "2")]⟩

/-- Example 18: `activity(a1, 2011-11-16T16:05:00, 2011-11-16T16:06:00,
[ ex:host="server.example.org", prov:type='ex:edit' ])`. -/
def ex18 : Statement := .activity ⟨⟨none, "a1"⟩, some "2011-11-16T16:05:00",
  some "2011-11-16T16:06:00", [(ex "host", s "server.example.org"), ptype (ex "edit")]⟩

/-- Example 19: `wasGeneratedBy(e1, a1, 2001-10-26T21:32:52, [ ex:port="p1" ])`. -/
def ex19 : Statement := .generation ⟨none, ⟨none, "e1"⟩, some ⟨none, "a1"⟩,
  some "2001-10-26T21:32:52", [(ex "port", s "p1")]⟩

/-- Example 20: `wasGeneratedBy(e, -, 2001-10-26T21:32:52)`. -/
def ex20 : Statement := .generation ⟨none, ⟨none, "e"⟩, none, some "2001-10-26T21:32:52", []⟩

/-- Example 21: `used(a1, e1, 2011-11-16T16:00:00, [ ex:parameter="p1" ])`. -/
def ex21 : Statement := .usage ⟨none, ⟨none, "a1"⟩, some ⟨none, "e1"⟩,
  some "2011-11-16T16:00:00", [(ex "parameter", s "p1")]⟩

/-- Example 23: `wasStartedBy(a1, e1, -, 2011-11-16T16:05:00)`. -/
def ex23 : Statement := .start ⟨none, ⟨none, "a1"⟩, some ⟨none, "e1"⟩, none,
  some "2011-11-16T16:05:00", []⟩

/-- Example 26: `wasEndedBy(a1, e1, -, -)`. -/
def ex26 : Statement := .end ⟨none, ⟨none, "a1"⟩, some ⟨none, "e1"⟩, none, none, []⟩

/-- Example 27: `wasInvalidatedBy(ex:The-Painter, ex:crash, 1998-09-03T01:31:00,
[ ex:circumstances="plane accident" ])`. -/
def ex27 : Statement := .invalidation ⟨none, ex "The-Painter", some (ex "crash"),
  some "1998-09-03T01:31:00", [(ex "circumstances", s "plane accident")]⟩

/-- Example 30: `wasDerivedFrom(e2, e1, a, g2, u1)`. -/
def ex30 : Statement := .derivation ⟨none, ⟨none, "e2"⟩, ⟨none, "e1"⟩, some ⟨none, "a"⟩,
  some ⟨none, "g2"⟩, some ⟨none, "u1"⟩, []⟩

/-- Example 31: `wasDerivedFrom(tr:WD-prov-dm-20111215, tr:WD-prov-dm-20111018,
[ prov:type='prov:Revision' ])`. -/
def ex31 : Statement := .derivation ⟨none, qn "tr" "WD-prov-dm-20111215",
  qn "tr" "WD-prov-dm-20111018", none, none, none, [ptype (qn "prov" "Revision")]⟩

/-- Example 34: `agent(e1, [ex:employee="1234", ex:name="Alice", prov:type='prov:Person' ])`. -/
def ex34 : Statement := .agent ⟨⟨none, "e1"⟩, [(ex "employee", s "1234"), (ex "name", s "Alice"),
  ptype (qn "prov" "Person")]⟩

/-- Example 36: `wasAssociatedWith(ex:a, ex:ag1, -, [ prov:role="loggedInUser", ex:how="webapp" ])`. -/
def ex36 : Statement := .association ⟨none, ex "a", some (ex "ag1"), none,
  [(qn "prov" "role", s "loggedInUser"), (ex "how", s "webapp")]⟩

/-- Example 36 (plan): `entity(ex:wf, [ prov:type='prov:Plan', ex:label="Workflow 1",
prov:location="http://example.org/workflow1.bpel" %% xsd:anyURI ])`. -/
def ex36plan : Statement := .entity ⟨ex "wf", [ptype (qn "prov" "Plan"),
  (ex "label", s "Workflow 1"),
  (qn "prov" "location", .typed "http://example.org/workflow1.bpel" (qn "xsd" "anyURI"))]⟩

/-- Example 37: `wasAssociatedWith(ex:a, -, ex:wf)`: agent omitted, plan given. -/
def ex37 : Statement := .association ⟨none, ex "a", none, some (ex "wf"), []⟩

/-- Example 38: `actedOnBehalfOf(ag1, ag2, a, [ prov:type="line-management" ])`. -/
def ex38 : Statement := .delegation ⟨none, ⟨none, "ag1"⟩, ⟨none, "ag2"⟩, some ⟨none, "a"⟩,
  [(qn "prov" "type", s "line-management")]⟩

/-- Example 43: `specializationOf(ex:bbcNews2012-03-23, bbc:news/)`. -/
def ex43 : Statement := .specialization ⟨ex "bbcNews2012-03-23", qn "bbc" "news/"⟩

/-- Example 46: `entity(c0, [ prov:type='prov:EmptyCollection' ])`. -/
def ex46 : Statement := .entity ⟨⟨none, "c0"⟩, [ptype (qn "prov" "EmptyCollection")]⟩

/-- Example 48: `entity(ex:car01, [ prov:label="Voiture 01"@fr, prov:label="Car 01"@en ])`. -/
def ex48 : Statement := .entity ⟨ex "car01", [(qn "prov" "label", .langStr "Voiture 01" "fr"),
  (qn "prov" "label", .langStr "Car 01" "en")]⟩

/-- Example 49: `entity(ex:cell, [ prov:location="(5,5)", prov:value="10" %% xsd:integer ])`. -/
def ex49 : Statement := .entity ⟨ex "cell", [(qn "prov" "location", s "(5,5)"),
  (qn "prov" "value", .typed "10" (qn "xsd" "integer"))]⟩

/-- Example 50: `used(ex:div01, ex:cell, [ prov:role="divisor" ])`. -/
def ex50 : Statement := .usage ⟨none, ex "div01", some (ex "cell"), none,
  [(qn "prov" "role", s "divisor")]⟩

/-- All examples above are well-formed. -/
theorem examples_wf :
    [ex17, ex18, ex19, ex20, ex21, ex23, ex26, ex27, ex30, ex31, ex34, ex36, ex36plan, ex37,
     ex38, ex43, ex46, ex48, ex49, ex50].all Statement.wf = true := by decide

/-- Example 31 is a revision; Example 34 is a person; Example 46 is an empty collection. -/
theorem examples_types : ex31.hasType .revision = true ∧ ex34.hasType .person = true ∧
    ex46.hasType .emptyCollection = true ∧ ex36plan.hasType .plan = true := by decide

/-- Negative checks of the MUST conditions: a bare `wasGeneratedBy(e)` (no id, activity, time,
attributes) is rejected; prov:value twice is rejected; prov:role on an entity is rejected;
a non-string prov:label is rejected. -/
theorem wf_rejects :
    (Statement.generation ⟨none, ⟨none, "e"⟩, none, none, []⟩).wf = false ∧
    (Statement.entity ⟨⟨none, "e"⟩, [(qn "prov" "value", s "1"), (qn "prov" "value", s "2")]⟩).wf
      = false ∧
    (Statement.entity ⟨⟨none, "e"⟩, [(qn "prov" "role", s "r")]⟩).wf = false ∧
    (Statement.entity ⟨⟨none, "e"⟩, [(qn "prov" "label", .typed "1" (qn "xsd" "int"))]⟩).wf
      = false := by decide

/-- Example 40 as a document: two bundles `bob:bundle1`, `alice:bundle2` and the toplevel
bundle descriptions; well-formed with namespace declarations for ex, bob, alice, prov, xsd. -/
def ex40 : Document :=
  { namespaces := ⟨[⟨"ex", "http://example.org/"⟩, ⟨"bob", "http://bob.example.org/"⟩,
      ⟨"alice", "http://alice.example.org/"⟩, ⟨"prov", provNamespaceIRI⟩,
      ⟨"xsd", "http://www.w3.org/2001/XMLSchema#"⟩], none⟩,
    statements := [
      .entity ⟨qn "bob" "bundle1", [ptype (qn "prov" "Bundle")]⟩,
      .generation ⟨none, qn "bob" "bundle1", none, some "2012-05-24T10:30:00", []⟩,
      .attribution ⟨none, qn "bob" "bundle1", ex "Bob", []⟩,
      .entity ⟨qn "alice" "bundle2", [ptype (qn "prov" "Bundle")]⟩,
      .generation ⟨none, qn "alice" "bundle2", none, some "2012-05-25T11:15:00", []⟩,
      .attribution ⟨none, qn "alice" "bundle2", ex "Alice", []⟩ ],
    bundles := [
      ⟨qn "bob" "bundle1", [
        .entity ⟨ex "report1", [(qn "prov" "type", s "report"),
          (ex "version", .typed "1" (qn "xsd" "int"))]⟩,
        .generation ⟨none, ex "report1", none, some "2012-05-24T10:00:01", []⟩ ]⟩,
      ⟨qn "alice" "bundle2", [
        .entity ⟨ex "report1", []⟩,
        .entity ⟨ex "report2", [(qn "prov" "type", s "report"),
          (ex "version", .typed "2" (qn "xsd" "int"))]⟩,
        .generation ⟨none, ex "report2", none, some "2012-05-25T11:00:01", []⟩,
        .derivation ⟨none, ex "report2", ex "report1", none, none, none, []⟩ ]⟩ ] }

theorem ex40_wf : ex40.wf (fun _ => true) = true := by decide

theorem ex40_bundle_descriptions :
    (ex40.statements.filter Statement.isBundleDescription).length = 2 := by decide

end Examples

end Owl2Verify.SemWeb.Full.Prov.Dm
