import Owl2Verify.SemWeb.Full.SchemaOrg.DataTypes

/-!
  Owl2Verify.SemWeb.Full.SchemaOrg.Core
  The Schema.org data model (https://schema.org/docs/datamodel.html, site version V30.1,
  2026-09-16): types in a multiple-inheritance hierarchy, properties with several domains and
  ranges (`schema:domainIncludes`, `schema:rangeIncludes`), the reflective representation of a
  schema in terms of itself, data as RDF triples (multiple values, RDF lists and containers),
  the "expected type" checks with the pragmatic relaxations of the Conformance section, and the
  readings of `domainIncludes`/`rangeIncludes` in RDFS and OWL (developers page, "OWL").

  Everything is generic in the node type `N`; `Vocab N` names the distinguished terms.  The
  instantiation with the vocabulary fragment is in `Examples*.lean`.
-/

namespace Owl2Verify.SemWeb.Full.SchemaOrg

set_option linter.unusedSectionVars false

/-! ## Distinguished terms -/

/-- The terms the data model pages refer to by name. -/
structure Vocab (N : Type) where
  rdf_type : N
  rdfs_Class : N
  rdf_Property : N
  rdfs_subClassOf : N
  rdfs_subPropertyOf : N
  /-- `schema:Class` "A class, also often called a 'Type'; equivalent to rdfs:Class." -/
  Class : N
  /-- `schema:Property` "equivalent to rdf:Property." -/
  Property : N
  domainIncludes : N
  rangeIncludes : N
  inverseOf : N
  supersededBy : N
  /-- `schema:DataType` "The basic data types such as Integers, Strings, etc." -/
  DataType : N
  Thing : N
  Text : N
  URL : N
  Role : N
  Enumeration : N
  rdf_first : N
  rdf_rest : N
  rdf_nil : N
  rdf_Seq : N
  rdf_Bag : N
  rdf_Alt : N
  /-- The container membership properties `rdf:_1`, `rdf:_2`, ... -/
  cm : Nat → N
  /-- Which data type class has which lexical check (`DT.conforms`). -/
  dtKind : N → Option DT.DTKind

/-! ## Schemas (Data model, first part) -/

/-- A schema.  Data model: "We have a set of types, arranged in a multiple inheritance hierarchy
    where each type may be a sub-class of multiple types.  We have a set of properties: each
    property may have one or more types as its domains ... each property may have one or more
    types as its ranges."  `members` are the named instances (enumeration members such as
    `schema:InStock`, and `schema:True`/`schema:False`), as (instance, type) pairs.
    `inverseOf` and `supersededBy` are the two further meta-level properties of the `meta`
    section. -/
structure Schema (N : Type) where
  types : List N
  properties : List N
  dataTypes : List N
  subClassOf : List (N × N)
  subPropertyOf : List (N × N)
  domainIncludes : List (N × N)
  rangeIncludes : List (N × N)
  inverseOf : List (N × N)
  supersededBy : List (N × N)
  members : List (N × N)
  deriving Repr, DecidableEq

variable {N : Type} [DecidableEq N]

/-- One step of the upward closure: add the direct parents of the current set (without
    repeating elements). -/
def stepUp (edges : List (N × N)) (S : List N) : List N :=
  edges.foldl (fun acc e => if acc.contains e.1 && !acc.contains e.2 then acc ++ [e.2] else acc) S

/-- Upward closure along `edges`, with fuel; stops early when nothing is added.  Modelling note:
    fuel `edges.length + 1` suffices, since each round that does not stop adds at least one
    edge target. -/
def closure (edges : List (N × N)) : Nat → List N → List N
  | 0, S => S
  | n + 1, S =>
    let S' := stepUp edges S
    if S'.length == S.length then S else closure edges n S'

theorem mem_stepUp_of_mem (edges : List (N × N)) (S : List N) (x : N) (h : x ∈ S) :
    x ∈ stepUp edges S := by
  unfold stepUp
  suffices ∀ (es : List (N × N)) (acc : List N), x ∈ acc →
      x ∈ es.foldl (fun acc e => if acc.contains e.1 && !acc.contains e.2 then acc ++ [e.2]
        else acc) acc from this edges S h
  intro es
  induction es with
  | nil => intro acc h; exact h
  | cons e es ih =>
    intro acc hacc
    simp only [List.foldl]
    apply ih
    split
    · exact List.mem_append_left _ hacc
    · exact hacc

/-- The closure contains its starting set. -/
theorem mem_closure_of_mem (edges : List (N × N)) (n : Nat) (S : List N) (x : N) (h : x ∈ S) :
    x ∈ closure edges n S := by
  induction n generalizing S with
  | zero => exact h
  | succ n ih =>
    simp only [closure]
    split
    · exact h
    · exact ih _ (mem_stepUp_of_mem edges S x h)

/-- Reflexive-transitive closure of an edge list, as a relation (the meaning of `closure`). -/
inductive Reach (edges : List (N × N)) : N → N → Prop where
  | refl (x : N) : Reach edges x x
  | step {x y z : N} : Reach edges x y → (y, z) ∈ edges → Reach edges x z

theorem stepUp_sound (edges : List (N × N)) (S : List N) (y : N) (h : y ∈ stepUp edges S) :
    ∃ x ∈ S, Reach edges x y := by
  unfold stepUp at h
  suffices ∀ (es : List (N × N)) (acc : List N), (∀ e ∈ es, e ∈ edges) →
      (∀ z ∈ acc, ∃ x ∈ S, Reach edges x z) →
      ∀ z ∈ es.foldl (fun acc e => if acc.contains e.1 && !acc.contains e.2 then acc ++ [e.2]
        else acc) acc, ∃ x ∈ S, Reach edges x z by
    exact this edges S (fun e he => he) (fun z hz => ⟨z, hz, .refl z⟩) y h
  intro es
  induction es with
  | nil => intro acc _ hacc z hz; exact hacc z hz
  | cons e es ih =>
    intro acc hes hacc
    simp only [List.foldl]
    apply ih
    · intro e' he'; exact hes e' (List.mem_cons_of_mem _ he')
    · split
      · rename_i hc
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hacc z hz
        · simp at hz
          subst hz
          simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
          obtain ⟨x, hx, hr⟩ := hacc e.1 hc.1
          exact ⟨x, hx, .step hr (hes e (List.mem_cons_self))⟩
      · exact hacc

/-- Soundness of the closure: everything in it is reachable from the starting set. -/
theorem closure_sound (edges : List (N × N)) (n : Nat) (S : List N) (y : N)
    (h : y ∈ closure edges n S) : ∃ x ∈ S, Reach edges x y := by
  induction n generalizing S with
  | zero => exact ⟨y, h, .refl y⟩
  | succ n ih =>
    simp only [closure] at h
    split at h
    · exact ⟨y, h, .refl y⟩
    · obtain ⟨x, hx, hr⟩ := ih _ h
      obtain ⟨w, hw, hr'⟩ := stepUp_sound edges S x hx
      exact ⟨w, hw, reach_trans hr' hr⟩
where
  reach_trans {a b c : N} (h1 : Reach edges a b) (h2 : Reach edges b c) : Reach edges a c := by
    induction h2 with
    | refl => exact h1
    | step _ he ih => exact .step ih he

namespace Schema

/-- All super-types of `x`, `x` included ("each type may be a sub-class of multiple types"). -/
def supers (s : Schema N) (x : N) : List N := closure s.subClassOf (s.subClassOf.length + 1) [x]

/-- `a` is `b` or a (transitive) sub-type of `b`. -/
def isSubTypeOf (s : Schema N) (a b : N) : Bool := (s.supers a).contains b

/-- All super-properties of `p`, `p` included. -/
def superProps (s : Schema N) (p : N) : List N :=
  closure s.subPropertyOf (s.subPropertyOf.length + 1) [p]

/-- `p` is `q` or a (transitive) sub-property of `q`. -/
def isSubPropOf (s : Schema N) (p q : N) : Bool := (s.superProps p).contains q

/-- The declared domains of `p` ("each property may have one or more types as its domains"). -/
def domainsOf (s : Schema N) (p : N) : List N :=
  (s.domainIncludes.filter (fun e => e.1 == p)).map (·.2)

/-- The declared ranges of `p`. -/
def rangesOf (s : Schema N) (p : N) : List N :=
  (s.rangeIncludes.filter (fun e => e.1 == p)).map (·.2)

theorem mem_domainsOf (s : Schema N) (p D : N) : D ∈ s.domainsOf p ↔ (p, D) ∈ s.domainIncludes := by
  simp only [domainsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(p, D), ⟨h, rfl⟩, rfl⟩

theorem mem_rangesOf (s : Schema N) (p R : N) : R ∈ s.rangesOf p ↔ (p, R) ∈ s.rangeIncludes := by
  simp only [rangesOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(p, R), ⟨h, rfl⟩, rfl⟩

/-- `isSubTypeOf` is sound for the declared hierarchy. -/
theorem isSubTypeOf_sound (s : Schema N) (a b : N) (h : s.isSubTypeOf a b = true) :
    Reach s.subClassOf a b := by
  simp only [isSubTypeOf, supers, List.contains_iff_mem] at h
  obtain ⟨x, hx, hr⟩ := closure_sound _ _ _ _ h
  simp at hx; subst hx; exact hr

/-- Every type is a sub-type of itself. -/
theorem isSubTypeOf_refl (s : Schema N) (a : N) : s.isSubTypeOf a a = true := by
  simp only [isSubTypeOf, supers, List.contains_iff_mem]
  exact mem_closure_of_mem _ _ _ _ (List.mem_singleton_self a)

/-! ### Reflection: the schema represented in terms of itself

  Data model: "the schema presented here can be extended (with a few types like Class and
  Property and a few properties like domainIncludes and rangeIncludes) to allow for reflection,
  i.e., for the schema to be represented in terms of itself."  The canonical representation is
  RDF ("The canonical machine representation of schema.org is in RDF/Turtle"); a schema graph
  is a list of (subject, predicate, object) triples over `N`. -/

/-- A schema as triples. -/
def toGraph (V : Vocab N) (s : Schema N) : List (N × N × N) :=
  s.types.map (fun t => (t, V.rdf_type, V.rdfs_Class)) ++
  s.dataTypes.map (fun t => (t, V.rdf_type, V.DataType)) ++
  s.properties.map (fun p => (p, V.rdf_type, V.rdf_Property)) ++
  s.members.map (fun m => (m.1, V.rdf_type, m.2)) ++
  s.subClassOf.map (fun e => (e.1, V.rdfs_subClassOf, e.2)) ++
  s.subPropertyOf.map (fun e => (e.1, V.rdfs_subPropertyOf, e.2)) ++
  s.domainIncludes.map (fun e => (e.1, V.domainIncludes, e.2)) ++
  s.rangeIncludes.map (fun e => (e.1, V.rangeIncludes, e.2)) ++
  s.inverseOf.map (fun e => (e.1, V.inverseOf, e.2)) ++
  s.supersededBy.map (fun e => (e.1, V.supersededBy, e.2))

/-- The pairs (subject, object) of the triples with predicate `p`. -/
def pairsWith (g : List (N × N × N)) (p : N) : List (N × N) :=
  (g.filter (fun t => t.2.1 == p)).map (fun t => (t.1, t.2.2))

/-- Read a schema back from triples.  `schema:Class` is "equivalent to rdfs:Class" and
    `schema:Property` "equivalent to rdf:Property", so typing with either counts.  A subject
    typed with anything other than the four meta-classes and `schema:DataType` is a member of
    that type. -/
def ofGraph (V : Vocab N) (g : List (N × N × N)) : Schema N :=
  let ty := pairsWith g V.rdf_type
  let metaCls := [V.rdfs_Class, V.Class, V.rdf_Property, V.Property, V.DataType]
  { types := (ty.filter (fun e => e.2 == V.rdfs_Class || e.2 == V.Class)).map (·.1)
    properties := (ty.filter (fun e => e.2 == V.rdf_Property || e.2 == V.Property)).map (·.1)
    dataTypes := (ty.filter (fun e => e.2 == V.DataType)).map (·.1)
    members := ty.filter (fun e => !metaCls.contains e.2)
    subClassOf := pairsWith g V.rdfs_subClassOf
    subPropertyOf := pairsWith g V.rdfs_subPropertyOf
    domainIncludes := pairsWith g V.domainIncludes
    rangeIncludes := pairsWith g V.rangeIncludes
    inverseOf := pairsWith g V.inverseOf
    supersededBy := pairsWith g V.supersededBy }

end Schema

/-! ## Data (instance graphs) -/

/-- A literal: its text and, if given, its datatype (JSON-LD `@type` on a value, RDFa
    `datatype`).  Untyped literals are the usual case in schema.org markup. -/
structure Literal (N : Type) where
  lex : String
  dt : Option N
  deriving DecidableEq, Repr

/-- The object of a triple. -/
inductive Obj (N : Type) where
  | res (n : N)
  | lit (l : Literal N)
  deriving DecidableEq, Repr

/-- A data triple. -/
structure Triple (N : Type) where
  s : N
  p : N
  o : Obj N
  deriving DecidableEq, Repr

/-- Multiple Values: "Because of how the underlying RDF model works (representing data as
    independent triples), these multiple values are technically treated as an unordered set by
    default."  A graph is a list of triples read as a set (`Graph.Equiv`). -/
abbrev Graph (N : Type) := List (Triple N)

namespace Graph

/-- The values of property `p` on subject `s`.  "By default, any property in Schema.org can
    have multiple values." -/
def values (g : Graph N) (s p : N) : List (Obj N) :=
  (g.filter (fun t => t.s == s && t.p == p)).map (·.o)

theorem mem_values (g : Graph N) (s p : N) (o : Obj N) :
    o ∈ g.values s p ↔ ⟨s, p, o⟩ ∈ g := by
  simp only [values, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨s', p', o'⟩, ⟨h, rfl, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨⟨s, p, o⟩, ⟨h, rfl, rfl⟩, rfl⟩

/-- Two graphs with the same triples (order and repetition ignored). -/
def Equiv (g h : Graph N) : Prop := ∀ t, t ∈ g ↔ t ∈ h

/-- The values of a property do not depend on the order of the triples: the set reading. -/
theorem values_equiv {g h : Graph N} (e : Equiv g h) (s p : N) (o : Obj N) :
    o ∈ g.values s p ↔ o ∈ h.values s p := by
  rw [mem_values, mem_values]; exact e _

/-- RDF Lists: "An ordered list of elements, represented using rdf:first and rdf:rest."
    Decoding a list from its head node; `none` if the node is not a well-formed list (a node
    with zero or several `rdf:first`/`rdf:rest` values, or a cycle that exhausts the fuel;
    fuel = number of triples + 1). -/
def listElems (V : Vocab N) (g : Graph N) : Nat → N → Option (List (Obj N))
  | 0, _ => none
  | f + 1, n =>
    if n = V.rdf_nil then some []
    else match g.values n V.rdf_first, g.values n V.rdf_rest with
      | [x], [.res r] => (listElems V g f r).map (x :: ·)
      | _, _ => none

/-- RDF Containers rdf:Seq, rdf:Bag, rdf:Alt: a node typed with one of them; its elements are
    the values of `rdf:_1`, `rdf:_2`, ... in index order (indices up to the number of triples). -/
def containerElems (V : Vocab N) (g : Graph N) (n : N) : Option (List (Obj N)) :=
  let tys := g.values n V.rdf_type
  if tys.contains (.res V.rdf_Seq) || tys.contains (.res V.rdf_Bag) ||
     tys.contains (.res V.rdf_Alt) then
    some ((List.range g.length).flatMap (fun i => g.values n (V.cm (i + 1))))
  else none

/-- The elements of a collection (list first, then container), if `n` heads one. -/
def collectionElems (V : Vocab N) (g : Graph N) (n : N) : Option (List (Obj N)) :=
  match listElems V g (g.length + 1) n with
  | some es => some es
  | none => containerElems V g n

/-- Encode a list of values as an RDF list whose cells are the nodes `cell k`, `cell (k+1)`,
    ...; returns the head and the triples. -/
def encodeList (V : Vocab N) (cell : Nat → N) : Nat → List (Obj N) → N × Graph N
  | _, [] => (V.rdf_nil, [])
  | k, x :: xs =>
    let (h, g) := encodeList V cell (k + 1) xs
    (cell k, ⟨cell k, V.rdf_first, x⟩ :: ⟨cell k, V.rdf_rest, .res h⟩ :: g)

end Graph

/-! ## Expected types and the Conformance relaxations -/

/-- What a checker needs besides the schema. -/
structure Config (N : Type) where
  V : Vocab N
  P : DT.DTParams
  /-- Is this node an IRI (as opposed to a blank node)?  An IRI value stands for a URL. -/
  isIRI : N → Bool
  /-- The term named by an IRI written as text (for `additionalType` text values). -/
  resolve : String → Option N
  /-- Multiple Values and Collections: "Schema.org does not require all parsers to support RDF
      containers/collections." -/
  supportsCollections : Bool
  /-- Apply the Conformance relaxations (text for things, URL and Role everywhere). -/
  lenient : Bool

variable (cfg : Config N) (s : Schema N) (g : Graph N)

/-- The types of a node: values of `rdf:type` or of any sub-property of it (such as
    `schema:additionalType`, `rdfs:subPropertyOf rdf:type`; a text value is read through
    `resolve`), and, for a named member, the type the schema gives it. -/
def typesOf (n : N) : List N :=
  let tyProps := (g.map (·.p)).filter (fun q => s.isSubPropOf q cfg.V.rdf_type)
  let fromData := tyProps.flatMap (fun q => (g.values n q).filterMap fun
    | .res t => some t
    | .lit l => cfg.resolve l.lex)
  fromData ++ (s.members.filter (fun m => m.1 == n)).map (·.2)

/-- `n` is an instance of `T`: one of its types is `T` or a sub-type of `T`. -/
def isInstance (n T : N) : Bool := (typesOf cfg s g n).any (fun t => s.isSubTypeOf t T)

/-- A literal is a value of type `R`: if it carries a datatype, that datatype is (a sub-type of)
    `R` and its text passes the datatype's check; otherwise some data type class below `R`
    with a lexical check accepts its text. -/
def litConforms (l : Literal N) (R : N) : Bool :=
  match l.dt with
  | some d => s.isSubTypeOf d R &&
      (match cfg.V.dtKind d with
       | some k => DT.conforms cfg.P k l.lex
       | none => true)
  | none => (s.types.filter (fun D => s.isSubTypeOf D R)).any fun D =>
      match cfg.V.dtKind D with
      | some k => DT.conforms cfg.P k l.lex
      | none => false

/-- A value is of the expected type `R`: a node is an instance of `R`; a literal conforms to a
    data type below `R`.  (Choice: an IRI node is not read as a URL value here; the lenient mode
    accepts IRIs everywhere, see `relaxedOk`.) -/
def objExpected (o : Obj N) (R : N) : Bool :=
  match o with
  | .res n => isInstance cfg s g n R
  | .lit l => litConforms cfg s l R

/-- Data model: "each property may have one or more types as its ranges. The value(s) of the
    property should be instances of at least one of these types."  A property without declared
    ranges sets no expectation. -/
def rangeOk (p : N) (o : Obj N) : Bool :=
  let rs := s.rangesOf p
  rs.isEmpty || rs.any (objExpected cfg s g o)

/-- Conformance: "where we expect a property value of type Person, Place, Organization or some
    other subClassOf Thing, we will get a text string ... search engines will often accept this
    markup", and "some types such as Role and URL can be used with all properties". -/
def relaxedOk (p : N) (o : Obj N) : Bool :=
  rangeOk cfg s g p o ||
  (match o with
   | .lit l =>
     (s.rangesOf p).any (fun R => s.isSubTypeOf R cfg.V.Thing) || cfg.P.isURL l.lex
   | .res n => cfg.isIRI n || isInstance cfg s g n cfg.V.Role)

/-- The value check of one triple, in the configured mode.  Collections: "for parsers that do
    support these collection semantics, the declared range of the property applies to the
    individual elements within the collection, rather than the collection container itself." -/
def valueOk (p : N) (o : Obj N) : Bool :=
  let base := fun o => if cfg.lenient then relaxedOk cfg s g p o else rangeOk cfg s g p o
  match o with
  | .res n =>
    if cfg.supportsCollections then
      match Graph.collectionElems cfg.V g n with
      | some es => es.all base
      | none => base o
    else base o
  | .lit _ => base o

/-- Data model: "each property may have one or more types as its domains. The property may be
    used for instances of any of these types."  A property without declared domains sets no
    expectation. -/
def domainOk (n p : N) : Bool :=
  let ds := s.domainsOf p
  ds.isEmpty || ds.any (isInstance cfg s g n)

/-- The domain check in the configured mode.  In lenient mode a Role node may also carry the
    property it qualifies (Role page: "Such properties can be attached to a Role entity, which
    is then associated with the main entities using ordinary properties like 'member' or
    'actor'", so the Role node is the subject of the ordinary property too).  Choice: the data
    model's "Role and URL can be used with all properties" is read as covering this use. -/
def domainOkMode (n p : N) : Bool :=
  domainOk cfg s g n p || (cfg.lenient && isInstance cfg s g n cfg.V.Role)

theorem domainOkMode_strict (h : cfg.lenient = false) (n p : N) :
    domainOkMode cfg s g n p = domainOk cfg s g n p := by
  simp [domainOkMode, h]

/-- What a checker may report. -/
inductive Finding (N : Type) where
  /-- The subject is not an instance of any declared domain of the property. -/
  | unexpectedDomain (subj p : N)
  /-- The value is not of any declared range of the property. -/
  | unexpectedRange (subj p : N) (o : Obj N)
  /-- A term with a `supersededBy` statement is used. -/
  | superseded (term : N)
  deriving DecidableEq, Repr

/-- Is this triple one the checks apply to?  Only properties of the schema are checked:
    schema.org "is not intended as a universal ontology. We expect it to be used alongside other
    vocabulary"; the RDF collection vocabulary and typing triples are structure, not
    descriptions. -/
def checked (t : Triple N) : Bool := s.properties.contains t.p && !s.isSubPropOf t.p cfg.V.rdf_type

/-- The findings for a graph. -/
def check : List (Finding N) :=
  g.flatMap fun t =>
    (if checked cfg s t && !domainOkMode cfg s g t.s t.p then [.unexpectedDomain t.s t.p] else []) ++
    (if checked cfg s t && !valueOk cfg s g t.p t.o then [.unexpectedRange t.s t.p t.o] else []) ++
    (if (s.supersededBy.map (·.1)).contains t.p then [.superseded t.p] else []) ++
    (match t.o with
     | .res c => if s.isSubPropOf t.p cfg.V.rdf_type && (s.supersededBy.map (·.1)).contains c
                 then [.superseded c] else []
     | .lit _ => [])

/-- Severity of a finding. -/
inductive Severity where
  | warning
  | error
  deriving DecidableEq, Repr

/-- A checker: a way to produce findings and to classify them. -/
structure Checker (N : Type) where
  run : Graph N → List (Finding N)
  classify : Finding N → Severity

/-- Notes for toolmakers: "While it is appropriate and useful for such checkers to warn about
    published data that may be difficult or ambiguous for consumers, they are not obliged to
    treat unexpected structures as errors."  `Flexible` is the strongest reading: no
    type/property association finding is an error.  (The permission is not an obligation; the
    model only shows that a checker can meet it.) -/
def Checker.Flexible (c : Checker N) : Prop := ∀ f, c.classify f = .warning

/-- The reference checker: every finding is a warning. -/
def referenceChecker : Checker N where
  run := check cfg s
  classify _ := .warning

theorem referenceChecker_flexible : (referenceChecker cfg s).Flexible := fun _ => rfl

/-- Notes for toolmakers: "It is not an error for a schema.org entity description to include
    properties from several independent types ... It is useful but not required for the
    relevant types to be included in such a description."  Formally: with the reference checker,
    no graph has an error. -/
theorem no_errors (g : Graph N) :
    ∀ f ∈ (referenceChecker cfg s).run g, (referenceChecker cfg s).classify f = .warning :=
  fun _ _ => rfl

/-! ## Reading `domainIncludes` / `rangeIncludes` in RDFS and OWL

  Data model: "The data model used is very generic and derived from RDF Schema"; "The decision
  to allow multiple domains and ranges was purely pragmatic. While the computational properties
  of systems with a single domain and range are easier to understand, in practice, this forces
  the creation of a lot of artificial types".  Developers page, OWL: "schema:domainIncludes and
  schema:rangeIncludes values are converted into rdfs:domain and rdfs:range values using
  owl:unionOf to capture the multiplicity of values.  Included in the range values are the,
  implicit within the vocabulary, default values of Text, URL, and Role." -/

/-- A set-theoretic interpretation: class and property extensions over a domain `Δ`. -/
structure Interp (N Δ : Type) where
  cext : N → Δ → Prop
  pext : N → Δ → Δ → Prop

variable {Δ : Type}

/-- The interpretation satisfies the sub-class statements. -/
def SubClassSat (I : Interp N Δ) : Prop :=
  ∀ c d, (c, d) ∈ s.subClassOf → ∀ x, I.cext c x → I.cext d x

/-- Reading each `domainIncludes` statement as an `rdfs:domain` statement (RDFS semantics: the
    domains are conjunctive). -/
def RdfsDomainSat (I : Interp N Δ) : Prop :=
  ∀ p D, (p, D) ∈ s.domainIncludes → ∀ x y, I.pext p x y → I.cext D x

/-- Reading each `rangeIncludes` statement as an `rdfs:range` statement. -/
def RdfsRangeSat (I : Interp N Δ) : Prop :=
  ∀ p R, (p, R) ∈ s.rangeIncludes → ∀ x y, I.pext p x y → I.cext R y

/-- The OWL file's reading: `rdfs:domain` is the `owl:unionOf` of the declared domains (no
    axiom for a property without declared domains). -/
def UnionDomainSat (I : Interp N Δ) : Prop :=
  ∀ p x y, I.pext p x y → (s.domainsOf p).isEmpty = true ∨ ∃ D ∈ s.domainsOf p, I.cext D x

/-- The OWL file's reading of ranges, with the default range values `rs₀` (Text, URL, Role)
    added to the union. -/
def UnionRangeSat (rs₀ : List N) (I : Interp N Δ) : Prop :=
  ∀ p x y, I.pext p x y → (s.rangesOf p).isEmpty = true ∨ ∃ R ∈ s.rangesOf p ++ rs₀, I.cext R y

/-- The RDFS reading makes the domains conjunctive: a subject of a property with two declared
    domains belongs to both (the "artificial types" problem the data model names). -/
theorem rdfs_domains_intersect (I : Interp N Δ) (h : RdfsDomainSat s I) {p D₁ D₂ : N}
    (h₁ : (p, D₁) ∈ s.domainIncludes) (h₂ : (p, D₂) ∈ s.domainIncludes) {x y : Δ}
    (hp : I.pext p x y) : I.cext D₁ x ∧ I.cext D₂ x :=
  ⟨h p D₁ h₁ x y hp, h p D₂ h₂ x y hp⟩

/-- The RDFS reading is stronger than the union reading. -/
theorem rdfs_implies_union (I : Interp N Δ) (h : RdfsDomainSat s I) : UnionDomainSat s I := by
  intro p x y hp
  by_cases he : (s.domainsOf p).isEmpty = true
  · exact .inl he
  · right
    obtain ⟨D, hm⟩ : ∃ D, D ∈ s.domainsOf p := by
      cases hd : s.domainsOf p with
      | nil => rw [hd] at he; simp at he
      | cons D _ => exact ⟨D, List.mem_cons_self⟩
    exact ⟨D, hm, h p D ((Schema.mem_domainsOf s p D).mp hm) x y hp⟩

/-- Adding the default range values only weakens the range reading. -/
theorem unionRange_mono (rs₀ rs₁ : List N) (hsub : ∀ R ∈ rs₀, R ∈ rs₁) (I : Interp N Δ)
    (h : UnionRangeSat s rs₀ I) : UnionRangeSat s rs₁ I := by
  intro p x y hp
  rcases h p x y hp with h | ⟨R, hR, hc⟩
  · exact .inl h
  · right
    refine ⟨R, ?_, hc⟩
    rcases List.mem_append.mp hR with hR | hR
    · exact List.mem_append_left _ hR
    · exact List.mem_append_right _ (hsub R hR)

/-- The interpretation a data graph determines: a node is in a class when `isInstance` says so;
    a property relates two nodes when the graph has that triple. -/
def canonical : Interp N N where
  cext c x := isInstance cfg s g x c = true
  pext p x y := ⟨x, p, .res y⟩ ∈ g

theorem domainOk_iff (n p : N) :
    domainOk cfg s g n p = true ↔
      (s.domainsOf p).isEmpty = true ∨ ∃ D ∈ s.domainsOf p, isInstance cfg s g n D = true := by
  simp [domainOk, List.any_eq_true]

/-- Agreement of the domain check with the OWL union reading: every node-valued triple passes
    `domainOk` exactly when the graph's own interpretation satisfies the union reading of all
    `domainIncludes` statements. -/
theorem domainOk_iff_unionDomain :
    (∀ t ∈ g, ∀ y, t.o = .res y → domainOk cfg s g t.s t.p = true) ↔
      UnionDomainSat s (canonical cfg s g) := by
  constructor
  · intro H p x y hp
    exact (domainOk_iff cfg s g x p).mp (H _ hp y rfl)
  · intro H t ht y hy
    apply (domainOk_iff cfg s g t.s t.p).mpr
    apply H t.p t.s y
    show ⟨t.s, t.p, .res y⟩ ∈ g
    cases t; simp at hy; subst hy; exact ht

end Owl2Verify.SemWeb.Full.SchemaOrg
