import Owl2Verify.SemWeb.Full.OwlStructuralFull.Syntax

/-!
# OWL 2 Structural Specification: occurrences, ontologies, imports, declarations, restrictions

Part 2 of `Owl2Verify.SemWeb.Full.OwlStructuralFull`: Sections 3 (ontology conditions,
3.1–3.7 including the canonical parsing algorithm), 5 (reserved-vocabulary restrictions,
Table 5, typing constraints 5.8.1, declaration consistency 5.8.2), 7 (arity, facet
restrictions), 8.4, 9.3.5, 9.4, 9.5 (local restrictions on constructs).
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

/-! ## Occurrences

"X occurs in Ax" is used throughout the document (§5.8.1, §11). We collect, for every node of
the syntax tree, the entities, anonymous individuals and literals that occur *directly* in that
node, and separately enumerate all nested nodes. -/

/-- The datatype of a literal occurs as a `Datatype` (Figure 2/6: `Literal` has an association
`datatype` to the UML class `Datatype`). -/
def Literal.entities (lt : Literal) : List Entity := [⟨.Datatype, lt.datatype⟩]

/-- Entity occurring in an object property expression. -/
def ObjectPropertyExpression.entities (e : ObjectPropertyExpression) : List Entity :=
  [⟨.ObjectProperty, e.property⟩]

/-- Entities occurring in an individual (anonymous individuals are not entities, §5). -/
def Individual.entities : Individual → List Entity
  | .NamedIndividual i => [⟨.NamedIndividual, i⟩]
  | .AnonymousIndividual _ => []

/-- Anonymous individuals (node IDs) in an individual. -/
def Individual.anons : Individual → List String
  | .NamedIndividual _ => []
  | .AnonymousIndividual n => [n]

mutual
/-- All data ranges nested in `d`, including `d` itself. -/
def DataRange.subRanges : DataRange → List DataRange
  | d@(.Datatype _) => [d]
  | d@(.DataIntersectionOf l) => d :: DataRange.subRangesL l
  | d@(.DataUnionOf l) => d :: DataRange.subRangesL l
  | d@(.DataComplementOf e) => d :: DataRange.subRanges e
  | d@(.DataOneOf _) => [d]
  | d@(.DatatypeRestriction _ _) => [d]
termination_by structural x => x
/-- List version. -/
def DataRange.subRangesL : List DataRange → List DataRange
  | [] => []
  | d :: l => DataRange.subRanges d ++ DataRange.subRangesL l
termination_by structural x => x
end

/-- Literals occurring directly in a data range node. -/
def DataRange.localLiterals : DataRange → List Literal
  | .DataOneOf l => l
  | .DatatypeRestriction _ r => r.map (·.2)
  | _ => []

/-- Entities occurring directly in a data range node (datatypes, including datatypes of
literals). -/
def DataRange.localEntities (d : DataRange) : List Entity :=
  (match d with
   | .Datatype dt => [⟨.Datatype, dt⟩]
   | .DatatypeRestriction dt _ => [⟨.Datatype, dt⟩]
   | _ => []) ++ d.localLiterals.flatMap Literal.entities

mutual
/-- All class expressions nested in `c`, including `c` itself. -/
def ClassExpression.subExprs : ClassExpression → List ClassExpression
  | c@(.ObjectIntersectionOf l) => c :: ClassExpression.subExprsL l
  | c@(.ObjectUnionOf l) => c :: ClassExpression.subExprsL l
  | c@(.ObjectComplementOf e) => c :: ClassExpression.subExprs e
  | c@(.ObjectSomeValuesFrom _ e) => c :: ClassExpression.subExprs e
  | c@(.ObjectAllValuesFrom _ e) => c :: ClassExpression.subExprs e
  | c@(.ObjectMinCardinality _ _ e) => c :: ClassExpression.subExprsO e
  | c@(.ObjectMaxCardinality _ _ e) => c :: ClassExpression.subExprsO e
  | c@(.ObjectExactCardinality _ _ e) => c :: ClassExpression.subExprsO e
  | c => [c]
termination_by structural x => x
/-- List version. -/
def ClassExpression.subExprsL : List ClassExpression → List ClassExpression
  | [] => []
  | c :: l => ClassExpression.subExprs c ++ ClassExpression.subExprsL l
termination_by structural x => x
/-- Option version. -/
def ClassExpression.subExprsO : Option ClassExpression → List ClassExpression
  | none => []
  | some c => ClassExpression.subExprs c
termination_by structural x => x
end

/-- Data ranges occurring directly in a class expression node. -/
def ClassExpression.localDataRanges : ClassExpression → List DataRange
  | .DataSomeValuesFrom _ d | .DataAllValuesFrom _ d => [d]
  | .DataMinCardinality _ _ (some d) | .DataMaxCardinality _ _ (some d)
  | .DataExactCardinality _ _ (some d) => [d]
  | _ => []

/-- Object property expression of a class expression node (if any). -/
def ClassExpression.localOPEs : ClassExpression → List ObjectPropertyExpression
  | .ObjectSomeValuesFrom r _ | .ObjectAllValuesFrom r _ | .ObjectHasValue r _
  | .ObjectHasSelf r | .ObjectMinCardinality _ r _ | .ObjectMaxCardinality _ r _
  | .ObjectExactCardinality _ r _ => [r]
  | _ => []

/-- Individuals occurring directly in a class expression node. -/
def ClassExpression.localIndividuals : ClassExpression → List Individual
  | .ObjectOneOf l => l
  | .ObjectHasValue _ a => [a]
  | _ => []

/-- Literals occurring directly in a class expression node. -/
def ClassExpression.localLiterals : ClassExpression → List Literal
  | .DataHasValue _ lt => [lt]
  | _ => []

/-- Data property expressions occurring directly in a class expression node. -/
def ClassExpression.localDPEs : ClassExpression → List IRI
  | .DataSomeValuesFrom ps _ | .DataAllValuesFrom ps _ => ps
  | .DataHasValue p _ | .DataMinCardinality _ p _ | .DataMaxCardinality _ p _
  | .DataExactCardinality _ p _ => [p]
  | _ => []

/-- Entities occurring directly in a class expression node (not inside nested class
expressions or data ranges). -/
def ClassExpression.localEntities (c : ClassExpression) : List Entity :=
  (match c with | .Class i => [⟨.Class, i⟩] | _ => []) ++
  c.localOPEs.flatMap ObjectPropertyExpression.entities ++
  c.localIndividuals.flatMap Individual.entities ++
  c.localDPEs.map (fun p => ⟨.DataProperty, p⟩) ++
  c.localLiterals.flatMap Literal.entities

mutual
/-- All annotations nested in `a` (annotation annotations), including `a`. -/
def Annotation.subAnnotations : Annotation → List Annotation
  | a@(.mk l _ _) => a :: Annotation.subAnnotationsL l
termination_by structural x => x
/-- List version. -/
def Annotation.subAnnotationsL : List Annotation → List Annotation
  | [] => []
  | a :: l => Annotation.subAnnotations a ++ Annotation.subAnnotationsL l
termination_by structural x => x
end

/-- Anonymous individuals in an annotation value. -/
def AnnotationValue.anons : AnnotationValue → List String
  | .anonymous n => [n]
  | _ => []

/-- Literals in an annotation value. -/
def AnnotationValue.literals : AnnotationValue → List Literal
  | .literal lt => [lt]
  | _ => []

/-- Entities occurring directly in an annotation node: its annotation property and the
datatype of a literal value. -/
def Annotation.localEntities : Annotation → List Entity
  | .mk _ p v => ⟨.AnnotationProperty, p⟩ :: v.literals.flatMap Literal.entities

/-- Top-level class expressions of an axiom. -/
def Axiom.topClassExpressions : Axiom → List ClassExpression
  | .SubClassOf _ a b => [a, b]
  | .EquivalentClasses _ l | .DisjointClasses _ l | .DisjointUnion _ _ l => l
  | .ObjectPropertyDomain _ _ c | .ObjectPropertyRange _ _ c | .DataPropertyDomain _ _ c => [c]
  | .HasKey _ c _ _ | .ClassAssertion _ c _ => [c]
  | _ => []

/-- Top-level data ranges of an axiom. -/
def Axiom.topDataRanges : Axiom → List DataRange
  | .DataPropertyRange _ _ d | .DatatypeDefinition _ _ d => [d]
  | _ => []

/-- Object property expressions occurring directly in an axiom (outside class expressions). -/
def Axiom.localOPEs : Axiom → List ObjectPropertyExpression
  | .SubObjectPropertyOf _ (.ope a) b => [a, b]
  | .SubObjectPropertyOf _ (.ObjectPropertyChain l) b => l ++ [b]
  | .EquivalentObjectProperties _ l | .DisjointObjectProperties _ l => l
  | .InverseObjectProperties _ a b => [a, b]
  | .ObjectPropertyDomain _ r _ | .ObjectPropertyRange _ r _ | .FunctionalObjectProperty _ r
  | .InverseFunctionalObjectProperty _ r | .ReflexiveObjectProperty _ r
  | .IrreflexiveObjectProperty _ r | .SymmetricObjectProperty _ r
  | .AsymmetricObjectProperty _ r | .TransitiveObjectProperty _ r => [r]
  | .HasKey _ _ l _ => l
  | .ObjectPropertyAssertion _ r _ _ | .NegativeObjectPropertyAssertion _ r _ _ => [r]
  | .Declaration _ ⟨.ObjectProperty, i⟩ => [.ObjectProperty i]
  | _ => []

/-- Data property expressions occurring directly in an axiom (outside class expressions). -/
def Axiom.localDPEs : Axiom → List IRI
  | .SubDataPropertyOf _ a b => [a, b]
  | .EquivalentDataProperties _ l | .DisjointDataProperties _ l => l
  | .DataPropertyDomain _ p _ | .DataPropertyRange _ p _ | .FunctionalDataProperty _ p => [p]
  | .HasKey _ _ _ l => l
  | .DataPropertyAssertion _ p _ _ | .NegativeDataPropertyAssertion _ p _ _ => [p]
  | _ => []

/-- Individuals occurring directly in an axiom. -/
def Axiom.localIndividuals : Axiom → List Individual
  | .SameIndividual _ l | .DifferentIndividuals _ l => l
  | .ClassAssertion _ _ a => [a]
  | .ObjectPropertyAssertion _ _ a b | .NegativeObjectPropertyAssertion _ _ a b => [a, b]
  | .DataPropertyAssertion _ _ a _ | .NegativeDataPropertyAssertion _ _ a _ => [a]
  | _ => []

/-- Literals occurring directly in an axiom. -/
def Axiom.localLiterals : Axiom → List Literal
  | .DataPropertyAssertion _ _ _ lt | .NegativeDataPropertyAssertion _ _ _ lt => [lt]
  | .AnnotationAssertion _ _ _ v => v.literals
  | _ => []

/-- Anonymous individuals occurring directly in an axiom (individual positions, annotation
subjects and values of annotation assertions). -/
def Axiom.localAnons (ax : Axiom) : List String :=
  ax.localIndividuals.flatMap Individual.anons ++
  (match ax with
   | .AnnotationAssertion _ _ s v =>
       (match s with | .anonymous n => [n] | _ => []) ++ v.anons
   | _ => [])

/-- Entities occurring directly in an axiom. Declarations contribute their entity; the class of
`DisjointUnion`, the datatype of `DatatypeDefinition`, and the annotation properties of
annotation axioms are included. Annotation property *domain/range* `U` and annotation subjects
are plain IRIs, not entities (§10.2). -/
def Axiom.localEntities (ax : Axiom) : List Entity :=
  (match ax with
   | .Declaration _ e => [e]
   | .DisjointUnion _ c _ => [⟨.Class, c⟩]
   | .DatatypeDefinition _ dt _ => [⟨.Datatype, dt⟩]
   | .AnnotationAssertion _ p _ _ | .AnnotationPropertyDomain _ p _
   | .AnnotationPropertyRange _ p _ => [⟨.AnnotationProperty, p⟩]
   | .SubAnnotationPropertyOf _ p q => [⟨.AnnotationProperty, p⟩, ⟨.AnnotationProperty, q⟩]
   | _ => []) ++
  ax.localOPEs.flatMap ObjectPropertyExpression.entities ++
  ax.localDPEs.map (fun p => ⟨.DataProperty, p⟩) ++
  ax.localIndividuals.flatMap Individual.entities ++
  ax.localLiterals.flatMap Literal.entities

/-- All class expressions occurring in an axiom (nested ones included). -/
def Axiom.classExpressions (ax : Axiom) : List ClassExpression :=
  ax.topClassExpressions.flatMap ClassExpression.subExprs

/-- All data ranges occurring in an axiom (nested ones included). -/
def Axiom.dataRanges (ax : Axiom) : List DataRange :=
  (ax.topDataRanges ++ ax.classExpressions.flatMap ClassExpression.localDataRanges).flatMap
    DataRange.subRanges

/-- All annotations occurring in an axiom (axiom annotations and their annotations). -/
def Axiom.allAnnotations (ax : Axiom) : List Annotation :=
  ax.annotations.flatMap Annotation.subAnnotations

/-- All entities occurring in an axiom. -/
def Axiom.entities (ax : Axiom) : List Entity :=
  ax.localEntities ++ ax.classExpressions.flatMap ClassExpression.localEntities ++
  ax.dataRanges.flatMap DataRange.localEntities ++
  ax.allAnnotations.flatMap Annotation.localEntities

/-- All literals occurring in an axiom. -/
def Axiom.literals (ax : Axiom) : List Literal :=
  ax.localLiterals ++ ax.classExpressions.flatMap ClassExpression.localLiterals ++
  ax.dataRanges.flatMap DataRange.localLiterals ++
  ax.allAnnotations.flatMap (fun | .mk _ _ v => v.literals)

/-- All anonymous individuals occurring in an axiom. -/
def Axiom.anons (ax : Axiom) : List String :=
  ax.localAnons ++
  ax.classExpressions.flatMap (fun c => c.localIndividuals.flatMap Individual.anons) ++
  ax.allAnnotations.flatMap (fun | .mk _ _ v => v.anons)

/-- All object property expressions occurring in an axiom. -/
def Axiom.opes (ax : Axiom) : List ObjectPropertyExpression :=
  ax.localOPEs ++ ax.classExpressions.flatMap ClassExpression.localOPEs

/-- Entities of a set of axioms. -/
def axiomsEntities (Ax : List Axiom) : List Entity := Ax.flatMap Axiom.entities

/-- Entities of an ontology: axioms and ontology annotations. -/
def Ontology.entities (O : Ontology) : List Entity :=
  axiomsEntities O.axioms ++
  (O.ontologyAnnotations.flatMap Annotation.subAnnotations).flatMap Annotation.localEntities

/-- Literals of an ontology (axioms and ontology annotations). -/
def Ontology.literals (O : Ontology) : List Literal :=
  O.axioms.flatMap Axiom.literals ++
  (O.ontologyAnnotations.flatMap Annotation.subAnnotations).flatMap
    (fun | .mk _ _ v => v.literals)

/-- Data ranges of an ontology. -/
def Ontology.dataRanges (O : Ontology) : List DataRange := O.axioms.flatMap Axiom.dataRanges

/-- Class expressions of an ontology. -/
def Ontology.classExpressions (O : Ontology) : List ClassExpression :=
  O.axioms.flatMap Axiom.classExpressions

/-! ## Section 7 arity of data ranges -/

mutual
/-- §7 "Each data range is associated with a positive arity"; "All datatypes have arity one";
§7.1/§7.2 "All data ranges DR[i] MUST be of the same arity, and the resulting data range is of
that arity as well"; §7.3 complement has the arity of DR; §7.4, §7.5 arity one. `none` means
that the "same arity" requirement fails. -/
def DataRange.arity : DataRange → Option Nat
  | .Datatype _ => some 1
  | .DataIntersectionOf l => DataRange.arityL l
  | .DataUnionOf l => DataRange.arityL l
  | .DataComplementOf d => DataRange.arity d
  | .DataOneOf _ => some 1
  | .DatatypeRestriction _ _ => some 1
termination_by structural x => x
/-- Common arity of a nonempty list of data ranges. -/
def DataRange.arityL : List DataRange → Option Nat
  | [] => none
  | [d] => DataRange.arity d
  | d :: l => match DataRange.arity d, DataRange.arityL l with
    | some a, some b => if a = b then some a else none
    | _, _ => none
termination_by structural x => x
end

mutual
/-- Every grammatical data range has arity one: the document defines no data range of arity
more than one ("This specification currently does not define data ranges of arity more than
one", §7). -/
theorem DataRange.arity_eq_one : (d : DataRange) → d.grammarOK = true → d.arity = some 1
  | .Datatype _, _ => rfl
  | .DataIntersectionOf l, h => by
      simp only [DataRange.grammarOK, Bool.and_eq_true] at h
      simp only [DataRange.arity]
      exact DataRange.arityL_eq_one l (by
        intro e; subst e; simp [atLeast2] at h) h.2
  | .DataUnionOf l, h => by
      simp only [DataRange.grammarOK, Bool.and_eq_true] at h
      simp only [DataRange.arity]
      exact DataRange.arityL_eq_one l (by
        intro e; subst e; simp [atLeast2] at h) h.2
  | .DataComplementOf d, h => by
      simp only [DataRange.grammarOK] at h
      simp only [DataRange.arity]
      exact DataRange.arity_eq_one d h
  | .DataOneOf _, _ => rfl
  | .DatatypeRestriction _ _, _ => rfl
/-- List version. -/
theorem DataRange.arityL_eq_one : (l : List DataRange) → l ≠ [] →
    DataRange.grammarOKL l = true → DataRange.arityL l = some 1
  | [], h, _ => absurd rfl h
  | [d], _, h => by
      simp only [DataRange.grammarOKL, Bool.and_eq_true] at h
      simp only [DataRange.arityL]
      exact DataRange.arity_eq_one d h.1
  | d :: e :: l, _, h => by
      simp only [DataRange.grammarOKL, Bool.and_eq_true] at h
      have h1 := DataRange.arity_eq_one d h.1
      have h2 := DataRange.arityL_eq_one (e :: l) (by simp)
        (by simp only [DataRange.grammarOKL, Bool.and_eq_true]; exact h.2)
      simp only [DataRange.arityL] at h2 ⊢
      rw [h1, h2]
      simp
end

/-! ## Sections 7.1, 7.2, 8.4.1, 8.4.2, 9.3.5, 9.4, 9.5: restrictions listed in Section 3 -/

/-- §7.1 / §7.2 "All data ranges DR[i] MUST be of the same arity". -/
def DataRange.sameArityOK : DataRange → Bool
  | d@(.DataIntersectionOf _) | d@(.DataUnionOf _) => d.arity.isSome
  | _ => true

/-- §8.4.1 / §8.4.2 "a data range DR whose arity MUST be n". -/
def ClassExpression.dataArityOK : ClassExpression → Bool
  | .DataSomeValuesFrom ps d | .DataAllValuesFrom ps d => d.arity == some ps.length
  | _ => true

/-- §9.3.5 "The arity of DR MUST be one." -/
def Axiom.dataPropertyRangeOK : Axiom → Bool
  | .DataPropertyRange _ _ d => d.arity == some 1
  | _ => true

/-- Datatypes that are the datatype of a `DatatypeRestriction` in a list of data ranges. -/
def restrictedDatatypes (drs : List DataRange) : List IRI :=
  drs.filterMap (fun | .DatatypeRestriction dt _ => some dt | _ => none)

/-- §9.4 restrictions on `DatatypeDefinition( DT DR )`, relative to the axioms `Ax` of the
ontology: "the latter MUST be a unary data range"; "they MUST NOT occur in datatype
restrictions"; "they MUST NOT occur in literals". (The third requirement, "MUST explicitly
declare all datatypes that occur in datatype definitions", is a consequence of the typing
constraints of §5.8.1 and is checked there.) -/
def Axiom.datatypeDefinitionOK (Ax : List Axiom) : Axiom → Bool
  | .DatatypeDefinition _ dt d =>
      d.arity == some 1 &&
      !((restrictedDatatypes (Ax.flatMap Axiom.dataRanges)).contains dt) &&
      !((Ax.flatMap Axiom.literals).any (fun lt => lt.datatype == dt))
  | _ => true

/-- §9.5 "In each such axiom in an OWL ontology, m or n (or both) MUST be larger than zero." -/
def Axiom.hasKeyOK : Axiom → Bool
  | .HasKey _ _ l k => decide (0 < l.length + k.length)
  | _ => true

/-- §3.1 "An ontology without an ontology IRI MUST NOT contain a version IRI." -/
def Ontology.iriPresenceOK (O : Ontology) : Bool := O.versionIRI.isNone || O.ontologyIRI.isSome

/-- The restrictions of the first list of Section 3 that concern `O` itself ("O MUST satisfy
the restrictions on the presence of the ontology IRI and version IRI from Section 3.1. Each
DataIntersectionOf and DataUnionOf in O MUST satisfy ... 7.1 and 7.2 ... Each
DataSomeValuesFrom and DataAllValuesFrom ... 8.4.1 and 8.4.2 ... Each DataPropertyRange ...
9.3.5 ... Each DatatypeDefinition ... 9.4 ... Each HasKey axiom ... 9.5"). The datatype
definition restrictions are evaluated against the axioms of `O` (see the coverage file,
Observations). -/
def Ontology.localOWL2OK (O : Ontology) : Bool :=
  O.iriPresenceOK &&
  O.dataRanges.all DataRange.sameArityOK &&
  O.classExpressions.all ClassExpression.dataArityOK &&
  O.axioms.all Axiom.dataPropertyRangeOK &&
  O.axioms.all (Axiom.datatypeDefinitionOK O.axioms) &&
  O.axioms.all Axiom.hasKeyOK

/-! ## Section 5: restrictions on the reserved vocabulary, literals, facets -/

/-- §5.1–§5.6 restrictions on the IRI of an entity in an OWL 2 DL ontology:
* §5.1 "IRIs from the reserved vocabulary other than owl:Thing and owl:Nothing MUST NOT be used
  to identify classes";
* §5.2 a datatype IRI "MUST be rdfs:Literal, or identify a datatype in the OWL 2 datatype map,
  or not be in the reserved vocabulary";
* §5.3 object properties: only owl:topObjectProperty, owl:bottomObjectProperty reserved;
* §5.4 data properties: only owl:topDataProperty, owl:bottomDataProperty reserved;
* §5.5 annotation properties: only the nine built-in annotation properties reserved;
* §5.6.1 "IRIs from the reserved vocabulary MUST NOT be used to identify named individuals". -/
def Entity.reservedOK (dm : DatatypeMapParam) (e : Entity) : Bool :=
  match e.type with
  | .Class => !e.iri.isReserved || e.iri == owlThing || e.iri == owlNothing
  | .Datatype => e.iri == rdfsLiteral || dm.datatypes.contains e.iri || !e.iri.isReserved
  | .ObjectProperty => !e.iri.isReserved || e.iri == owlTopObjectProperty ||
      e.iri == owlBottomObjectProperty
  | .DataProperty => !e.iri.isReserved || e.iri == owlTopDataProperty ||
      e.iri == owlBottomDataProperty
  | .AnnotationProperty => !e.iri.isReserved || builtinAnnotationProperties.contains e.iri
  | .NamedIndividual => !e.iri.isReserved

/-- §5.7 "The lexical form of each literal occurring in an OWL 2 DL ontology MUST belong to the
lexical space of the literal's datatype." -/
def Literal.lexicalOK (dm : DatatypeMapParam) (lt : Literal) : Bool :=
  dm.inLexicalSpace lt.datatype lt.lexicalForm

/-- §7.5 "In an OWL 2 DL ontology, each pair ( F[i] , v[i] ) MUST be contained in the facet
space of DT". -/
def DataRange.facetsOK (dm : DatatypeMapParam) : DataRange → Bool
  | .DatatypeRestriction dt r => r.all (fun p => dm.inFacetSpace dt p.1 p.2)
  | _ => true

/-- §3.1 "IRIs from the reserved vocabulary MUST NOT be used as an ontology IRI or a version IRI
of an OWL 2 DL ontology." -/
def Ontology.reservedIRIsOK (O : Ontology) : Bool :=
  (match O.ontologyIRI with | some i => !i.isReserved | none => true) &&
  (match O.versionIRI with | some i => !i.isReserved | none => true)

/-! ## Section 5.8 Declarations and typing -/

/-- Table 5. Declarations of Built-In Entities. -/
def table5 (dm : DatatypeMapParam) : List Entity :=
  [⟨.Class, owlThing⟩, ⟨.Class, owlNothing⟩, ⟨.ObjectProperty, owlTopObjectProperty⟩,
   ⟨.ObjectProperty, owlBottomObjectProperty⟩, ⟨.DataProperty, owlTopDataProperty⟩,
   ⟨.DataProperty, owlBottomDataProperty⟩, ⟨.Datatype, rdfsLiteral⟩] ++
  dm.datatypes.map (fun i => ⟨.Datatype, i⟩) ++
  builtinAnnotationProperties.map (fun i => ⟨.AnnotationProperty, i⟩)

/-- Entities declared by `Declaration` axioms in `Ax`. -/
def declaredEntities (Ax : List Axiom) : List Entity :=
  Ax.filterMap (fun | .Declaration _ e => some e | _ => none)

/-- §5.8.1 "An IRI I is declared to be of type T in Ax if a declaration axiom of type T for I
is contained in Ax or in the set of built-in declarations listed in Table 5." -/
def declaredAs (dm : DatatypeMapParam) (Ax : List Axiom) (T : EntityType) (I : IRI) : Bool :=
  (declaredEntities Ax ++ table5 dm).contains ⟨T, I⟩

/-- Is the entity type a property type? -/
def EntityType.isProperty : EntityType → Bool
  | .ObjectProperty | .DataProperty | .AnnotationProperty => true
  | _ => false

/-- §5.8.1 "The set Ax satisfies the typing constraints of OWL 2 DL if": every object, data,
annotation property, class and datatype occurring in some axiom is declared with that type; "No
IRI I is declared in Ax as being of more than one type of property"; "No IRI I is declared in
ax to be both a class and a datatype." Individuals need no declaration ("An IRI I can be used as
an individual in O even if I is not declared as an individual in O"). -/
def typingConstraints (dm : DatatypeMapParam) (Ax : List Axiom) : Bool :=
  let decls := declaredEntities Ax ++ table5 dm
  (axiomsEntities Ax).all (fun e =>
    e.type == .NamedIndividual || declaredAs dm Ax e.type e.iri) &&
  decls.all (fun d => decls.all (fun d' =>
    !(d.iri == d'.iri && d.type.isProperty && d'.type.isProperty && d.type != d'.type) &&
    !(d.iri == d'.iri && d.type == .Class && d'.type == .Datatype)))

/-- §5.8.2 "An ontology O is said to have consistent declarations if each IRI I occurring in the
axiom closure of O in position of an entity with a type T is declared in O as having type T."
`Ax` is the axiom closure; declarations are looked up in `Ax` plus Table 5 (see coverage file,
Observations, for the reading of "declared in O"). -/
def consistentDeclarations (dm : DatatypeMapParam) (Ax : List Axiom) : Bool :=
  (axiomsEntities Ax).all (fun e => declaredAs dm Ax e.type e.iri)

/-! ## Sections 3.2–3.4 Documents, imports, closures -/

/-- §3.2 the two assumptions about ontology documents: "Each ontology document can be accessed
via an IRI" and "can be converted in some well-defined way into an ontology". Retrieval,
redirection and conversion are a parameter: `store I` is the ontology in the document accessed
via `I`, if any. -/
abbrev Store := IRI → Option Ontology

/-- §3.4 the derived association `directlyImports`: the ontologies obtained by accessing the
`directlyImportsDocuments` IRIs. -/
def directlyImports (store : Store) (O : Ontology) : List Ontology :=
  O.directlyImportsDocuments.filterMap store

/-- §3.4 "The logical imports relation ... is the transitive closure of directly imports." -/
def Imports (store : Store) : Ontology → Ontology → Prop :=
  Relation.TransGen (fun A B => B ∈ directlyImports store A)

/-- §3.4 "The import closure of an ontology O is a set containing O and all the ontologies that
O imports." -/
def InImportClosure (store : Store) (O O' : Ontology) : Prop := O' = O ∨ Imports store O O'

/-- All imported documents can be retrieved (CP 2.1 "All steps of this process MUST be
successfully completed"). -/
def importsResolvable (store : Store) (O : Ontology) : Bool :=
  O.directlyImportsDocuments.all (fun i => (store i).isSome)

/-- Breadth-first search over import IRIs. Fuel: one unit per round; with fuel at least the
number of distinct IRIs reachable the result is the full set (modelling note). -/
def importIRIs (store : Store) : Nat → List IRI → List IRI → List IRI
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, i :: rest, seen =>
      if seen.contains i then importIRIs store n rest seen
      else match store i with
        | some O => importIRIs store n (rest ++ O.directlyImportsDocuments) (seen ++ [i])
        | none => importIRIs store n rest (seen ++ [i])

/-- Executable import closure (`O` first; duplicates removed). -/
def importClosure (store : Store) (fuel : Nat) (O : Ontology) : List Ontology :=
  (O :: (importIRIs store fuel O.directlyImportsDocuments []).filterMap store).eraseDups

/-! ### Standardising anonymous individuals apart (§3.4, §5.6.2) -/

/-- Rename node IDs in an individual. -/
def Individual.mapAnon (f : String → String) : Individual → Individual
  | .AnonymousIndividual n => .AnonymousIndividual (f n)
  | a => a

mutual
/-- Rename node IDs in a class expression. -/
def ClassExpression.mapAnon (f : String → String) : ClassExpression → ClassExpression
  | .ObjectIntersectionOf l => .ObjectIntersectionOf (ClassExpression.mapAnonL f l)
  | .ObjectUnionOf l => .ObjectUnionOf (ClassExpression.mapAnonL f l)
  | .ObjectComplementOf c => .ObjectComplementOf (ClassExpression.mapAnon f c)
  | .ObjectOneOf l => .ObjectOneOf (l.map (Individual.mapAnon f))
  | .ObjectSomeValuesFrom r c => .ObjectSomeValuesFrom r (ClassExpression.mapAnon f c)
  | .ObjectAllValuesFrom r c => .ObjectAllValuesFrom r (ClassExpression.mapAnon f c)
  | .ObjectHasValue r a => .ObjectHasValue r (a.mapAnon f)
  | .ObjectMinCardinality n r c => .ObjectMinCardinality n r (ClassExpression.mapAnonO f c)
  | .ObjectMaxCardinality n r c => .ObjectMaxCardinality n r (ClassExpression.mapAnonO f c)
  | .ObjectExactCardinality n r c => .ObjectExactCardinality n r (ClassExpression.mapAnonO f c)
  | c => c
termination_by structural x => x
/-- List version. -/
def ClassExpression.mapAnonL (f : String → String) : List ClassExpression → List ClassExpression
  | [] => []
  | c :: l => ClassExpression.mapAnon f c :: ClassExpression.mapAnonL f l
termination_by structural x => x
/-- Option version. -/
def ClassExpression.mapAnonO (f : String → String) :
    Option ClassExpression → Option ClassExpression
  | none => none
  | some c => some (ClassExpression.mapAnon f c)
termination_by structural x => x
end

/-- Rename node IDs in an annotation value. -/
def AnnotationValue.mapAnon (f : String → String) : AnnotationValue → AnnotationValue
  | .anonymous n => .anonymous (f n)
  | v => v

mutual
/-- Rename node IDs in an annotation. -/
def Annotation.mapAnon (f : String → String) : Annotation → Annotation
  | .mk l p v => .mk (Annotation.mapAnonL f l) p (v.mapAnon f)
termination_by structural x => x
/-- List version. -/
def Annotation.mapAnonL (f : String → String) : List Annotation → List Annotation
  | [] => []
  | a :: l => Annotation.mapAnon f a :: Annotation.mapAnonL f l
termination_by structural x => x
end

/-- Rename node IDs in an axiom. -/
def Axiom.mapAnon (f : String → String) (ax : Axiom) : Axiom :=
  let A := Annotation.mapAnonL f
  let C := ClassExpression.mapAnon f
  let I := Individual.mapAnon f
  match ax with
  | .Declaration a e => .Declaration (A a) e
  | .SubClassOf a x y => .SubClassOf (A a) (C x) (C y)
  | .EquivalentClasses a l => .EquivalentClasses (A a) (l.map C)
  | .DisjointClasses a l => .DisjointClasses (A a) (l.map C)
  | .DisjointUnion a c l => .DisjointUnion (A a) c (l.map C)
  | .SubObjectPropertyOf a x y => .SubObjectPropertyOf (A a) x y
  | .EquivalentObjectProperties a l => .EquivalentObjectProperties (A a) l
  | .DisjointObjectProperties a l => .DisjointObjectProperties (A a) l
  | .InverseObjectProperties a x y => .InverseObjectProperties (A a) x y
  | .ObjectPropertyDomain a r c => .ObjectPropertyDomain (A a) r (C c)
  | .ObjectPropertyRange a r c => .ObjectPropertyRange (A a) r (C c)
  | .FunctionalObjectProperty a r => .FunctionalObjectProperty (A a) r
  | .InverseFunctionalObjectProperty a r => .InverseFunctionalObjectProperty (A a) r
  | .ReflexiveObjectProperty a r => .ReflexiveObjectProperty (A a) r
  | .IrreflexiveObjectProperty a r => .IrreflexiveObjectProperty (A a) r
  | .SymmetricObjectProperty a r => .SymmetricObjectProperty (A a) r
  | .AsymmetricObjectProperty a r => .AsymmetricObjectProperty (A a) r
  | .TransitiveObjectProperty a r => .TransitiveObjectProperty (A a) r
  | .SubDataPropertyOf a x y => .SubDataPropertyOf (A a) x y
  | .EquivalentDataProperties a l => .EquivalentDataProperties (A a) l
  | .DisjointDataProperties a l => .DisjointDataProperties (A a) l
  | .DataPropertyDomain a p c => .DataPropertyDomain (A a) p (C c)
  | .DataPropertyRange a p d => .DataPropertyRange (A a) p d
  | .FunctionalDataProperty a p => .FunctionalDataProperty (A a) p
  | .DatatypeDefinition a dt d => .DatatypeDefinition (A a) dt d
  | .HasKey a c l k => .HasKey (A a) (C c) l k
  | .SameIndividual a l => .SameIndividual (A a) (l.map I)
  | .DifferentIndividuals a l => .DifferentIndividuals (A a) (l.map I)
  | .ClassAssertion a c x => .ClassAssertion (A a) (C c) (I x)
  | .ObjectPropertyAssertion a r x y => .ObjectPropertyAssertion (A a) r (I x) (I y)
  | .NegativeObjectPropertyAssertion a r x y =>
      .NegativeObjectPropertyAssertion (A a) r (I x) (I y)
  | .DataPropertyAssertion a p x v => .DataPropertyAssertion (A a) p (I x) v
  | .NegativeDataPropertyAssertion a p x v => .NegativeDataPropertyAssertion (A a) p (I x) v
  | .AnnotationAssertion a p s v =>
      .AnnotationAssertion (A a) p
        (match s with | .anonymous n => .anonymous (f n) | s => s) (v.mapAnon f)
  | .SubAnnotationPropertyOf a x y => .SubAnnotationPropertyOf (A a) x y
  | .AnnotationPropertyDomain a p u => .AnnotationPropertyDomain (A a) p u
  | .AnnotationPropertyRange a p u => .AnnotationPropertyRange (A a) p u

/-- Fresh node ID for the `k`-th ontology of the import closure. `#` cannot occur in a SPARQL
`BLANK_NODE_LABEL`, so the renamed IDs of different ontologies cannot clash with each other or
with original IDs (§5.6.2 "a fresh anonymous individual (i.e., an anonymous individual whose
node ID is unique in the import closure of O)"). -/
def freshNodeID (k : Nat) (n : String) : String := n ++ "#" ++ toString k

/-- §3.4 "The axiom closure of an ontology O is the smallest set that contains all the axioms
from each ontology O' in the import closure of O with all anonymous individuals standardized
apart"; §5.6.2. The `k`-th imported ontology (k ≥ 1) has its node IDs renamed with
`freshNodeID k`; those of `O` itself are kept. -/
def standardizeApart : Nat → List Ontology → List Axiom
  | _, [] => []
  | 0, O :: rest => O.axioms ++ standardizeApart 1 rest
  | k + 1, O :: rest =>
      O.axioms.map (Axiom.mapAnon (freshNodeID (k + 1))) ++ standardizeApart (k + 2) rest

/-- §3.4 the axiom closure of `O`. -/
def axiomClosure (store : Store) (fuel : Nat) (O : Ontology) : List Axiom :=
  standardizeApart 0 (importClosure store fuel O)

/-- §3.4 "The import closure of O SHOULD NOT contain ontologies O[1] and O[2] such that O[1] and
O[2] are different ontology versions from the same ontology series, or O[1] contains an
ontology annotation owl:incompatibleWith with the value equal to either the ontology IRI or the
version IRI of O[2]." -/
def importClosureShouldOK (cl : List Ontology) : Bool :=
  cl.all (fun O1 => cl.all (fun O2 =>
    !(O1 != O2 && O1.ontologyIRI.isSome && O1.ontologyIRI == O2.ontologyIRI) &&
    !(O1.ontologyAnnotations.any (fun
        | .mk _ p (.iri v) => p == owl "incompatibleWith" &&
            (some v == O2.ontologyIRI || some v == O2.versionIRI)
        | _ => false))))

/-- Section 3, first list: "O is an OWL 2 ontology". The clause "Each O' directly imported into
O MUST satisfy all of these restrictions as well" is applied along the whole import closure
(it is recursive). Imports must be retrievable (CP 2.1). -/
def IsOWL2Ontology (store : Store) (O : Ontology) : Prop :=
  ∀ O', InImportClosure store O O' → O'.localOWL2OK = true ∧ importsResolvable store O' = true

/-- Executable version of `IsOWL2Ontology` (complete when `fuel` bounds the import closure). -/
def isOWL2OntologyB (store : Store) (fuel : Nat) (O : Ontology) : Bool :=
  (importClosure store fuel O).all (fun O' => O'.localOWL2OK && importsResolvable store O')

/-! ### Section 3.1 / 3.2 / 3.3 naming and versioning conventions -/

/-- §3.1 conventions, for a collection of ontologies that exist together: "If an ontology has an
ontology IRI but no version IRI, then a different ontology with the same ontology IRI but no
version IRI SHOULD NOT exist. If an ontology has both an ontology IRI and a version IRI, then a
different ontology with the same ontology IRI and the same version IRI SHOULD NOT exist." -/
def namingConventionsOK (os : List Ontology) : Bool :=
  os.all (fun O1 => os.all (fun O2 =>
    O1 == O2 || !(O1.ontologyIRI.isSome && O1.ontologyIRI == O2.ontologyIRI &&
      O1.versionIRI == O2.versionIRI)))

/-- §3.2 "The ontology document of an ontology O SHOULD be accessible via the IRIs determined by
the following rules"; §3.3 versioning. `none` = "MAY be accessible via any IRI"; `isCurrent` says
whether `O` is the current version of its ontology series (§3.1 "exactly one ontology version is
regarded as the current one"). -/
def shouldBeAccessibleVia (O : Ontology) (isCurrent : Bool) : Option (List IRI) :=
  match O.ontologyIRI, O.versionIRI with
  | none, _ => none
  | some oi, none => some [oi]
  | some oi, some vi => some (if isCurrent then [vi, oi] else [vi])

/-! ### Section 3.7 prefix declarations -/

/-- §3.7 "An ontology document MUST contain at most one such declaration per prefix name, and
it MUST NOT declare a prefix name listed in Table 2." -/
def prefixDeclarationsOK (ps : List PrefixDeclaration) : Bool :=
  (ps.map (·.prefixName)).eraseDups.length == ps.length &&
  ps.all (fun p => !(table2.any (fun s => s.1 == p.prefixName)))

/-- Look up a prefix name in a list of declarations. -/
def lookupPrefix (ps : List PrefixDeclaration) (pn : String) : Option IRI :=
  (ps.find? (fun p => p.prefixName == pn)).map (·.iri)

/-- §3.7 expansion of an abbreviated IRI `pn:rp`: "The abbreviated IRI is split into a prefix
name pn: — the part up to and including the : (U+3A) character — and the remaining part rp";
"If pn: is not one of the standard prefix names listed in Table 2, then the prefix declarations
... MUST contain a declaration for pn:"; "The resulting full IRI is obtained by concatenating
the string representation of PI with rp. The resulting IRI MUST be a valid IRI." (`none` when a
MUST fails.) -/
def expandAbbreviatedIRI (lp : LexicalParams) (ps : List PrefixDeclaration) (abbr : String) :
    Option IRI :=
  match splitAtFirst ':' abbr.toList with
  | none => none
  | some (pnc, rp) =>
    let pn := String.ofList (pnc ++ [':'])
    let pi : Option String :=
      match table2.find? (fun s => s.1 == pn) with
      | some s => some s.2
      | none => (lookupPrefix ps pn).map (·.str)
    match pi with
    | none => none
    | some p =>
      let full := p ++ String.ofList rp
      if lp.isAbsoluteIRI full then some ⟨full⟩ else none

/-! ## Section 3.6 Canonical parsing -/

/-- The syntax-dependent parts of canonical parsing (§3.6), as parameters:
* `retrieve` — CP 2.1 "Retrieve the ontology document D[I] from I as specified in Section 3.2"
  (including any redirection);
* `decl`, `imp` — CP 2.2 "compute the set Decl(D[I]) of declarations explicitly present in D[I]
  and the set Imp(D[I]) of IRIs of ontology documents directly imported in D[I]";
* `populate` — CP 3.3 "analyze D and populate O[D] ... Use the declarations in AllDecl(D) to
  disambiguate IRIs if needed; it MUST be possible to disambiguate all IRIs" (`none` = failure).
-/
structure ParsingSyntax (D : Type) where
  retrieve : IRI → Option D
  decl : D → List Entity
  imp : D → List IRI
  populate : D → List Entity → Option Ontology

/-- CP 1–CP 2: "Make AllDoc and Processed equal to the empty set, and make ToProcess equal to
the set containing only the IRI GI. While ToProcess is not empty, remove an arbitrary IRI I from
it and, if I is not contained in Processed, ..." (the arbitrary choice is the head of the list).
Fuel: one unit per removed IRI; `none` if fuel runs out or a retrieval fails. -/
def cpCollect {D : Type} (S : ParsingSyntax D) :
    Nat → List IRI → List IRI → List (IRI × D) → Option (List (IRI × D))
  | _, [], _, acc => some acc
  | 0, _ :: _, _, _ => none
  | n + 1, i :: rest, processed, acc =>
      if processed.contains i then cpCollect S n rest processed acc
      else match S.retrieve i with
        | none => none
        | some d => cpCollect S n (rest ++ S.imp d) (processed ++ [i]) (acc ++ [(i, d)])

/-- Documents reachable from document `d` by (direct or indirect) imports within `allDoc`
(BFS; fuel = number of rounds). -/
def cpReachable {D : Type} (S : ParsingSyntax D) (allDoc : List (IRI × D)) :
    Nat → List IRI → List IRI → List IRI
  | 0, _, seen => seen
  | _ + 1, [], seen => seen
  | n + 1, i :: rest, seen =>
      if seen.contains i then cpReachable S allDoc n rest seen
      else match allDoc.find? (fun p => p.1 == i) with
        | some (_, d) => cpReachable S allDoc n (rest ++ S.imp d) (seen ++ [i])
        | none => cpReachable S allDoc n rest (seen ++ [i])

/-- CP 3.1 "Compute the set AllDecl(D) as the union of the set Decl(D), the sets Decl(D') for each
ontology document D' that is (directly or indirectly) imported into D, and the set of all
declarations listed in Table 5." -/
def cpAllDecl {D : Type} (S : ParsingSyntax D) (dm : DatatypeMapParam)
    (allDoc : List (IRI × D)) (d : D) : List Entity :=
  let reach := cpReachable S allDoc allDoc.length (S.imp d) []
  S.decl d ++ (reach.filterMap (fun i => (allDoc.find? (fun p => p.1 == i)).map (·.2))).flatMap
    S.decl ++ table5 dm

/-- The result of canonical parsing: the ontology `O[D]` for each document IRI. CP 4 / CP 5:
the `directlyImports` / `imports` associations are derived from this table through
`resultStore` and `directlyImports` / `Imports`. -/
def resultStore (res : List (IRI × Ontology)) : Store :=
  fun i => (res.find? (fun p => p.1 == i)).map (·.2)

/-- §3.6 canonical parsing CP 1 – CP 6, for document IRI `GI`. `dl = true` adds the OWL 2 DL
requirement of CP 3.1 ("For an OWL 2 DL ontology, the set AllDecl(D) MUST satisfy the typing
constraints from Section 5.8.1"). Returns `none` when a MUST step fails. -/
def canonicalParse {D : Type} (S : ParsingSyntax D) (dm : DatatypeMapParam) (dl : Bool)
    (fuel : Nat) (GI : IRI) : Option (List (IRI × Ontology)) :=
  match cpCollect S fuel [GI] [] [] with
  | none => none
  | some allDoc =>
    -- CP 3 (3.1 – 3.3)
    let step : (IRI × D) → Option (IRI × Ontology) := fun (i, d) =>
      let ad := cpAllDecl S dm allDoc d
      if dl && !typingConstraints dm (ad.map (Axiom.Declaration [])) then none
      else (S.populate d ad).map (fun o => (i, o))
    match allDoc.mapM step with
    | none => none
    | some res =>
      -- CP 6 "ensure that O[D] is an OWL 2 ontology"
      if res.all (fun p => isOWL2OntologyB (resultStore res) fuel p.2) then some res else none

end Owl2Verify.SemWeb.Full.OwlStructuralFull
