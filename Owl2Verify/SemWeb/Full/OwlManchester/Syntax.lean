import Owl2Verify.SemWeb.Full.OwlManchester.Lexical

/-!
# OWL 2 Manchester Syntax §2.1-§2.5: abstract syntax

One Lean type per nonterminal of the grammar, following its layering:

* §2.1 `IRI`, `Datatype`, `individual`, `literal`, `entity`;
* §2.2 `annotation`, `annotationTarget`, `annotations`, `ontologyDocument`, `ontology`;
* §2.3 `objectPropertyExpression`, `dataRange` / `dataConjunction` / `dataPrimary` /
  `dataAtomic`, `datatypeRestriction`, `facet`;
* §2.4 `description` / `conjunction` / `primary` / `restriction` / `atomic`;
* §2.5 the six frames, their sections, `fact`, `misc`.

`<NT>List`, `<NT>2List` and `<NT>AnnotatedList` are Lean lists; their length conditions
(non-empty, at least two) are part of `wf` predicates at the end of the file.  An
`<NT>AnnotatedList` is a list of pairs (annotations, element), where an empty annotation list
means that the optional `[annotations]` is absent.

Where the grammar leaves a choice to typing (object versus data property in restrictions,
facts, keys and the misc property axioms), the abstract syntax records the choice the parser
made (see `Parser.lean`).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-- §2.1 `IRI := fullIRI | abbreviatedIRI | simpleIRI`.  `abbr p l` is `p:l` (prefix without
its colon; the empty prefix is `[]`). -/
inductive MIRI where
  | full (i : Text)
  | abbr (pfx : Text) (loc : Text)
  | simple (loc : Text)
  deriving DecidableEq, Repr

/-- §2.1 `Datatype ::= datatypeIRI | 'integer' | 'decimal' | 'float' | 'string'`. -/
inductive MDatatype where
  | iri (i : MIRI)
  | integer | decimal | float | string
  deriving DecidableEq, Repr

/-- §2.1 `individual ::= individualIRI | nodeID`. -/
inductive MIndividual where
  | iri (i : MIRI)
  | node (n : Text)
  deriving DecidableEq, Repr

/-- §2.1 `literal ::= typedLiteral | stringLiteralNoLanguage | stringLiteralWithLanguage |
integerLiteral | decimalLiteral | floatingPointLiteral`.  Quoted strings are stored unescaped;
number literals keep their characters. -/
inductive MLiteral where
  | typed (lex : Text) (dt : MDatatype)
  | noLang (lex : Text)
  | lang (lex : Text) (tag : Text)
  | integer (t : Text)
  | decimal (t : Text)
  | float (t : Text)
  deriving DecidableEq, Repr

/-- §2.1 `entity ::= 'Datatype' '(' Datatype ')' | 'Class' '(' classIRI ')' | ...`.  (The
grammar defines `entity` but no other production uses it; see the Observations.) -/
inductive MEntity where
  | datatype (d : MDatatype)
  | «class» (c : MIRI)
  | objectProperty (p : MIRI)
  | dataProperty (p : MIRI)
  | annotationProperty (p : MIRI)
  | namedIndividual (i : MIRI)
  deriving DecidableEq, Repr

/-- §2.2 `annotationTarget ::= nodeID | IRI | literal`. -/
inductive MAnnTarget where
  | node (n : Text)
  | iri (i : MIRI)
  | lit (l : MLiteral)
  deriving DecidableEq, Repr

/-- §2.2 `annotation ::= annotationPropertyIRI annotationTarget`, together with the optional
`[annotations]` that precede it in an `annotationAnnotatedList` (which is how annotations are
themselves annotated). -/
inductive MAnnotation where
  | mk (anns : List MAnnotation) (prop : MIRI) (target : MAnnTarget)
  deriving Repr

/-- §2.2 `annotations ::= 'Annotations:' annotationAnnotatedList`: the list of annotations
(each annotation carries its own preceding annotations). -/
abbrev MAnnotations := List MAnnotation

/-- §2.3 `objectPropertyExpression ::= objectPropertyIRI | inverseObjectProperty`,
`inverseObjectProperty ::= 'inverse' objectPropertyIRI`. -/
inductive MOPE where
  | iri (p : MIRI)
  | inv (p : MIRI)
  deriving DecidableEq, Repr

/-- §2.3 `facet ::= 'length' | 'minLength' | 'maxLength' | 'pattern' | 'langRange' | '<=' | '<' |
'>=' | '>'`. -/
inductive Facet where
  | length | minLength | maxLength | pattern | langRange | le | lt | ge | gt
  deriving DecidableEq, Repr

/-- §2.3 `dataAtomic ::= Datatype | '{' literalList '}' | datatypeRestriction |
'(' dataRange ')'`, with `datatypeRestriction ::= Datatype '[' facet restrictionValue
{ ',' facet restrictionValue } ']'`.  The layers above it are
`dataPrimary ::= [ 'not' ] dataAtomic` (a pair `Bool × DataAtomic`),
`dataConjunction ::= dataPrimary { 'and' dataPrimary }` (a list of primaries) and
`dataRange ::= dataConjunction { 'or' dataConjunction }` (a list of conjunctions); `paren`
holds a `dataRange` in this layered form. -/
inductive DataAtomic where
  | datatype (d : MDatatype)
  | oneOf (ls : List MLiteral)
  | restriction (d : MDatatype) (fs : List (Facet × MLiteral))
  | paren (r : List (List (Bool × DataAtomic)))
  deriving Repr

/-- §2.3 `dataPrimary ::= [ 'not' ] dataAtomic`. -/
abbrev DataPrimary := Bool × DataAtomic
/-- §2.3 `dataConjunction ::= dataPrimary 'and' dataPrimary { 'and' dataPrimary } |
dataPrimary`. -/
abbrev DataConjunction := List DataPrimary
/-- §2.3 `dataRange ::= dataConjunction 'or' dataConjunction { 'or' dataConjunction } |
dataConjunction`. -/
abbrev MDataRange := List DataConjunction

mutual
/-- §2.4 `primary ::= [ 'not' ] ( restriction | atomic )`. -/
inductive Primary where
  | restr (neg : Bool) (r : Restriction)
  | atom (neg : Bool) (a : Atomic)
/-- §2.4 `restriction`: the thirteen alternatives. -/
inductive Restriction where
  | objSome (p : MOPE) (f : Primary)
  | objOnly (p : MOPE) (f : Primary)
  | objValue (p : MOPE) (i : MIndividual)
  | objSelf (p : MOPE)
  | objMin (p : MOPE) (n : Nat) (f : Option Primary)
  | objMax (p : MOPE) (n : Nat) (f : Option Primary)
  | objExactly (p : MOPE) (n : Nat) (f : Option Primary)
  | dataSome (p : MIRI) (f : DataPrimary)
  | dataOnly (p : MIRI) (f : DataPrimary)
  | dataValue (p : MIRI) (l : MLiteral)
  | dataMin (p : MIRI) (n : Nat) (f : Option DataPrimary)
  | dataMax (p : MIRI) (n : Nat) (f : Option DataPrimary)
  | dataExactly (p : MIRI) (n : Nat) (f : Option DataPrimary)
/-- §2.4 `atomic ::= classIRI | '{' individualList '}' | '(' description ')'`. -/
inductive Atomic where
  | cls (c : MIRI)
  | oneOf (is : List MIndividual)
  | paren (d : List Conjunction)
/-- §2.4 `conjunction ::= classIRI 'that' [ 'not' ] restriction { 'and' [ 'not' ] restriction }
| primary 'and' primary { 'and' primary } | primary`.  `and ps` covers the last two
alternatives (one element: the bare `primary`). -/
inductive Conjunction where
  | that (c : MIRI) (rs : List (Bool × Restriction))
  | and (ps : List Primary)
end

/-- §2.4 `description ::= conjunction 'or' conjunction { 'or' conjunction } | conjunction`. -/
abbrev Description := List Conjunction

/-- `<NT>AnnotatedList ::= [annotations] <NT> { ',' [annotations] <NT> }`. -/
abbrev AnnList (α : Type) := List (MAnnotations × α)

/-- §2.5 `objectPropertyCharacteristic`. -/
inductive Characteristic where
  | functional | inverseFunctional | reflexive | irreflexive | symmetric | asymmetric | transitive
  deriving DecidableEq, Repr

/-- §2.5 `fact ::= [ 'not' ] (objectPropertyFact | dataPropertyFact)`,
`objectPropertyFact ::= objectPropertyIRI individual`,
`dataPropertyFact ::= dataPropertyIRI literal`. -/
inductive Fact where
  | obj (neg : Bool) (p : MIRI) (i : MIndividual)
  | data (neg : Bool) (p : MIRI) (l : MLiteral)
  deriving DecidableEq, Repr

/-- A property in a `HasKey:` list, sorted by the parser into object or data property. -/
inductive KeyProp where
  | obj (p : MOPE)
  | data (p : MIRI)
  deriving DecidableEq, Repr

/-- §2.5 `datatypeFrame` pieces: `'Annotations:' annotationAnnotatedList` and
`'EquivalentTo:' annotations dataRange`. -/
inductive DatatypeSection where
  | annotations (l : AnnList MAnnotation)
  | equivalentTo (anns : MAnnotations) (r : MDataRange)

/-- §2.5 `classFrame` pieces. -/
inductive ClassSection where
  | annotations (l : AnnList MAnnotation)
  | subClassOf (l : AnnList Description)
  | equivalentTo (l : AnnList Description)
  | disjointWith (l : AnnList Description)
  | disjointUnionOf (anns : MAnnotations) (ds : List Description)
  | hasKey (anns : MAnnotations) (ps : List KeyProp)

/-- §2.5 `objectPropertyFrame` pieces. -/
inductive ObjectPropertySection where
  | annotations (l : AnnList MAnnotation)
  | domain (l : AnnList Description)
  | range (l : AnnList Description)
  | characteristics (l : AnnList Characteristic)
  | subPropertyOf (l : AnnList MOPE)
  | equivalentTo (l : AnnList MOPE)
  | disjointWith (l : AnnList MOPE)
  | inverseOf (l : AnnList MOPE)
  | subPropertyChain (anns : MAnnotations) (ps : List MOPE)

/-- §2.5 `dataPropertyFrame` pieces. -/
inductive DataPropertySection where
  | annotations (l : AnnList MAnnotation)
  | domain (l : AnnList Description)
  | range (l : AnnList MDataRange)
  | characteristics (anns : MAnnotations)
  | subPropertyOf (l : AnnList MIRI)
  | equivalentTo (l : AnnList MIRI)
  | disjointWith (l : AnnList MIRI)

/-- §2.5 `annotationPropertyFrame` pieces. -/
inductive AnnotationPropertySection where
  | annotations (l : AnnList MAnnotation)
  | domain (l : AnnList MIRI)
  | range (l : AnnList MIRI)
  | subPropertyOf (l : AnnList MIRI)

/-- §2.5 `individualFrame` pieces. -/
inductive IndividualSection where
  | annotations (l : AnnList MAnnotation)
  | types (l : AnnList Description)
  | facts (l : AnnList Fact)
  | sameAs (l : AnnList MIndividual)
  | differentFrom (l : AnnList MIndividual)

/-- §2.5 `misc`.  The two `EquivalentProperties:` and the two `DisjointProperties:`
alternatives are told apart by typing (object or data properties). -/
inductive Misc where
  | equivalentClasses (anns : MAnnotations) (ds : List Description)
  | disjointClasses (anns : MAnnotations) (ds : List Description)
  | equivalentObjectProperties (anns : MAnnotations) (ps : List MOPE)
  | disjointObjectProperties (anns : MAnnotations) (ps : List MOPE)
  | equivalentDataProperties (anns : MAnnotations) (ps : List MIRI)
  | disjointDataProperties (anns : MAnnotations) (ps : List MIRI)
  | sameIndividual (anns : MAnnotations) (is : List MIndividual)
  | differentIndividuals (anns : MAnnotations) (is : List MIndividual)

/-- §2.2 `frame ::= datatypeFrame | classFrame | objectPropertyFrame | dataPropertyFrame |
annotationPropertyFrame | individualFrame | misc`.

The last two constructors exist only for the *literal* reading of §2.5 (see `Reading` in
`Parser.lean`): as printed, the alternative `| 'HasKey:' ...` stands outside the braces of
`classFrame`, and `| 'Domain:' ... | 'Range:' ... | 'SubPropertyOf:' ...` outside the braces of
`annotationPropertyFrame`, so read literally they are frames of their own, with no subject. -/
inductive Frame where
  | datatype (d : MDatatype) (ss : List DatatypeSection)
  | «class» (c : MIRI) (ss : List ClassSection)
  | objectProperty (p : MIRI) (ss : List ObjectPropertySection)
  | dataProperty (p : MIRI) (ss : List DataPropertySection)
  | annotationProperty (p : MIRI) (ss : List AnnotationPropertySection)
  | individual (i : MIndividual) (ss : List IndividualSection)
  | misc (m : Misc)
  /-- Literal reading only: `'HasKey:' annotations (...)` as a frame without a class. -/
  | headlessHasKey (anns : MAnnotations) (ps : List KeyProp)
  /-- Literal reading only: `'Domain:' IRIAnnotatedList` etc. as a frame without a property. -/
  | headlessAnnProp (s : AnnotationPropertySection)

/-- §2.2 `ontology ::= 'Ontology:' [ ontologyIRI [ versionIRI ] ] { import } { annotations }
{ frame }`.  `annotations` keeps the `Annotations:` blocks separately. -/
structure MOntology where
  iri : Option MIRI
  version : Option MIRI
  imports : List MIRI
  annotations : List (AnnList MAnnotation)
  frames : List Frame

/-- §2.2 `ontologyDocument ::= { prefixDeclaration } ontology`,
`prefixDeclaration ::= 'Prefix:' prefixName fullIRI` (prefix name with its colon). -/
structure MDocument where
  prefixes : List (Text × Text)
  ontology : MOntology

/-! ## Length conditions of the list meta-productions -/

/-- `<NT>List` and `<NT>AnnotatedList` are non-empty. -/
def nonEmpty {α} (l : List α) : Bool := !l.isEmpty
/-- `<NT>2List` has at least two elements. -/
def atLeastTwo {α} (l : List α) : Bool := 2 ≤ l.length

/-- The list-length conditions of §2 on a class section. -/
def ClassSection.wf : ClassSection → Bool
  | .annotations l | .subClassOf l | .equivalentTo l | .disjointWith l => nonEmpty l
  | .hasKey _ ps => nonEmpty ps
  | .disjointUnionOf _ ds => atLeastTwo ds

/-- The list-length conditions on a misc axiom (`description2List`, `individual2List`, ...). -/
def Misc.wf : Misc → Bool
  | .equivalentClasses _ ds | .disjointClasses _ ds => atLeastTwo ds
  | .equivalentObjectProperties _ ps | .disjointObjectProperties _ ps => atLeastTwo ps
  | .equivalentDataProperties _ ps | .disjointDataProperties _ ps => atLeastTwo ps
  | .sameIndividual _ is | .differentIndividuals _ is => atLeastTwo is

end Owl2Verify.SemWeb.Full.OwlManchester
