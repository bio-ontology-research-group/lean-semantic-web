import Owl2Verify.SemWeb.Full.Swrl.Builtins

/-!
  Owl2Verify.SemWeb.Full.Swrl.Core
  Complete Lean translation, part 2 of 3, of

    "SWRL: A Semantic Web Rule Language Combining OWL and RuleML"
    W3C Member Submission 21 May 2004, https://www.w3.org/submissions/SWRL/

  Sections 2 (abstract syntax), 3 (direct model-theoretic semantics) and 4
  (example rules).  The OWL material that SWRL builds on (descriptions, data
  ranges, axioms, interpretations; OWL S&AS) is defined minimally here, as the
  task requires.  Core Lean only.
-/

namespace Owl2Verify.SemWeb.Full.Swrl

/-! ## The OWL base (minimal; OWL S&AS is a different specification) -/

/-- "Names in the abstract syntax are RDF URI references" (Section 2). -/
abbrev URIreference := String
/-- individualID -/
abbrev IndividualID := URIreference

/-- owl:Thing (Section 2 namespace table: owl = http://www.w3.org/2002/07/owl#). -/
def owlThing : URIreference := "http://www.w3.org/2002/07/owl#Thing"

/-- OWL abstract syntax `dataLiteral`: a typed literal (lexical form and
  datatype URI) or a plain literal (lexical form with optional language). -/
inductive DataLiteral where
  | typed (lex : String) (datatype : URIreference)
  | plain (lex : String) (lang : Option String)
  deriving DecidableEq, Repr

/-- OWL abstract syntax `dataRange` (datatype ID or oneOf a set of literals). -/
inductive DataRange where
  | datatype (d : URIreference)
  | oneOf (ls : List DataLiteral)
  deriving DecidableEq, Repr

/-- OWL abstract syntax `description` (minimal: named classes, boolean
  combinations, enumerations, and the restrictions on individual-valued and
  datavalued properties).  Section 2.1 only says "description"; the OWL S&AS
  grammar is delegated, so this is a PARAMETER-style fragment (see coverage).
  The individual-valued and datavalued restrictions are separate constructors
  because Section 2 distinguishes the two property kinds. -/
inductive Description where
  | named (c : URIreference)
  | intersectionOf (ds : List Description)
  | unionOf (ds : List Description)
  | complementOf (d : Description)
  | oneOf (is : List IndividualID)
  | objSomeValuesFrom (p : URIreference) (d : Description)
  | objAllValuesFrom (p : URIreference) (d : Description)
  | objHasValue (p : URIreference) (i : IndividualID)
  | objMinCardinality (p : URIreference) (n : Nat)
  | objMaxCardinality (p : URIreference) (n : Nat)
  | objCardinality (p : URIreference) (n : Nat)
  | dataSomeValuesFrom (p : URIreference) (r : DataRange)
  | dataAllValuesFrom (p : URIreference) (r : DataRange)
  | dataHasValue (p : URIreference) (l : DataLiteral)
  | dataMinCardinality (p : URIreference) (n : Nat)
  | dataMaxCardinality (p : URIreference) (n : Nat)
  | dataCardinality (p : URIreference) (n : Nat)
  deriving Repr

/-- An annotation (property, value); no semantic consequence (Section 3). -/
structure Annotation where
  property : URIreference
  value : String
  deriving DecidableEq, Repr

/-! ## 2.1 Rules: abstract syntax -/

/-- `i-variable ::= 'I-variable(' URIreference ')'`. -/
structure IVariable where
  id : URIreference
  deriving DecidableEq, Repr

/-- `d-variable ::= 'D-variable(' URIreference ')'`. -/
structure DVariable where
  id : URIreference
  deriving DecidableEq, Repr

/-- `i-object ::= i-variable | individualID`. -/
inductive IObject where
  | var (v : IVariable)
  | indiv (i : IndividualID)
  deriving DecidableEq, Repr

/-- `d-object ::= d-variable | dataLiteral`. -/
inductive DObject where
  | var (v : DVariable)
  | lit (l : DataLiteral)
  deriving DecidableEq, Repr

/-- `atom ::= description '(' i-object ')' | dataRange '(' d-object ')'
  | individualvaluedPropertyID '(' i-object i-object ')'
  | datavaluedPropertyID '(' i-object d-object ')'
  | sameAs '(' i-object i-object ')' | differentFrom '(' i-object i-object ')'
  | builtIn '(' builtinID { d-object } ')'`, with `builtinID ::= URIreference`. -/
inductive Atom where
  | description (d : Description) (x : IObject)
  | dataRange (r : DataRange) (z : DObject)
  | individualvaluedProperty (p : URIreference) (x y : IObject)
  | datavaluedProperty (p : URIreference) (x : IObject) (z : DObject)
  | sameAs (x y : IObject)
  | differentFrom (x y : IObject)
  | builtIn (r : URIreference) (args : List DObject)
  deriving Repr

/-- `antecedent ::= 'Antecedent(' { atom } ')'` (a possibly empty list). -/
abbrev Antecedent := List Atom
/-- `consequent ::= 'Consequent(' { atom } ')'` (a possibly empty list). -/
abbrev Consequent := List Atom

/-- `rule ::= 'Implies(' [ URIreference ] { annotation } antecedent consequent ')'`.
  The text says "a (possibly empty) set of atoms"; the grammar has a sequence;
  we keep the sequence (order is semantically irrelevant, see
  `Rule.sat_swap`-style lemmas below). -/
structure Rule where
  name : Option URIreference
  annotations : List Annotation
  antecedent : Antecedent
  consequent : Consequent
  deriving Repr

/-- The OWL axioms and facts needed here (minimal fragment of OWL S&AS; the
  specification only says "Axioms may be of various kinds, e.g., subClass
  axioms and equivalentClass axioms"). -/
inductive OwlAxiom where
  | subClassOf (c d : Description)
  | equivalentClasses (cs : List Description)
  | disjointClasses (cs : List Description)
  | subPropertyOf (p q : URIreference)
  | equivalentProperties (ps : List URIreference)
  | functional (p : URIreference)
  | inverseFunctional (p : URIreference)
  | transitive (p : URIreference)
  | symmetric (p : URIreference)
  | domain (p : URIreference) (d : Description)
  | range (p : URIreference) (d : Description)
  | dataPropertyRange (p : URIreference) (r : DataRange)
  -- facts
  | individualType (i : IndividualID) (d : Description)
  | individualObjectValue (i : IndividualID) (p : URIreference) (j : IndividualID)
  | individualDataValue (i : IndividualID) (p : URIreference) (l : DataLiteral)
  | sameIndividual (is : List IndividualID)
  | differentIndividuals (is : List IndividualID)
  deriving Repr

/-- `axiom ::= rule` (Section 2.1): the extension of the OWL axioms. -/
inductive Axiom where
  | owl (a : OwlAxiom)
  | rule (r : Rule)
  deriving Repr

/-- "An OWL ontology in the abstract syntax contains a sequence of axioms and
  facts" (Section 2.1).  Header directives (imports, versioning) have no
  bearing on SWRL and are omitted. -/
structure Ontology where
  axioms : List Axiom
  deriving Repr

/-! ### Safety and the prose restrictions on the syntax -/

/-- The i-variables occurring in an i-object. -/
def IObject.ivars : IObject → List IVariable
  | .var v => [v]
  | .indiv _ => []

/-- The d-variables occurring in a d-object. -/
def DObject.dvars : DObject → List DVariable
  | .var v => [v]
  | .lit _ => []

/-- The i-variables of an atom. (Descriptions contain no variables.) -/
def Atom.ivars : Atom → List IVariable
  | .description _ x => x.ivars
  | .dataRange _ _ => []
  | .individualvaluedProperty _ x y => x.ivars ++ y.ivars
  | .datavaluedProperty _ x _ => x.ivars
  | .sameAs x y => x.ivars ++ y.ivars
  | .differentFrom x y => x.ivars ++ y.ivars
  | .builtIn _ _ => []

/-- The d-variables of an atom. -/
def Atom.dvars : Atom → List DVariable
  | .description _ _ => []
  | .dataRange _ z => z.dvars
  | .individualvaluedProperty _ _ _ => []
  | .datavaluedProperty _ _ z => z.dvars
  | .sameAs _ _ => []
  | .differentFrom _ _ => []
  | .builtIn _ zs => zs.flatMap DObject.dvars

/-- Section 2.1: "only variables that occur in the antecedent of a rule may
  occur in the consequent (a condition usually referred to as 'safety')". -/
def Rule.Safe (r : Rule) : Prop :=
  (∀ a ∈ r.consequent, ∀ v ∈ a.ivars, ∃ b ∈ r.antecedent, v ∈ b.ivars) ∧
  (∀ a ∈ r.consequent, ∀ v ∈ a.dvars, ∃ b ∈ r.antecedent, v ∈ b.dvars)

/-- A vocabulary: which URIs are declared as classes, datatypes,
  individual-valued and datavalued properties.  Section 2 requires that
  `individualvaluedPropertyID` and `datavaluedPropertyID` be such properties
  and "descriptions"/"data ranges" be built from declared names (OWL DL
  typing, imported from OWL S&AS). -/
structure Vocabulary where
  isClass : URIreference → Prop
  isDatatype : URIreference → Prop
  isObjProp : URIreference → Prop
  isDataProp : URIreference → Prop

mutual
/-- A description uses only declared names, with property kinds respected. -/
def Description.WellTyped (V : Vocabulary) : Description → Prop
  | .named c => V.isClass c
  | .intersectionOf ds => Description.WellTypedAll V ds
  | .unionOf ds => Description.WellTypedAll V ds
  | .complementOf d => d.WellTyped V
  | .oneOf _ => True
  | .objSomeValuesFrom p d => V.isObjProp p ∧ d.WellTyped V
  | .objAllValuesFrom p d => V.isObjProp p ∧ d.WellTyped V
  | .objHasValue p _ => V.isObjProp p
  | .objMinCardinality p _ => V.isObjProp p
  | .objMaxCardinality p _ => V.isObjProp p
  | .objCardinality p _ => V.isObjProp p
  | .dataSomeValuesFrom p r => V.isDataProp p ∧ DataRange.WellTyped V r
  | .dataAllValuesFrom p r => V.isDataProp p ∧ DataRange.WellTyped V r
  | .dataHasValue p _ => V.isDataProp p
  | .dataMinCardinality p _ => V.isDataProp p
  | .dataMaxCardinality p _ => V.isDataProp p
  | .dataCardinality p _ => V.isDataProp p
/-- Auxiliary: all members of a list of descriptions are well typed. -/
def Description.WellTypedAll (V : Vocabulary) : List Description → Prop
  | [] => True
  | d :: ds => d.WellTyped V ∧ Description.WellTypedAll V ds
/-- A data range uses declared datatypes. -/
def DataRange.WellTyped (V : Vocabulary) : DataRange → Prop
  | .datatype d => V.isDatatype d
  | .oneOf _ => True
end

/-- The prose well-formedness conditions of Section 2.1 on one atom: the
  predicate of each atom kind is of the right kind ("C is an OWL description
  or data range, P is an OWL property").  (The positional typing of the
  arguments, i-objects versus d-objects, is already enforced by the types.) -/
def Atom.WellTyped (V : Vocabulary) : Atom → Prop
  | .description d _ => d.WellTyped V
  | .dataRange r _ => DataRange.WellTyped V r
  | .individualvaluedProperty p _ _ => V.isObjProp p
  | .datavaluedProperty p _ _ => V.isDataProp p
  | .sameAs _ _ => True
  | .differentFrom _ _ => True
  | .builtIn _ _ => True

/-- A rule is well formed: all atoms well typed and the safety condition. -/
def Rule.WellFormed (V : Vocabulary) (r : Rule) : Prop :=
  (∀ a ∈ r.antecedent, a.WellTyped V) ∧ (∀ a ∈ r.consequent, a.WellTyped V) ∧ r.Safe

/-- Section 2.1: "In the context of OWL Lite, descriptions in atoms of the form
  C(x) may be restricted to class names." -/
def Atom.OwlLite : Atom → Bool
  | .description (.named _) _ => true
  | .description _ _ => false
  | _ => true

/-- Section 2.2: "In this syntax, built-in relations that are functional can
  be written in functional notation, i.e. `op:numeric-add(?x,3,?z)` can be
  written instead as `?x = op:numeric-add(3,?z)`."  The translation of the
  functional form `?z = f(args)` to the atom `builtIn(f, z args)`. -/
def Atom.functionalForm (z : DObject) (f : URIreference) (args : List DObject) : Atom :=
  .builtIn f (z :: args)

/-! ## 3.1 Interpreting rules -/

/-- A vocabulary-independent abstract OWL interpretation
  `I = <R, EC, ER, L, S, LV>` (Section 3.1) together with the (extended)
  datatype map `D`.  `LV ⊆ R` is a predicate, `EC` maps class and datatype
  names to subsets of `R` (as one map, as in the text), `ER` maps property
  names to binary relations on `R`, `L` maps data literals to `R`
  (conditions below), `S` maps individual names to `R`.  "To handle the
  built-in relations, we augment the datatype map to map the built-in
  relations to tuples over the appropriate sets": `D f` is the set of tuples
  of resources for the built-in with URI `f`.  Modelling note: `R : Type`
  (universe 0), so quantification over interpretations stays in `Prop`. -/
structure Interp where
  R : Type
  LV : R → Prop
  EC : URIreference → R → Prop
  ER : URIreference → R → R → Prop
  L : DataLiteral → R
  S : IndividualID → R
  D : URIreference → List R → Prop

/-- The conditions of OWL S&AS that the SWRL text recalls ("L is a mapping from
  typed literals to elements of LV, and S is a mapping from individual names
  to elements of EC(owl:Thing)", "EC is a mapping from classes and datatypes
  to subsets of R and LV respectively", "ER ... binary relations on R") plus
  the minimal sanity conditions needed to talk about bindings: classes are
  inside owl:Thing, `owl:Thing` and `LV` are non-empty, datavalued properties
  relate things to literal values.  These are a MODELLING of the delegated
  OWL semantics, not SWRL text. -/
structure Interp.WF (V : Vocabulary) (I : Interp) : Prop where
  thing_nonempty : ∃ x, I.EC owlThing x
  lv_nonempty : ∃ x, I.LV x
  S_thing : ∀ i, I.EC owlThing (I.S i)
  L_lv : ∀ l, I.LV (I.L l)
  class_thing : ∀ c, V.isClass c → ∀ x, I.EC c x → I.EC owlThing x
  datatype_lv : ∀ d, V.isDatatype d → ∀ x, I.EC d x → I.LV x
  obj_prop : ∀ p, V.isObjProp p → ∀ x y, I.ER p x y → I.EC owlThing x ∧ I.EC owlThing y
  data_prop : ∀ p, V.isDataProp p → ∀ x y, I.ER p x y → I.EC owlThing x ∧ I.LV y

/-- "at least n related values": n distinct related elements exist. -/
def Interp.atLeast (I : Interp) (p : URIreference) (n : Nat) (x : I.R) : Prop :=
  ∃ l : List I.R, l.Nodup ∧ l.length = n ∧ ∀ y ∈ l, I.ER p x y

/-- "at most n related values". -/
def Interp.atMost (I : Interp) (p : URIreference) (n : Nat) (x : I.R) : Prop :=
  ∀ l : List I.R, l.Nodup → (∀ y ∈ l, I.ER p x y) → l.length ≤ n

/-- The extension of a data range (OWL S&AS `ED`): a datatype denotes `EC d`,
  `oneOf` denotes the values of its literals. -/
def Interp.rext (I : Interp) : DataRange → I.R → Prop
  | .datatype d, y => I.EC d y
  | .oneOf ls, y => ∃ l ∈ ls, I.L l = y

mutual
/-- The extension `EC(C)` of a description (OWL S&AS, restricted to the
  constructors above). -/
def Interp.dext (I : Interp) : Description → I.R → Prop
  | .named c, x => I.EC c x
  | .intersectionOf ds, x => I.dextAll ds x
  | .unionOf ds, x => I.dextAny ds x
  | .complementOf d, x => ¬ I.dext d x
  | .oneOf is, x => ∃ i ∈ is, I.S i = x
  | .objSomeValuesFrom p d, x => ∃ y, I.ER p x y ∧ I.dext d y
  | .objAllValuesFrom p d, x => ∀ y, I.ER p x y → I.dext d y
  | .objHasValue p i, x => I.ER p x (I.S i)
  | .objMinCardinality p n, x => I.atLeast p n x
  | .objMaxCardinality p n, x => I.atMost p n x
  | .objCardinality p n, x => I.atLeast p n x ∧ I.atMost p n x
  | .dataSomeValuesFrom p r, x => ∃ y, I.ER p x y ∧ I.rext r y
  | .dataAllValuesFrom p r, x => ∀ y, I.ER p x y → I.rext r y
  | .dataHasValue p l, x => I.ER p x (I.L l)
  | .dataMinCardinality p n, x => I.atLeast p n x
  | .dataMaxCardinality p n, x => I.atMost p n x
  | .dataCardinality p n, x => I.atLeast p n x ∧ I.atMost p n x
/-- Auxiliary: membership in all of a list of descriptions. -/
def Interp.dextAll (I : Interp) : List Description → I.R → Prop
  | [], _ => True
  | d :: ds, x => I.dext d x ∧ I.dextAll ds x
/-- Auxiliary: membership in some description of a list. -/
def Interp.dextAny (I : Interp) : List Description → I.R → Prop
  | [], _ => False
  | d :: ds, x => I.dext d x ∨ I.dextAny ds x
end

/-- "Given an abstract OWL interpretation I, a binding B(I) is an abstract OWL
  interpretation that extends I such that S maps i-variables to elements of
  EC(owl:Thing) and L maps d-variables to elements of LV respectively."
  Modelling: the extension is represented by the pair of variable maps; the
  extended `S` and `L` are `Binding.S` and `Binding.L`, which agree with `I.S`
  and `I.L` on individuals and literals by construction (`Binding.S_indiv`,
  `Binding.L_lit`).  The two variable kinds are separate namespaces. -/
structure Binding (I : Interp) where
  ivar : IVariable → I.R
  dvar : DVariable → I.R
  ivar_thing : ∀ v, I.EC owlThing (ivar v)
  dvar_lv : ∀ v, I.LV (dvar v)

/-- The extended `S` of a binding, on i-objects. -/
def Binding.S {I : Interp} (B : Binding I) : IObject → I.R
  | .var v => B.ivar v
  | .indiv i => I.S i

/-- The extended `L` of a binding, on d-objects. -/
def Binding.L {I : Interp} (B : Binding I) : DObject → I.R
  | .var v => B.dvar v
  | .lit l => I.L l

/-- A binding extends `I`: it agrees with `I` on individual names. -/
theorem Binding.S_indiv {I : Interp} (B : Binding I) (i : IndividualID) :
    B.S (.indiv i) = I.S i := rfl

/-- A binding extends `I`: it agrees with `I` on literals. -/
theorem Binding.L_lit {I : Interp} (B : Binding I) (l : DataLiteral) :
    B.L (.lit l) = I.L l := rfl

/-- The Interpretation Conditions Table of Section 3.1: when an atom is
  satisfied by `B(I)`.

  | Atom | Condition |
  | C(x) | S(x) ∈ EC(C) |
  | D(z) | S(z) ∈ EC(D)   (here `L(z)`: z is a data object, see Observations) |
  | P(x,y) | <S(x),S(y)> ∈ ER(P) |
  | Q(x,z) | <S(x),L(z)> ∈ ER(Q) |
  | sameAs(x,y) | S(x) = S(y) |
  | differentFrom(x,y) | S(x) ≠ S(y) |
  | builtIn(r,z1,...,zn) | <S(z1),...,S(zn)> ∈ D(f)   (here `L(zi)` and `D(r)`) |
  -/
def Binding.SatAtom {I : Interp} (B : Binding I) : Atom → Prop
  | .description d x => I.dext d (B.S x)
  | .dataRange r z => I.rext r (B.L z)
  | .individualvaluedProperty p x y => I.ER p (B.S x) (B.S y)
  | .datavaluedProperty p x z => I.ER p (B.S x) (B.L z)
  | .sameAs x y => B.S x = B.S y
  | .differentFrom x y => B.S x ≠ B.S y
  | .builtIn r zs => I.D r (zs.map B.L)

/-- "A binding B(I) satisfies an antecedent A iff A is empty or B(I) satisfies
  every atom in A." -/
def Binding.SatAntecedent {I : Interp} (B : Binding I) (A : Antecedent) : Prop :=
  A = [] ∨ ∀ a ∈ A, B.SatAtom a

/-- "A binding B(I) satisfies a consequent C iff C is not empty and B(I)
  satisfies every atom in C." -/
def Binding.SatConsequent {I : Interp} (B : Binding I) (C : Consequent) : Prop :=
  C ≠ [] ∧ ∀ a ∈ C, B.SatAtom a

/-- "A rule is satisfied by an interpretation I iff for every binding B such
  that B(I) satisfies the antecedent, B(I) also satisfies the consequent."
  Rule names and annotations play no role ("Note that rule annotations have no
  semantic consequences and neither do the URI references associated with
  rules"). -/
def Interp.SatRule (I : Interp) (r : Rule) : Prop :=
  ∀ B : Binding I, B.SatAntecedent r.antecedent → B.SatConsequent r.consequent

/-- Satisfaction of the OWL axioms and facts of the minimal fragment
  (semantic conditions of OWL S&AS; Section 3: "The semantic conditions
  relating to axioms and ontologies are unchanged"). -/
def Interp.SatOwl (I : Interp) : OwlAxiom → Prop
  | .subClassOf c d => ∀ x, I.dext c x → I.dext d x
  | .equivalentClasses cs => ∀ c ∈ cs, ∀ d ∈ cs, ∀ x, I.dext c x ↔ I.dext d x
  | .disjointClasses cs => ∀ c ∈ cs, ∀ d ∈ cs, c ≠ d → ∀ x, ¬ (I.dext c x ∧ I.dext d x)
  | .subPropertyOf p q => ∀ x y, I.ER p x y → I.ER q x y
  | .equivalentProperties ps => ∀ p ∈ ps, ∀ q ∈ ps, ∀ x y, I.ER p x y ↔ I.ER q x y
  | .functional p => ∀ x y z, I.ER p x y → I.ER p x z → y = z
  | .inverseFunctional p => ∀ x y z, I.ER p y x → I.ER p z x → y = z
  | .transitive p => ∀ x y z, I.ER p x y → I.ER p y z → I.ER p x z
  | .symmetric p => ∀ x y, I.ER p x y → I.ER p y x
  | .domain p d => ∀ x y, I.ER p x y → I.dext d x
  | .range p d => ∀ x y, I.ER p x y → I.dext d y
  | .dataPropertyRange p r => ∀ x y, I.ER p x y → I.rext r y
  | .individualType i d => I.dext d (I.S i)
  | .individualObjectValue i p j => I.ER p (I.S i) (I.S j)
  | .individualDataValue i p l => I.ER p (I.S i) (I.L l)
  | .sameIndividual is => ∀ i ∈ is, ∀ j ∈ is, I.S i = I.S j
  | .differentIndividuals is => ∀ i ∈ is, ∀ j ∈ is, i ≠ j → I.S i ≠ I.S j

/-- Satisfaction of an axiom (OWL axiom, fact or rule). -/
def Interp.SatAxiom (I : Interp) : Axiom → Prop
  | .owl a => I.SatOwl a
  | .rule r => I.SatRule r

/-- "an interpretation satisfies an ontology iff it satisfies every axiom
  (including rules) and fact in the ontology". -/
def Interp.SatOntology (I : Interp) (O : Ontology) : Prop :=
  ∀ a ∈ O.axioms, I.SatAxiom a

/-- "an ontology is consistent iff it is satisfied by at least one
  interpretation" (interpretations being the well-formed ones for `V`). -/
def Ontology.Consistent (V : Vocabulary) (O : Ontology) : Prop :=
  ∃ I : Interp, I.WF V ∧ I.SatOntology O

/-- "an ontology O2 is entailed by an ontology O1 iff every interpretation
  that satisfies O1 also satisfies O2". -/
def Ontology.Entails (V : Vocabulary) (O1 O2 : Ontology) : Prop :=
  ∀ I : Interp, I.WF V → I.SatOntology O1 → I.SatOntology O2

/-- Entailment relative to a class `P` of admissible interpretations, e.g. the
  ones that implement a given datatype map (Section 3: "allowing the datatype
  map to vary allows different implementations of SWRL to implement different
  built-in relations"). -/
def Ontology.EntailsUnder (V : Vocabulary) (P : Interp → Prop) (O1 O2 : Ontology) : Prop :=
  ∀ I : Interp, I.WF V → P I → I.SatOntology O1 → I.SatOntology O2

/-! ### The datatype map: built-ins are interpreted through Section 8 -/

/-- xsd namespace (Section 2). -/
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"

/-- Natural number from a non-empty digit string (`String.toNat?` does not
  reduce in the kernel, so a direct parser is used). -/
def parseNat? (l : List Char) : Option Nat :=
  if l.isEmpty then none else
  l.foldlM (fun acc c => if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- Integer from a lexical form `[+-]?[0-9]+` (no whitespace handling). -/
def parseInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: r => (parseNat? r).map (fun n => -(n : Int))
  | '+' :: r => (parseNat? r).map (fun n => (n : Int))
  | l => (parseNat? l).map (fun n => (n : Int))

/-- The standard lexical-to-value map used here for the concrete part of
  Section 8: the xsd integer family (no range checks), xsd:boolean, xsd:string,
  untyped literals; every other typed literal becomes an `ext` value. -/
def standardLex : DataLiteral → Option Value
  | .plain lex lang => some (.plain lex lang)
  | .typed lex dt =>
      if ["integer", "int", "long", "short", "byte", "nonNegativeInteger",
          "nonPositiveInteger", "positiveInteger", "negativeInteger", "unsignedInt",
          "unsignedLong", "unsignedShort", "unsignedByte"].any (fun n => dt == xsdNS ++ n) then
        (parseInt? lex).map Value.int
      else if dt == xsdNS ++ "boolean" then
        (if lex == "true" || lex == "1" then some (.bool true)
         else if lex == "false" || lex == "0" then some (.bool false) else none)
      else if dt == xsdNS ++ "string" then some (.str lex)
      else some (.ext dt lex)

/-- Section 3.1: "To handle the built-in relations, we augment the datatype map
  to map the built-in relations to tuples over the appropriate sets ... It is
  suggested that if a SWRL implementation implements a particular datatype,
  then it implement the built-ins for that datatype from Section 8."
  An interpretation implements the Section 8 built-ins w.r.t. a map `val` from
  resources to values and the parameters `E` when, for every built-in, a tuple
  of resources is in `D(swrlb:b)` iff all its members have values and the
  built-in relation holds of the values. -/
def Interp.ImplementsSwrlb (I : Interp) (E : External) (val : I.R → Option Value) : Prop :=
  ∀ b : Builtin, ∀ rs : List I.R,
    I.D b.uri rs ↔ ∃ vs, rs.mapM val = some vs ∧ builtinRel E b vs

/-- The value map must agree with literal interpretation (`standardLex`). -/
def Interp.LiteralsAgree (I : Interp) (val : I.R → Option Value) : Prop :=
  ∀ l v, standardLex l = some v → val (I.L l) = some v

/-! ## Structural facts -/

/-- sameAs and differentFrom are complementary under every binding. -/
theorem sameAs_differentFrom_complement {I : Interp} (B : Binding I) (x y : IObject) :
    B.SatAtom (.sameAs x y) ↔ ¬ B.SatAtom (.differentFrom x y) := by
  simp [Binding.SatAtom]

/-- Rule names and annotations have no semantic consequence (Section 3). -/
theorem Interp.SatRule_name_irrelevant (I : Interp) (r : Rule) (n : Option URIreference)
    (as : List Annotation) :
    I.SatRule { r with name := n, annotations := as } ↔ I.SatRule r := Iff.rfl

/-- Empty antecedent: "treated as trivially true", so the consequent must be
  satisfied under every binding. -/
theorem Interp.SatRule_empty_antecedent (I : Interp) (n : Option URIreference)
    (as : List Annotation) (C : Consequent) :
    I.SatRule ⟨n, as, [], C⟩ ↔ ∀ B : Binding I, B.SatConsequent C := by
  constructor
  · intro h B; exact h B (Or.inl rfl)
  · intro h B _; exact h B

/-- Empty consequent: "treated as trivially false", so no binding may satisfy
  the antecedent. -/
theorem Interp.SatRule_empty_consequent (I : Interp) (n : Option URIreference)
    (as : List Annotation) (A : Antecedent) :
    I.SatRule ⟨n, as, A, []⟩ ↔ ∀ B : Binding I, ¬ B.SatAntecedent A := by
  constructor
  · intro h B hB; exact (h B hB).1 rfl
  · intro h B hB; exact absurd hB (h B)

/-- A well-formed interpretation has a binding (the non-emptiness conditions). -/
theorem Interp.WF.exists_binding {V : Vocabulary} {I : Interp} (h : I.WF V) :
    Nonempty (Binding I) := by
  obtain ⟨x, hx⟩ := h.thing_nonempty
  obtain ⟨y, hy⟩ := h.lv_nonempty
  exact ⟨⟨fun _ => x, fun _ => y, fun _ => hx, fun _ => hy⟩⟩

/-- A rule with empty antecedent and empty consequent is unsatisfiable by every
  well-formed interpretation (consistent with Section 1: the empty antecedent
  is satisfied by everything, so the empty consequent can never be). -/
theorem Interp.SatRule_empty_empty_false {V : Vocabulary} {I : Interp} (h : I.WF V)
    (n : Option URIreference) (as : List Annotation) :
    ¬ I.SatRule ⟨n, as, [], []⟩ := by
  intro hr
  obtain ⟨B⟩ := h.exists_binding
  exact (hr B (Or.inl rfl)).1 rfl

/-- Weakening the antecedent: adding atoms to the antecedent preserves
  satisfaction. -/
theorem Interp.SatRule_antecedent_mono (I : Interp) (r : Rule) (extra : List Atom)
    (h : I.SatRule r) :
    I.SatRule { r with antecedent := r.antecedent ++ extra } := by
  intro B hB
  apply h B
  rcases hB with hB | hB
  · exact Or.inl (List.append_eq_nil_iff.mp hB).1
  · right
    intro a ha
    exact hB a (List.mem_append_left _ ha)

/-- The Lloyd-Topor decomposition claimed in Sections 1 and 2.1: "rules with
  conjunctive consequents could easily [be] transformed ... into multiple rules
  each with an atomic consequent".  For a non-empty consequent, the rule holds
  iff each of its single-atom splits holds. -/
theorem Interp.SatRule_split (I : Interp) (n : Option URIreference) (as : List Annotation)
    (A : Antecedent) (C : Consequent) (hC : C ≠ []) :
    I.SatRule ⟨n, as, A, C⟩ ↔ ∀ c ∈ C, I.SatRule ⟨n, as, A, [c]⟩ := by
  constructor
  · intro h c hc B hB
    have := h B hB
    refine ⟨by simp, ?_⟩
    intro a ha
    simp at ha
    subst ha
    exact this.2 _ hc
  · intro h B hB
    refine ⟨hC, ?_⟩
    intro c hc
    exact ((h c hc B hB).2 c (by simp))

/-- The order of atoms is irrelevant: a permutation of the antecedent does not
  change satisfaction (the specification speaks of a "set of atoms"). -/
theorem Binding.SatAntecedent_perm {I : Interp} (B : Binding I) {A A' : Antecedent}
    (h : A.Perm A') : B.SatAntecedent A ↔ B.SatAntecedent A' := by
  unfold Binding.SatAntecedent
  have e : A = [] ↔ A' = [] := by
    rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff, h.length_eq]
  constructor
  · rintro (h0 | h0)
    · exact Or.inl (e.mp h0)
    · exact Or.inr (fun a ha => h0 a (h.symm.subset ha))
  · rintro (h0 | h0)
    · exact Or.inl (e.mpr h0)
    · exact Or.inr (fun a ha => h0 a (h.subset ha))

/-- A ground atom (no variables) is satisfied independently of the binding. -/
def Atom.Ground (a : Atom) : Prop :=
  a.ivars = [] ∧ a.dvars = [] ∧ (match a with | .builtIn _ zs => ∀ z ∈ zs, ∀ v, z ≠ .var v | _ => True)

theorem Atom.ground_sat_indep {I : Interp} (B B' : Binding I) (a : Atom) (h : a.Ground) :
    B.SatAtom a ↔ B'.SatAtom a := by
  obtain ⟨h1, h2, h3⟩ := h
  cases a with
  | description d x =>
      cases x with
      | var v => simp [Atom.ivars, IObject.ivars] at h1
      | indiv i => rfl
  | dataRange r z =>
      cases z with
      | var v => simp [Atom.dvars, DObject.dvars] at h2
      | lit l => rfl
  | individualvaluedProperty p x y =>
      cases x with
      | var v => simp [Atom.ivars, IObject.ivars] at h1
      | indiv i =>
        cases y with
        | var v => simp [Atom.ivars, IObject.ivars] at h1
        | indiv j => rfl
  | datavaluedProperty p x z =>
      cases x with
      | var v => simp [Atom.ivars, IObject.ivars] at h1
      | indiv i =>
        cases z with
        | var v => simp [Atom.dvars, DObject.dvars] at h2
        | lit l => rfl
  | sameAs x y =>
      cases x with
      | var v => simp [Atom.ivars, IObject.ivars] at h1
      | indiv i =>
        cases y with
        | var v => simp [Atom.ivars, IObject.ivars] at h1
        | indiv j => rfl
  | differentFrom x y =>
      cases x with
      | var v => simp [Atom.ivars, IObject.ivars] at h1
      | indiv i =>
        cases y with
        | var v => simp [Atom.ivars, IObject.ivars] at h1
        | indiv j => rfl
  | builtIn r zs =>
      have : zs.map B.L = zs.map B'.L := by
        apply List.map_congr_left
        intro z hz
        cases z with
        | var v => exact absurd rfl (h3 _ hz v)
        | lit l => rfl
      simp only [Binding.SatAtom, this]

/-- Unconditional facts (Section 2.1: "Rules with an empty antecedent can thus
  be used to provide unconditional facts"): a rule with empty antecedent and a
  non-empty ground consequent holds iff the consequent holds under (any)
  binding. -/
theorem Interp.SatRule_unconditional {V : Vocabulary} {I : Interp} (h : I.WF V)
    (n : Option URIreference) (as : List Annotation) (C : Consequent) (hC : C ≠ [])
    (hg : ∀ a ∈ C, a.Ground) (B0 : Binding I) :
    I.SatRule ⟨n, as, [], C⟩ ↔ ∀ a ∈ C, B0.SatAtom a := by
  rw [Interp.SatRule_empty_antecedent]
  constructor
  · intro H a ha; exact (H B0).2 a ha
  · intro H B
    refine ⟨hC, fun a ha => ?_⟩
    exact (Atom.ground_sat_indep B0 B a (hg a ha)).mp (H a ha)

/-- A subset of axioms is entailed. -/
theorem Ontology.entails_of_subset (V : Vocabulary) (O1 O2 : Ontology)
    (h : ∀ a ∈ O2.axioms, a ∈ O1.axioms) : O1.Entails V O2 :=
  fun _ _ hI a ha => hI a (h a ha)

/-- Entailment is reflexive. -/
theorem Ontology.entails_refl (V : Vocabulary) (O : Ontology) : O.Entails V O :=
  fun _ _ h => h

/-- Entailment is transitive. -/
theorem Ontology.entails_trans (V : Vocabulary) {O1 O2 O3 : Ontology}
    (h12 : O1.Entails V O2) (h23 : O2.Entails V O3) : O1.Entails V O3 :=
  fun I hw hI => h23 I hw (h12 I hw hI)

/-! ## 4 Example rules -/

/-- Shorthand for an i-variable object. -/
def iv (x : String) : IObject := .var ⟨x⟩
/-- Shorthand for a d-variable object. -/
def dv (x : String) : DObject := .var ⟨x⟩
/-- Shorthand for a named description. -/
def cls (c : String) : Description := .named c

/-- Example 4.1-1: `hasParent(?x1,?x2) ∧ hasBrother(?x2,?x3) ⇒ hasUncle(?x1,?x3)`. -/
def ex4_1_1 : Rule where
  name := none
  annotations := []
  antecedent := [.individualvaluedProperty "hasParent" (iv "x1") (iv "x2"),
                 .individualvaluedProperty "hasBrother" (iv "x2") (iv "x3")]
  consequent := [.individualvaluedProperty "hasUncle" (iv "x1") (iv "x3")]

/-- Example 4.1-2: `Student(?x1) ⇒ Person(?x1)`. -/
def ex4_1_2 : Rule where
  name := none
  annotations := []
  antecedent := [.description (cls "Student") (iv "x1")]
  consequent := [.description (cls "Person") (iv "x1")]

/-- Example 4.1-3: the style of an art object is the style of its creator. As
  printed in Section 4: `creator(I-variable(z) I-variable(x))` (compare
  Example 5.1-3, which has `creator(x z)`; see Observations). -/
def ex4_1_3 : Rule where
  name := none
  annotations := []
  antecedent := [.description (cls "Artist") (iv "x"),
                 .individualvaluedProperty "artistStyle" (iv "x") (iv "y"),
                 .description (cls "Style") (iv "y"),
                 .individualvaluedProperty "creator" (iv "z") (iv "x")]
  consequent := [.individualvaluedProperty "style/period" (iv "z") (iv "y")]

/-- Example 4.1-4, as printed in the abstract syntax: includes the atom
  `Style(I-variable(y))`, which the informal rule above it lacks. -/
def ex4_1_4 : Rule where
  name := none
  annotations := []
  antecedent := [.description (cls "Artist") (iv "x"),
                 .description (.objMaxCardinality "artistStyle" 1) (iv "x"),
                 .description (cls "Style") (iv "y"),
                 .individualvaluedProperty "creator" (iv "z") (iv "x")]
  consequent := [.description (.objMaxCardinality "style/period" 1) (iv "z")]

instance (r : Rule) : Decidable r.Safe := by
  unfold Rule.Safe; infer_instance

/-- Examples 4.1-1 to 4.1-4 are safe. -/
theorem ex4_safe : ex4_1_1.Safe ∧ ex4_1_2.Safe ∧ ex4_1_3.Safe ∧ ex4_1_4.Safe := by
  decide

/-! ### A small model for Example 4.1-1 -/

/-- Individuals John = 0, Mary = 1, Bill = 2; the data values are the numbers
  from 10 on. `withUncle` says whether `hasUncle(John, Bill)` holds. -/
@[reducible] def exModel (withUncle : Bool) : Interp where
  R := Nat
  LV := fun x => 10 ≤ x
  EC := fun c x => c = owlThing ∧ x < 10
  ER := fun p x y =>
    (p = "hasParent" ∧ x = 0 ∧ y = 1) ∨ (p = "hasBrother" ∧ x = 1 ∧ y = 2)
      ∨ (p = "hasUncle" ∧ withUncle = true ∧ x = 0 ∧ y = 2)
  L := fun _ => 10
  S := fun i => if i = "John" then 0 else if i = "Mary" then 1 else 2
  D := fun _ _ => False

/-- The vocabulary of the model. -/
def exVocab : Vocabulary where
  isClass := fun c => c = owlThing
  isDatatype := fun _ => False
  isObjProp := fun p => p = "hasParent" ∨ p = "hasBrother" ∨ p = "hasUncle"
  isDataProp := fun _ => False

theorem exModel_wf (b : Bool) : (exModel b).WF exVocab where
  thing_nonempty := ⟨0, by simp [exModel]⟩
  lv_nonempty := ⟨10, by simp [exModel]⟩
  S_thing := by
    intro i
    refine ⟨by simp [exModel], ?_⟩
    show (if i = "John" then 0 else if i = "Mary" then 1 else 2) < 10
    split <;> try split
    all_goals omega
  L_lv := by intro l; simp [exModel]
  class_thing := by intro c hc x hx; simp [exVocab] at hc; subst hc; exact hx
  datatype_lv := by intro d hd; simp [exVocab] at hd
  obj_prop := by
    intro p hp x y h
    simp only [exModel] at h ⊢
    rcases h with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ <;> simp
  data_prop := by intro p hp; simp [exVocab] at hp

/-- Example 4.1-1: a model in which John has Mary as a parent, Mary has Bill as
  a brother and John has Bill as an uncle satisfies the rule. -/
theorem ex4_1_1_sat : (exModel true).SatRule ex4_1_1 := by
  intro B hB
  rcases hB with h | h
  · simp [ex4_1_1] at h
  · have h1 := h (.individualvaluedProperty "hasParent" (iv "x1") (iv "x2")) (by simp [ex4_1_1])
    have h2 := h (.individualvaluedProperty "hasBrother" (iv "x2") (iv "x3")) (by simp [ex4_1_1])
    simp [Binding.SatAtom, Binding.S, iv, exModel] at h1 h2
    refine ⟨by simp [ex4_1_1], ?_⟩
    intro a ha
    simp [ex4_1_1] at ha
    subst ha
    simp [Binding.SatAtom, Binding.S, iv, exModel]
    omega

/-- A binding with x1 = John, x2 = Mary, x3 = Bill. -/
def uncleBinding : Binding (exModel false) where
  ivar := fun v => if v.id = "x1" then 0 else if v.id = "x2" then 1 else 2
  dvar := fun _ => 10
  ivar_thing := by
    intro v
    refine ⟨rfl, ?_⟩
    show (if v.id = "x1" then 0 else if v.id = "x2" then 1 else 2) < 10
    split <;> try split
    all_goals omega
  dvar_lv := by intro v; show 10 ≤ 10; omega

/-- ... while the model without `hasUncle(John, Bill)` does not: the binding
  above satisfies the antecedent but not the consequent. -/
theorem ex4_1_1_unsat : ¬ (exModel false).SatRule ex4_1_1 := by
  intro h
  have hA : uncleBinding.SatAntecedent ex4_1_1.antecedent := by
    right
    intro a ha
    simp [ex4_1_1] at ha
    rcases ha with rfl | rfl <;>
      simp [Binding.SatAtom, Binding.S, iv, exModel, uncleBinding]
  have := (h uncleBinding hA).2 (.individualvaluedProperty "hasUncle" (iv "x1") (iv "x3"))
    (by simp [ex4_1_1])
  simp [Binding.SatAtom, Binding.S, iv, exModel, uncleBinding] at this

/-- Example 4.1-2: "It is logically equivalent to write instead
  `SubClassOf(Student Person)`": the rule and the subclass axiom entail each
  other (for a vocabulary in which `Student` is a class). -/
theorem ex4_1_2_equiv (V : Vocabulary) (hS : V.isClass "Student") :
    Ontology.Entails V ⟨[.rule ex4_1_2]⟩ ⟨[.owl (.subClassOf (cls "Student") (cls "Person"))]⟩ ∧
    Ontology.Entails V ⟨[.owl (.subClassOf (cls "Student") (cls "Person"))]⟩ ⟨[.rule ex4_1_2]⟩ := by
  constructor
  · intro I hw hI a ha
    simp at ha
    subst ha
    have hr : I.SatRule ex4_1_2 := hI (.rule ex4_1_2) (by simp)
    intro x hx
    obtain ⟨y, hy⟩ := hw.lv_nonempty
    let B : Binding I := ⟨fun _ => x, fun _ => y,
      fun _ => hw.class_thing "Student" hS x hx, fun _ => hy⟩
    have := hr B (Or.inr (by
      intro a ha
      simp [ex4_1_2] at ha
      subst ha
      exact hx))
    exact this.2 (.description (cls "Person") (iv "x1")) (by simp [ex4_1_2])
  · intro I hw hI a ha
    simp at ha
    subst ha
    intro B hB
    refine ⟨by simp [ex4_1_2], ?_⟩
    intro a ha
    simp [ex4_1_2] at ha
    subst ha
    rcases hB with h | h
    · simp [ex4_1_2] at h
    · exact (hI (.owl (.subClassOf (cls "Student") (cls "Person"))) (by simp)) _
        (h (.description (cls "Student") (iv "x1")) (by simp [ex4_1_2]))

/-! ### Built-in atoms through the datatype map -/

/-- The canonical augmented datatype map: the built-in with URI `f` holds of a
  tuple of resources iff the URI names a built-in of Section 8 and the
  built-in relation holds of the values of the resources. -/
def swrlbMap (E : External) {R : Type} (val : R → Option Value) (f : String) (rs : List R) :
    Prop :=
  ∃ b, Builtin.ofURI? f = some b ∧ ∃ vs, rs.mapM val = some vs ∧ builtinRel E b vs

/-- An interpretation whose datatype map is the canonical one implements all
  built-ins of Section 8: the datatype-map augmentation of Section 3.1 exists
  for every interpretation and value map. -/
theorem swrlbMap_implements (I : Interp) (E : External) (val : I.R → Option Value)
    (hD : I.D = swrlbMap E val) : I.ImplementsSwrlb E val := by
  intro b rs
  rw [hD]
  unfold swrlbMap
  constructor
  · rintro ⟨b', hb', vs, h1, h2⟩
    rw [Builtin.ofURI?_uri] at hb'
    cases hb'
    exact ⟨vs, h1, h2⟩
  · rintro ⟨vs, h1, h2⟩
    exact ⟨b, Builtin.ofURI?_uri b, vs, h1, h2⟩

/-- A built-in atom `builtIn(swrlb:b, z1 ... zn)` is satisfied by a binding iff
  the values of the arguments stand in the relation of Section 8. -/
theorem Binding.satAtom_builtIn_swrlb {I : Interp} (B : Binding I) (E : External)
    (val : I.R → Option Value) (h : I.ImplementsSwrlb E val) (b : Builtin)
    (zs : List DObject) :
    B.SatAtom (.builtIn b.uri zs) ↔ ∃ vs, (zs.map B.L).mapM val = some vs ∧ builtinRel E b vs :=
  h b _

/-! ### Syntactic checks on the examples -/

/-- Section 2.1: Example 4.1-1 is well formed over the vocabulary of the model
  (its properties are declared individual-valued properties, it is safe). -/
theorem ex4_1_1_wellFormed : ex4_1_1.WellFormed exVocab := by
  refine ⟨?_, ?_, ex4_safe.1⟩ <;>
  · intro a ha
    simp [ex4_1_1] at ha
    rcases ha with rfl | rfl <;> simp [Atom.WellTyped, exVocab]

/-- Section 2.1 (OWL Lite): Example 4.1-1 uses no complex description, Example
  4.1-4 does (a `maxCardinality` restriction in a class atom). -/
theorem owlLite_examples :
    (ex4_1_1.antecedent ++ ex4_1_1.consequent).all Atom.OwlLite = true ∧
    (ex4_1_4.antecedent ++ ex4_1_4.consequent).all Atom.OwlLite = false := by
  decide

/-- Section 2.2: `op:numeric-add(?x,3,?z)` written functionally as
  `?x = op:numeric-add(3,?z)`. -/
example : Atom.functionalForm (dv "x") "op:numeric-add" [.lit (.typed "3" (xsdNS ++ "int")), dv "z"] =
    .builtIn "op:numeric-add" [dv "x", .lit (.typed "3" (xsdNS ++ "int")), dv "z"] := rfl

end Owl2Verify.SemWeb.Full.Swrl
