/-!
# OWL 2 Structural Specification and Functional-Style Syntax (Second Edition): abstract syntax

W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-syntax/ .

Part 1 of the full translation (`Owl2Verify.SemWeb.Full.OwlStructuralFull`): Sections 2.1, 2.3,
2.4, 3 (UML class Ontology), 5, 6, 7, 8, 9, 10 and the grammar of Appendix 13 as Lean
inductive types. Constructor names follow the grammar's nonterminals. Each list-valued field
corresponds to a `{ X }` repetition of the grammar; the minimum numbers of arguments that the
grammar imposes (e.g. `ClassExpression ClassExpression { ClassExpression }`) are checked by the
predicates `*.grammarOK` below.

Datatype maps (Section 4) are taken as a parameter (`DatatypeMapParam`), as are the parts of the
document that are delegated to other specifications (RFC 3987 IRIs, BCP 47 language tags,
SPARQL `BLANK_NODE_LABEL`).
-/

namespace Owl2Verify.SemWeb.Full.OwlStructuralFull

/-! ## Generic helpers (not part of the specification) -/

/-- `isPrefixOfChars p s`: the character list `p` is a prefix of `s`. Written by hand because
core `String.startsWith` does not reduce in the kernel (needed for `decide`). -/
def isPrefixOfChars : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: p, b :: s => a == b && isPrefixOfChars p s

/-- Split a character list at the first occurrence of `c` (the separator is dropped). -/
def splitAtFirst (c : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | x :: xs => if x = c then some ([], xs) else
      match splitAtFirst c xs with
      | some (a, b) => some (x :: a, b)
      | none => none

/-- Decidable equality for one-field constructors (used by the hand-written `DecidableEq`
instances of the nested inductive types, for which `deriving DecidableEq` is not available). -/
def decCtor1 {α γ : Sort _} {a a' : α} {x y : γ} (da : Decidable (a = a'))
    (mk : a = a' → x = y) (inj : x = y → a = a') : Decidable (x = y) :=
  match da with
  | isTrue h => isTrue (mk h)
  | isFalse h => isFalse (fun e => h (inj e))

/-- Two-field version of `decCtor1`. -/
def decCtor2 {α β γ : Sort _} {a a' : α} {b b' : β} {x y : γ}
    (da : Decidable (a = a')) (db : Decidable (b = b'))
    (mk : a = a' → b = b' → x = y) (inj : x = y → a = a' ∧ b = b') : Decidable (x = y) :=
  match da, db with
  | isTrue h1, isTrue h2 => isTrue (mk h1 h2)
  | isFalse h, _ => isFalse (fun e => h (inj e).1)
  | _, isFalse h => isFalse (fun e => h (inj e).2)

/-- Three-field version of `decCtor1`. -/
def decCtor3 {α β δ γ : Sort _} {a a' : α} {b b' : β} {c c' : δ} {x y : γ}
    (da : Decidable (a = a')) (db : Decidable (b = b')) (dc : Decidable (c = c'))
    (mk : a = a' → b = b' → c = c' → x = y) (inj : x = y → a = a' ∧ b = b' ∧ c = c') :
    Decidable (x = y) :=
  match da, db, dc with
  | isTrue h1, isTrue h2, isTrue h3 => isTrue (mk h1 h2 h3)
  | isFalse h, _, _ => isFalse (fun e => h (inj e).1)
  | _, isFalse h, _ => isFalse (fun e => h (inj e).2.1)
  | _, _, isFalse h => isFalse (fun e => h (inj e).2.2)

/-! ## Section 2.4 IRIs -/

/-- §2.4 "In the structural specification, IRIs are represented by the IRI UML class. Two IRIs
are structurally equivalent if and only if their string representations are identical."
An `IRI` is its string representation; Lean equality of `IRI` is structural equivalence. -/
structure IRI where
  str : String
  deriving DecidableEq, Repr, Inhabited

/-- §2.4 "an IRI I whose string representation consists of PI followed by the remaining
characters rc" — `I.hasPrefix PI`. -/
def IRI.hasPrefix (i : IRI) (p : String) : Bool := isPrefixOfChars p.toList i.str.toList

/-- Parameters that the document delegates to other specifications (RFC 3987, BCP 47, SPARQL).
§2.4 "Each IRI MUST be absolute"; §2.3 `languageTag` "matching the langtag production from
[BCP 47]"; §2.3 `nodeID` "matching the BLANK_NODE_LABEL production of [SPARQL]". -/
structure LexicalParams where
  /-- RFC 3987 absolute IRI (the string representation, without `<` `>`). -/
  isAbsoluteIRI : String → Bool
  /-- BCP 47 `langtag` (without the leading `@`). -/
  isLangTag : String → Bool
  /-- SPARQL `BLANK_NODE_LABEL` (including the leading `_:`). -/
  isBlankNodeLabel : String → Bool

/-! ### Table 2: standard prefix names -/

/-- Table 2 prefix IRI of `rdf:`. -/
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- Table 2 prefix IRI of `rdfs:`. -/
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
/-- Table 2 prefix IRI of `xsd:`. -/
def xsdNS : String := "http://www.w3.org/2001/XMLSchema#"
/-- Table 2 prefix IRI of `owl:`. -/
def owlNS : String := "http://www.w3.org/2002/07/owl#"

/-- Table 2. Declarations of the Standard Prefix Names (prefix name including the colon). -/
def table2 : List (String × String) :=
  [("rdf:", rdfNS), ("rdfs:", rdfsNS), ("xsd:", xsdNS), ("owl:", owlNS)]

/-- `rdf:x` -/
def rdf (x : String) : IRI := ⟨rdfNS ++ x⟩
/-- `rdfs:x` -/
def rdfs (x : String) : IRI := ⟨rdfsNS ++ x⟩
/-- `xsd:x` -/
def xsd (x : String) : IRI := ⟨xsdNS ++ x⟩
/-- `owl:x` -/
def owl (x : String) : IRI := ⟨owlNS ++ x⟩

/-- §2.4 "IRIs with prefixes rdf:, rdfs:, xsd:, and owl: constitute the reserved vocabulary of
OWL 2." -/
def IRI.isReserved (i : IRI) : Bool := table2.any (fun p => i.hasPrefix p.2)

/-- Table 3. Reserved Vocabulary of OWL 2 with Special Treatment (all 58 entries). -/
def table3 : List IRI :=
  [owl "backwardCompatibleWith", owl "bottomDataProperty", owl "bottomObjectProperty",
   owl "deprecated", owl "incompatibleWith", owl "Nothing", owl "priorVersion", owl "rational",
   owl "real", owl "versionInfo", owl "Thing", owl "topDataProperty", owl "topObjectProperty",
   rdf "langRange", rdf "PlainLiteral", rdf "XMLLiteral", rdfs "comment", rdfs "isDefinedBy",
   rdfs "label", rdfs "Literal", rdfs "seeAlso", xsd "anyURI", xsd "base64Binary",
   xsd "boolean", xsd "byte", xsd "dateTime", xsd "dateTimeStamp", xsd "decimal", xsd "double",
   xsd "float", xsd "hexBinary", xsd "int", xsd "integer", xsd "language", xsd "length",
   xsd "long", xsd "maxExclusive", xsd "maxInclusive", xsd "maxLength", xsd "minExclusive",
   xsd "minInclusive", xsd "minLength", xsd "Name", xsd "NCName", xsd "negativeInteger",
   xsd "NMTOKEN", xsd "nonNegativeInteger", xsd "nonPositiveInteger", xsd "normalizedString",
   xsd "pattern", xsd "positiveInteger", xsd "short", xsd "string", xsd "token",
   xsd "unsignedByte", xsd "unsignedInt", xsd "unsignedLong", xsd "unsignedShort"]

/-- §5.1 built-in class `owl:Thing`. -/
def owlThing : IRI := owl "Thing"
/-- §5.1 built-in class `owl:Nothing`. -/
def owlNothing : IRI := owl "Nothing"
/-- §5.3 built-in object property `owl:topObjectProperty`. -/
def owlTopObjectProperty : IRI := owl "topObjectProperty"
/-- §5.3 built-in object property `owl:bottomObjectProperty`. -/
def owlBottomObjectProperty : IRI := owl "bottomObjectProperty"
/-- §5.4 built-in data property `owl:topDataProperty`. -/
def owlTopDataProperty : IRI := owl "topDataProperty"
/-- §5.4 built-in data property `owl:bottomDataProperty`. -/
def owlBottomDataProperty : IRI := owl "bottomDataProperty"
/-- §5.2 built-in datatype `rdfs:Literal`. -/
def rdfsLiteral : IRI := rdfs "Literal"
/-- §5.7 `rdf:PlainLiteral`. -/
def rdfPlainLiteral : IRI := rdf "PlainLiteral"

/-- §5.5 the built-in annotation properties: rdfs:label, rdfs:comment, rdfs:seeAlso,
rdfs:isDefinedBy, owl:deprecated, owl:versionInfo, owl:priorVersion,
owl:backwardCompatibleWith, owl:incompatibleWith. -/
def builtinAnnotationProperties : List IRI :=
  [rdfs "label", rdfs "comment", rdfs "seeAlso", rdfs "isDefinedBy", owl "deprecated",
   owl "versionInfo", owl "priorVersion", owl "backwardCompatibleWith", owl "incompatibleWith"]

/-! ## Section 5.7 Literals -/

/-- §5.7 "Each literal consists of a lexical form, which is a string, and a datatype".
"Two literals are structurally equivalent if and only if both the lexical form and the datatype
are structurally equivalent" — Lean equality. -/
structure Literal where
  lexicalForm : String
  datatype : IRI
  deriving DecidableEq, Repr

/-- §5.7 grammar `Literal := typedLiteral | stringLiteralNoLanguage | stringLiteralWithLanguage`
(concrete syntax; the abbreviations are "not reflected in the structural specification"). -/
inductive LiteralSyntax where
  /-- `typedLiteral := lexicalForm '^^' Datatype` -/
  | typedLiteral (lexicalForm : String) (datatype : IRI)
  /-- `stringLiteralNoLanguage := quotedString` -/
  | stringLiteralNoLanguage (s : String)
  /-- `stringLiteralWithLanguage := quotedString languageTag` (tag stored without `@`) -/
  | stringLiteralWithLanguage (s : String) (languageTag : String)
  deriving DecidableEq, Repr

/-- §5.7 expansion of the abbreviations: `"abc"` is `"abc@"^^rdf:PlainLiteral` and `"abc"@en`
is `"abc@en"^^rdf:PlainLiteral`. -/
def LiteralSyntax.toLiteral : LiteralSyntax → Literal
  | .typedLiteral lf dt => ⟨lf, dt⟩
  | .stringLiteralNoLanguage s => ⟨s ++ "@", rdfPlainLiteral⟩
  | .stringLiteralWithLanguage s t => ⟨s ++ "@" ++ t, rdfPlainLiteral⟩

/-! ## Section 4 (parameter): datatype maps -/

/-- Section 4 is translated by another module; here a datatype map is a parameter with exactly
the observations this document uses:
* `datatypes`: the IRIs of the datatypes in the OWL 2 datatype map (§4, used in §5.2, Table 5,
  §11.2);
* `inLexicalSpace DT s`: `s` is in the lexical space of `DT` (§5.7);
* `inFacetSpace DT F lt`: the pair ( F , value of lt ) is in the facet space of `DT` (§7.5). -/
structure DatatypeMapParam where
  datatypes : List IRI
  inLexicalSpace : IRI → String → Bool
  inFacetSpace : IRI → IRI → Literal → Bool

/-! ## Section 5 Entities and individuals -/

/-- §5.1 `Class := IRI` -/
abbrev Class := IRI
/-- §5.2 `Datatype := IRI` -/
abbrev Datatype := IRI
/-- §5.3 `ObjectProperty := IRI` -/
abbrev ObjectProperty := IRI
/-- §5.4 `DataProperty := IRI` -/
abbrev DataProperty := IRI
/-- §5.5 `AnnotationProperty := IRI` -/
abbrev AnnotationProperty := IRI
/-- §5.6.1 `NamedIndividual := IRI` -/
abbrev NamedIndividual := IRI

/-- §5.6 `Individual := NamedIndividual | AnonymousIndividual`;
§5.6.2 `AnonymousIndividual := nodeID` (the UML attribute `nodeID : String`). -/
inductive Individual where
  | NamedIndividual (iri : IRI)
  | AnonymousIndividual (nodeID : String)
  deriving DecidableEq, Repr

/-- §5.8 the six entity types of `Entity := 'Class' '(' Class ')' | ...`. -/
inductive EntityType where
  | Class | Datatype | ObjectProperty | DataProperty | AnnotationProperty | NamedIndividual
  deriving DecidableEq, Repr

/-- §5 "Classes, datatypes, object properties, data properties, annotation properties, and named
individuals are entities, and they are all uniquely identified by an IRI"; §5.8 grammar
`Entity`. -/
structure Entity where
  type : EntityType
  iri : IRI
  deriving DecidableEq, Repr

/-! ## Section 6 Property expressions -/

/-- §6.1 `ObjectPropertyExpression := ObjectProperty | InverseObjectProperty`;
§6.1.1 `InverseObjectProperty := 'ObjectInverseOf' '(' ObjectProperty ')'` (only a named
object property can be inverted). -/
inductive ObjectPropertyExpression where
  | ObjectProperty (op : IRI)
  | ObjectInverseOf (op : IRI)
  deriving DecidableEq, Repr

/-- §6.2 `DataPropertyExpression := DataProperty`. -/
abbrev DataPropertyExpression := IRI

/-- The object property occurring in an object property expression. -/
def ObjectPropertyExpression.property : ObjectPropertyExpression → IRI
  | .ObjectProperty p => p
  | .ObjectInverseOf p => p

/-! ## Section 7 Data ranges -/

/-- §7 `DataRange := Datatype | DataIntersectionOf | DataUnionOf | DataComplementOf | DataOneOf
| DatatypeRestriction`. `DatatypeRestriction` carries the list of (constrainingFacet,
restrictionValue) pairs of
`'DatatypeRestriction' '(' Datatype constrainingFacet restrictionValue { ... } ')'`. -/
inductive DataRange where
  | Datatype (dt : IRI)
  | DataIntersectionOf (dataRanges : List DataRange)
  | DataUnionOf (dataRanges : List DataRange)
  | DataComplementOf (dataRange : DataRange)
  | DataOneOf (literals : List Literal)
  | DatatypeRestriction (dt : IRI) (restrictions : List (IRI × Literal))
  deriving Repr

mutual
/-- Decidable (structural) equality of data ranges. -/
def DataRange.decEq : (a b : DataRange) → Decidable (a = b)
  | .Datatype x0, .Datatype y0 =>
      decCtor1 (_root_.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .DataIntersectionOf x0, .DataIntersectionOf y0 =>
      decCtor1 (DataRange.decEqL x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .DataUnionOf x0, .DataUnionOf y0 =>
      decCtor1 (DataRange.decEqL x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .DataComplementOf x0, .DataComplementOf y0 =>
      decCtor1 (DataRange.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .DataOneOf x0, .DataOneOf y0 =>
      decCtor1 (_root_.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .DatatypeRestriction x0 x1, .DatatypeRestriction y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (_root_.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .Datatype _, .DataIntersectionOf _
  | .Datatype _, .DataUnionOf _
  | .Datatype _, .DataComplementOf _
  | .Datatype _, .DataOneOf _
  | .Datatype _, .DatatypeRestriction _ _ => isFalse (by intro e; cases e)
  | .DataIntersectionOf _, .Datatype _
  | .DataIntersectionOf _, .DataUnionOf _
  | .DataIntersectionOf _, .DataComplementOf _
  | .DataIntersectionOf _, .DataOneOf _
  | .DataIntersectionOf _, .DatatypeRestriction _ _ => isFalse (by intro e; cases e)
  | .DataUnionOf _, .Datatype _
  | .DataUnionOf _, .DataIntersectionOf _
  | .DataUnionOf _, .DataComplementOf _
  | .DataUnionOf _, .DataOneOf _
  | .DataUnionOf _, .DatatypeRestriction _ _ => isFalse (by intro e; cases e)
  | .DataComplementOf _, .Datatype _
  | .DataComplementOf _, .DataIntersectionOf _
  | .DataComplementOf _, .DataUnionOf _
  | .DataComplementOf _, .DataOneOf _
  | .DataComplementOf _, .DatatypeRestriction _ _ => isFalse (by intro e; cases e)
  | .DataOneOf _, .Datatype _
  | .DataOneOf _, .DataIntersectionOf _
  | .DataOneOf _, .DataUnionOf _
  | .DataOneOf _, .DataComplementOf _
  | .DataOneOf _, .DatatypeRestriction _ _ => isFalse (by intro e; cases e)
  | .DatatypeRestriction _ _, .Datatype _
  | .DatatypeRestriction _ _, .DataIntersectionOf _
  | .DatatypeRestriction _ _, .DataUnionOf _
  | .DatatypeRestriction _ _, .DataComplementOf _
  | .DatatypeRestriction _ _, .DataOneOf _ => isFalse (by intro e; cases e)
termination_by structural x => x
/-- List version of `DataRange.decEq`. -/
def DataRange.decEqL : (a b : List DataRange) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: l, b :: m => decCtor2 (DataRange.decEq a b) (DataRange.decEqL l m)
      (by intro h1 h2; subst h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
termination_by structural x => x
end

instance : DecidableEq DataRange := DataRange.decEq

/-! ## Section 8 Class expressions -/

/-- §8 `ClassExpression := Class | ObjectIntersectionOf | ObjectUnionOf | ObjectComplementOf |
ObjectOneOf | ObjectSomeValuesFrom | ObjectAllValuesFrom | ObjectHasValue | ObjectHasSelf |
ObjectMinCardinality | ObjectMaxCardinality | ObjectExactCardinality | DataSomeValuesFrom |
DataAllValuesFrom | DataHasValue | DataMinCardinality | DataMaxCardinality |
DataExactCardinality`. Optional arguments `[ ClassExpression ]`, `[ DataRange ]` are `Option`. -/
inductive ClassExpression where
  | Class (c : IRI)
  | ObjectIntersectionOf (classExpressions : List ClassExpression)
  | ObjectUnionOf (classExpressions : List ClassExpression)
  | ObjectComplementOf (classExpression : ClassExpression)
  | ObjectOneOf (individuals : List Individual)
  | ObjectSomeValuesFrom (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectAllValuesFrom (ope : ObjectPropertyExpression) (ce : ClassExpression)
  | ObjectHasValue (ope : ObjectPropertyExpression) (individual : Individual)
  | ObjectHasSelf (ope : ObjectPropertyExpression)
  | ObjectMinCardinality (n : Nat) (ope : ObjectPropertyExpression) (ce : Option ClassExpression)
  | ObjectMaxCardinality (n : Nat) (ope : ObjectPropertyExpression) (ce : Option ClassExpression)
  | ObjectExactCardinality (n : Nat) (ope : ObjectPropertyExpression) (ce : Option ClassExpression)
  | DataSomeValuesFrom (dpes : List IRI) (dr : DataRange)
  | DataAllValuesFrom (dpes : List IRI) (dr : DataRange)
  | DataHasValue (dpe : IRI) (lt : Literal)
  | DataMinCardinality (n : Nat) (dpe : IRI) (dr : Option DataRange)
  | DataMaxCardinality (n : Nat) (dpe : IRI) (dr : Option DataRange)
  | DataExactCardinality (n : Nat) (dpe : IRI) (dr : Option DataRange)
  deriving Repr

mutual
/-- Decidable (structural) equality of class expressions. -/
def ClassExpression.decEq : (a b : ClassExpression) → Decidable (a = b)
  | .Class x0, .Class y0 =>
      decCtor1 (_root_.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .ObjectIntersectionOf x0, .ObjectIntersectionOf y0 =>
      decCtor1 (ClassExpression.decEqL x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .ObjectUnionOf x0, .ObjectUnionOf y0 =>
      decCtor1 (ClassExpression.decEqL x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .ObjectComplementOf x0, .ObjectComplementOf y0 =>
      decCtor1 (ClassExpression.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .ObjectOneOf x0, .ObjectOneOf y0 =>
      decCtor1 (_root_.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .ObjectSomeValuesFrom x0 x1, .ObjectSomeValuesFrom y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (ClassExpression.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .ObjectAllValuesFrom x0 x1, .ObjectAllValuesFrom y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (ClassExpression.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .ObjectHasValue x0 x1, .ObjectHasValue y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (_root_.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .ObjectHasSelf x0, .ObjectHasSelf y0 =>
      decCtor1 (_root_.decEq x0 y0)
        (by intro h0; subst h0; rfl) (by intro e; cases e; exact rfl)
  | .ObjectMinCardinality x0 x1 x2, .ObjectMinCardinality y0 y1 y2 =>
      decCtor3 (_root_.decEq x0 y0) (_root_.decEq x1 y1) (ClassExpression.decEqO x2 y2)
        (by intro h0 h1 h2; subst h0 h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
  | .ObjectMaxCardinality x0 x1 x2, .ObjectMaxCardinality y0 y1 y2 =>
      decCtor3 (_root_.decEq x0 y0) (_root_.decEq x1 y1) (ClassExpression.decEqO x2 y2)
        (by intro h0 h1 h2; subst h0 h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
  | .ObjectExactCardinality x0 x1 x2, .ObjectExactCardinality y0 y1 y2 =>
      decCtor3 (_root_.decEq x0 y0) (_root_.decEq x1 y1) (ClassExpression.decEqO x2 y2)
        (by intro h0 h1 h2; subst h0 h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
  | .DataSomeValuesFrom x0 x1, .DataSomeValuesFrom y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (_root_.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .DataAllValuesFrom x0 x1, .DataAllValuesFrom y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (_root_.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .DataHasValue x0 x1, .DataHasValue y0 y1 =>
      decCtor2 (_root_.decEq x0 y0) (_root_.decEq x1 y1)
        (by intro h0 h1; subst h0 h1; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
  | .DataMinCardinality x0 x1 x2, .DataMinCardinality y0 y1 y2 =>
      decCtor3 (_root_.decEq x0 y0) (_root_.decEq x1 y1) (_root_.decEq x2 y2)
        (by intro h0 h1 h2; subst h0 h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
  | .DataMaxCardinality x0 x1 x2, .DataMaxCardinality y0 y1 y2 =>
      decCtor3 (_root_.decEq x0 y0) (_root_.decEq x1 y1) (_root_.decEq x2 y2)
        (by intro h0 h1 h2; subst h0 h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
  | .DataExactCardinality x0 x1 x2, .DataExactCardinality y0 y1 y2 =>
      decCtor3 (_root_.decEq x0 y0) (_root_.decEq x1 y1) (_root_.decEq x2 y2)
        (by intro h0 h1 h2; subst h0 h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
  | .Class _, .ObjectIntersectionOf _
  | .Class _, .ObjectUnionOf _
  | .Class _, .ObjectComplementOf _
  | .Class _, .ObjectOneOf _
  | .Class _, .ObjectSomeValuesFrom _ _
  | .Class _, .ObjectAllValuesFrom _ _
  | .Class _, .ObjectHasValue _ _
  | .Class _, .ObjectHasSelf _
  | .Class _, .ObjectMinCardinality _ _ _
  | .Class _, .ObjectMaxCardinality _ _ _
  | .Class _, .ObjectExactCardinality _ _ _
  | .Class _, .DataSomeValuesFrom _ _
  | .Class _, .DataAllValuesFrom _ _
  | .Class _, .DataHasValue _ _
  | .Class _, .DataMinCardinality _ _ _
  | .Class _, .DataMaxCardinality _ _ _
  | .Class _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectIntersectionOf _, .Class _
  | .ObjectIntersectionOf _, .ObjectUnionOf _
  | .ObjectIntersectionOf _, .ObjectComplementOf _
  | .ObjectIntersectionOf _, .ObjectOneOf _
  | .ObjectIntersectionOf _, .ObjectSomeValuesFrom _ _
  | .ObjectIntersectionOf _, .ObjectAllValuesFrom _ _
  | .ObjectIntersectionOf _, .ObjectHasValue _ _
  | .ObjectIntersectionOf _, .ObjectHasSelf _
  | .ObjectIntersectionOf _, .ObjectMinCardinality _ _ _
  | .ObjectIntersectionOf _, .ObjectMaxCardinality _ _ _
  | .ObjectIntersectionOf _, .ObjectExactCardinality _ _ _
  | .ObjectIntersectionOf _, .DataSomeValuesFrom _ _
  | .ObjectIntersectionOf _, .DataAllValuesFrom _ _
  | .ObjectIntersectionOf _, .DataHasValue _ _
  | .ObjectIntersectionOf _, .DataMinCardinality _ _ _
  | .ObjectIntersectionOf _, .DataMaxCardinality _ _ _
  | .ObjectIntersectionOf _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectUnionOf _, .Class _
  | .ObjectUnionOf _, .ObjectIntersectionOf _
  | .ObjectUnionOf _, .ObjectComplementOf _
  | .ObjectUnionOf _, .ObjectOneOf _
  | .ObjectUnionOf _, .ObjectSomeValuesFrom _ _
  | .ObjectUnionOf _, .ObjectAllValuesFrom _ _
  | .ObjectUnionOf _, .ObjectHasValue _ _
  | .ObjectUnionOf _, .ObjectHasSelf _
  | .ObjectUnionOf _, .ObjectMinCardinality _ _ _
  | .ObjectUnionOf _, .ObjectMaxCardinality _ _ _
  | .ObjectUnionOf _, .ObjectExactCardinality _ _ _
  | .ObjectUnionOf _, .DataSomeValuesFrom _ _
  | .ObjectUnionOf _, .DataAllValuesFrom _ _
  | .ObjectUnionOf _, .DataHasValue _ _
  | .ObjectUnionOf _, .DataMinCardinality _ _ _
  | .ObjectUnionOf _, .DataMaxCardinality _ _ _
  | .ObjectUnionOf _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectComplementOf _, .Class _
  | .ObjectComplementOf _, .ObjectIntersectionOf _
  | .ObjectComplementOf _, .ObjectUnionOf _
  | .ObjectComplementOf _, .ObjectOneOf _
  | .ObjectComplementOf _, .ObjectSomeValuesFrom _ _
  | .ObjectComplementOf _, .ObjectAllValuesFrom _ _
  | .ObjectComplementOf _, .ObjectHasValue _ _
  | .ObjectComplementOf _, .ObjectHasSelf _
  | .ObjectComplementOf _, .ObjectMinCardinality _ _ _
  | .ObjectComplementOf _, .ObjectMaxCardinality _ _ _
  | .ObjectComplementOf _, .ObjectExactCardinality _ _ _
  | .ObjectComplementOf _, .DataSomeValuesFrom _ _
  | .ObjectComplementOf _, .DataAllValuesFrom _ _
  | .ObjectComplementOf _, .DataHasValue _ _
  | .ObjectComplementOf _, .DataMinCardinality _ _ _
  | .ObjectComplementOf _, .DataMaxCardinality _ _ _
  | .ObjectComplementOf _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectOneOf _, .Class _
  | .ObjectOneOf _, .ObjectIntersectionOf _
  | .ObjectOneOf _, .ObjectUnionOf _
  | .ObjectOneOf _, .ObjectComplementOf _
  | .ObjectOneOf _, .ObjectSomeValuesFrom _ _
  | .ObjectOneOf _, .ObjectAllValuesFrom _ _
  | .ObjectOneOf _, .ObjectHasValue _ _
  | .ObjectOneOf _, .ObjectHasSelf _
  | .ObjectOneOf _, .ObjectMinCardinality _ _ _
  | .ObjectOneOf _, .ObjectMaxCardinality _ _ _
  | .ObjectOneOf _, .ObjectExactCardinality _ _ _
  | .ObjectOneOf _, .DataSomeValuesFrom _ _
  | .ObjectOneOf _, .DataAllValuesFrom _ _
  | .ObjectOneOf _, .DataHasValue _ _
  | .ObjectOneOf _, .DataMinCardinality _ _ _
  | .ObjectOneOf _, .DataMaxCardinality _ _ _
  | .ObjectOneOf _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectSomeValuesFrom _ _, .Class _
  | .ObjectSomeValuesFrom _ _, .ObjectIntersectionOf _
  | .ObjectSomeValuesFrom _ _, .ObjectUnionOf _
  | .ObjectSomeValuesFrom _ _, .ObjectComplementOf _
  | .ObjectSomeValuesFrom _ _, .ObjectOneOf _
  | .ObjectSomeValuesFrom _ _, .ObjectAllValuesFrom _ _
  | .ObjectSomeValuesFrom _ _, .ObjectHasValue _ _
  | .ObjectSomeValuesFrom _ _, .ObjectHasSelf _
  | .ObjectSomeValuesFrom _ _, .ObjectMinCardinality _ _ _
  | .ObjectSomeValuesFrom _ _, .ObjectMaxCardinality _ _ _
  | .ObjectSomeValuesFrom _ _, .ObjectExactCardinality _ _ _
  | .ObjectSomeValuesFrom _ _, .DataSomeValuesFrom _ _
  | .ObjectSomeValuesFrom _ _, .DataAllValuesFrom _ _
  | .ObjectSomeValuesFrom _ _, .DataHasValue _ _
  | .ObjectSomeValuesFrom _ _, .DataMinCardinality _ _ _
  | .ObjectSomeValuesFrom _ _, .DataMaxCardinality _ _ _
  | .ObjectSomeValuesFrom _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectAllValuesFrom _ _, .Class _
  | .ObjectAllValuesFrom _ _, .ObjectIntersectionOf _
  | .ObjectAllValuesFrom _ _, .ObjectUnionOf _
  | .ObjectAllValuesFrom _ _, .ObjectComplementOf _
  | .ObjectAllValuesFrom _ _, .ObjectOneOf _
  | .ObjectAllValuesFrom _ _, .ObjectSomeValuesFrom _ _
  | .ObjectAllValuesFrom _ _, .ObjectHasValue _ _
  | .ObjectAllValuesFrom _ _, .ObjectHasSelf _
  | .ObjectAllValuesFrom _ _, .ObjectMinCardinality _ _ _
  | .ObjectAllValuesFrom _ _, .ObjectMaxCardinality _ _ _
  | .ObjectAllValuesFrom _ _, .ObjectExactCardinality _ _ _
  | .ObjectAllValuesFrom _ _, .DataSomeValuesFrom _ _
  | .ObjectAllValuesFrom _ _, .DataAllValuesFrom _ _
  | .ObjectAllValuesFrom _ _, .DataHasValue _ _
  | .ObjectAllValuesFrom _ _, .DataMinCardinality _ _ _
  | .ObjectAllValuesFrom _ _, .DataMaxCardinality _ _ _
  | .ObjectAllValuesFrom _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectHasValue _ _, .Class _
  | .ObjectHasValue _ _, .ObjectIntersectionOf _
  | .ObjectHasValue _ _, .ObjectUnionOf _
  | .ObjectHasValue _ _, .ObjectComplementOf _
  | .ObjectHasValue _ _, .ObjectOneOf _
  | .ObjectHasValue _ _, .ObjectSomeValuesFrom _ _
  | .ObjectHasValue _ _, .ObjectAllValuesFrom _ _
  | .ObjectHasValue _ _, .ObjectHasSelf _
  | .ObjectHasValue _ _, .ObjectMinCardinality _ _ _
  | .ObjectHasValue _ _, .ObjectMaxCardinality _ _ _
  | .ObjectHasValue _ _, .ObjectExactCardinality _ _ _
  | .ObjectHasValue _ _, .DataSomeValuesFrom _ _
  | .ObjectHasValue _ _, .DataAllValuesFrom _ _
  | .ObjectHasValue _ _, .DataHasValue _ _
  | .ObjectHasValue _ _, .DataMinCardinality _ _ _
  | .ObjectHasValue _ _, .DataMaxCardinality _ _ _
  | .ObjectHasValue _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectHasSelf _, .Class _
  | .ObjectHasSelf _, .ObjectIntersectionOf _
  | .ObjectHasSelf _, .ObjectUnionOf _
  | .ObjectHasSelf _, .ObjectComplementOf _
  | .ObjectHasSelf _, .ObjectOneOf _
  | .ObjectHasSelf _, .ObjectSomeValuesFrom _ _
  | .ObjectHasSelf _, .ObjectAllValuesFrom _ _
  | .ObjectHasSelf _, .ObjectHasValue _ _
  | .ObjectHasSelf _, .ObjectMinCardinality _ _ _
  | .ObjectHasSelf _, .ObjectMaxCardinality _ _ _
  | .ObjectHasSelf _, .ObjectExactCardinality _ _ _
  | .ObjectHasSelf _, .DataSomeValuesFrom _ _
  | .ObjectHasSelf _, .DataAllValuesFrom _ _
  | .ObjectHasSelf _, .DataHasValue _ _
  | .ObjectHasSelf _, .DataMinCardinality _ _ _
  | .ObjectHasSelf _, .DataMaxCardinality _ _ _
  | .ObjectHasSelf _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectMinCardinality _ _ _, .Class _
  | .ObjectMinCardinality _ _ _, .ObjectIntersectionOf _
  | .ObjectMinCardinality _ _ _, .ObjectUnionOf _
  | .ObjectMinCardinality _ _ _, .ObjectComplementOf _
  | .ObjectMinCardinality _ _ _, .ObjectOneOf _
  | .ObjectMinCardinality _ _ _, .ObjectSomeValuesFrom _ _
  | .ObjectMinCardinality _ _ _, .ObjectAllValuesFrom _ _
  | .ObjectMinCardinality _ _ _, .ObjectHasValue _ _
  | .ObjectMinCardinality _ _ _, .ObjectHasSelf _
  | .ObjectMinCardinality _ _ _, .ObjectMaxCardinality _ _ _
  | .ObjectMinCardinality _ _ _, .ObjectExactCardinality _ _ _
  | .ObjectMinCardinality _ _ _, .DataSomeValuesFrom _ _
  | .ObjectMinCardinality _ _ _, .DataAllValuesFrom _ _
  | .ObjectMinCardinality _ _ _, .DataHasValue _ _
  | .ObjectMinCardinality _ _ _, .DataMinCardinality _ _ _
  | .ObjectMinCardinality _ _ _, .DataMaxCardinality _ _ _
  | .ObjectMinCardinality _ _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectMaxCardinality _ _ _, .Class _
  | .ObjectMaxCardinality _ _ _, .ObjectIntersectionOf _
  | .ObjectMaxCardinality _ _ _, .ObjectUnionOf _
  | .ObjectMaxCardinality _ _ _, .ObjectComplementOf _
  | .ObjectMaxCardinality _ _ _, .ObjectOneOf _
  | .ObjectMaxCardinality _ _ _, .ObjectSomeValuesFrom _ _
  | .ObjectMaxCardinality _ _ _, .ObjectAllValuesFrom _ _
  | .ObjectMaxCardinality _ _ _, .ObjectHasValue _ _
  | .ObjectMaxCardinality _ _ _, .ObjectHasSelf _
  | .ObjectMaxCardinality _ _ _, .ObjectMinCardinality _ _ _
  | .ObjectMaxCardinality _ _ _, .ObjectExactCardinality _ _ _
  | .ObjectMaxCardinality _ _ _, .DataSomeValuesFrom _ _
  | .ObjectMaxCardinality _ _ _, .DataAllValuesFrom _ _
  | .ObjectMaxCardinality _ _ _, .DataHasValue _ _
  | .ObjectMaxCardinality _ _ _, .DataMinCardinality _ _ _
  | .ObjectMaxCardinality _ _ _, .DataMaxCardinality _ _ _
  | .ObjectMaxCardinality _ _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .ObjectExactCardinality _ _ _, .Class _
  | .ObjectExactCardinality _ _ _, .ObjectIntersectionOf _
  | .ObjectExactCardinality _ _ _, .ObjectUnionOf _
  | .ObjectExactCardinality _ _ _, .ObjectComplementOf _
  | .ObjectExactCardinality _ _ _, .ObjectOneOf _
  | .ObjectExactCardinality _ _ _, .ObjectSomeValuesFrom _ _
  | .ObjectExactCardinality _ _ _, .ObjectAllValuesFrom _ _
  | .ObjectExactCardinality _ _ _, .ObjectHasValue _ _
  | .ObjectExactCardinality _ _ _, .ObjectHasSelf _
  | .ObjectExactCardinality _ _ _, .ObjectMinCardinality _ _ _
  | .ObjectExactCardinality _ _ _, .ObjectMaxCardinality _ _ _
  | .ObjectExactCardinality _ _ _, .DataSomeValuesFrom _ _
  | .ObjectExactCardinality _ _ _, .DataAllValuesFrom _ _
  | .ObjectExactCardinality _ _ _, .DataHasValue _ _
  | .ObjectExactCardinality _ _ _, .DataMinCardinality _ _ _
  | .ObjectExactCardinality _ _ _, .DataMaxCardinality _ _ _
  | .ObjectExactCardinality _ _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .DataSomeValuesFrom _ _, .Class _
  | .DataSomeValuesFrom _ _, .ObjectIntersectionOf _
  | .DataSomeValuesFrom _ _, .ObjectUnionOf _
  | .DataSomeValuesFrom _ _, .ObjectComplementOf _
  | .DataSomeValuesFrom _ _, .ObjectOneOf _
  | .DataSomeValuesFrom _ _, .ObjectSomeValuesFrom _ _
  | .DataSomeValuesFrom _ _, .ObjectAllValuesFrom _ _
  | .DataSomeValuesFrom _ _, .ObjectHasValue _ _
  | .DataSomeValuesFrom _ _, .ObjectHasSelf _
  | .DataSomeValuesFrom _ _, .ObjectMinCardinality _ _ _
  | .DataSomeValuesFrom _ _, .ObjectMaxCardinality _ _ _
  | .DataSomeValuesFrom _ _, .ObjectExactCardinality _ _ _
  | .DataSomeValuesFrom _ _, .DataAllValuesFrom _ _
  | .DataSomeValuesFrom _ _, .DataHasValue _ _
  | .DataSomeValuesFrom _ _, .DataMinCardinality _ _ _
  | .DataSomeValuesFrom _ _, .DataMaxCardinality _ _ _
  | .DataSomeValuesFrom _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .DataAllValuesFrom _ _, .Class _
  | .DataAllValuesFrom _ _, .ObjectIntersectionOf _
  | .DataAllValuesFrom _ _, .ObjectUnionOf _
  | .DataAllValuesFrom _ _, .ObjectComplementOf _
  | .DataAllValuesFrom _ _, .ObjectOneOf _
  | .DataAllValuesFrom _ _, .ObjectSomeValuesFrom _ _
  | .DataAllValuesFrom _ _, .ObjectAllValuesFrom _ _
  | .DataAllValuesFrom _ _, .ObjectHasValue _ _
  | .DataAllValuesFrom _ _, .ObjectHasSelf _
  | .DataAllValuesFrom _ _, .ObjectMinCardinality _ _ _
  | .DataAllValuesFrom _ _, .ObjectMaxCardinality _ _ _
  | .DataAllValuesFrom _ _, .ObjectExactCardinality _ _ _
  | .DataAllValuesFrom _ _, .DataSomeValuesFrom _ _
  | .DataAllValuesFrom _ _, .DataHasValue _ _
  | .DataAllValuesFrom _ _, .DataMinCardinality _ _ _
  | .DataAllValuesFrom _ _, .DataMaxCardinality _ _ _
  | .DataAllValuesFrom _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .DataHasValue _ _, .Class _
  | .DataHasValue _ _, .ObjectIntersectionOf _
  | .DataHasValue _ _, .ObjectUnionOf _
  | .DataHasValue _ _, .ObjectComplementOf _
  | .DataHasValue _ _, .ObjectOneOf _
  | .DataHasValue _ _, .ObjectSomeValuesFrom _ _
  | .DataHasValue _ _, .ObjectAllValuesFrom _ _
  | .DataHasValue _ _, .ObjectHasValue _ _
  | .DataHasValue _ _, .ObjectHasSelf _
  | .DataHasValue _ _, .ObjectMinCardinality _ _ _
  | .DataHasValue _ _, .ObjectMaxCardinality _ _ _
  | .DataHasValue _ _, .ObjectExactCardinality _ _ _
  | .DataHasValue _ _, .DataSomeValuesFrom _ _
  | .DataHasValue _ _, .DataAllValuesFrom _ _
  | .DataHasValue _ _, .DataMinCardinality _ _ _
  | .DataHasValue _ _, .DataMaxCardinality _ _ _
  | .DataHasValue _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .DataMinCardinality _ _ _, .Class _
  | .DataMinCardinality _ _ _, .ObjectIntersectionOf _
  | .DataMinCardinality _ _ _, .ObjectUnionOf _
  | .DataMinCardinality _ _ _, .ObjectComplementOf _
  | .DataMinCardinality _ _ _, .ObjectOneOf _
  | .DataMinCardinality _ _ _, .ObjectSomeValuesFrom _ _
  | .DataMinCardinality _ _ _, .ObjectAllValuesFrom _ _
  | .DataMinCardinality _ _ _, .ObjectHasValue _ _
  | .DataMinCardinality _ _ _, .ObjectHasSelf _
  | .DataMinCardinality _ _ _, .ObjectMinCardinality _ _ _
  | .DataMinCardinality _ _ _, .ObjectMaxCardinality _ _ _
  | .DataMinCardinality _ _ _, .ObjectExactCardinality _ _ _
  | .DataMinCardinality _ _ _, .DataSomeValuesFrom _ _
  | .DataMinCardinality _ _ _, .DataAllValuesFrom _ _
  | .DataMinCardinality _ _ _, .DataHasValue _ _
  | .DataMinCardinality _ _ _, .DataMaxCardinality _ _ _
  | .DataMinCardinality _ _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .DataMaxCardinality _ _ _, .Class _
  | .DataMaxCardinality _ _ _, .ObjectIntersectionOf _
  | .DataMaxCardinality _ _ _, .ObjectUnionOf _
  | .DataMaxCardinality _ _ _, .ObjectComplementOf _
  | .DataMaxCardinality _ _ _, .ObjectOneOf _
  | .DataMaxCardinality _ _ _, .ObjectSomeValuesFrom _ _
  | .DataMaxCardinality _ _ _, .ObjectAllValuesFrom _ _
  | .DataMaxCardinality _ _ _, .ObjectHasValue _ _
  | .DataMaxCardinality _ _ _, .ObjectHasSelf _
  | .DataMaxCardinality _ _ _, .ObjectMinCardinality _ _ _
  | .DataMaxCardinality _ _ _, .ObjectMaxCardinality _ _ _
  | .DataMaxCardinality _ _ _, .ObjectExactCardinality _ _ _
  | .DataMaxCardinality _ _ _, .DataSomeValuesFrom _ _
  | .DataMaxCardinality _ _ _, .DataAllValuesFrom _ _
  | .DataMaxCardinality _ _ _, .DataHasValue _ _
  | .DataMaxCardinality _ _ _, .DataMinCardinality _ _ _
  | .DataMaxCardinality _ _ _, .DataExactCardinality _ _ _ => isFalse (by intro e; cases e)
  | .DataExactCardinality _ _ _, .Class _
  | .DataExactCardinality _ _ _, .ObjectIntersectionOf _
  | .DataExactCardinality _ _ _, .ObjectUnionOf _
  | .DataExactCardinality _ _ _, .ObjectComplementOf _
  | .DataExactCardinality _ _ _, .ObjectOneOf _
  | .DataExactCardinality _ _ _, .ObjectSomeValuesFrom _ _
  | .DataExactCardinality _ _ _, .ObjectAllValuesFrom _ _
  | .DataExactCardinality _ _ _, .ObjectHasValue _ _
  | .DataExactCardinality _ _ _, .ObjectHasSelf _
  | .DataExactCardinality _ _ _, .ObjectMinCardinality _ _ _
  | .DataExactCardinality _ _ _, .ObjectMaxCardinality _ _ _
  | .DataExactCardinality _ _ _, .ObjectExactCardinality _ _ _
  | .DataExactCardinality _ _ _, .DataSomeValuesFrom _ _
  | .DataExactCardinality _ _ _, .DataAllValuesFrom _ _
  | .DataExactCardinality _ _ _, .DataHasValue _ _
  | .DataExactCardinality _ _ _, .DataMinCardinality _ _ _
  | .DataExactCardinality _ _ _, .DataMaxCardinality _ _ _ => isFalse (by intro e; cases e)
termination_by structural x => x
/-- List version of `ClassExpression.decEq`. -/
def ClassExpression.decEqL : (a b : List ClassExpression) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: l, b :: m => decCtor2 (ClassExpression.decEq a b) (ClassExpression.decEqL l m)
      (by intro h1 h2; subst h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
termination_by structural x => x
/-- Option version of `ClassExpression.decEq`. -/
def ClassExpression.decEqO : (a b : Option ClassExpression) → Decidable (a = b)
  | none, none => isTrue rfl
  | none, some _ => isFalse (by intro e; cases e)
  | some _, none => isFalse (by intro e; cases e)
  | some a, some b => decCtor1 (ClassExpression.decEq a b)
      (by intro h; subst h; rfl) (by intro e; cases e; rfl)
termination_by structural x => x
end

instance : DecidableEq ClassExpression := ClassExpression.decEq

/-! ## Section 10 Annotations -/

/-- §10.1 `AnnotationValue := AnonymousIndividual | IRI | Literal`. -/
inductive AnnotationValue where
  | anonymous (nodeID : String)
  | iri (i : IRI)
  | literal (lt : Literal)
  deriving DecidableEq, Repr

/-- §10.2.1 `AnnotationSubject := IRI | AnonymousIndividual`. -/
inductive AnnotationSubject where
  | iri (i : IRI)
  | anonymous (nodeID : String)
  deriving DecidableEq, Repr

/-- §10.1 `Annotation := 'Annotation' '(' annotationAnnotations AnnotationProperty
AnnotationValue ')'`, `annotationAnnotations := { Annotation }`. -/
inductive Annotation where
  | mk (annotationAnnotations : List Annotation) (property : IRI) (value : AnnotationValue)
  deriving Repr

mutual
/-- Decidable (structural) equality of annotations. -/
def Annotation.decEq : (a b : Annotation) → Decidable (a = b)
  | .mk l p v, .mk l' p' v' => decCtor3 (Annotation.decEqL l l') (_root_.decEq p p')
      (_root_.decEq v v') (by intro h1 h2 h3; subst h1 h2 h3; rfl)
      (by intro e; cases e; exact ⟨rfl, rfl, rfl⟩)
termination_by structural x => x
/-- List version of `Annotation.decEq`. -/
def Annotation.decEqL : (a b : List Annotation) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: l, b :: m => decCtor2 (Annotation.decEq a b) (Annotation.decEqL l m)
      (by intro h1 h2; subst h1 h2; rfl) (by intro e; cases e; exact ⟨rfl, rfl⟩)
termination_by structural x => x
end

instance : DecidableEq Annotation := Annotation.decEq

/-! ## Section 9 Axioms -/

/-- §9.2.1 `subObjectPropertyExpression := ObjectPropertyExpression | propertyExpressionChain`,
`propertyExpressionChain := 'ObjectPropertyChain' '(' ObjectPropertyExpression
ObjectPropertyExpression { ObjectPropertyExpression } ')'` (ordered, nonunique). -/
inductive SubObjectPropertyExpression where
  | ope (e : ObjectPropertyExpression)
  | ObjectPropertyChain (chain : List ObjectPropertyExpression)
  deriving DecidableEq, Repr

/-- §9 `Axiom := Declaration | ClassAxiom | ObjectPropertyAxiom | DataPropertyAxiom |
DatatypeDefinition | HasKey | Assertion | AnnotationAxiom`, flattened to the 37 concrete axiom
productions of the grammar (§5.8, §9.1–§9.6, §10.2). The first field of every constructor is
`axiomAnnotations := { Annotation }`. -/
inductive Axiom where
  /-- §5.8 `'Declaration' '(' axiomAnnotations Entity ')'` -/
  | Declaration (anns : List Annotation) (entity : Entity)
  /-- §9.1.1 -/
  | SubClassOf (anns : List Annotation) (sub sup : ClassExpression)
  /-- §9.1.2 -/
  | EquivalentClasses (anns : List Annotation) (ces : List ClassExpression)
  /-- §9.1.3 -/
  | DisjointClasses (anns : List Annotation) (ces : List ClassExpression)
  /-- §9.1.4 `'DisjointUnion' '(' axiomAnnotations Class disjointClassExpressions ')'` -/
  | DisjointUnion (anns : List Annotation) (c : IRI) (ces : List ClassExpression)
  /-- §9.2.1 -/
  | SubObjectPropertyOf (anns : List Annotation) (sub : SubObjectPropertyExpression)
      (sup : ObjectPropertyExpression)
  /-- §9.2.2 -/
  | EquivalentObjectProperties (anns : List Annotation) (opes : List ObjectPropertyExpression)
  /-- §9.2.3 -/
  | DisjointObjectProperties (anns : List Annotation) (opes : List ObjectPropertyExpression)
  /-- §9.2.4 -/
  | InverseObjectProperties (anns : List Annotation) (ope1 ope2 : ObjectPropertyExpression)
  /-- §9.2.5 -/
  | ObjectPropertyDomain (anns : List Annotation) (ope : ObjectPropertyExpression)
      (ce : ClassExpression)
  /-- §9.2.6 -/
  | ObjectPropertyRange (anns : List Annotation) (ope : ObjectPropertyExpression)
      (ce : ClassExpression)
  /-- §9.2.7 -/
  | FunctionalObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.2.8 -/
  | InverseFunctionalObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.2.9 -/
  | ReflexiveObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.2.10 -/
  | IrreflexiveObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.2.11 -/
  | SymmetricObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.2.12 -/
  | AsymmetricObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.2.13 -/
  | TransitiveObjectProperty (anns : List Annotation) (ope : ObjectPropertyExpression)
  /-- §9.3.1 -/
  | SubDataPropertyOf (anns : List Annotation) (sub sup : IRI)
  /-- §9.3.2 -/
  | EquivalentDataProperties (anns : List Annotation) (dpes : List IRI)
  /-- §9.3.3 -/
  | DisjointDataProperties (anns : List Annotation) (dpes : List IRI)
  /-- §9.3.4 -/
  | DataPropertyDomain (anns : List Annotation) (dpe : IRI) (ce : ClassExpression)
  /-- §9.3.5 -/
  | DataPropertyRange (anns : List Annotation) (dpe : IRI) (dr : DataRange)
  /-- §9.3.6 -/
  | FunctionalDataProperty (anns : List Annotation) (dpe : IRI)
  /-- §9.4 -/
  | DatatypeDefinition (anns : List Annotation) (dt : IRI) (dr : DataRange)
  /-- §9.5 `'HasKey' '(' axiomAnnotations ClassExpression '(' { ObjectPropertyExpression } ')'
  '(' { DataPropertyExpression } ')' ')'` -/
  | HasKey (anns : List Annotation) (ce : ClassExpression) (opes : List ObjectPropertyExpression)
      (dpes : List IRI)
  /-- §9.6.1 -/
  | SameIndividual (anns : List Annotation) (inds : List Individual)
  /-- §9.6.2 -/
  | DifferentIndividuals (anns : List Annotation) (inds : List Individual)
  /-- §9.6.3 -/
  | ClassAssertion (anns : List Annotation) (ce : ClassExpression) (a : Individual)
  /-- §9.6.4 -/
  | ObjectPropertyAssertion (anns : List Annotation) (ope : ObjectPropertyExpression)
      (source target : Individual)
  /-- §9.6.5 -/
  | NegativeObjectPropertyAssertion (anns : List Annotation) (ope : ObjectPropertyExpression)
      (source target : Individual)
  /-- §9.6.6 -/
  | DataPropertyAssertion (anns : List Annotation) (dpe : IRI) (source : Individual)
      (target : Literal)
  /-- §9.6.7 -/
  | NegativeDataPropertyAssertion (anns : List Annotation) (dpe : IRI) (source : Individual)
      (target : Literal)
  /-- §10.2.1 -/
  | AnnotationAssertion (anns : List Annotation) (ap : IRI) (subject : AnnotationSubject)
      (value : AnnotationValue)
  /-- §10.2.2 -/
  | SubAnnotationPropertyOf (anns : List Annotation) (sub sup : IRI)
  /-- §10.2.3 -/
  | AnnotationPropertyDomain (anns : List Annotation) (ap : IRI) (u : IRI)
  /-- §10.2.4 -/
  | AnnotationPropertyRange (anns : List Annotation) (ap : IRI) (u : IRI)
  deriving DecidableEq, Repr

/-- The grammar's axiom categories (§9 `Axiom := ...`, §9.1 `ClassAxiom`, §9.2
`ObjectPropertyAxiom`, §9.3 `DataPropertyAxiom`, §9.6 `Assertion`, §10.2 `AnnotationAxiom`). -/
inductive AxiomCategory where
  | Declaration | ClassAxiom | ObjectPropertyAxiom | DataPropertyAxiom | DatatypeDefinition
  | HasKey | Assertion | AnnotationAxiom
  deriving DecidableEq, Repr

/-- Category of an axiom, per the grammar of §9. -/
def Axiom.category : Axiom → AxiomCategory
  | .Declaration .. => .Declaration
  | .SubClassOf .. | .EquivalentClasses .. | .DisjointClasses .. | .DisjointUnion .. => .ClassAxiom
  | .SubObjectPropertyOf .. | .EquivalentObjectProperties .. | .DisjointObjectProperties ..
  | .InverseObjectProperties .. | .ObjectPropertyDomain .. | .ObjectPropertyRange ..
  | .FunctionalObjectProperty .. | .InverseFunctionalObjectProperty ..
  | .ReflexiveObjectProperty .. | .IrreflexiveObjectProperty .. | .SymmetricObjectProperty ..
  | .AsymmetricObjectProperty .. | .TransitiveObjectProperty .. => .ObjectPropertyAxiom
  | .SubDataPropertyOf .. | .EquivalentDataProperties .. | .DisjointDataProperties ..
  | .DataPropertyDomain .. | .DataPropertyRange .. | .FunctionalDataProperty .. =>
      .DataPropertyAxiom
  | .DatatypeDefinition .. => .DatatypeDefinition
  | .HasKey .. => .HasKey
  | .SameIndividual .. | .DifferentIndividuals .. | .ClassAssertion ..
  | .ObjectPropertyAssertion .. | .NegativeObjectPropertyAssertion ..
  | .DataPropertyAssertion .. | .NegativeDataPropertyAssertion .. => .Assertion
  | .AnnotationAssertion .. | .SubAnnotationPropertyOf .. | .AnnotationPropertyDomain ..
  | .AnnotationPropertyRange .. => .AnnotationAxiom

/-- §9 `axiomAnnotations` of an axiom. -/
def Axiom.annotations : Axiom → List Annotation
  | .Declaration a .. | .SubClassOf a .. | .EquivalentClasses a .. | .DisjointClasses a ..
  | .DisjointUnion a .. | .SubObjectPropertyOf a .. | .EquivalentObjectProperties a ..
  | .DisjointObjectProperties a .. | .InverseObjectProperties a .. | .ObjectPropertyDomain a ..
  | .ObjectPropertyRange a .. | .FunctionalObjectProperty a ..
  | .InverseFunctionalObjectProperty a .. | .ReflexiveObjectProperty a ..
  | .IrreflexiveObjectProperty a .. | .SymmetricObjectProperty a ..
  | .AsymmetricObjectProperty a .. | .TransitiveObjectProperty a .. | .SubDataPropertyOf a ..
  | .EquivalentDataProperties a .. | .DisjointDataProperties a .. | .DataPropertyDomain a ..
  | .DataPropertyRange a .. | .FunctionalDataProperty a .. | .DatatypeDefinition a ..
  | .HasKey a .. | .SameIndividual a .. | .DifferentIndividuals a .. | .ClassAssertion a ..
  | .ObjectPropertyAssertion a .. | .NegativeObjectPropertyAssertion a ..
  | .DataPropertyAssertion a .. | .NegativeDataPropertyAssertion a ..
  | .AnnotationAssertion a .. | .SubAnnotationPropertyOf a .. | .AnnotationPropertyDomain a ..
  | .AnnotationPropertyRange a .. => a

/-! ## Section 3 Ontologies -/

/-- §3, Figure 1 and §3.7 `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ]
directlyImportsDocuments ontologyAnnotations axioms ')'`. The derived associations
`directlyImports` and `imports` are functions of a document store (Part 2, `Restrictions`). -/
structure Ontology where
  ontologyIRI : Option IRI
  versionIRI : Option IRI
  directlyImportsDocuments : List IRI
  ontologyAnnotations : List Annotation
  axioms : List Axiom
  deriving DecidableEq, Repr

/-- §3.7 `prefixDeclaration := 'Prefix' '(' prefixName '=' fullIRI ')'` (prefix name includes
the final colon). -/
structure PrefixDeclaration where
  prefixName : String
  iri : IRI
  deriving DecidableEq, Repr

/-- §3.7 `ontologyDocument := { prefixDeclaration } Ontology`. -/
structure OntologyDocument where
  prefixDeclarations : List PrefixDeclaration
  ontology : Ontology
  deriving DecidableEq, Repr

/-! ## Grammar arity constraints (Appendix 13)

The grammar requires at least two arguments in `X X { X }` positions and at least one in
`X { X }` positions; these are not expressed by `List`, so they are checked here. -/

/-- `2 ≤ l.length`, the `X X { X }` pattern. -/
def atLeast2 {α} (l : List α) : Bool := decide (2 ≤ l.length)
/-- `1 ≤ l.length`, the `X { X }` pattern. -/
def atLeast1 {α} (l : List α) : Bool := decide (1 ≤ l.length)

mutual
/-- §7 grammar: `DataIntersectionOf`/`DataUnionOf` take ≥ 2 data ranges, `DataOneOf` ≥ 1
literal, `DatatypeRestriction` ≥ 1 facet pair. -/
def DataRange.grammarOK : DataRange → Bool
  | .Datatype _ => true
  | .DataIntersectionOf l => atLeast2 l && DataRange.grammarOKL l
  | .DataUnionOf l => atLeast2 l && DataRange.grammarOKL l
  | .DataComplementOf d => DataRange.grammarOK d
  | .DataOneOf l => atLeast1 l
  | .DatatypeRestriction _ r => atLeast1 r
termination_by structural x => x
/-- List version. -/
def DataRange.grammarOKL : List DataRange → Bool
  | [] => true
  | d :: l => DataRange.grammarOK d && DataRange.grammarOKL l
termination_by structural x => x
end

/-- Optional data range grammar check. -/
def DataRange.grammarOKO : Option DataRange → Bool
  | none => true
  | some d => d.grammarOK

mutual
/-- §8 grammar: `ObjectIntersectionOf`/`ObjectUnionOf` ≥ 2, `ObjectOneOf` ≥ 1,
`DataSomeValuesFrom`/`DataAllValuesFrom` ≥ 1 data property expression. -/
def ClassExpression.grammarOK : ClassExpression → Bool
  | .Class _ => true
  | .ObjectIntersectionOf l => atLeast2 l && ClassExpression.grammarOKL l
  | .ObjectUnionOf l => atLeast2 l && ClassExpression.grammarOKL l
  | .ObjectComplementOf c => ClassExpression.grammarOK c
  | .ObjectOneOf l => atLeast1 l
  | .ObjectSomeValuesFrom _ c => ClassExpression.grammarOK c
  | .ObjectAllValuesFrom _ c => ClassExpression.grammarOK c
  | .ObjectHasValue _ _ => true
  | .ObjectHasSelf _ => true
  | .ObjectMinCardinality _ _ c => ClassExpression.grammarOKO c
  | .ObjectMaxCardinality _ _ c => ClassExpression.grammarOKO c
  | .ObjectExactCardinality _ _ c => ClassExpression.grammarOKO c
  | .DataSomeValuesFrom ps d => atLeast1 ps && d.grammarOK
  | .DataAllValuesFrom ps d => atLeast1 ps && d.grammarOK
  | .DataHasValue _ _ => true
  | .DataMinCardinality _ _ d => DataRange.grammarOKO d
  | .DataMaxCardinality _ _ d => DataRange.grammarOKO d
  | .DataExactCardinality _ _ d => DataRange.grammarOKO d
termination_by structural x => x
/-- List version. -/
def ClassExpression.grammarOKL : List ClassExpression → Bool
  | [] => true
  | c :: l => ClassExpression.grammarOK c && ClassExpression.grammarOKL l
termination_by structural x => x
/-- Option version. -/
def ClassExpression.grammarOKO : Option ClassExpression → Bool
  | none => true
  | some c => ClassExpression.grammarOK c
termination_by structural x => x
end

/-- §9, §10 grammar arity constraints of the axiom productions. -/
def Axiom.grammarOK : Axiom → Bool
  | .Declaration _ _ => true
  | .SubClassOf _ a b => a.grammarOK && b.grammarOK
  | .EquivalentClasses _ l | .DisjointClasses _ l => atLeast2 l && ClassExpression.grammarOKL l
  | .DisjointUnion _ _ l => atLeast2 l && ClassExpression.grammarOKL l
  | .SubObjectPropertyOf _ (.ope _) _ => true
  | .SubObjectPropertyOf _ (.ObjectPropertyChain l) _ => atLeast2 l
  | .EquivalentObjectProperties _ l | .DisjointObjectProperties _ l => atLeast2 l
  | .InverseObjectProperties .. => true
  | .ObjectPropertyDomain _ _ c | .ObjectPropertyRange _ _ c => c.grammarOK
  | .FunctionalObjectProperty .. | .InverseFunctionalObjectProperty ..
  | .ReflexiveObjectProperty .. | .IrreflexiveObjectProperty .. | .SymmetricObjectProperty ..
  | .AsymmetricObjectProperty .. | .TransitiveObjectProperty .. => true
  | .SubDataPropertyOf .. => true
  | .EquivalentDataProperties _ l | .DisjointDataProperties _ l => atLeast2 l
  | .DataPropertyDomain _ _ c => c.grammarOK
  | .DataPropertyRange _ _ d => d.grammarOK
  | .FunctionalDataProperty .. => true
  | .DatatypeDefinition _ _ d => d.grammarOK
  | .HasKey _ c _ _ => c.grammarOK
  | .SameIndividual _ l | .DifferentIndividuals _ l => atLeast2 l
  | .ClassAssertion _ c _ => c.grammarOK
  | .ObjectPropertyAssertion .. | .NegativeObjectPropertyAssertion ..
  | .DataPropertyAssertion .. | .NegativeDataPropertyAssertion .. => true
  | .AnnotationAssertion .. | .SubAnnotationPropertyOf .. | .AnnotationPropertyDomain ..
  | .AnnotationPropertyRange .. => true

/-- §3.7 grammar `Ontology := 'Ontology' '(' [ ontologyIRI [ versionIRI ] ] ...`: a version IRI
can only be written after an ontology IRI; every axiom conforms to the grammar. -/
def Ontology.grammarOK (O : Ontology) : Bool :=
  (O.versionIRI.isNone || O.ontologyIRI.isSome) && O.axioms.all Axiom.grammarOK

/-! ## Section 2.1 Structural equivalence -/

/-- §2.1 "If o1 and o2 are unordered associations without repetitions, they are structurally
equivalent if each element of o1 is structurally equivalent to some element of o2 and vice
versa." -/
def setEqBy {α} (eq : α → α → Bool) (l m : List α) : Bool :=
  l.all (fun x => m.any (eq x)) && m.all (fun y => l.any (fun x => eq x y))

/-- §2.1 "If o1 and o2 are ordered associations with repetitions, they are structurally
equivalent if they contain the same number of elements and each element of o1 is structurally
equivalent to the element of o2 with the same index." -/
def listEqBy {α} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: l, y :: m => eq x y && listEqBy eq l m
  | _, _ => false

mutual
/-- §2.1 structural equivalence of data ranges. Unordered: the data ranges of
`DataIntersectionOf`/`DataUnionOf`, the literals of `DataOneOf`, the facet restrictions of
`DatatypeRestriction` (Figure 6). -/
def DataRange.structEq : DataRange → DataRange → Bool
  | .Datatype a, b => match b with | .Datatype b => a == b | _ => false
  | .DataIntersectionOf l, b => match b with
    | .DataIntersectionOf m => DataRange.allMatch l m && m.all (fun y => DataRange.someMatch l y)
    | _ => false
  | .DataUnionOf l, b => match b with
    | .DataUnionOf m => DataRange.allMatch l m && m.all (fun y => DataRange.someMatch l y)
    | _ => false
  | .DataComplementOf a, b => match b with
    | .DataComplementOf b => DataRange.structEq a b | _ => false
  | .DataOneOf l, b => match b with | .DataOneOf m => setEqBy (· == ·) l m | _ => false
  | .DatatypeRestriction a l, b => match b with
    | .DatatypeRestriction b m => a == b && setEqBy (· == ·) l m | _ => false
termination_by structural x => x
/-- Each element of the first list is structurally equivalent to some element of the second. -/
def DataRange.allMatch : List DataRange → List DataRange → Bool
  | [], _ => true
  | x :: l, m => m.any (fun y => DataRange.structEq x y) && DataRange.allMatch l m
termination_by structural x => x
/-- Some element of the list is structurally equivalent to `y`. -/
def DataRange.someMatch : List DataRange → DataRange → Bool
  | [], _ => false
  | x :: l, y => DataRange.structEq x y || DataRange.someMatch l y
termination_by structural x => x
end

/-- Optional data ranges. -/
def DataRange.structEqO : Option DataRange → Option DataRange → Bool
  | none, none => true
  | some a, some b => a.structEq b
  | _, _ => false

mutual
/-- §2.1 structural equivalence of class expressions. Unordered: the operands of
`ObjectIntersectionOf`/`ObjectUnionOf`, the individuals of `ObjectOneOf`; ordered: the data
property expressions of `DataSomeValuesFrom`/`DataAllValuesFrom` ("{ ordered, nonunique }",
Figure 10). -/
def ClassExpression.structEq : ClassExpression → ClassExpression → Bool
  | .Class a, b => match b with | .Class b => a == b | _ => false
  | .ObjectIntersectionOf l, b => match b with
    | .ObjectIntersectionOf m =>
        ClassExpression.allMatch l m && m.all (fun y => ClassExpression.someMatch l y)
    | _ => false
  | .ObjectUnionOf l, b => match b with
    | .ObjectUnionOf m =>
        ClassExpression.allMatch l m && m.all (fun y => ClassExpression.someMatch l y)
    | _ => false
  | .ObjectComplementOf a, b => match b with
    | .ObjectComplementOf b => ClassExpression.structEq a b | _ => false
  | .ObjectOneOf l, b => match b with | .ObjectOneOf m => setEqBy (· == ·) l m | _ => false
  | .ObjectSomeValuesFrom r a, b => match b with
    | .ObjectSomeValuesFrom s b => r == s && ClassExpression.structEq a b | _ => false
  | .ObjectAllValuesFrom r a, b => match b with
    | .ObjectAllValuesFrom s b => r == s && ClassExpression.structEq a b | _ => false
  | .ObjectHasValue r a, b => match b with
    | .ObjectHasValue s b => r == s && a == b | _ => false
  | .ObjectHasSelf r, b => match b with | .ObjectHasSelf s => r == s | _ => false
  | .ObjectMinCardinality n r a, b => match b with
    | .ObjectMinCardinality m s b => n == m && r == s && ClassExpression.structEqO a b
    | _ => false
  | .ObjectMaxCardinality n r a, b => match b with
    | .ObjectMaxCardinality m s b => n == m && r == s && ClassExpression.structEqO a b
    | _ => false
  | .ObjectExactCardinality n r a, b => match b with
    | .ObjectExactCardinality m s b => n == m && r == s && ClassExpression.structEqO a b
    | _ => false
  | .DataSomeValuesFrom ps d, b => match b with
    | .DataSomeValuesFrom qs e => listEqBy (· == ·) ps qs && d.structEq e | _ => false
  | .DataAllValuesFrom ps d, b => match b with
    | .DataAllValuesFrom qs e => listEqBy (· == ·) ps qs && d.structEq e | _ => false
  | .DataHasValue p a, b => match b with
    | .DataHasValue q b => p == q && a == b | _ => false
  | .DataMinCardinality n p d, b => match b with
    | .DataMinCardinality m q e => n == m && p == q && DataRange.structEqO d e | _ => false
  | .DataMaxCardinality n p d, b => match b with
    | .DataMaxCardinality m q e => n == m && p == q && DataRange.structEqO d e | _ => false
  | .DataExactCardinality n p d, b => match b with
    | .DataExactCardinality m q e => n == m && p == q && DataRange.structEqO d e | _ => false
termination_by structural x => x
/-- Each element of the first list is structurally equivalent to some element of the second. -/
def ClassExpression.allMatch : List ClassExpression → List ClassExpression → Bool
  | [], _ => true
  | x :: l, m => m.any (fun y => ClassExpression.structEq x y) && ClassExpression.allMatch l m
termination_by structural x => x
/-- Some element of the list is structurally equivalent to `y`. -/
def ClassExpression.someMatch : List ClassExpression → ClassExpression → Bool
  | [], _ => false
  | x :: l, y => ClassExpression.structEq x y || ClassExpression.someMatch l y
termination_by structural x => x
/-- Optional class expressions. -/
def ClassExpression.structEqO : Option ClassExpression → Option ClassExpression → Bool
  | none, b => b.isNone
  | some a, b => match b with | some b => ClassExpression.structEq a b | none => false
termination_by structural x => x
end

mutual
/-- §2.1 structural equivalence of annotations (annotation annotations are a set). -/
def Annotation.structEq : Annotation → Annotation → Bool
  | .mk l p v, .mk m q w =>
      p == q && v == w && Annotation.allMatch l m && m.all (fun y => Annotation.someMatch l y)
termination_by structural x => x
/-- Each element of the first list is structurally equivalent to some element of the second. -/
def Annotation.allMatch : List Annotation → List Annotation → Bool
  | [], _ => true
  | x :: l, m => m.any (fun y => Annotation.structEq x y) && Annotation.allMatch l m
termination_by structural x => x
/-- Some element of the list is structurally equivalent to `y`. -/
def Annotation.someMatch : List Annotation → Annotation → Bool
  | [], _ => false
  | x :: l, y => Annotation.structEq x y || Annotation.someMatch l y
termination_by structural x => x
end

/-- Sets of annotations. -/
def annsEq (l m : List Annotation) : Bool := setEqBy Annotation.structEq l m
/-- Sets of class expressions. -/
def cesEq (l m : List ClassExpression) : Bool := setEqBy ClassExpression.structEq l m

/-- §2.1 structural equivalence of axioms. §9: "axiom annotations do affect structural
equivalence". Ordered: property chains (Figure 14 "{ ordered, nonunique }"); everything else
unordered. -/
def Axiom.structEq : Axiom → Axiom → Bool
  | .Declaration a e, .Declaration b f => annsEq a b && e == f
  | .SubClassOf a x y, .SubClassOf b u v => annsEq a b && x.structEq u && y.structEq v
  | .EquivalentClasses a l, .EquivalentClasses b m => annsEq a b && cesEq l m
  | .DisjointClasses a l, .DisjointClasses b m => annsEq a b && cesEq l m
  | .DisjointUnion a c l, .DisjointUnion b d m => annsEq a b && c == d && cesEq l m
  | .SubObjectPropertyOf a (.ope x) y, .SubObjectPropertyOf b (.ope u) v =>
      annsEq a b && x == u && y == v
  | .SubObjectPropertyOf a (.ObjectPropertyChain x) y,
    .SubObjectPropertyOf b (.ObjectPropertyChain u) v =>
      annsEq a b && listEqBy (· == ·) x u && y == v
  | .EquivalentObjectProperties a l, .EquivalentObjectProperties b m =>
      annsEq a b && setEqBy (· == ·) l m
  | .DisjointObjectProperties a l, .DisjointObjectProperties b m =>
      annsEq a b && setEqBy (· == ·) l m
  | .InverseObjectProperties a x y, .InverseObjectProperties b u v =>
      annsEq a b && x == u && y == v
  | .ObjectPropertyDomain a r x, .ObjectPropertyDomain b s y => annsEq a b && r == s && x.structEq y
  | .ObjectPropertyRange a r x, .ObjectPropertyRange b s y => annsEq a b && r == s && x.structEq y
  | .FunctionalObjectProperty a r, .FunctionalObjectProperty b s
  | .InverseFunctionalObjectProperty a r, .InverseFunctionalObjectProperty b s
  | .ReflexiveObjectProperty a r, .ReflexiveObjectProperty b s
  | .IrreflexiveObjectProperty a r, .IrreflexiveObjectProperty b s
  | .SymmetricObjectProperty a r, .SymmetricObjectProperty b s
  | .AsymmetricObjectProperty a r, .AsymmetricObjectProperty b s
  | .TransitiveObjectProperty a r, .TransitiveObjectProperty b s => annsEq a b && r == s
  | .SubDataPropertyOf a x y, .SubDataPropertyOf b u v => annsEq a b && x == u && y == v
  | .EquivalentDataProperties a l, .EquivalentDataProperties b m
  | .DisjointDataProperties a l, .DisjointDataProperties b m => annsEq a b && setEqBy (· == ·) l m
  | .DataPropertyDomain a p x, .DataPropertyDomain b q y => annsEq a b && p == q && x.structEq y
  | .DataPropertyRange a p x, .DataPropertyRange b q y => annsEq a b && p == q && x.structEq y
  | .FunctionalDataProperty a p, .FunctionalDataProperty b q => annsEq a b && p == q
  | .DatatypeDefinition a p x, .DatatypeDefinition b q y => annsEq a b && p == q && x.structEq y
  | .HasKey a c l k, .HasKey b d m j =>
      annsEq a b && c.structEq d && setEqBy (· == ·) l m && setEqBy (· == ·) k j
  | .SameIndividual a l, .SameIndividual b m
  | .DifferentIndividuals a l, .DifferentIndividuals b m => annsEq a b && setEqBy (· == ·) l m
  | .ClassAssertion a c x, .ClassAssertion b d y => annsEq a b && c.structEq d && x == y
  | .ObjectPropertyAssertion a r x y, .ObjectPropertyAssertion b s u v
  | .NegativeObjectPropertyAssertion a r x y, .NegativeObjectPropertyAssertion b s u v =>
      annsEq a b && r == s && x == u && y == v
  | .DataPropertyAssertion a p x y, .DataPropertyAssertion b q u v
  | .NegativeDataPropertyAssertion a p x y, .NegativeDataPropertyAssertion b q u v =>
      annsEq a b && p == q && x == u && y == v
  | .AnnotationAssertion a p x y, .AnnotationAssertion b q u v =>
      annsEq a b && p == q && x == u && y == v
  | .SubAnnotationPropertyOf a x y, .SubAnnotationPropertyOf b u v
  | .AnnotationPropertyDomain a x y, .AnnotationPropertyDomain b u v
  | .AnnotationPropertyRange a x y, .AnnotationPropertyRange b u v =>
      annsEq a b && x == u && y == v
  | _, _ => false

/-- §2.1 structural equivalence of ontologies (Figure 1: imports, annotations and axioms are
sets). -/
def Ontology.structEq (O O' : Ontology) : Bool :=
  O.ontologyIRI == O'.ontologyIRI && O.versionIRI == O'.versionIRI &&
  setEqBy (· == ·) O.directlyImportsDocuments O'.directlyImportsDocuments &&
  annsEq O.ontologyAnnotations O'.ontologyAnnotations &&
  setEqBy Axiom.structEq O.axioms O'.axioms

end Owl2Verify.SemWeb.Full.OwlStructuralFull
