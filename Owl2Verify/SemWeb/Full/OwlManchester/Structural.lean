import Lean.Elab.Term

/-!
# OWL 2 Manchester Syntax: the OWL 2 structural objects it maps to

Full Lean translation of *OWL 2 Web Ontology Language Manchester Syntax (Second Edition)*,
W3C Working Group Note 11 December 2012 (see `audit/semweb/coverage/owl-manchester.md`).

Section 4 of the Note maps Manchester documents to the OWL 2 Functional-Style Syntax of the
*Structural Specification* [OWL 2 Specification].  By instruction this module does not import the
other OWL 2 modules of the library (they were being edited at the same time), so this file
defines locally the structural objects the mapping needs: entities, literals, individuals,
property expressions, data ranges, class expressions, annotations, every axiom type of the
Structural Specification, and ontologies, together with a printer to functional-style text
(used to state the validation examples as text comparisons, since Lean's `deriving DecidableEq`
does not handle nested inductive types).

Modelling notes:
* Texts are lists of Unicode code points (`Text = List Nat`).  Constant texts in definitions and
  examples are written with the macro `omn! "..."`, which expands at elaboration time into a list
  of numerals, so the kernel never has to decode a `String`.
* IRIs in the structural objects are full IRIs (the text between `<` and `>`): abbreviated IRIs
  are expanded by the translation of Section 4.2 (`Translate.lean`).
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-- A text: a list of Unicode code points. -/
abbrev Text := List Nat

open Lean in
/-- `omn! "text"` is the list of code points of the string literal, computed when the term is
elaborated (so the kernel sees a plain list of numerals). -/
macro "omn! " s:str : term => do
  let l := s.getString.toList.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$(l.toArray),*] : Text))

/-- Code points of a Lean string (only for `#eval` display helpers; slow in the kernel). -/
def textOf (s : String) : Text := s.toList.map Char.toNat

/-- Render a text as a Lean string (display only). -/
def Text.toStr (t : Text) : String := String.ofList (t.map Char.ofNat)

/-- Concatenate texts with a separator. -/
def Text.join (sep : Text) : List Text → Text
  | [] => []
  | [t] => t
  | t :: ts => t ++ sep ++ Text.join sep ts

/-- A full IRI (the characters between `<` and `>`). -/
abbrev IRI := Text

/-! ## Standard namespaces (Manchester Note §2.2, fixed prefixes) -/

/-- §2.2: "Prefix: rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>". -/
def rdfNS : Text := omn! "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
/-- §2.2: "Prefix: rdfs: <http://www.w3.org/2000/01/rdf-schema#>". -/
def rdfsNS : Text := omn! "http://www.w3.org/2000/01/rdf-schema#"
/-- §2.2: "Prefix: xsd: <http://www.w3.org/2001/XMLSchema#>". -/
def xsdNS : Text := omn! "http://www.w3.org/2001/XMLSchema#"
/-- §2.2: "Prefix: owl: <http://www.w3.org/2002/07/owl#>". -/
def owlNS : Text := omn! "http://www.w3.org/2002/07/owl#"

/-- `xsd:` followed by a local name. -/
def xsd (l : Text) : IRI := xsdNS ++ l
/-- `owl:` followed by a local name. -/
def owl (l : Text) : IRI := owlNS ++ l
/-- `rdfs:` followed by a local name. -/
def rdfs (l : Text) : IRI := rdfsNS ++ l
/-- `rdf:` followed by a local name. -/
def rdf (l : Text) : IRI := rdfNS ++ l

/-! ## Structural objects of OWL 2 (Structural Specification, Sections 5 to 10) -/

/-- Literals in their functional-style forms: `"lex"^^DT`, `"lex"` (no language tag) and
`"lex"@tag`.  Lexical forms are stored unescaped. -/
inductive Literal where
  | typed (lex : Text) (dt : IRI)
  | noLang (lex : Text)
  | lang (lex : Text) (tag : Text)
  deriving DecidableEq, Repr

/-- Individuals: named (an IRI) or anonymous (a node ID, stored with its `_:` prefix). -/
inductive Individual where
  | named (i : IRI)
  | anon (n : Text)
  deriving DecidableEq, Repr

/-- Object property expressions: an object property or `ObjectInverseOf( P )`. -/
inductive OPE where
  | obj (p : IRI)
  | inv (p : IRI)
  deriving DecidableEq, Repr

/-- Data ranges (Structural Specification §7). -/
inductive DataRange where
  | datatype (d : IRI)
  | intersectionOf (rs : List DataRange)
  | unionOf (rs : List DataRange)
  | complementOf (r : DataRange)
  | oneOf (ls : List Literal)
  /-- `DatatypeRestriction( DT f1 v1 ... fn vn )`. -/
  | restriction (d : IRI) (fs : List (IRI × Literal))
  deriving Repr

/-- Class expressions (Structural Specification §8).  Data property restrictions carry a list of
data properties because `DataSomeValuesFrom` and `DataAllValuesFrom` are n-ary in OWL 2. -/
inductive ClassExpr where
  | cls (c : IRI)
  | intersectionOf (cs : List ClassExpr)
  | unionOf (cs : List ClassExpr)
  | complementOf (c : ClassExpr)
  | oneOf (is : List Individual)
  | objSome (p : OPE) (c : ClassExpr)
  | objAll (p : OPE) (c : ClassExpr)
  | objHasValue (p : OPE) (i : Individual)
  | objHasSelf (p : OPE)
  | objMin (n : Nat) (p : OPE) (c : Option ClassExpr)
  | objMax (n : Nat) (p : OPE) (c : Option ClassExpr)
  | objExact (n : Nat) (p : OPE) (c : Option ClassExpr)
  | dataSome (ps : List IRI) (r : DataRange)
  | dataAll (ps : List IRI) (r : DataRange)
  | dataHasValue (p : IRI) (l : Literal)
  | dataMin (n : Nat) (p : IRI) (r : Option DataRange)
  | dataMax (n : Nat) (p : IRI) (r : Option DataRange)
  | dataExact (n : Nat) (p : IRI) (r : Option DataRange)
  deriving Repr

/-- Annotation values (Structural Specification §10.1). -/
inductive AnnValue where
  | anon (n : Text)
  | iri (i : IRI)
  | lit (l : Literal)
  deriving DecidableEq, Repr

/-- Annotations, possibly annotated themselves: `Annotation( anns AP AV )`. -/
inductive Annotation where
  | mk (anns : List Annotation) (prop : IRI) (val : AnnValue)
  deriving Repr

/-- Annotation subjects: an IRI or an anonymous individual. -/
inductive AnnSubject where
  | iri (i : IRI)
  | anon (n : Text)
  deriving DecidableEq, Repr

/-- The six entity kinds of a declaration. -/
inductive EntityKind where
  | «class» | datatype | objectProperty | dataProperty | annotationProperty | namedIndividual
  deriving DecidableEq, Repr

/-- An entity: a kind and an IRI. -/
structure Entity where
  kind : EntityKind
  iri : IRI
  deriving DecidableEq, Repr

/-- The subproperty side of `SubObjectPropertyOf`: an expression or a property chain. -/
inductive SubOPE where
  | ope (e : OPE)
  | chain (es : List OPE)
  deriving DecidableEq, Repr

/-- Every axiom type of the Structural Specification (§5.8, §9, §10.2), without the axiom
annotations (those are in `Axiom`). -/
inductive AxiomBody where
  | declaration (e : Entity)
  -- class expression axioms (§9.1)
  | subClassOf (sub sup : ClassExpr)
  | equivalentClasses (cs : List ClassExpr)
  | disjointClasses (cs : List ClassExpr)
  | disjointUnion (c : IRI) (cs : List ClassExpr)
  -- object property axioms (§9.2)
  | subObjectPropertyOf (sub : SubOPE) (sup : OPE)
  | equivalentObjectProperties (ps : List OPE)
  | disjointObjectProperties (ps : List OPE)
  | inverseObjectProperties (p q : OPE)
  | objectPropertyDomain (p : OPE) (c : ClassExpr)
  | objectPropertyRange (p : OPE) (c : ClassExpr)
  | functionalObjectProperty (p : OPE)
  | inverseFunctionalObjectProperty (p : OPE)
  | reflexiveObjectProperty (p : OPE)
  | irreflexiveObjectProperty (p : OPE)
  | symmetricObjectProperty (p : OPE)
  | asymmetricObjectProperty (p : OPE)
  | transitiveObjectProperty (p : OPE)
  -- data property axioms (§9.3)
  | subDataPropertyOf (sub sup : IRI)
  | equivalentDataProperties (ps : List IRI)
  | disjointDataProperties (ps : List IRI)
  | dataPropertyDomain (p : IRI) (c : ClassExpr)
  | dataPropertyRange (p : IRI) (r : DataRange)
  | functionalDataProperty (p : IRI)
  -- datatype definitions (§9.4) and keys (§9.5)
  | datatypeDefinition (d : IRI) (r : DataRange)
  | hasKey (c : ClassExpr) (ops : List OPE) (dps : List IRI)
  -- assertions (§9.6)
  | sameIndividual (is : List Individual)
  | differentIndividuals (is : List Individual)
  | classAssertion (c : ClassExpr) (i : Individual)
  | objectPropertyAssertion (p : OPE) (a b : Individual)
  | negativeObjectPropertyAssertion (p : OPE) (a b : Individual)
  | dataPropertyAssertion (p : IRI) (a : Individual) (l : Literal)
  | negativeDataPropertyAssertion (p : IRI) (a : Individual) (l : Literal)
  -- annotation axioms (§10.2)
  | annotationAssertion (p : IRI) (s : AnnSubject) (v : AnnValue)
  | subAnnotationPropertyOf (sub sup : IRI)
  | annotationPropertyDomain (p : IRI) (d : IRI)
  | annotationPropertyRange (p : IRI) (r : IRI)
  deriving Repr

/-- An axiom: its annotations and its body. -/
structure Axiom where
  anns : List Annotation
  body : AxiomBody
  deriving Repr

/-- A functional-style ontology document: prefix declarations (prefix name with its colon, and
the IRI), ontology IRI, version IRI, imports, ontology annotations and axioms. -/
structure Ontology where
  prefixes : List (Text × IRI)
  iri : Option IRI
  version : Option IRI
  imports : List IRI
  anns : List Annotation
  axioms : List Axiom
  deriving Repr

/-! ## Printer to functional-style text

The printer writes full IRIs in angle brackets and escapes `"` and `\` in lexical forms.  It is
used to compare translation results with the expected functional-style axioms. -/

section Printer

/-- `"` and `\` are written as `\"` and `\\` (functional-style `quotedString`). -/
def escapeLex : Text → Text
  | [] => []
  | c :: cs => (if c = 34 || c = 92 then [92, c] else [c]) ++ escapeLex cs

/-- `<iri>`. -/
def iriText (i : IRI) : Text := [60] ++ i ++ [62]

/-- `Name( args )` with the arguments separated by single spaces. -/
def app (name : Text) (args : List Text) : Text := name ++ [40] ++ Text.join [32] args ++ [41]

def Literal.print : Literal → Text
  | .typed l d => [34] ++ escapeLex l ++ [34, 94, 94] ++ iriText d
  | .noLang l => [34] ++ escapeLex l ++ [34]
  | .lang l t => [34] ++ escapeLex l ++ [34, 64] ++ t

def Individual.print : Individual → Text
  | .named i => iriText i
  | .anon n => n

def OPE.print : OPE → Text
  | .obj p => iriText p
  | .inv p => app (omn! "ObjectInverseOf") [iriText p]

mutual
def DataRange.print : DataRange → Text
  | .datatype d => iriText d
  | .intersectionOf rs => app (omn! "DataIntersectionOf") (DataRange.printList rs)
  | .unionOf rs => app (omn! "DataUnionOf") (DataRange.printList rs)
  | .complementOf r => app (omn! "DataComplementOf") [r.print]
  | .oneOf ls => app (omn! "DataOneOf") (ls.map Literal.print)
  | .restriction d fs =>
      app (omn! "DatatypeRestriction") (iriText d :: fs.map (fun fv => iriText fv.1 ++ [32] ++ fv.2.print))
def DataRange.printList : List DataRange → List Text
  | [] => []
  | r :: rs => r.print :: DataRange.printList rs
end

/-- Optional last argument. -/
def optArg {α} (f : α → Text) : Option α → List Text
  | none => []
  | some a => [f a]

/-- Decimal digits of a natural number. -/
def natText (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

mutual
def ClassExpr.print : ClassExpr → Text
  | .cls c => iriText c
  | .intersectionOf cs => app (omn! "ObjectIntersectionOf") (ClassExpr.printList cs)
  | .unionOf cs => app (omn! "ObjectUnionOf") (ClassExpr.printList cs)
  | .complementOf c => app (omn! "ObjectComplementOf") [c.print]
  | .oneOf is => app (omn! "ObjectOneOf") (is.map Individual.print)
  | .objSome p c => app (omn! "ObjectSomeValuesFrom") [p.print, c.print]
  | .objAll p c => app (omn! "ObjectAllValuesFrom") [p.print, c.print]
  | .objHasValue p i => app (omn! "ObjectHasValue") [p.print, i.print]
  | .objHasSelf p => app (omn! "ObjectHasSelf") [p.print]
  | .objMin n p c => app (omn! "ObjectMinCardinality") ([natText n, p.print] ++ ClassExpr.printOpt c)
  | .objMax n p c => app (omn! "ObjectMaxCardinality") ([natText n, p.print] ++ ClassExpr.printOpt c)
  | .objExact n p c => app (omn! "ObjectExactCardinality") ([natText n, p.print] ++ ClassExpr.printOpt c)
  | .dataSome ps r => app (omn! "DataSomeValuesFrom") (ps.map iriText ++ [r.print])
  | .dataAll ps r => app (omn! "DataAllValuesFrom") (ps.map iriText ++ [r.print])
  | .dataHasValue p l => app (omn! "DataHasValue") [iriText p, l.print]
  | .dataMin n p r => app (omn! "DataMinCardinality") ([natText n, iriText p] ++ optArg DataRange.print r)
  | .dataMax n p r => app (omn! "DataMaxCardinality") ([natText n, iriText p] ++ optArg DataRange.print r)
  | .dataExact n p r => app (omn! "DataExactCardinality") ([natText n, iriText p] ++ optArg DataRange.print r)
def ClassExpr.printList : List ClassExpr → List Text
  | [] => []
  | c :: cs => c.print :: ClassExpr.printList cs
def ClassExpr.printOpt : Option ClassExpr → List Text
  | none => []
  | some c => [c.print]
end

def AnnValue.print : AnnValue → Text
  | .anon n => n
  | .iri i => iriText i
  | .lit l => l.print

mutual
def Annotation.print : Annotation → Text
  | .mk anns p v => app (omn! "Annotation") (Annotation.printList anns ++ [iriText p, v.print])
def Annotation.printList : List Annotation → List Text
  | [] => []
  | a :: as => a.print :: Annotation.printList as
end

def EntityKind.name : EntityKind → Text
  | .class => omn! "Class"
  | .datatype => omn! "Datatype"
  | .objectProperty => omn! "ObjectProperty"
  | .dataProperty => omn! "DataProperty"
  | .annotationProperty => omn! "AnnotationProperty"
  | .namedIndividual => omn! "NamedIndividual"

def AnnSubject.print : AnnSubject → Text
  | .iri i => iriText i
  | .anon n => n

def SubOPE.print : SubOPE → Text
  | .ope e => e.print
  | .chain es => app (omn! "ObjectPropertyChain") (es.map OPE.print)

/-- Name and non-annotation arguments of an axiom. -/
def AxiomBody.parts : AxiomBody → Text × List Text
  | .declaration e => (omn! "Declaration", [app e.kind.name [iriText e.iri]])
  | .subClassOf a b => (omn! "SubClassOf", [a.print, b.print])
  | .equivalentClasses cs => (omn! "EquivalentClasses", cs.map ClassExpr.print)
  | .disjointClasses cs => (omn! "DisjointClasses", cs.map ClassExpr.print)
  | .disjointUnion c cs => (omn! "DisjointUnion", iriText c :: cs.map ClassExpr.print)
  | .subObjectPropertyOf s p => (omn! "SubObjectPropertyOf", [s.print, p.print])
  | .equivalentObjectProperties ps => (omn! "EquivalentObjectProperties", ps.map OPE.print)
  | .disjointObjectProperties ps => (omn! "DisjointObjectProperties", ps.map OPE.print)
  | .inverseObjectProperties p q => (omn! "InverseObjectProperties", [p.print, q.print])
  | .objectPropertyDomain p c => (omn! "ObjectPropertyDomain", [p.print, c.print])
  | .objectPropertyRange p c => (omn! "ObjectPropertyRange", [p.print, c.print])
  | .functionalObjectProperty p => (omn! "FunctionalObjectProperty", [p.print])
  | .inverseFunctionalObjectProperty p => (omn! "InverseFunctionalObjectProperty", [p.print])
  | .reflexiveObjectProperty p => (omn! "ReflexiveObjectProperty", [p.print])
  | .irreflexiveObjectProperty p => (omn! "IrreflexiveObjectProperty", [p.print])
  | .symmetricObjectProperty p => (omn! "SymmetricObjectProperty", [p.print])
  | .asymmetricObjectProperty p => (omn! "AsymmetricObjectProperty", [p.print])
  | .transitiveObjectProperty p => (omn! "TransitiveObjectProperty", [p.print])
  | .subDataPropertyOf a b => (omn! "SubDataPropertyOf", [iriText a, iriText b])
  | .equivalentDataProperties ps => (omn! "EquivalentDataProperties", ps.map iriText)
  | .disjointDataProperties ps => (omn! "DisjointDataProperties", ps.map iriText)
  | .dataPropertyDomain p c => (omn! "DataPropertyDomain", [iriText p, c.print])
  | .dataPropertyRange p r => (omn! "DataPropertyRange", [iriText p, r.print])
  | .functionalDataProperty p => (omn! "FunctionalDataProperty", [iriText p])
  | .datatypeDefinition d r => (omn! "DatatypeDefinition", [iriText d, r.print])
  | .hasKey c ops dps => (omn! "HasKey",
      [c.print, [40] ++ Text.join [32] (ops.map OPE.print) ++ [41],
       [40] ++ Text.join [32] (dps.map iriText) ++ [41]])
  | .sameIndividual is => (omn! "SameIndividual", is.map Individual.print)
  | .differentIndividuals is => (omn! "DifferentIndividuals", is.map Individual.print)
  | .classAssertion c i => (omn! "ClassAssertion", [c.print, i.print])
  | .objectPropertyAssertion p a b => (omn! "ObjectPropertyAssertion", [p.print, a.print, b.print])
  | .negativeObjectPropertyAssertion p a b =>
      (omn! "NegativeObjectPropertyAssertion", [p.print, a.print, b.print])
  | .dataPropertyAssertion p a l => (omn! "DataPropertyAssertion", [iriText p, a.print, l.print])
  | .negativeDataPropertyAssertion p a l =>
      (omn! "NegativeDataPropertyAssertion", [iriText p, a.print, l.print])
  | .annotationAssertion p s v => (omn! "AnnotationAssertion", [iriText p, s.print, v.print])
  | .subAnnotationPropertyOf a b => (omn! "SubAnnotationPropertyOf", [iriText a, iriText b])
  | .annotationPropertyDomain p d => (omn! "AnnotationPropertyDomain", [iriText p, iriText d])
  | .annotationPropertyRange p r => (omn! "AnnotationPropertyRange", [iriText p, iriText r])

/-- Functional-style text of an axiom. -/
def Axiom.print (a : Axiom) : Text :=
  let (n, args) := a.body.parts
  app n (a.anns.map Annotation.print ++ args)

/-- Functional-style text of an ontology document. -/
def Ontology.print (o : Ontology) : Text :=
  let pre := o.prefixes.map (fun pi => omn! "Prefix(" ++ pi.1 ++ [61] ++ iriText pi.2 ++ [41, 10])
  pre.foldr (· ++ ·) [] ++
  app (omn! "Ontology")
    (optArg iriText o.iri ++ optArg iriText o.version ++
     o.imports.map (fun i => app (omn! "Import") [iriText i]) ++
     o.anns.map Annotation.print ++ o.axioms.map Axiom.print)

end Printer

end Owl2Verify.SemWeb.Full.OwlManchester
