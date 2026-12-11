/-
  Owl2Verify.SemWeb.Full.OwlMappingRdf.Syntax

  Complete Lean translation of "OWL 2 Web Ontology Language: Mapping to RDF Graphs
  (Second Edition)", W3C Recommendation 11 December 2012,
  https://www.w3.org/TR/owl2-mapping-to-rdf/  -- part 1 of 4: terms and syntax.

  This file holds
  * IRIs (as numbers) and every reserved IRI that the Mapping uses (rdf:, rdfs:, owl:, xsd:);
  * RDF terms, triples and graphs (Section 1 notation: `*:x`, `_:x`, `x`, `lt`, `xlt`);
  * a self-contained abstract syntax of OWL 2 (the "structural specification" that the
    Mapping translates from and to; another module formalises that specification fully,
    this one does not depend on it);
  * a generic s-expression encoding used for structural equivalence (sets compared as
    sets, lists as lists, anonymous individuals by node ID) and to compute the anonymous
    individuals of an ontology.

  Modelling notes
  * IRIs are natural numbers: reserved vocabulary below 1000, user IRIs from 1000 on.
    IRI resolution, prefixes and the string form of IRIs are not part of the Mapping.
  * Blank nodes are natural numbers. Anonymous individuals `_:n` of the abstract syntax
    are the blank node `n`.
  * A structural literal is `{lex, dt}` exactly as written in Table 1:
    "abc@"^^rdf:PlainLiteral and "abc@langTag"^^rdf:PlainLiteral are the plain-literal forms.
-/
namespace Owl2Verify.SemWeb.Full.OwlMappingRdf

/-! ## IRIs and reserved vocabulary -/

/-- An IRI (Section 1: `*:x denotes an IRI`). Modelled as a number. -/
structure IRI where
  id : Nat
deriving DecidableEq, Repr

/-! ### rdf: -/
def rdfType : IRI := ⟨1⟩
def rdfFirst : IRI := ⟨2⟩
def rdfRest : IRI := ⟨3⟩
def rdfNil : IRI := ⟨4⟩
def rdfList : IRI := ⟨5⟩
def rdfProperty : IRI := ⟨6⟩
def rdfPlainLiteral : IRI := ⟨7⟩
def rdfXMLLiteral : IRI := ⟨8⟩
/-! ### rdfs: -/
def rdfsSubClassOf : IRI := ⟨10⟩
def rdfsSubPropertyOf : IRI := ⟨11⟩
def rdfsDomain : IRI := ⟨12⟩
def rdfsRange : IRI := ⟨13⟩
def rdfsClass : IRI := ⟨14⟩
def rdfsDatatype : IRI := ⟨15⟩
def rdfsLiteral : IRI := ⟨16⟩
def rdfsLabel : IRI := ⟨17⟩
def rdfsComment : IRI := ⟨18⟩
def rdfsSeeAlso : IRI := ⟨19⟩
def rdfsIsDefinedBy : IRI := ⟨20⟩
/-! ### owl: -/
def owlOntology : IRI := ⟨30⟩
def owlImports : IRI := ⟨31⟩
def owlVersionIRI : IRI := ⟨32⟩
def owlClass : IRI := ⟨33⟩
def owlObjectProperty : IRI := ⟨34⟩
def owlDatatypeProperty : IRI := ⟨35⟩
def owlAnnotationProperty : IRI := ⟨36⟩
def owlNamedIndividual : IRI := ⟨37⟩
def owlOntologyProperty : IRI := ⟨38⟩
def owlRestriction : IRI := ⟨39⟩
def owlDataRange : IRI := ⟨40⟩
def owlAxiom : IRI := ⟨41⟩
def owlAnnotation : IRI := ⟨42⟩
def owlAnnotatedSource : IRI := ⟨43⟩
def owlAnnotatedProperty : IRI := ⟨44⟩
def owlAnnotatedTarget : IRI := ⟨45⟩
def owlAllDisjointClasses : IRI := ⟨46⟩
def owlAllDisjointProperties : IRI := ⟨47⟩
def owlAllDifferent : IRI := ⟨48⟩
def owlNegativePropertyAssertion : IRI := ⟨49⟩
def owlMembers : IRI := ⟨50⟩
def owlDistinctMembers : IRI := ⟨51⟩
def owlSourceIndividual : IRI := ⟨52⟩
def owlAssertionProperty : IRI := ⟨53⟩
def owlTargetIndividual : IRI := ⟨54⟩
def owlTargetValue : IRI := ⟨55⟩
def owlInverseOf : IRI := ⟨56⟩
def owlIntersectionOf : IRI := ⟨57⟩
def owlUnionOf : IRI := ⟨58⟩
def owlComplementOf : IRI := ⟨59⟩
def owlDatatypeComplementOf : IRI := ⟨60⟩
def owlOneOf : IRI := ⟨61⟩
def owlOnDatatype : IRI := ⟨62⟩
def owlWithRestrictions : IRI := ⟨63⟩
def owlOnProperty : IRI := ⟨64⟩
def owlOnProperties : IRI := ⟨65⟩
def owlSomeValuesFrom : IRI := ⟨66⟩
def owlAllValuesFrom : IRI := ⟨67⟩
def owlHasValue : IRI := ⟨68⟩
def owlHasSelf : IRI := ⟨69⟩
def owlMinCardinality : IRI := ⟨70⟩
def owlMaxCardinality : IRI := ⟨71⟩
def owlCardinality : IRI := ⟨72⟩
def owlMinQualifiedCardinality : IRI := ⟨73⟩
def owlMaxQualifiedCardinality : IRI := ⟨74⟩
def owlQualifiedCardinality : IRI := ⟨75⟩
def owlOnClass : IRI := ⟨76⟩
def owlOnDataRange : IRI := ⟨77⟩
def owlEquivalentClass : IRI := ⟨78⟩
def owlDisjointWith : IRI := ⟨79⟩
def owlDisjointUnionOf : IRI := ⟨80⟩
def owlPropertyChainAxiom : IRI := ⟨81⟩
def owlEquivalentProperty : IRI := ⟨82⟩
def owlPropertyDisjointWith : IRI := ⟨83⟩
def owlFunctionalProperty : IRI := ⟨84⟩
def owlInverseFunctionalProperty : IRI := ⟨85⟩
def owlReflexiveProperty : IRI := ⟨86⟩
def owlIrreflexiveProperty : IRI := ⟨87⟩
def owlSymmetricProperty : IRI := ⟨88⟩
def owlAsymmetricProperty : IRI := ⟨89⟩
def owlTransitiveProperty : IRI := ⟨90⟩
def owlHasKey : IRI := ⟨91⟩
def owlSameAs : IRI := ⟨92⟩
def owlDifferentFrom : IRI := ⟨93⟩
def owlDeprecatedClass : IRI := ⟨94⟩
def owlDeprecatedProperty : IRI := ⟨95⟩
def owlDeprecated : IRI := ⟨96⟩
def owlThing : IRI := ⟨97⟩
def owlNothing : IRI := ⟨98⟩
def owlTopObjectProperty : IRI := ⟨99⟩
def owlBottomObjectProperty : IRI := ⟨100⟩
def owlTopDataProperty : IRI := ⟨101⟩
def owlBottomDataProperty : IRI := ⟨102⟩
def owlVersionInfo : IRI := ⟨103⟩
def owlPriorVersion : IRI := ⟨104⟩
def owlBackwardCompatibleWith : IRI := ⟨105⟩
def owlIncompatibleWith : IRI := ⟨106⟩
def owlReal : IRI := ⟨107⟩
def owlRational : IRI := ⟨108⟩
/-! ### xsd: (the OWL 2 datatype map, Structural Specification Section 4) -/
def xsdBoolean : IRI := ⟨120⟩
def xsdNonNegativeInteger : IRI := ⟨121⟩
def xsdInteger : IRI := ⟨122⟩
def xsdDecimal : IRI := ⟨123⟩
def xsdString : IRI := ⟨124⟩
/-- The remaining datatype-map IRIs (xsd:double, float, nonPositiveInteger, positiveInteger,
negativeInteger, long, int, short, byte, unsignedLong, unsignedInt, unsignedShort, unsignedByte,
normalizedString, token, language, Name, NCName, NMTOKEN, hexBinary, base64Binary, anyURI,
dateTime, dateTimeStamp) are numbered 125..148; only their number matters here. -/
def xsdOther (i : Nat) : IRI := ⟨125 + i⟩
/-- xsd:minInclusive etc. (constraining facets) are ordinary IRIs for the Mapping; one is named. -/
def xsdMinInclusive : IRI := ⟨160⟩
def xsdMaxInclusive : IRI := ⟨161⟩

/-! ## RDF terms (Section 1 notation) -/

/-- An RDF literal as in RDF Concepts (2004): plain (with optional language tag) or typed. -/
inductive RLit where
  | plain (lex : String) (lang : Option String)
  | typed (lex : String) (dt : IRI)
deriving DecidableEq, Repr

/-- An RDF node: `*:x` (IRI), `_:x` (blank node), `lt` (literal). Section 1: "x denotes a blank
node or an IRI", "xlt denotes a blank node, an IRI, or a literal". -/
inductive Node where
  | iri (i : IRI)
  | blank (b : Nat)
  | lit (l : RLit)
deriving DecidableEq, Repr

instance : Coe IRI Node := ⟨Node.iri⟩

def Node.isIRI : Node → Bool | .iri _ => true | _ => false
def Node.isBlank : Node → Bool | .blank _ => true | _ => false
def Node.isLit : Node → Bool | .lit _ => true | _ => false
/-- `x` in the Section 1 notation: a blank node or an IRI. -/
def Node.isRes : Node → Bool | .lit _ => false | _ => true
def Node.asIRI : Node → Option IRI | .iri i => some i | _ => none

/-- An RDF triple `s p o .`. -/
structure Triple where
  s : Node
  p : Node
  o : Node
deriving DecidableEq, Repr

/-- An RDF graph. A list read as a set (all operations below are set operations). -/
abbrev Graph := List Triple

/-- Shorthand `tr s p o`. -/
def tr (s : Node) (p : IRI) (o : Node) : Triple := ⟨s, .iri p, o⟩

/-- Set equality of graphs (same triples, order and duplicates ignored). -/
def Graph.sameSet (g h : Graph) : Bool := g.all (h.contains ·) && h.all (g.contains ·)

/-- Remove duplicate triples (a graph is a set). -/
def dedup : Graph → Graph
  | [] => []
  | t :: ts => let r := dedup ts; if r.contains t then r else t :: r

/-! ## The abstract syntax of OWL 2 (as needed by the Mapping: every construct of Table 1)

The Mapping names the parts in Section 2.1: OP, OPE, DP, DPE, AP, C, CE, DT, DR, U, F, a,
*:a, lt, as, av. -/

/-- A structural literal `"lex"^^dt`. Table 1 writes plain literals as
`"abc@"^^rdf:PlainLiteral` and `"abc@langTag"^^rdf:PlainLiteral`. -/
structure Literal where
  lex : String
  dt : IRI
deriving DecidableEq, Repr

/-- `a`: an individual, named (`*:a`) or anonymous (`_:a`). -/
inductive Individual where
  | named (i : IRI)
  | anon (b : Nat)
deriving DecidableEq, Repr

/-- OPE: an object property or `ObjectInverseOf( OP )`. -/
inductive OPE where
  | op (p : IRI)
  | inv (p : IRI)
deriving DecidableEq, Repr

/-- DR: data ranges (Structural Specification Section 7). -/
inductive DataRange where
  | datatype (dt : IRI)
  | intersectionOf (drs : List DataRange)
  | unionOf (drs : List DataRange)
  | complementOf (dr : DataRange)
  | oneOf (lts : List Literal)
  /-- `DatatypeRestriction( DT F1 lt1 ... Fn ltn )`. -/
  | restriction (dt : IRI) (fs : List (IRI × Literal))
deriving Repr

/-- CE: class expressions (Structural Specification Section 8). The unqualified and the
qualified cardinality forms are separate constructors, as they are separate rows of Table 1. -/
inductive ClassExpr where
  | cls (c : IRI)
  | intersectionOf (ces : List ClassExpr)
  | unionOf (ces : List ClassExpr)
  | complementOf (ce : ClassExpr)
  | oneOf (as : List Individual)
  | objSome (p : OPE) (ce : ClassExpr)
  | objAll (p : OPE) (ce : ClassExpr)
  | objHasValue (p : OPE) (a : Individual)
  | objHasSelf (p : OPE)
  | objMin (n : Nat) (p : OPE)
  | objMinQ (n : Nat) (p : OPE) (ce : ClassExpr)
  | objMax (n : Nat) (p : OPE)
  | objMaxQ (n : Nat) (p : OPE) (ce : ClassExpr)
  | objExact (n : Nat) (p : OPE)
  | objExactQ (n : Nat) (p : OPE) (ce : ClassExpr)
  /-- `DataSomeValuesFrom( DPE1 ... DPEn DR )`. -/
  | dataSome (ps : List IRI) (dr : DataRange)
  | dataAll (ps : List IRI) (dr : DataRange)
  | dataHasValue (p : IRI) (lt : Literal)
  | dataMin (n : Nat) (p : IRI)
  | dataMinQ (n : Nat) (p : IRI) (dr : DataRange)
  | dataMax (n : Nat) (p : IRI)
  | dataMaxQ (n : Nat) (p : IRI) (dr : DataRange)
  | dataExact (n : Nat) (p : IRI)
  | dataExactQ (n : Nat) (p : IRI) (dr : DataRange)
deriving Repr

/-- av: an annotation value (anonymous individual, IRI, or literal). -/
inductive AnnValue where
  | anon (b : Nat)
  | iri (i : IRI)
  | lit (l : Literal)
deriving DecidableEq, Repr

/-- as: an annotation subject (IRI or anonymous individual). -/
inductive AnnSubject where
  | iri (i : IRI)
  | anon (b : Nat)
deriving DecidableEq, Repr

/-- `Annotation( annotation1 ... annotationn AP av )`. -/
inductive Annotation where
  | mk (anns : List Annotation) (ap : IRI) (av : AnnValue)
deriving Repr

/-- The six entity kinds that can be declared. -/
inductive Entity where
  | cls (i : IRI)
  | datatype (i : IRI)
  | objProp (i : IRI)
  | dataProp (i : IRI)
  | annProp (i : IRI)
  | namedInd (i : IRI)
deriving DecidableEq, Repr

/-- Subproperty expression of `SubObjectPropertyOf`: an OPE or `ObjectPropertyChain(...)`. -/
inductive SubOPE where
  | ope (p : OPE)
  | chain (ps : List OPE)
deriving DecidableEq, Repr

/-- `ax'`: an axiom without its axiom annotations. One constructor per axiom type of Table 1. -/
inductive AxiomBody where
  | declaration (e : Entity)
  | subClassOf (sub sup : ClassExpr)
  | equivalentClasses (ces : List ClassExpr)
  | disjointClasses (ces : List ClassExpr)
  | disjointUnion (c : IRI) (ces : List ClassExpr)
  | subObjectPropertyOf (sub : SubOPE) (sup : OPE)
  | equivalentObjectProperties (ps : List OPE)
  | disjointObjectProperties (ps : List OPE)
  | objectPropertyDomain (p : OPE) (ce : ClassExpr)
  | objectPropertyRange (p : OPE) (ce : ClassExpr)
  | inverseObjectProperties (p q : OPE)
  | functionalObjectProperty (p : OPE)
  | inverseFunctionalObjectProperty (p : OPE)
  | reflexiveObjectProperty (p : OPE)
  | irreflexiveObjectProperty (p : OPE)
  | symmetricObjectProperty (p : OPE)
  | asymmetricObjectProperty (p : OPE)
  | transitiveObjectProperty (p : OPE)
  | subDataPropertyOf (p q : IRI)
  | equivalentDataProperties (ps : List IRI)
  | disjointDataProperties (ps : List IRI)
  | dataPropertyDomain (p : IRI) (ce : ClassExpr)
  | dataPropertyRange (p : IRI) (dr : DataRange)
  | functionalDataProperty (p : IRI)
  | datatypeDefinition (dt : IRI) (dr : DataRange)
  | hasKey (ce : ClassExpr) (ops : List OPE) (dps : List IRI)
  | sameIndividual (as : List Individual)
  | differentIndividuals (as : List Individual)
  | classAssertion (ce : ClassExpr) (a : Individual)
  | objectPropertyAssertion (p : OPE) (a b : Individual)
  | negativeObjectPropertyAssertion (p : OPE) (a b : Individual)
  | dataPropertyAssertion (p : IRI) (a : Individual) (lt : Literal)
  | negativeDataPropertyAssertion (p : IRI) (a : Individual) (lt : Literal)
  | annotationAssertion (ap : IRI) (s : AnnSubject) (v : AnnValue)
  | subAnnotationPropertyOf (p q : IRI)
  | annotationPropertyDomain (p : IRI) (u : IRI)
  | annotationPropertyRange (p : IRI) (u : IRI)
deriving Repr

/-- An axiom `ax` = axiom annotations + `ax'` (Section 2.3: "Let ax' be the axiom that is
obtained from ax by removing all axiom annotations"). -/
structure Axiom where
  anns : List Annotation
  body : AxiomBody
deriving Repr

/-- `Ontology( [ontologyIRI [versionIRI]] Import(...)* annotation* axiom* )`. -/
structure Ontology where
  iri : Option IRI
  version : Option IRI
  imports : List IRI
  anns : List Annotation
  axioms : List Axiom
deriving Repr

/-- Unannotated axiom. -/
def ax (b : AxiomBody) : Axiom := ⟨[], b⟩
/-- Annotation without nested annotations. -/
def ann0 (ap : IRI) (v : AnnValue) : Annotation := .mk [] ap v

/-! ## Generic encoding, structural equivalence, anonymous individuals

`SExp` is an s-expression. `canon*` encodes the abstract syntax, sorting (and de-duplicating)
the arguments that the Structural Specification treats as SETS: annotations, axioms, imports,
the operands of intersection/union/oneOf, the arguments of Equivalent*/Disjoint*/SameIndividual/
DifferentIndividuals, the class list of DisjointUnion, and both HasKey lists. Property chains,
the properties of n-ary data restrictions and facet lists keep their order.
Structural equivalence (Structural Specification Section 3, delegated) is equality of these
encodings: atomic values are compared by equality, "unordered associations without
repetitions" as sorted duplicate-free lists, "ordered associations" as lists, and anonymous
individuals by node ID (Structural Specification 5.6.2: "these two individuals are structurally
equivalent (because they have the same node ID)"). -/

inductive SExp where
  | nat (n : Nat)
  | str (s : String)
  | node (tag : Nat) (args : List SExp)
deriving Repr

def cmpNat (a b : Nat) : Ordering := if a < b then .lt else if a = b then .eq else .gt

def cmpChars : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => match cmpNat a.toNat b.toNat with
    | .eq => cmpChars as bs
    | o => o

mutual
/-- A total order on `SExp` (used only to sort set-valued arguments). -/
def SExp.cmp : SExp → SExp → Ordering
  | .nat a, .nat b => cmpNat a b
  | .nat _, _ => .lt
  | .str _, .nat _ => .gt
  | .str a, .str b => cmpChars a.toList b.toList
  | .str _, .node _ _ => .lt
  | .node _ _, .nat _ => .gt
  | .node _ _, .str _ => .gt
  | .node t as, .node u bs => match cmpNat t u with
    | .eq => SExp.cmpList as bs
    | o => o
def SExp.cmpList : List SExp → List SExp → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => match SExp.cmp a b with
    | .eq => SExp.cmpList as bs
    | o => o
end

def SExp.beq (a b : SExp) : Bool := SExp.cmp a b == .eq

/-- Insert into a sorted list without duplicates. -/
def sinsert (x : SExp) : List SExp → List SExp
  | [] => [x]
  | y :: ys => match SExp.cmp x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: sinsert x ys

/-- Sorted, duplicate-free version of a list (a set). -/
def sset (l : List SExp) : List SExp := l.foldr sinsert []

def tagSet (t : Nat) (l : List SExp) : SExp := .node t (sset l)

def canonIRI (i : IRI) : SExp := .nat i.id
def canonLit (l : Literal) : SExp := .node 1 [.str l.lex, canonIRI l.dt]
def canonInd : Individual → SExp
  | .named i => .node 2 [canonIRI i]
  | .anon b => .node 3 [.nat b]
def canonOPE : OPE → SExp
  | .op p => .node 4 [canonIRI p]
  | .inv p => .node 5 [canonIRI p]

mutual
def canonDR : DataRange → SExp
  | .datatype d => .node 10 [canonIRI d]
  | .intersectionOf l => tagSet 11 (canonDRs l)
  | .unionOf l => tagSet 12 (canonDRs l)
  | .complementOf d => .node 13 [canonDR d]
  | .oneOf lts => tagSet 14 (lts.map canonLit)
  | .restriction d fs => .node 15 (canonIRI d :: fs.map (fun f => .node 16 [canonIRI f.1, canonLit f.2]))
def canonDRs : List DataRange → List SExp
  | [] => []
  | d :: ds => canonDR d :: canonDRs ds
end

mutual
def canonCE : ClassExpr → SExp
  | .cls c => .node 20 [canonIRI c]
  | .intersectionOf l => tagSet 21 (canonCEs l)
  | .unionOf l => tagSet 22 (canonCEs l)
  | .complementOf c => .node 23 [canonCE c]
  | .oneOf as => tagSet 24 (as.map canonInd)
  | .objSome p c => .node 25 [canonOPE p, canonCE c]
  | .objAll p c => .node 26 [canonOPE p, canonCE c]
  | .objHasValue p a => .node 27 [canonOPE p, canonInd a]
  | .objHasSelf p => .node 28 [canonOPE p]
  | .objMin n p => .node 29 [.nat n, canonOPE p]
  | .objMinQ n p c => .node 30 [.nat n, canonOPE p, canonCE c]
  | .objMax n p => .node 31 [.nat n, canonOPE p]
  | .objMaxQ n p c => .node 32 [.nat n, canonOPE p, canonCE c]
  | .objExact n p => .node 33 [.nat n, canonOPE p]
  | .objExactQ n p c => .node 34 [.nat n, canonOPE p, canonCE c]
  | .dataSome ps d => .node 35 [.node 0 (ps.map canonIRI), canonDR d]
  | .dataAll ps d => .node 36 [.node 0 (ps.map canonIRI), canonDR d]
  | .dataHasValue p l => .node 37 [canonIRI p, canonLit l]
  | .dataMin n p => .node 38 [.nat n, canonIRI p]
  | .dataMinQ n p d => .node 39 [.nat n, canonIRI p, canonDR d]
  | .dataMax n p => .node 40 [.nat n, canonIRI p]
  | .dataMaxQ n p d => .node 41 [.nat n, canonIRI p, canonDR d]
  | .dataExact n p => .node 42 [.nat n, canonIRI p]
  | .dataExactQ n p d => .node 43 [.nat n, canonIRI p, canonDR d]
def canonCEs : List ClassExpr → List SExp
  | [] => []
  | c :: cs => canonCE c :: canonCEs cs
end

def canonAV : AnnValue → SExp
  | .anon b => .node 3 [.nat b]
  | .iri i => .node 50 [canonIRI i]
  | .lit l => canonLit l

def canonAS : AnnSubject → SExp
  | .iri i => .node 50 [canonIRI i]
  | .anon b => .node 3 [.nat b]

mutual
def canonAnn : Annotation → SExp
  | .mk anns ap v => .node 51 [tagSet 0 (canonAnns anns), canonIRI ap, canonAV v]
def canonAnns : List Annotation → List SExp
  | [] => []
  | a :: as => canonAnn a :: canonAnns as
end

def canonEntity : Entity → SExp
  | .cls i => .node 60 [canonIRI i]
  | .datatype i => .node 61 [canonIRI i]
  | .objProp i => .node 62 [canonIRI i]
  | .dataProp i => .node 63 [canonIRI i]
  | .annProp i => .node 64 [canonIRI i]
  | .namedInd i => .node 65 [canonIRI i]

def canonSubOPE : SubOPE → SExp
  | .ope p => canonOPE p
  | .chain ps => .node 66 (ps.map canonOPE)

def canonBody : AxiomBody → SExp
  | .declaration e => .node 100 [canonEntity e]
  | .subClassOf a b => .node 101 [canonCE a, canonCE b]
  | .equivalentClasses l => tagSet 102 (canonCEs l)
  | .disjointClasses l => tagSet 103 (canonCEs l)
  | .disjointUnion c l => .node 104 [canonIRI c, tagSet 0 (canonCEs l)]
  | .subObjectPropertyOf s p => .node 105 [canonSubOPE s, canonOPE p]
  | .equivalentObjectProperties l => tagSet 106 (l.map canonOPE)
  | .disjointObjectProperties l => tagSet 107 (l.map canonOPE)
  | .objectPropertyDomain p c => .node 108 [canonOPE p, canonCE c]
  | .objectPropertyRange p c => .node 109 [canonOPE p, canonCE c]
  | .inverseObjectProperties p q => .node 110 [canonOPE p, canonOPE q]
  | .functionalObjectProperty p => .node 111 [canonOPE p]
  | .inverseFunctionalObjectProperty p => .node 112 [canonOPE p]
  | .reflexiveObjectProperty p => .node 113 [canonOPE p]
  | .irreflexiveObjectProperty p => .node 114 [canonOPE p]
  | .symmetricObjectProperty p => .node 115 [canonOPE p]
  | .asymmetricObjectProperty p => .node 116 [canonOPE p]
  | .transitiveObjectProperty p => .node 117 [canonOPE p]
  | .subDataPropertyOf p q => .node 118 [canonIRI p, canonIRI q]
  | .equivalentDataProperties l => tagSet 119 (l.map canonIRI)
  | .disjointDataProperties l => tagSet 120 (l.map canonIRI)
  | .dataPropertyDomain p c => .node 121 [canonIRI p, canonCE c]
  | .dataPropertyRange p d => .node 122 [canonIRI p, canonDR d]
  | .functionalDataProperty p => .node 123 [canonIRI p]
  | .datatypeDefinition d r => .node 124 [canonIRI d, canonDR r]
  | .hasKey c ops dps => .node 125 [canonCE c, tagSet 0 (ops.map canonOPE), tagSet 0 (dps.map canonIRI)]
  | .sameIndividual l => tagSet 126 (l.map canonInd)
  | .differentIndividuals l => tagSet 127 (l.map canonInd)
  | .classAssertion c a => .node 128 [canonCE c, canonInd a]
  | .objectPropertyAssertion p a b => .node 129 [canonOPE p, canonInd a, canonInd b]
  | .negativeObjectPropertyAssertion p a b => .node 130 [canonOPE p, canonInd a, canonInd b]
  | .dataPropertyAssertion p a l => .node 131 [canonIRI p, canonInd a, canonLit l]
  | .negativeDataPropertyAssertion p a l => .node 132 [canonIRI p, canonInd a, canonLit l]
  | .annotationAssertion ap s v => .node 133 [canonIRI ap, canonAS s, canonAV v]
  | .subAnnotationPropertyOf p q => .node 134 [canonIRI p, canonIRI q]
  | .annotationPropertyDomain p u => .node 135 [canonIRI p, canonIRI u]
  | .annotationPropertyRange p u => .node 136 [canonIRI p, canonIRI u]

def canonAxiom (a : Axiom) : SExp := .node 150 [tagSet 0 (canonAnns a.anns), canonBody a.body]

def canonOpt : Option IRI → SExp
  | none => .node 0 []
  | some i => .node 1 [canonIRI i]

def canonOntology (o : Ontology) : SExp :=
  .node 200 [canonOpt o.iri, canonOpt o.version, tagSet 0 (o.imports.map canonIRI),
    tagSet 0 (canonAnns o.anns), tagSet 0 (o.axioms.map canonAxiom)]

/-- Structural equivalence of ontologies: equality of canonical encodings (anonymous
individuals compared by node ID, as Structural Specification 5.6.2 says). -/
def structEquiv (o1 o2 : Ontology) : Bool := SExp.beq (canonOntology o1) (canonOntology o2)

/-- Structural equivalence of axioms. -/
def axEquiv (a b : Axiom) : Bool := SExp.beq (canonAxiom a) (canonAxiom b)
/-- Structural equivalence of annotations. -/
def annEquiv (a b : Annotation) : Bool := SExp.beq (canonAnn a) (canonAnn b)

mutual
/-- The node IDs of all anonymous individuals occurring in an encoded term (tag 3). -/
def SExp.anons : SExp → List Nat
  | .nat _ => []
  | .str _ => []
  | .node 3 [.nat b] => [b]
  | .node _ args => SExp.anonsList args
def SExp.anonsList : List SExp → List Nat
  | [] => []
  | a :: as => SExp.anons a ++ SExp.anonsList as
end

/-- One more than the largest anonymous-individual node ID of `o` (0 if none). Fresh blank
nodes of the forward mapping are numbered from here, so they never clash with `_:a`. -/
def freshStart (o : Ontology) : Nat :=
  (SExp.anons (canonOntology o)).foldl (fun m b => max m (b + 1)) 0

/-! ## Arity restrictions the Mapping relies on

Table 1 distinguishes rows by arity ("n ≥ 2", "n > 2"), and the reverse tables require
"n ≥ 2" for lists. The Structural Specification fixes the minimal arities; they are collected
here as a Boolean well-formedness check (only arities, no typing). -/

mutual
def DataRange.arityOK : DataRange → Bool
  | .datatype _ => true
  | .intersectionOf l => l.length ≥ 2 && DataRange.arityOKs l
  | .unionOf l => l.length ≥ 2 && DataRange.arityOKs l
  | .complementOf d => d.arityOK
  | .oneOf l => l.length ≥ 1
  | .restriction _ fs => fs.length ≥ 1
def DataRange.arityOKs : List DataRange → Bool
  | [] => true
  | d :: ds => d.arityOK && DataRange.arityOKs ds
end

mutual
def ClassExpr.arityOK : ClassExpr → Bool
  | .cls _ => true
  | .intersectionOf l => l.length ≥ 2 && ClassExpr.arityOKs l
  | .unionOf l => l.length ≥ 2 && ClassExpr.arityOKs l
  | .complementOf c => c.arityOK
  | .oneOf l => l.length ≥ 1
  | .objSome _ c | .objAll _ c | .objMinQ _ _ c | .objMaxQ _ _ c | .objExactQ _ _ c => c.arityOK
  | .dataSome ps d | .dataAll ps d => ps.length ≥ 1 && d.arityOK
  | .dataMinQ _ _ d | .dataMaxQ _ _ d | .dataExactQ _ _ d => d.arityOK
  | _ => true
def ClassExpr.arityOKs : List ClassExpr → Bool
  | [] => true
  | c :: cs => c.arityOK && ClassExpr.arityOKs cs
end

def AxiomBody.arityOK : AxiomBody → Bool
  | .subClassOf a b => a.arityOK && b.arityOK
  | .equivalentClasses l | .disjointClasses l => l.length ≥ 2 && ClassExpr.arityOKs l
  | .disjointUnion _ l => l.length ≥ 2 && ClassExpr.arityOKs l
  | .subObjectPropertyOf (.chain ps) _ => ps.length ≥ 2
  | .equivalentObjectProperties l | .disjointObjectProperties l => l.length ≥ 2
  | .equivalentDataProperties l | .disjointDataProperties l => l.length ≥ 2
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c => c.arityOK
  | .dataPropertyRange _ d | .datatypeDefinition _ d => d.arityOK
  | .hasKey c ops dps => c.arityOK && (ops.length + dps.length ≥ 1)
  | .sameIndividual l | .differentIndividuals l => l.length ≥ 2
  | .classAssertion c _ => c.arityOK
  | _ => true

/-- Arity well-formedness of an ontology; a version IRI needs an ontology IRI. -/
def Ontology.arityOK (o : Ontology) : Bool :=
  o.axioms.all (fun a => a.body.arityOK) && (o.iri.isSome || o.version.isNone)

end Owl2Verify.SemWeb.Full.OwlMappingRdf
