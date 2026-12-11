import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlDirect

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlParse

  SPARQL 1.1 Entailment Regimes, Appendix B and B.1: parsing basic graph
  patterns into objects of the extended OWL 2 structural specification, in full
  for the constructs of the OWL 2 Mapping to RDF Graphs (W3C Recommendation 11
  December 2012, §3), which Appendix B.1 says the parsing "follows closely":

  * Table 3 (RDF lists), Table 4 (ontology header), Tables 5 and 6 (OWL 1 DL
    compatibility: redundant triples, additional declaration triples), Table 7
    (declarations, also reified ones), Table 8 (reification blank nodes RIND),
    Table 9 + Appendix B.1 table (CE/DR/OPE/DPE/AP initialised from AllDecl,
    variables allowed), Table 11 (object property expressions), Table 12 and 14
    (data ranges), Table 13 and 15 (class expressions), Table 16 (axioms without
    annotations), Table 18 (OWL 1 DL compatibility axioms), Table 10 / end of
    §3.2.5 (annotation assertions for annotation properties);
  * Appendix B CP 1 – CP 4, the typing constraints, the B.1 restriction that
    facet IRIs and cardinalities are not variables, and the CP 4 rule on
    undeclared variables;
  * a concrete `OwlDirectBackground` (`parsedBackground`) in which O(G), AllDecl
    and OE are these parsers; only OWL 2 Direct Semantics entailment,
    consistency and the OWL 2 DL global restrictions stay PARAMETERS.

  Modelling notes (deviations from the step-by-step, triple-removing process of
  the Mapping, which is not deterministic as written):
  * Expressions are computed recursively ("CE(x) for a blank node x is the
    expression of the pattern whose triples have subject x") with fuel
    `|BGP| + 1`; cyclic structures run out of fuel and fail.
  * "Matched triples are removed": a triple counts as consumed (`isAux`) if its
    subject is the ontology header node, a reification node (RIND), an RDF list
    cell (rdf:first / rdf:rest / rdf:type rdf:List), a facet node of a datatype
    restriction, or a blank node with a parsed expression and the predicate
    belongs to that expression's pattern; also the redundant triples of Table 5.
    Every other triple must match a row of Table 16/18 ("At the end of this
    process, the graph G MUST be empty"), else parsing fails.
  * Axiom annotations (Table 17) and annotations of annotations are checked for
    their main triple but dropped (they carry no semantics under the Direct
    Semantics, §7.1); ontology annotations likewise.
  * Lists are not checked for shared tails across different lists (Table 3
    "MUST NOT be possible to match the list pattern to two maximal subsets");
    a single list must not revisit a cell.
  * NN_INT(n) accepts typed literals with an unsigned digit string and an
    integer-derived XSD datatype or xsd:decimal.
  * When a blank node carries two competing patterns (e.g. both owl:unionOf and
    owl:intersectionOf) the first in table order is taken.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull
namespace OwlParse

/-! ## Objects of the extended OWL 2 structural specification -/

/-- Min / max / exact cardinality restrictions. -/
inductive CardKind where
  | min | max | exact
  deriving DecidableEq, Repr

/-- The object property characteristics of Table 16. -/
inductive PropChar where
  | functional | inverseFunctional | reflexive | irreflexive | symmetric | asymmetric | transitive
  deriving DecidableEq, Repr

/-- Object property expressions (Table 11): `OPE(*:x)` for a declared object
  property (or object property variable, B.1) and `ObjectInverseOf(OPE(*:y))`. -/
inductive OPEx where
  | prop (e : EntityRef)
  | inverse (e : EntityRef)
  deriving DecidableEq, Repr

/-- Data ranges (Tables 12 and 14).  Facet IRIs are IRIs, not variables (B.1
  "Variables are not allowed in the mapping for facet restrictions in the last
  column of Table 12 for *:wi"). -/
inductive DRx where
  | datatype (e : EntityRef)
  | intersectionOf (l : List DRx)
  | unionOf (l : List DRx)
  | complementOf (d : DRx)
  | oneOf (l : List LiteralE)
  | restriction (dt : EntityRef) (facets : List (IRI × LiteralE))
  deriving Repr

/-- Class expressions (Tables 13 and 15).  Cardinalities are numbers, never
  variables (B.1 "the n that denotes a non-negative integer in cardinality
  restrictions is not redefined"). -/
inductive CEx where
  | cls (e : EntityRef)
  | intersectionOf (l : List CEx)
  | unionOf (l : List CEx)
  | complementOf (c : CEx)
  | oneOf (l : List EntityRef)
  | objSome (p : OPEx) (c : CEx)
  | objAll (p : OPEx) (c : CEx)
  | objHasValue (p : OPEx) (i : EntityRef)
  | objHasSelf (p : OPEx)
  | objCard (k : CardKind) (n : Nat) (p : OPEx) (c : Option CEx)
  | dataSome (ps : List EntityRef) (d : DRx)
  | dataAll (ps : List EntityRef) (d : DRx)
  | dataHasValue (p : EntityRef) (l : LiteralE)
  | dataCard (k : CardKind) (n : Nat) (p : EntityRef) (d : Option DRx)
  deriving Repr

/-- Axioms (Table 16, Table 18, declarations, annotation axioms). -/
inductive AxiomX where
  | declaration (et : EntityType) (e : EntityRef)
  | subClassOf (c d : CEx)
  | equivalentClasses (l : List CEx)
  | disjointClasses (l : List CEx)
  | disjointUnion (c : CEx) (l : List CEx)
  | subObjectPropertyOf (p q : OPEx)
  | subObjectPropertyOfChain (chain : List OPEx) (q : OPEx)
  | equivalentObjectProperties (p q : OPEx)
  | disjointObjectProperties (l : List OPEx)
  | objectPropertyDomain (p : OPEx) (c : CEx)
  | objectPropertyRange (p : OPEx) (c : CEx)
  | inverseObjectProperties (p q : OPEx)
  | objectPropertyCharacteristic (k : PropChar) (p : OPEx)
  | subDataPropertyOf (p q : EntityRef)
  | equivalentDataProperties (p q : EntityRef)
  | disjointDataProperties (l : List EntityRef)
  | dataPropertyDomain (p : EntityRef) (c : CEx)
  | dataPropertyRange (p : EntityRef) (d : DRx)
  | functionalDataProperty (p : EntityRef)
  | datatypeDefinition (dt : EntityRef) (d : DRx)
  | hasKey (c : CEx) (ops : List OPEx) (dps : List EntityRef)
  | sameIndividual (l : List IndividualE)
  | differentIndividuals (l : List IndividualE)
  | classAssertion (c : CEx) (a : IndividualE)
  | objectPropertyAssertion (p : OPEx) (a b : IndividualE)
  | negativeObjectPropertyAssertion (p : OPEx) (a b : IndividualE)
  | dataPropertyAssertion (p : EntityRef) (a : IndividualE) (l : LiteralE)
  | negativeDataPropertyAssertion (p : EntityRef) (a : IndividualE) (l : LiteralE)
  | annotationAssertion (ap : EntityRef) (s : PTerm) (v : PTerm)
  | subAnnotationPropertyOf (p q : EntityRef)
  | annotationPropertyDomain (p : EntityRef) (d : EntityRef)
  | annotationPropertyRange (p : EntityRef) (r : EntityRef)
  deriving Repr

/-! ## Helpers on BGPs (read as RDF graphs "which may also contain variables in any position") -/

abbrev Decls := List (EntityType × EntityRef)

def iriP (i : IRI) : PTerm := .term (.iri i)

/-- Objects `o` of the triples `s p o`. -/
def objs (B : BGP) (s : PTerm) (p : IRI) : List PTerm :=
  B.filterMap fun tp => if tp.s = s ∧ tp.p = iriP p then some tp.o else none

/-- The only element of a one-element list. -/
def single? {α : Type} : List α → Option α
  | [a] => some a
  | _ => none

def hasType (B : BGP) (s : PTerm) (T : IRI) : Bool :=
  B.contains ⟨s, iriP (rdf "type"), iriP T⟩

def isBNodeP : PTerm → Bool
  | .term (.bnode _) => true
  | _ => false

def isIriOrBNodeP : PTerm → Bool
  | .term (.iri _) => true
  | .term (.bnode _) => true
  | _ => false

/-- `*:x` declared with entity type `et` in `d` (B.1: `*:x` is an IRI or a variable). -/
def declared (d : Decls) (et : EntityType) (x : PTerm) : Option EntityRef :=
  match x.toRef with
  | some r => if d.contains (et, r) then some r else none
  | none => none

/-! ## Table 3: RDF lists -/

/-- Items and cells of the list with main node `x` ("SEQ" = `rdf:nil`; a cell
  `_:x rdf:first y . _:x rdf:rest z`); fails on a revisited cell. -/
def listItems (B : BGP) : Nat → PTerm → Option (List PTerm × List PTerm)
  | 0, _ => none
  | n + 1, x =>
    if x = iriP (rdf "nil") then some ([], [])
    else if isBNodeP x then
      match single? (objs B x (rdf "first")), single? (objs B x (rdf "rest")) with
      | some y, some z => (listItems B n z).bind fun r =>
          if r.2.contains x then none else some (y :: r.1, x :: r.2)
      | _, _ => none
    else none

/-- `T(SEQ y1 ... yn)` matched at node `x`: the items. -/
def seqOf (B : BGP) (x : PTerm) : Option (List PTerm) :=
  (listItems B (B.length + 1) x).map Prod.fst

/-! ## NN_INT -/

def isDigitChar (c : Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')

/-- Datatypes whose literals with an unsigned digit string denote non-negative integers. -/
def nnIntTypes : List IRI :=
  ["integer", "nonNegativeInteger", "positiveInteger", "int", "long", "short", "byte",
   "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte", "decimal"].map xsd

/-- "The notation NN_INT(n) can be matched to any literal whose value n is a
  nonnegative integer." (Never a variable: B.1.) -/
def nnInt : PTerm → Option Nat
  | .term (.lit (.typed l dt)) =>
    let cs := match l.toList with
      | '+' :: r => r
      | r => r
    if nnIntTypes.contains dt && !cs.isEmpty && cs.all isDigitChar then some (ofDigits cs) else none
  | _ => none

/-- The literal `"true"^^xsd:boolean` (owl:hasSelf). -/
def trueLit : PTerm := .term (.lit (.typed "true" (xsd "boolean")))

/-! ## Table 9 / B.1: OPE, DPE, AP; Table 11 -/

/-- OPE(x): a declared object property (or object property variable), or
  Table 11 "_:x owl:inverseOf *:y . { OPE(_:x) = ε and OPE(*:y) ≠ ε } ↦
  ObjectInverseOf( OPE(*:y) )". -/
def opeOf (B : BGP) (d : Decls) (x : PTerm) : Option OPEx :=
  match x.toRef with
  | some _ => (declared d .objectProperty x).map .prop
  | none =>
    if isBNodeP x then
      match single? (objs B x (owl "inverseOf")) with
      | some y => (declared d .objectProperty y).map .inverse
      | none => none
    else none

/-- DPE(x) (Table 9 / B.1). -/
def dpeOf (d : Decls) (x : PTerm) : Option EntityRef := declared d .dataProperty x
/-- AP(x) (Table 9 / B.1). -/
def apOf (d : Decls) (x : PTerm) : Option EntityRef := declared d .annotationProperty x

/-! ## Table 12 and 14: data ranges -/

/-- A facet node of a datatype restriction: "_:zi *:wi lti" (exactly one
  triple; `*:wi` an IRI). -/
def facetOf (B : BGP) (z : PTerm) : Option (IRI × LiteralE) :=
  if !isBNodeP z then none
  else match B.filter (fun tp => tp.s = z) with
    | [tp] => match tp.p, tp.o.toLiteralE with
      | .term (.iri w), some lt => some (w, lt)
      | _, _ => none
    | _ => none

/-- DR(x): Table 9 for `*:x` (declared datatypes and datatype variables),
  Table 12 (DataIntersectionOf, DataUnionOf, DataComplementOf, DataOneOf,
  DatatypeRestriction) and Table 14 (owl:DataRange with owl:oneOf). -/
def drOf (B : BGP) (d : Decls) : Nat → PTerm → Option DRx
  | 0, _ => none
  | n + 1, x =>
    match x.toRef with
    | some _ => (declared d .datatype x).map .datatype
    | none =>
    if !isBNodeP x then none
    else if hasType B x (rdfs "Datatype") then
      match single? (objs B x (owl "intersectionOf")) with
      | some l => (seqOf B l).bind fun ys =>
          if 2 ≤ ys.length then (ys.mapM (drOf B d n)).map .intersectionOf else none
      | none =>
      match single? (objs B x (owl "unionOf")) with
      | some l => (seqOf B l).bind fun ys =>
          if 2 ≤ ys.length then (ys.mapM (drOf B d n)).map .unionOf else none
      | none =>
      match single? (objs B x (owl "datatypeComplementOf")) with
      | some y => (drOf B d n y).map .complementOf
      | none =>
      match single? (objs B x (owl "oneOf")) with
      | some l => (seqOf B l).bind fun ys =>
          if 1 ≤ ys.length then (ys.mapM PTerm.toLiteralE).map .oneOf else none
      | none =>
      match single? (objs B x (owl "onDatatype")), single? (objs B x (owl "withRestrictions")) with
      | some y, some l =>
        match declared d .datatype y with
        | some dt => (seqOf B l).bind fun zs => (zs.mapM (facetOf B)).map (.restriction dt)
        | none => none
      | _, _ => none
    else if hasType B x (owl "DataRange") then
      match single? (objs B x (owl "oneOf")) with
      | some l => (seqOf B l).bind fun ys =>
          if ys.isEmpty then some (.complementOf (.datatype (.iri (rdfs "Literal"))))
          else (ys.mapM PTerm.toLiteralE).map .oneOf
      | none => none
    else none

/-! ## Table 13 and 15: class expressions -/

/-- The cardinality predicates of Table 13: (predicate, kind, qualified?). -/
def cardPreds : List (IRI × CardKind × Bool) :=
  [(owl "minQualifiedCardinality", .min, true), (owl "maxQualifiedCardinality", .max, true),
   (owl "qualifiedCardinality", .exact, true), (owl "minCardinality", .min, false),
   (owl "maxCardinality", .max, false), (owl "cardinality", .exact, false)]

def cardOf (B : BGP) (x : PTerm) : Option (CardKind × Nat × Bool) :=
  cardPreds.findSome? fun c => ((single? (objs B x c.1)).bind nnInt).map fun n => (c.2.1, n, c.2.2)

/-- CE(x): Table 9 for `*:x` (declared classes and class variables), Table 13
  (Boolean connectives, enumerations, object and data restrictions) and Table 15
  (OWL 1 DL forms with empty or singleton lists). -/
def ceOf (B : BGP) (d : Decls) : Nat → PTerm → Option CEx
  | 0, _ => none
  | n + 1, x =>
    match x.toRef with
    | some _ => (declared d .class_ x).map .cls
    | none =>
    if !isBNodeP x then none
    else if hasType B x (owl "Class") then
      match single? (objs B x (owl "intersectionOf")) with
      | some l => (seqOf B l).bind fun ys => match ys with
          | [] => some (.cls (.iri (owl "Thing")))
          | [y] => ceOf B d n y
          | _ => (ys.mapM (ceOf B d n)).map .intersectionOf
      | none =>
      match single? (objs B x (owl "unionOf")) with
      | some l => (seqOf B l).bind fun ys => match ys with
          | [] => some (.cls (.iri (owl "Nothing")))
          | [y] => ceOf B d n y
          | _ => (ys.mapM (ceOf B d n)).map .unionOf
      | none =>
      match single? (objs B x (owl "complementOf")) with
      | some y => (ceOf B d n y).map .complementOf
      | none =>
      match single? (objs B x (owl "oneOf")) with
      | some l => (seqOf B l).bind fun ys =>
          if ys.isEmpty then some (.cls (.iri (owl "Nothing"))) else (ys.mapM PTerm.toRef).map .oneOf
      | none => none
    else if hasType B x (owl "Restriction") then
      let svf := single? (objs B x (owl "someValuesFrom"))
      let avf := single? (objs B x (owl "allValuesFrom"))
      let hv := single? (objs B x (owl "hasValue"))
      let hs := single? (objs B x (owl "hasSelf"))
      let card := cardOf B x
      let onC := single? (objs B x (owl "onClass"))
      let onD := single? (objs B x (owl "onDataRange"))
      match single? (objs B x (owl "onProperty")) with
      | some y =>
        match opeOf B d y with
        | some p =>
          if let some z := svf then (ceOf B d n z).map (.objSome p)
          else if let some z := avf then (ceOf B d n z).map (.objAll p)
          else if let some z := hv then z.toRef.map (.objHasValue p)
          else if let some z := hs then (if z = trueLit then some (.objHasSelf p) else none)
          else match card with
            | some (k, m, true) => (onC.bind (ceOf B d n)).map fun c => .objCard k m p (some c)
            | some (k, m, false) => some (.objCard k m p none)
            | none => none
        | none =>
        match dpeOf d y with
        | some p =>
          if let some z := svf then (drOf B d n z).map (.dataSome [p])
          else if let some z := avf then (drOf B d n z).map (.dataAll [p])
          else if let some z := hv then z.toLiteralE.map (.dataHasValue p)
          else match card with
            | some (k, m, true) => (onD.bind (drOf B d n)).map fun r => .dataCard k m p (some r)
            | some (k, m, false) => some (.dataCard k m p none)
            | none => none
        | none => none
      | none =>
        match single? (objs B x (owl "onProperties")) with
        | some l => (seqOf B l).bind fun ys =>
            if ys.isEmpty then none
            else (ys.mapM (dpeOf d)).bind fun ps =>
              if let some z := svf then (drOf B d n z).map (.dataSome ps)
              else if let some z := avf then (drOf B d n z).map (.dataAll ps)
              else none
        | none => none
    else none

/-! ## Consumed ("removed") triples -/

/-- Predicates of the expression patterns of Tables 11–15. -/
def exprPreds : List IRI :=
  ["intersectionOf", "unionOf", "complementOf", "oneOf", "onProperty", "onProperties",
   "someValuesFrom", "allValuesFrom", "hasValue", "hasSelf", "minQualifiedCardinality",
   "maxQualifiedCardinality", "qualifiedCardinality", "minCardinality", "maxCardinality",
   "cardinality", "onClass", "onDataRange", "datatypeComplementOf", "onDatatype",
   "withRestrictions", "inverseOf"].map owl

/-- Types of expression nodes (incl. the redundant ones removed by Table 5). -/
def exprTypes : List IRI := [owl "Class", owl "Restriction", rdfs "Datatype", owl "DataRange", rdfs "Class"]

/-- Table 8 "Identifying Reification Blank Nodes". -/
def rindTypes : List IRI :=
  ["Axiom", "Annotation", "AllDisjointClasses", "AllDisjointProperties", "AllDifferent",
   "NegativePropertyAssertion"].map owl

/-- The property types of Table 5 (for which `x rdf:type rdf:Property` is redundant). -/
def propertyTypes : List IRI :=
  ["ObjectProperty", "FunctionalProperty", "InverseFunctionalProperty", "TransitiveProperty",
   "DatatypeProperty", "AnnotationProperty", "OntologyProperty"].map owl

def isRind (B : BGP) (x : PTerm) : Bool := isBNodeP x && rindTypes.any (hasType B x)

/-- Table 4: the ontology header node (`x rdf:type owl:Ontology`, x an IRI or blank node). -/
def isHeader (B : BGP) (x : PTerm) : Bool := isIriOrBNodeP x && hasType B x (owl "Ontology")

def isListCell (B : BGP) (x : PTerm) : Bool := isBNodeP x && !(objs B x (rdf "first")).isEmpty

def isFacetNode (B : BGP) (x : PTerm) : Bool :=
  isBNodeP x && B.any (fun tp => tp.p == iriP (rdf "first") && tp.o == x) &&
    B.any (fun tp => tp.s == x && owl2FacetNames.any (fun f => tp.p == iriP f))

/-- A blank node whose expression (CE, DR or OPE) is defined. -/
def isExprNode (B : BGP) (d : Decls) (fuel : Nat) (x : PTerm) : Bool :=
  isBNodeP x && ((ceOf B d fuel x).isSome || (drOf B d fuel x).isSome || (opeOf B d x).isSome)

/-- A triple consumed by the header, reification, list, facet or expression
  patterns, or removed by Table 5. -/
def isAux (B : BGP) (d : Decls) (fuel : Nat) (tp : TriplePattern) : Bool :=
  let isTypeTo (T : IRI) := tp.p == iriP (rdf "type") && tp.o == iriP T
  isHeader B tp.s || isRind B tp.s ||
  (isListCell B tp.s && (tp.p == iriP (rdf "first") || tp.p == iriP (rdf "rest") || isTypeTo (rdf "List"))) ||
  isFacetNode B tp.s ||
  (isExprNode B d fuel tp.s &&
    (exprPreds.any (fun p => tp.p == iriP p) || exprTypes.any isTypeTo)) ||
  (isTypeTo (rdfs "Class") &&
    [owl "Class", rdfs "Datatype", owl "DataRange", owl "Restriction"].any (hasType B tp.s)) ||
  (isTypeTo (rdf "Property") && propertyTypes.any (hasType B tp.s))

/-! ## Table 7 (with Table 6): Decl(BGP) -/

/-- The declaration types of Table 7 / Table 16 (owl:OntologyProperty becomes
  owl:AnnotationProperty by Table 6). -/
def declTypes : List (IRI × EntityType) :=
  [(owl "Class", .class_), (rdfs "Datatype", .datatype), (owl "ObjectProperty", .objectProperty),
   (owl "DatatypeProperty", .dataProperty), (owl "AnnotationProperty", .annotationProperty),
   (owl "NamedIndividual", .namedIndividual), (owl "OntologyProperty", .annotationProperty)]

/-- Table 6: characteristics that add an object-property declaration. -/
def table6ObjectTypes : List IRI := ["InverseFunctionalProperty", "TransitiveProperty", "SymmetricProperty"].map owl

/-- CP 2 "Compute Decl(BGP) as specified in Section 3.1 of the OWL 2 Mapping to
  RDF graphs specification with the difference that import statements do not
  result in the addition of triples": Table 7 (plain and reified declarations)
  after the Table 6 replacements. -/
def declOf (B : BGP) : Decls :=
  (B.filterMap fun tp =>
    if tp.p = iriP (rdf "type") then
      match tp.o with
      | .term (.iri T) =>
        match declTypes.lookup T with
        | some et => tp.s.toRef.map fun r => (et, r)
        | none => if table6ObjectTypes.contains T then tp.s.toRef.map fun r => (.objectProperty, r) else none
      | _ => none
    else none) ++
  (B.filterMap fun tp =>
    if tp.p = iriP (rdf "type") ∧ tp.o = iriP (owl "Axiom") then
      match single? (objs B tp.s (owl "annotatedSource")), single? (objs B tp.s (owl "annotatedProperty")),
            single? (objs B tp.s (owl "annotatedTarget")) with
      | some y, some p, some (.term (.iri T)) =>
        if p = iriP (rdf "type") then
          match declTypes.lookup T, y.toRef with
          | some et, some r => some (et, r)
          | _, _ => none
        else none
      | _, _, _ => none
    else none)

/-- CP 2 "Initialize AllDecl(BGP) as the union of Decl(BGP) and declarations
  from O(SG)", together with the built-in declarations (Table 5 of the
  Structural Specification, §7.3). -/
def allDecl (B : BGP) (fromOSG : List (EntityType × IRI)) : Decls :=
  declOf B ++ fromOSG.map (fun p => (p.1, .iri p.2)) ++ builtinDecls

/-! ## Table 16 and 18: axioms -/

def propCharTypes : List (IRI × PropChar) :=
  [(owl "InverseFunctionalProperty", .inverseFunctional), (owl "ReflexiveProperty", .reflexive),
   (owl "IrreflexiveProperty", .irreflexive), (owl "SymmetricProperty", .symmetric),
   (owl "AsymmetricProperty", .asymmetric), (owl "TransitiveProperty", .transitive)]

def _root_.Owl2Verify.SemWeb.Full.SparqlEntailmentFull.EntityRef.toPTerm : EntityRef → PTerm
  | .iri i => .term (.iri i)
  | .var v => .var v

/-- "x *:y z / x *:y lt / x *:y xlt" for a property `*:y`: ObjectPropertyAssertion
  if OPE(*:y) ≠ ε, DataPropertyAssertion if DPE(*:y) ≠ ε, annotation
  (Table 10, AnnotationAssertion) if AP(*:y) ≠ ε. -/
def assertionOf (B : BGP) (d : Decls) (tp : TriplePattern) : Option (List AxiomX) :=
  match tp.p.toRef with
  | none => none
  | some _ =>
    match opeOf B d tp.p with
    | some q => match tp.s.toIndividual, tp.o.toIndividual with
      | some a, some b => some [.objectPropertyAssertion q a b]
      | _, _ => none
    | none =>
    match dpeOf d tp.p with
    | some q => match tp.s.toIndividual, tp.o.toLiteralE with
      | some a, some l => some [.dataPropertyAssertion q a l]
      | _, _ => none
    | none => (apOf d tp.p).map fun q => [.annotationAssertion q tp.s tp.o]

/-- Table 16 "Parsing of Axioms without Annotations" (and Table 18) for one
  triple that is not consumed by an expression, list, header or reification
  pattern.  `none` if no row matches ("It MUST be possible to disambiguate all
  IRIs and variables"; "At the end of this process, the graph G MUST be empty"). -/
def axiomOf (B : BGP) (d : Decls) (fuel : Nat) (tp : TriplePattern) : Option (List AxiomX) :=
  let ce := ceOf B d fuel
  let dr := drOf B d fuel
  let ope := opeOf B d
  let dpe := dpeOf d
  let ap := apOf d
  let s := tp.s
  let o := tp.o
  let classAssertion : Option (List AxiomX) :=
    (ce o).bind fun c => s.toIndividual.map fun a => [.classAssertion c a]
  let both {α β : Type} (f : PTerm → Option α) (g : PTerm → Option β) : Option (α × β) :=
    match f s, g o with
    | some a, some b => some (a, b)
    | _, _ => none
  let seqWith {α : Type} (f : PTerm → Option α) (min : Nat) : Option (List α) :=
    (seqOf B o).bind fun ys => if min ≤ ys.length then ys.mapM f else none
  let table18 (mk : List CEx → CEx) (empty : CEx) : Option (List AxiomX) :=
    match s.toRef, ce s with
    | some _, some c => (seqOf B o).bind fun ys => match ys with
      | [] => some [.equivalentClasses [c, empty]]
      | [y] => (ce y).map fun e => [.equivalentClasses [c, e]]
      | _ => (ys.mapM ce).map fun es => [.equivalentClasses [c, mk es]]
    | _, _ => none
  if tp.p = iriP (rdf "type") then
    match o with
    | .term (.iri T) =>
      match declTypes.lookup T with
      | some et => s.toRef.map fun r => [.declaration et r]
      | none =>
      if T = owl "FunctionalProperty" then
        match ope s with
        | some q => some [.objectPropertyCharacteristic .functional q]
        | none => (dpe s).map fun q => [.functionalDataProperty q]
      else match propCharTypes.lookup T with
      | some k => (ope s).map fun q =>
          (if table6ObjectTypes.contains T then
            (match s.toRef with
             | some r => [AxiomX.declaration .objectProperty r]
             | none => []) else []) ++ [.objectPropertyCharacteristic k q]
      | none =>
      if T = owl "DeprecatedClass" ∨ T = owl "DeprecatedProperty" then
        s.toRef.map fun r => [.annotationAssertion (.iri (owl "deprecated")) r.toPTerm trueLit]
      else classAssertion
    | _ => classAssertion
  else if tp.p = iriP (rdfs "subClassOf") then
    (both ce ce).map fun (c, e) => [.subClassOf c e]
  else if tp.p = iriP (owl "equivalentClass") then
    match both ce ce with
    | some (c, e) => some [.equivalentClasses [c, e]]
    | none => match s.toRef, both dr dr with
      | some _, some (a, b) => match a with
        | .datatype r => some [.datatypeDefinition r b]
        | _ => none
      | _, _ => none
  else if tp.p = iriP (owl "disjointWith") then
    (both ce ce).map fun (c, e) => [.disjointClasses [c, e]]
  else if tp.p = iriP (owl "disjointUnionOf") then
    match s.toRef, ce s with
    | some _, some c => (seqWith ce 2).map fun es => [.disjointUnion c es]
    | _, _ => none
  else if tp.p = iriP (rdfs "subPropertyOf") then
    match both ope ope with
    | some (p, q) => some [.subObjectPropertyOf p q]
    | none => match both dpe dpe with
      | some (p, q) => some [.subDataPropertyOf p q]
      | none => (both ap ap).map fun (p, q) => [.subAnnotationPropertyOf p q]
  else if tp.p = iriP (owl "propertyChainAxiom") then
    match ope s with
    | some q => (seqWith ope 2).map fun ps => [.subObjectPropertyOfChain ps q]
    | none => none
  else if tp.p = iriP (owl "equivalentProperty") then
    match both ope ope with
    | some (p, q) => some [.equivalentObjectProperties p q]
    | none => (both dpe dpe).map fun (p, q) => [.equivalentDataProperties p q]
  else if tp.p = iriP (owl "propertyDisjointWith") then
    match both ope ope with
    | some (p, q) => some [.disjointObjectProperties [p, q]]
    | none => (both dpe dpe).map fun (p, q) => [.disjointDataProperties [p, q]]
  else if tp.p = iriP (rdfs "domain") then
    match both ope ce with
    | some (p, c) => some [.objectPropertyDomain p c]
    | none => match both dpe ce with
      | some (p, c) => some [.dataPropertyDomain p c]
      | none => (both ap PTerm.toRef).map fun (p, r) => [.annotationPropertyDomain p r]
  else if tp.p = iriP (rdfs "range") then
    match both ope ce with
    | some (p, c) => some [.objectPropertyRange p c]
    | none => match both dpe dr with
      | some (p, r) => some [.dataPropertyRange p r]
      | none => (both ap PTerm.toRef).map fun (p, r) => [.annotationPropertyRange p r]
  else if tp.p = iriP (owl "inverseOf") then
    (both ope ope).map fun (p, q) => [.inverseObjectProperties p q]
  else if tp.p = iriP (owl "hasKey") then
    match ce s with
    | some c => (seqWith (fun y => match ope y with
          | some q => some (Sum.inl q)
          | none => (dpe y).map Sum.inr) 1).map fun ks =>
        [.hasKey c (ks.filterMap fun k => match k with | .inl q => some q | .inr _ => none)
                   (ks.filterMap fun k => match k with | .inr q => some q | .inl _ => none)]
    | none => none
  else if tp.p = iriP (owl "sameAs") then
    (both PTerm.toIndividual PTerm.toIndividual).map fun (a, b) => [.sameIndividual [a, b]]
  else if tp.p = iriP (owl "differentFrom") then
    (both PTerm.toIndividual PTerm.toIndividual).map fun (a, b) => [.differentIndividuals [a, b]]
  else if tp.p = iriP (owl "complementOf") then
    match s.toRef, ce s with
    | some _, some c => (ce o).map fun e => [.equivalentClasses [c, .complementOf e]]
    | _, _ => none
  else if tp.p = iriP (owl "unionOf") then table18 .unionOf (.cls (.iri (owl "Nothing")))
  else if tp.p = iriP (owl "intersectionOf") then table18 .intersectionOf (.cls (.iri (owl "Thing")))
  else if tp.p = iriP (owl "oneOf") then
    match s.toRef, ce s with
    | some _, some c => (seqOf B o).bind fun ys =>
        if ys.isEmpty then some [.equivalentClasses [c, .cls (.iri (owl "Nothing"))]]
        else (ys.mapM PTerm.toRef).map fun is => [.equivalentClasses [c, .oneOf is]]
    | _, _ => none
  else assertionOf B d tp

/-- Axioms from reification nodes (Table 16 rows for owl:AllDisjointClasses,
  owl:AllDisjointProperties, owl:AllDifferent, owl:NegativePropertyAssertion;
  Table 17 owl:Axiom and Table 10 owl:Annotation nodes, whose annotations are
  dropped after checking that the annotated main triple exists). -/
def rindAxiom (B : BGP) (d : Decls) (fuel : Nat) (x : PTerm) : Option (List AxiomX) :=
  let ope := opeOf B d
  let dpe := dpeOf d
  let members := single? (objs B x (owl "members"))
  if hasType B x (owl "AllDisjointClasses") then
    (members.bind (seqOf B)).bind fun ys =>
      if 2 ≤ ys.length then (ys.mapM (ceOf B d fuel)).map fun cs => [.disjointClasses cs] else none
  else if hasType B x (owl "AllDisjointProperties") then
    (members.bind (seqOf B)).bind fun ys =>
      if 2 ≤ ys.length then
        match ys.mapM ope with
        | some ps => some [.disjointObjectProperties ps]
        | none => (ys.mapM dpe).map fun ps => [.disjointDataProperties ps]
      else none
  else if hasType B x (owl "AllDifferent") then
    let l := match members with
      | some m => some m
      | none => single? (objs B x (owl "distinctMembers"))
    (l.bind (seqOf B)).bind fun ys =>
      if 2 ≤ ys.length then (ys.mapM PTerm.toIndividual).map fun as => [.differentIndividuals as] else none
  else if hasType B x (owl "NegativePropertyAssertion") then
    match single? (objs B x (owl "sourceIndividual")), single? (objs B x (owl "assertionProperty")) with
    | some w, some y =>
      match single? (objs B x (owl "targetIndividual")), single? (objs B x (owl "targetValue")) with
      | some z, none => match ope y, w.toIndividual, z.toIndividual with
        | some p, some a, some b => some [.negativeObjectPropertyAssertion p a b]
        | _, _, _ => none
      | none, some lt => match dpe y, w.toIndividual, lt.toLiteralE with
        | some p, some a, some l => some [.negativeDataPropertyAssertion p a l]
        | _, _, _ => none
      | _, _ => none
    | _, _ => none
  else if hasType B x (owl "Axiom") then
    match single? (objs B x (owl "annotatedSource")), single? (objs B x (owl "annotatedProperty")),
          single? (objs B x (owl "annotatedTarget")) with
    | some s, some p, some o => if B.contains ⟨s, p, o⟩ then some [] else none
    | _, _, _ => none
  else if hasType B x (owl "Annotation") then some []
  else none

/-- Table 4: "It MUST be possible to match exactly one such pattern to G in
  exactly one way": the number of header nodes. -/
def headerNodes (B : BGP) : List PTerm :=
  ((B.filter fun tp => tp.p == iriP (rdf "type") && tp.o == iriP (owl "Ontology") &&
    isIriOrBNodeP tp.s).map TriplePattern.s).eraseDups

/-- §3.2 of the Mapping: populate the ontology from a graph/BGP with the
  declarations `d` (= AllDecl). -/
def parseCore (B : BGP) (d : Decls) : Option (List AxiomX) :=
  let fuel := B.length + 1
  if (headerNodes B).length ≠ 1 then none
  else
    let main := B.filter fun tp => !isAux B d fuel tp
    let rinds := ((B.map TriplePattern.s).eraseDups).filter (isRind B)
    match main.mapM (axiomOf B d fuel), rinds.mapM (rindAxiom B d fuel) with
    | some a, some r => some (a.flatten ++ r.flatten)
    | _, _ => none

/-! ## Variables in individual and literal positions (CP 4) -/

def _root_.Owl2Verify.SemWeb.Full.SparqlEntailmentFull.EntityRef.var? : EntityRef → Option Var
  | .var v => some v
  | .iri _ => none

mutual
def DRx.litVars : DRx → List Var
  | .datatype _ => []
  | .intersectionOf l => DRx.litVarsL l
  | .unionOf l => DRx.litVarsL l
  | .complementOf r => r.litVars
  | .oneOf l => l.filterMap LiteralE.var?
  | .restriction _ fs => fs.filterMap fun f => f.2.var?
def DRx.litVarsL : List DRx → List Var
  | [] => []
  | r :: rs => r.litVars ++ DRx.litVarsL rs
end

def DRx.litVarsO : Option DRx → List Var
  | none => []
  | some r => r.litVars

mutual
/-- Variables in individual positions of a class expression (ObjectOneOf, ObjectHasValue). -/
def CEx.indVars : CEx → List Var
  | .cls _ => []
  | .intersectionOf l => CEx.indVarsL l
  | .unionOf l => CEx.indVarsL l
  | .complementOf c => c.indVars
  | .oneOf l => l.filterMap EntityRef.var?
  | .objSome _ c => c.indVars
  | .objAll _ c => c.indVars
  | .objHasValue _ i => i.var?.toList
  | .objHasSelf _ => []
  | .objCard _ _ _ c => CEx.indVarsO c
  | .dataSome _ _ => []
  | .dataAll _ _ => []
  | .dataHasValue _ _ => []
  | .dataCard _ _ _ _ => []
def CEx.indVarsL : List CEx → List Var
  | [] => []
  | c :: cs => c.indVars ++ CEx.indVarsL cs
def CEx.indVarsO : Option CEx → List Var
  | none => []
  | some c => c.indVars
end

mutual
/-- Variables in literal positions of a class expression. -/
def CEx.litVars : CEx → List Var
  | .cls _ => []
  | .intersectionOf l => CEx.litVarsL l
  | .unionOf l => CEx.litVarsL l
  | .complementOf c => c.litVars
  | .oneOf _ => []
  | .objSome _ c => c.litVars
  | .objAll _ c => c.litVars
  | .objHasValue _ _ => []
  | .objHasSelf _ => []
  | .objCard _ _ _ c => CEx.litVarsO c
  | .dataSome _ r => r.litVars
  | .dataAll _ r => r.litVars
  | .dataHasValue _ l => l.var?.toList
  | .dataCard _ _ _ r => DRx.litVarsO r
def CEx.litVarsL : List CEx → List Var
  | [] => []
  | c :: cs => c.litVars ++ CEx.litVarsL cs
def CEx.litVarsO : Option CEx → List Var
  | none => []
  | some c => c.litVars
end

def AxiomX.indVars : AxiomX → List Var
  | .subClassOf c e => c.indVars ++ e.indVars
  | .equivalentClasses l => CEx.indVarsL l
  | .disjointClasses l => CEx.indVarsL l
  | .disjointUnion c l => c.indVars ++ CEx.indVarsL l
  | .objectPropertyDomain _ c => c.indVars
  | .objectPropertyRange _ c => c.indVars
  | .dataPropertyDomain _ c => c.indVars
  | .hasKey c _ _ => c.indVars
  | .sameIndividual l => l.filterMap IndividualE.var?
  | .differentIndividuals l => l.filterMap IndividualE.var?
  | .classAssertion c a => c.indVars ++ a.var?.toList
  | .objectPropertyAssertion _ a b => a.var?.toList ++ b.var?.toList
  | .negativeObjectPropertyAssertion _ a b => a.var?.toList ++ b.var?.toList
  | .dataPropertyAssertion _ a _ => a.var?.toList
  | .negativeDataPropertyAssertion _ a _ => a.var?.toList
  | _ => []

def AxiomX.litVars : AxiomX → List Var
  | .subClassOf c e => c.litVars ++ e.litVars
  | .equivalentClasses l => CEx.litVarsL l
  | .disjointClasses l => CEx.litVarsL l
  | .disjointUnion c l => c.litVars ++ CEx.litVarsL l
  | .objectPropertyDomain _ c => c.litVars
  | .objectPropertyRange _ c => c.litVars
  | .dataPropertyDomain _ c => c.litVars
  | .dataPropertyRange _ r => r.litVars
  | .datatypeDefinition _ r => r.litVars
  | .hasKey c _ _ => c.litVars
  | .classAssertion c _ => c.litVars
  | .dataPropertyAssertion _ _ l => l.var?.toList
  | .negativeDataPropertyAssertion _ _ l => l.var?.toList
  | _ => []

/-- CP 4 "Variables that are not declared as being of some type occur either
  only in individual positions or only in literal positions; otherwise BGP is
  not legal for the regime." -/
def cp4VarsOK (d : Decls) (axs : List AxiomX) (B : BGP) : Bool :=
  let iv := axs.flatMap AxiomX.indVars
  let lv := axs.flatMap AxiomX.litVars
  B.vars.all fun x => d.any (fun p => p.2 == .var x) || !(iv.contains x && lv.contains x)

/-! ## Appendix B: CP 1 – CP 4 for a BGP; O(G) for a graph -/

/-- Appendix B for a BGP: typing constraints, CP 1 (ontology header), CP 2
  (AllDecl from Decl(BGP), the declarations from O(SG) and the built-ins), CP 3
  and CP 4 (populate OE(BGP); every triple must be parsed; the rule on
  undeclared variables).  `none` = the BGP is not legal for O(SG). -/
def parseBGP (fresh : BNode) (fromOSG : List (EntityType × IRI)) (B : BGP) : Option (List AxiomX) :=
  if satisfiesTyping B then
    let B1 := CP1 fresh B
    let d := allDecl B1 fromOSG
    match parseCore B1 d with
    | some axs => if cp4VarsOK d axs B1 then some axs else none
    | none => none
  else none

/-- O(G) (§7.1, OWL 2 Mapping to RDF Graphs §3) for an RDF graph: the graph must
  have exactly one ontology header; `importDecls` are the declarations of the
  imported ontologies (the imports closure itself is a PARAMETER: retrieving
  documents is outside the document). -/
def ontologyOf (importDecls : List (EntityType × IRI)) (G : Graph) : Option (List AxiomX) :=
  let B := G.toBGP
  parseCore B (allDecl B importDecls)

/-- The declarations of the document from which O(G) is obtained ("AllDecl(DSG)"),
  IRIs only (variables cannot occur in a graph). -/
def declsOfGraph (importDecls : List (EntityType × IRI)) (G : Graph) : List (EntityType × IRI) :=
  (declOf G.toBGP).filterMap (fun p => match p.2 with
    | .iri i => some (p.1, i)
    | .var _ => none) ++ importDecls

/-! ## Inspection of axioms (for the regime conditions) -/

/-- §7.1 non-logical axioms: declarations and annotation axioms. -/
def AxiomX.kind : AxiomX → AxiomKind
  | .declaration _ _ => .declaration
  | .annotationAssertion _ _ _ => .annotation
  | .subAnnotationPropertyOf _ _ => .annotation
  | .annotationPropertyDomain _ _ => .annotation
  | .annotationPropertyRange _ _ => .annotation
  | _ => .logical

def _root_.Owl2Verify.SemWeb.Full.SparqlEntailmentFull.LiteralE.toPTerm : LiteralE → PTerm
  | .typedLiteral l dt => .term (.lit (.typed l dt))
  | .stringLiteralNoLanguage s => .term (.lit (.plain s))
  | .stringLiteralWithLanguage s t => .term (.lit (.lang s t))
  | .var v => .var v

def _root_.Owl2Verify.SemWeb.Full.SparqlEntailmentFull.IndividualE.toPTerm : IndividualE → PTerm
  | .named i => .term (.iri i)
  | .anonymous b => .term (.bnode b)
  | .var v => .var v

def OPEx.leaves : OPEx → List PTerm
  | .prop e => [e.toPTerm]
  | .inverse e => [e.toPTerm]

mutual
def DRx.leaves : DRx → List PTerm
  | .datatype e => [e.toPTerm]
  | .intersectionOf l => DRx.leavesL l
  | .unionOf l => DRx.leavesL l
  | .complementOf r => r.leaves
  | .oneOf l => l.map LiteralE.toPTerm
  | .restriction dt fs => dt.toPTerm :: fs.flatMap fun f => [.term (.iri f.1), f.2.toPTerm]
def DRx.leavesL : List DRx → List PTerm
  | [] => []
  | r :: rs => r.leaves ++ DRx.leavesL rs
end

def DRx.leavesO : Option DRx → List PTerm
  | none => []
  | some r => r.leaves

mutual
def CEx.leaves : CEx → List PTerm
  | .cls e => [e.toPTerm]
  | .intersectionOf l => CEx.leavesL l
  | .unionOf l => CEx.leavesL l
  | .complementOf c => c.leaves
  | .oneOf l => l.map EntityRef.toPTerm
  | .objSome p c => p.leaves ++ c.leaves
  | .objAll p c => p.leaves ++ c.leaves
  | .objHasValue p i => p.leaves ++ [i.toPTerm]
  | .objHasSelf p => p.leaves
  | .objCard _ _ p c => p.leaves ++ CEx.leavesO c
  | .dataSome ps r => ps.map EntityRef.toPTerm ++ r.leaves
  | .dataAll ps r => ps.map EntityRef.toPTerm ++ r.leaves
  | .dataHasValue p l => [p.toPTerm, l.toPTerm]
  | .dataCard _ _ p r => p.toPTerm :: DRx.leavesO r
def CEx.leavesL : List CEx → List PTerm
  | [] => []
  | c :: cs => c.leaves ++ CEx.leavesL cs
def CEx.leavesO : Option CEx → List PTerm
  | none => []
  | some c => c.leaves
end

/-- All IRIs, literals, blank nodes and variables occurring in an axiom. -/
def AxiomX.leaves : AxiomX → List PTerm
  | .declaration _ e => [e.toPTerm]
  | .subClassOf c e => c.leaves ++ e.leaves
  | .equivalentClasses l => CEx.leavesL l
  | .disjointClasses l => CEx.leavesL l
  | .disjointUnion c l => c.leaves ++ CEx.leavesL l
  | .subObjectPropertyOf p q => p.leaves ++ q.leaves
  | .subObjectPropertyOfChain ps q => ps.flatMap OPEx.leaves ++ q.leaves
  | .equivalentObjectProperties p q => p.leaves ++ q.leaves
  | .disjointObjectProperties l => l.flatMap OPEx.leaves
  | .objectPropertyDomain p c => p.leaves ++ c.leaves
  | .objectPropertyRange p c => p.leaves ++ c.leaves
  | .inverseObjectProperties p q => p.leaves ++ q.leaves
  | .objectPropertyCharacteristic _ p => p.leaves
  | .subDataPropertyOf p q => [p.toPTerm, q.toPTerm]
  | .equivalentDataProperties p q => [p.toPTerm, q.toPTerm]
  | .disjointDataProperties l => l.map EntityRef.toPTerm
  | .dataPropertyDomain p c => p.toPTerm :: c.leaves
  | .dataPropertyRange p r => p.toPTerm :: r.leaves
  | .functionalDataProperty p => [p.toPTerm]
  | .datatypeDefinition dt r => dt.toPTerm :: r.leaves
  | .hasKey c ops dps => c.leaves ++ ops.flatMap OPEx.leaves ++ dps.map EntityRef.toPTerm
  | .sameIndividual l => l.map IndividualE.toPTerm
  | .differentIndividuals l => l.map IndividualE.toPTerm
  | .classAssertion c a => c.leaves ++ [a.toPTerm]
  | .objectPropertyAssertion p a b => p.leaves ++ [a.toPTerm, b.toPTerm]
  | .negativeObjectPropertyAssertion p a b => p.leaves ++ [a.toPTerm, b.toPTerm]
  | .dataPropertyAssertion p a l => [p.toPTerm, a.toPTerm, l.toPTerm]
  | .negativeDataPropertyAssertion p a l => [p.toPTerm, a.toPTerm, l.toPTerm]
  | .annotationAssertion ap s v => [ap.toPTerm, s, v]
  | .subAnnotationPropertyOf p q => [p.toPTerm, q.toPTerm]
  | .annotationPropertyDomain p r => [p.toPTerm, r.toPTerm]
  | .annotationPropertyRange p r => [p.toPTerm, r.toPTerm]

def AxiomX.vars (ax : AxiomX) : List Var := ax.leaves.filterMap fun | .var v => some v | _ => none
def AxiomX.terms (ax : AxiomX) : List Term := ax.leaves.filterMap PTerm.toTerm?
/-- Anonymous individuals (the only blank nodes an axiom can contain). -/
def AxiomX.anonInds (ax : AxiomX) : List BNode :=
  ax.leaves.filterMap fun | .term (.bnode b) => some b | _ => none

def _root_.Owl2Verify.SemWeb.Full.SparqlEntailmentFull.IndividualE.sk (sk : SkolemMap) : IndividualE → IndividualE
  | .anonymous b => match sk b with
    | some i => .named i
    | none => .anonymous b
  | a => a

def _root_.Owl2Verify.SemWeb.Full.SparqlEntailmentFull.PTerm.skT (sk : SkolemMap) : PTerm → PTerm
  | .term t => .term (t.sk sk)
  | .var v => .var v

/-- sk applied to the anonymous individuals of an axiom ("sk(O(SG)) the
  resulting Skolemization"). -/
def AxiomX.sk (sk : SkolemMap) : AxiomX → AxiomX
  | .sameIndividual l => .sameIndividual (l.map (IndividualE.sk sk))
  | .differentIndividuals l => .differentIndividuals (l.map (IndividualE.sk sk))
  | .classAssertion c a => .classAssertion c (a.sk sk)
  | .objectPropertyAssertion p a b => .objectPropertyAssertion p (a.sk sk) (b.sk sk)
  | .negativeObjectPropertyAssertion p a b => .negativeObjectPropertyAssertion p (a.sk sk) (b.sk sk)
  | .dataPropertyAssertion p a l => .dataPropertyAssertion p (a.sk sk) l
  | .negativeDataPropertyAssertion p a l => .negativeDataPropertyAssertion p (a.sk sk) l
  | .annotationAssertion ap s v => .annotationAssertion ap (s.skT sk) (v.skT sk)
  | ax => ax

/-! ## The concrete background: O, AllDecl and OE are the parsers above -/

/-- An `OwlDirectBackground` in which the RDF-to-ontology mapping O(G), the
  declarations AllDecl(DSG) and the BGP mapping OE are the concrete parsers of
  this file.  Remaining PARAMETERS: the declarations contributed by imported
  ontologies (`importDecls`), OWL 2 Direct Semantics entailment and consistency
  (w.r.t. the datatype map), and the OWL 2 DL global restrictions (`isDL`,
  Structural Specification §11).  The fresh blank node of CP 1 is `fresh`. -/
def parsedBackground (fresh : BNode) (importDecls : Graph → List (EntityType × IRI))
    (entails : List AxiomX → AxiomX → Prop) (consistent : List AxiomX → Prop)
    (isDL : List AxiomX → Prop) : OwlDirectBackground where
  Axiom := AxiomX
  O := fun G => ontologyOf (importDecls G) G
  declsOf := fun G => declsOfGraph (importDecls G) G
  OE := fun decls B => parseBGP fresh decls B
  kind := AxiomX.kind
  vars := AxiomX.vars
  anonInds := AxiomX.anonInds
  terms := AxiomX.terms
  sk := AxiomX.sk
  entails := entails
  consistent := consistent
  isDL := isDL

end OwlParse
end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
