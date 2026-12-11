import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Regimes

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.OwlDirect

  SPARQL 1.1 Entailment Regimes, Section 7 (OWL 2 Direct Semantics Entailment
  Regime) and Appendix B (Mapping from BGPs to the extended OWL 2 Structural
  Specification).

  The OWL 2 structural specification, the mapping from RDF graphs to ontologies
  (O(G), canonical parsing with imports), its extension to BGPs (OE), the OWL 2
  Direct Semantics and the OWL 2 DL global restrictions are other
  specifications: they are PARAMETERS bundled in `OwlDirectBackground`.  What
  this document itself adds is transcribed concretely: the extended grammar
  (§7.1.2), variable typing (§7.1.3, Appendix B), the regime table (§7.2),
  conditions (C1)–(C3), structural equivalence with variables (Appendix B), the
  steps CP 1–CP 4, and the Table of Appendix B.1.  A small concrete parser for a
  fragment of BGPs (`parseFragment`) implements CP 1–CP 4 for class/property
  assertions and subclass axioms, to check the document's examples.
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## §7.1.2 Extended grammar for OWL 2 Direct Semantics BGPs -/

/-- "Class := IRI | Var" -/
inductive ClassE where
  | iri (i : IRI)
  | var (v : Var)
  deriving DecidableEq, Repr
/-- "ObjectProperty := IRI | Var" -/
inductive ObjectPropertyE where
  | iri (i : IRI)
  | var (v : Var)
  deriving DecidableEq, Repr
/-- "DataProperty := IRI | Var" -/
inductive DataPropertyE where
  | iri (i : IRI)
  | var (v : Var)
  deriving DecidableEq, Repr
/-- "Individual := NamedIndividual | AnonymousIndividual | Var" -/
inductive IndividualE where
  | named (i : IRI)
  | anonymous (b : BNode)
  | var (v : Var)
  deriving DecidableEq, Repr
/-- "Literal := typedLiteral | stringLiteralNoLanguage | stringLiteralWithLanguage | Var" -/
inductive LiteralE where
  | typedLiteral (lex : String) (dt : IRI)
  | stringLiteralNoLanguage (s : String)
  | stringLiteralWithLanguage (s : String) (tag : String)
  | var (v : Var)
  deriving DecidableEq, Repr

/-! ## §7.1 Non-logical axioms; §7.1.1 imports -/

/-- §7.1 "Axioms (triples) that carry no semantics are Annotations, Entity
  Declarations, Ontology Properties (imports, ontology IRIs). Such axioms are
  called non-logical axioms". -/
inductive AxiomKind where
  | annotation | declaration | ontologyProperty | logical
  deriving DecidableEq, Repr

def AxiomKind.isLogical : AxiomKind → Bool
  | .logical => true
  | _ => false

/-- Entity types of OWL 2 declarations (used by CP 2 and Appendix B.1). -/
inductive EntityType where
  | class_ | datatype | objectProperty | dataProperty | annotationProperty | namedIndividual
  deriving DecidableEq, Repr

/-! ## The OWL 2 background (PARAMETERS) -/

/-- The parts of other specifications that §7 relies on.
  * `Axiom`: axioms of the extended structural specification (they may contain
    variables and anonymous individuals);
  * `O`: "the ontology structure for G, denoted O(G), is obtained by mapping the
    queried RDF graph into an OWL 2 ontology ... This mapping is only defined for
    OWL 2 DL ontologies"; includes the imports closure (§7.1.1);
  * `declsOf`: the declarations AllDecl(DSG) of the document from which O(SG) is obtained;
  * `OE`: Appendix B, CP 1–CP 4, given AllDecl from O(SG): `none` when "it MUST be
    possible to disambiguate all IRIs and variables" fails;
  * `kind`, `vars`, `anonInds`, `terms`, `sk`: inspection of axioms;
  * `entails`, `consistent`: OWL 2 Direct Semantics (w.r.t. the datatype map);
  * `isDL`: "results in a valid OWL 2 DL ontology" (global restrictions, (C3)). -/
structure OwlDirectBackground where
  Axiom : Type
  O : Graph → Option (List Axiom)
  declsOf : Graph → List (EntityType × IRI)
  OE : List (EntityType × IRI) → BGP → Option (List Axiom)
  kind : Axiom → AxiomKind
  vars : Axiom → List Var
  anonInds : Axiom → List BNode
  terms : Axiom → List Term
  sk : SkolemMap → Axiom → Axiom
  entails : List Axiom → Axiom → Prop
  consistent : List Axiom → Prop
  isDL : List Axiom → Prop

namespace OwlDirectBackground
variable (W : OwlDirectBackground)

/-- "Let Ax be a function that takes an ontology O from the extended structural
  specification and returns all axioms in O." (ontologies are axiom lists). -/
def Ax (O : List W.Axiom) : List W.Axiom := O

/-- "AI(BGP) the set of anonymous individuals in OE(BGP)". -/
def AI (OB : List W.Axiom) : List BNode := OB.flatMap W.anonInds

/-- "Each logical axiom ax in sk(OE(P(BGP))) is ground": no variables, no anonymous individuals. -/
def groundAx (ax : W.Axiom) : Prop := W.vars ax = [] ∧ W.anonInds ax = []

/-- "sk a total mapping from anonymous individuals in O(SG) to IRIs from a
  vocabulary disjoint from the vocabulary of O(SG) and BGP". -/
def IsSkolemizationO (sk : SkolemMap) (OSG : List W.Axiom) (B : BGP) : Prop :=
  (∀ b ∈ W.AI OSG, (sk b).isSome) ∧
  (∀ b c i, sk b = some i → sk c = some i → b = c) ∧
  (∀ b i, sk b = some i → (∀ ax ∈ OSG, Term.iri i ∉ W.terms ax) ∧ Term.iri i ∉ B.vocab)

end OwlDirectBackground

/-! ## §7.1.3 Variable Typing (also Appendix B, first paragraph) -/

/-- "TYPE is one of owl:Class, owl:ObjectProperty, owl:DatatypeProperty, or owl:NamedIndividual". -/
def typingTypes : List IRI := [owl "Class", owl "ObjectProperty", owl "DatatypeProperty", owl "NamedIndividual"]

/-- The types `?x` is declared to have: "If BGP contains a triple ?x rdf:type
  TYPE ... ?x is declared to be of type TYPE." -/
def declaredTypes (B : BGP) (x : Var) : List IRI :=
  (B.filterMap fun tp =>
    if tp.s = .var x ∧ tp.p = .term (.iri (rdf "type")) then
      match tp.o with
      | .term (.iri T) => if T ∈ typingTypes then some T else none
      | _ => none
    else none).eraseDups

/-- "BGP satisfies the typing constraints of the entailment regime if no
  variable is declared as being of more than one type." -/
def satisfiesTyping (B : BGP) : Bool := B.vars.all fun x => (declaredTypes B x).length ≤ 1

/-! ## §7.2 The regime table -/

namespace OwlDirectBackground
variable (W : OwlDirectBackground)

/-- "Legal Graphs: Any RDF graph which can be mapped into an OWL 2 DL ontology document." -/
def legalGraph (G : Graph) : Prop := (W.O G).isSome

/-- "A basic graph pattern is legal for O(G) if it satisfies the typing
  constraints of the entailment regime and can be mapped into an OWL ontology or
  a set of OWL axioms from the extended OWL structural specification using the
  declarations from O(G)." -/
def legalBGP (G : Graph) (B : BGP) : Prop := satisfiesTyping B = true ∧ (W.OE (W.declsOf G) B).isSome

/-- "The query Q is legal for the regime and O(G) if all basic graph patterns in
  Q are legal for O(G)." (Q is also required to be a legal SPARQL query.) -/
def legalQuery (Q : List BGP) (G : Graph) : Prop := anyLegalQuery Q G ∧ ∀ B ∈ Q, W.legalBGP G B

/-- §7.2 "A solution mapping μ is a possible solution for BGP from G under the
  OWL 2 Direct Semantics if dom(μ) = V(BGP) and there is an RDF instance mapping
  σ from AI(BGP) to RDF-T such that dom(σ)=AI(BGP) and the pattern instance
  mapping P=(μ, σ) is such that P(BGP) are well-formed RDF triples that are legal
  for the regime (i.e., P(BGP) is a variable-free and legal basic graph pattern
  for O(SG)) and OWL 2 Direct Semantics entailed by O(SG)."
  `OB` is OE(BGP); `OP` is OE(P(BGP)).  "Entailed" is read as: every logical
  axiom of OE(P(BGP)) is entailed by O(SG). -/
def PossibleWitness (SG : Graph) (B : BGP) (μ : SolMap) (σ : InstMap) : Prop :=
  ∃ OSG OB, W.O SG = some OSG ∧ W.OE (W.declsOf SG) B = some OB ∧
    InstDomEq σ (W.AI OB) ∧
    ∃ G', InstGraph μ σ B G' ∧ G'.wellFormed = true ∧ W.legalBGP SG G'.toBGP ∧
      ∃ OP, W.OE (W.declsOf SG) G'.toBGP = some OP ∧
        ∀ ax ∈ OP, (W.kind ax).isLogical = true → W.entails OSG ax

def PossibleSolution (SG : Graph) (B : BGP) (μ : SolMap) : Prop :=
  DomEq μ B.vars ∧ ∃ σ, W.PossibleWitness SG B μ σ

/-- "(C1) Each logical axiom ax in sk(OE(P(BGP))) is ground and entailed by
  sk(O(SG)) under the OWL 2 Direct Semantics." -/
def C1 (sk : SkolemMap) (SG : Graph) (B : BGP) (μ : SolMap) (σ : InstMap) : Prop :=
  ∃ OSG G' OP, W.O SG = some OSG ∧ InstGraph μ σ B G' ∧ W.OE (W.declsOf SG) G'.toBGP = some OP ∧
    ∀ ax ∈ OP, (W.kind ax).isLogical = true →
      W.groundAx (W.sk sk ax) ∧ W.entails (OSG.map (W.sk sk)) (W.sk sk ax)

/-- "(C2) For each variable x in V(BGP), if μ(x) is a literal, then μ(x) is in
  Lit(SG) and μ(x) occurs in O(SG) or in owl2V-Minus otherwise." -/
def C2 {Val} (C : CanonicalSetup Val) (SG : Graph) (B : BGP) (μ : SolMap) : Prop :=
  ∀ x ∈ B.vars, ∀ t, μ x = some t →
    match t with
    | .lit l => l ∈ LitSG C SG
    | _ => (∃ OSG, W.O SG = some OSG ∧ ∃ ax ∈ OSG, t ∈ W.terms ax) ∨ ∃ i, t = .iri i ∧ i ∈ owl2VMinus

/-- "(C3) Adding all axioms in OE(P(BGP)) to O(SG) results in a valid OWL 2 DL ontology." -/
def C3 (SG : Graph) (B : BGP) (μ : SolMap) (σ : InstMap) : Prop :=
  ∃ OSG G' OP, W.O SG = some OSG ∧ InstGraph μ σ B G' ∧ W.OE (W.declsOf SG) G'.toBGP = some OP ∧
    W.isDL (OSG ++ OP)

def Qualifies {Val} (C : CanonicalSetup Val) (sk : SkolemMap) (SG : Graph) (B : BGP)
    (μ : SolMap) (σ : InstMap) : Prop :=
  DomEq μ B.vars ∧ W.PossibleWitness SG B μ σ ∧ W.C1 sk SG B μ σ ∧ W.C2 C SG B μ ∧ W.C3 SG B μ σ

/-- §7.2 "A possible solution μ is a solution for BGP from SG under OWL 2 Direct
  Semantics if: (C1) ... (C2) ... (C3) ..." (joint reading, as in `Solution`). -/
def Solution {Val} (C : CanonicalSetup Val) (sk : SkolemMap) (SG : Graph) (B : BGP) (μ : SolMap) : Prop :=
  ∃ σ, W.Qualifies C sk SG B μ σ

/-- §7.2 multiplicity clause. -/
def Multiplicity {Val} (C : CanonicalSetup Val) (sk : SkolemMap) (SG : Graph) (B : BGP)
    (μ : SolMap) (n : Nat) : Prop :=
  IsMaxCount (W.Qualifies C sk SG B μ) n

/-- §7.2 Illegal Handling: "In case the query is illegal due to syntax errors,
  the system MUST raise a MalformedQuery fault. In case the queried graph is
  illegal due to syntax errors, the system MUST raise a QueryRequestRefused
  fault. If the queried ontology is not an OWL 2 DL ontology or the query is not
  legal for the ontology, the system MAY refuse the query and raise a
  QueryRequestRefused error." -/
def directIllegalHandling : List HandlingRule :=
  standardIllegalHandling ++
  [ ⟨fun s => !s.graphLegal, .may, [.queryRequestRefused]⟩,
    ⟨fun s => !s.queryLegal, .may, [.queryRequestRefused]⟩ ]

/-- §7.2 Inconsistency: "If the queried ontology is inconsistent under OWL 2
  Direct Semantics, the system MUST raise an error." -/
def directInconsistency : List HandlingRule := [⟨fun s => !s.consistent, .must, [.error]⟩]

/-- §7.2 OWL 2 Direct Semantics Entailment Regime table.  The `entailment` field
  of `EntailmentRegime` is an RDF-graph relation; for this regime the relation
  is between ontologies, so the regime carries `E`, an RDF-graph presentation
  of it supplied by the caller (`O(G) ⊨ OE(H)` lifted to graphs). -/
def regime {Val} (C : CanonicalSetup Val) (E : EntailmentRelation) : EntailmentRegime where
  name := "OWL 2 Direct Semantics"
  iri := "http://www.w3.org/ns/entailment/OWL-Direct"
  legalGraph := W.legalGraph
  legalQuery := W.legalQuery
  illegalHandling := directIllegalHandling
  entailment := E
  inconsistency := directInconsistency
  solution := fun SG B μ => ∃ sk, W.IsSkolemizationO sk ((W.O SG).getD []) B ∧ W.Solution C sk SG B μ
  multiplicity := fun SG B μ n => ∃ sk, W.IsSkolemizationO sk ((W.O SG).getD []) B ∧ W.Multiplicity C sk SG B μ n

end OwlDirectBackground

/-- §7.5 profile IRIs listed for the Direct Semantics (DL, EL, QL, RL; no Full). -/
def directProfiles : List OwlProfile := [.dl, .el, .ql, .rl]

/-! ## Appendix B: structural equivalence extended with variables -/

/-- Objects of the extended structural specification, abstractly: atomic values,
  variables, unordered associations without repetitions, ordered associations
  with repetitions, and instances of UML classes (class name + associations in
  a fixed order). -/
inductive SObj where
  | atom (s : String)
  | var (v : Var)
  | unordered (l : List SObj)
  | ordered (l : List SObj)
  | inst (cls : String) (assocs : List SObj)
  deriving Repr

mutual
/-- Appendix B "Objects o1 and o2 from the extended structural specification are
  structurally equivalent if the following conditions hold: atomic values ...
  equal; variables ... equal according to the notion of string equality;
  unordered associations without repetitions ... each element of o1 is
  structurally equivalent to some element of o2 and vice versa; ordered
  associations with repetitions ... same number of elements and each element of
  o1 is structurally equivalent to the element of o2 with the same index;
  instances of UML classes ... same UML class, and each association of o1 is
  structurally equivalent to the corresponding association of o2 and vice versa." -/
inductive StructEq : SObj → SObj → Prop where
  | atom (a : String) : StructEq (.atom a) (.atom a)
  | var (v : Var) : StructEq (.var v) (.var v)
  | unordered (l1 l2 : List SObj) : AllHaveMatch l1 l2 → AllMatched l1 l2 →
      StructEq (.unordered l1) (.unordered l2)
  | orderedNil : StructEq (.ordered []) (.ordered [])
  | orderedCons (x y : SObj) (xs ys : List SObj) :
      StructEq x y → StructEq (.ordered xs) (.ordered ys) →
      StructEq (.ordered (x :: xs)) (.ordered (y :: ys))
  | inst (c : String) (as1 as2 : List SObj) :
      StructEq (.ordered as1) (.ordered as2) → StructEq (.inst c as1) (.inst c as2)
/-- `HasMatch x l`: x is structurally equivalent to some element of l. -/
inductive HasMatch : SObj → List SObj → Prop where
  | head (x y : SObj) (ys : List SObj) : StructEq x y → HasMatch x (y :: ys)
  | tail (x y : SObj) (ys : List SObj) : HasMatch x ys → HasMatch x (y :: ys)
/-- `IsMatched y l`: some element of l is structurally equivalent to y. -/
inductive IsMatched : SObj → List SObj → Prop where
  | head (y x : SObj) (xs : List SObj) : StructEq x y → IsMatched y (x :: xs)
  | tail (y x : SObj) (xs : List SObj) : IsMatched y xs → IsMatched y (x :: xs)
/-- "each element of o1 is structurally equivalent to some element of o2" -/
inductive AllHaveMatch : List SObj → List SObj → Prop where
  | nil (l2 : List SObj) : AllHaveMatch [] l2
  | cons (x : SObj) (xs l2 : List SObj) : HasMatch x l2 → AllHaveMatch xs l2 → AllHaveMatch (x :: xs) l2
/-- "and vice versa" -/
inductive AllMatched : List SObj → List SObj → Prop where
  | nil (l1 : List SObj) : AllMatched l1 []
  | cons (y : SObj) (l1 ys : List SObj) : IsMatched y l1 → AllMatched l1 ys → AllMatched l1 (y :: ys)
end

/-! ## Appendix B: the steps CP 1 – CP 4 -/

/-- Declaration triples (OWL 2 Mapping to RDF Graphs, Table 7): `x rdf:type T`
  for T one of the declaration types. -/
def declTypeOf (T : IRI) : Option EntityType :=
  if T = owl "Class" then some .class_
  else if T = rdfs "Datatype" then some .datatype
  else if T = owl "ObjectProperty" then some .objectProperty
  else if T = owl "DatatypeProperty" then some .dataProperty
  else if T = owl "AnnotationProperty" then some .annotationProperty
  else if T = owl "NamedIndividual" then some .namedIndividual
  else none

/-- CP 1 "If BGP contains no triple of the form x rdf:type owl:Ontology for x an
  IRI or a blank node, then extend BGP with _:x rdf:type owl:Ontology for _:x a
  fresh blank node not occurring in BGP and SG." (`fresh` supplied by the caller.) -/
def CP1 (fresh : BNode) (B : BGP) : BGP :=
  let isHeader : TriplePattern → Bool := fun tp =>
    tp.p == .term (.iri (rdf "type")) && tp.o == .term (.iri (owl "Ontology")) &&
    (match tp.s with | .term (.iri _) => true | .term (.bnode _) => true | _ => false)
  if B.any isHeader then B
  else B ++ [⟨.term (.bnode fresh), .term (.iri (rdf "type")), .term (.iri (owl "Ontology"))⟩]

/-- An entity occurrence in a declaration: an IRI or (extended) a variable. -/
inductive EntityRef where
  | iri (i : IRI)
  | var (v : Var)
  deriving DecidableEq, Repr

/-- CP 2 "Compute Decl(BGP) as specified in Section 3.1 of the OWL 2 Mapping to
  RDF graphs specification with the difference that import statements do not
  result in the addition of triples" — for declaration triples `*:x rdf:type T`. -/
def Decl (B : BGP) : List (EntityType × EntityRef) :=
  B.filterMap fun tp =>
    if tp.p = .term (.iri (rdf "type")) then
      match tp.o with
      | .term (.iri T) => match declTypeOf T, tp.s with
        | some et, .term (.iri i) => some (et, .iri i)
        | some et, .var v => some (et, .var v)
        | _, _ => none
      | _ => none
    else none

/-- CP 2 "Initialize AllDecl(BGP) as the union of Decl(BGP) and declarations from O(SG)". -/
def AllDecl (B : BGP) (fromOSG : List (EntityType × IRI)) : List (EntityType × EntityRef) :=
  Decl B ++ fromOSG.map fun p => (p.1, .iri p.2)

/-- Appendix B.1 table: "If AllDecl(G) contains this declaration... then perform
  this assignment": Declaration(Class(*:x)) ↦ CE(*:x) := a class variable;
  Datatype ↦ DR := a datatype variable; ObjectProperty ↦ OPE := an object
  property variable; DataProperty ↦ DPE := a data property variable;
  AnnotationProperty ↦ AP := "an annotation property with name *:x". -/
inductive VarAssignment where
  | classVariable (x : Var)
  | datatypeVariable (x : Var)
  | objectPropertyVariable (x : Var)
  | dataPropertyVariable (x : Var)
  | annotationPropertyNamed (x : Var)
  deriving DecidableEq, Repr

def tableB1 (et : EntityType) (x : Var) : Option VarAssignment :=
  match et with
  | .class_ => some (.classVariable x)
  | .datatype => some (.datatypeVariable x)
  | .objectProperty => some (.objectPropertyVariable x)
  | .dataProperty => some (.dataPropertyVariable x)
  | .annotationProperty => some (.annotationPropertyNamed x)
  | .namedIndividual => none

/-- A fragment of the extended structural specification (CP 3: "the UML classes
  are taken to be extended such that entities can also be variables"), large
  enough for the document's examples. -/
inductive AxiomE where
  | declaration (et : EntityType) (e : EntityRef)
  | classAssertion (c : ClassE) (a : IndividualE)
  | objectPropertyAssertion (p : ObjectPropertyE) (a b : IndividualE)
  | dataPropertyAssertion (p : DataPropertyE) (a : IndividualE) (l : LiteralE)
  | subClassOf (c d : ClassE)
  | equivalentClasses (c d : ClassE)
  | disjointClasses (c d : ClassE)
  deriving DecidableEq, Repr

def AxiomE.kind : AxiomE → AxiomKind
  | .declaration _ _ => .declaration
  | _ => .logical

/-- Is `r` declared with type `et` in `decls`? -/
def isDeclared (decls : List (EntityType × EntityRef)) (et : EntityType) (r : EntityRef) : Bool :=
  decls.contains (et, r)

def PTerm.toRef : PTerm → Option EntityRef
  | .term (.iri i) => some (.iri i)
  | .var v => some (.var v)
  | _ => none

def PTerm.toIndividual : PTerm → Option IndividualE
  | .term (.iri i) => some (.named i)
  | .term (.bnode b) => some (.anonymous b)
  | .var v => some (.var v)
  | _ => none

def PTerm.toLiteralE : PTerm → Option LiteralE
  | .term (.lit (.typed l dt)) => some (.typedLiteral l dt)
  | .term (.lit (.plain s)) => some (.stringLiteralNoLanguage s)
  | .term (.lit (.lang s t)) => some (.stringLiteralWithLanguage s t)
  | .var v => some (.var v)
  | _ => none

def EntityRef.toClass : EntityRef → ClassE
  | .iri i => .iri i
  | .var v => .var v
def EntityRef.toOP : EntityRef → ObjectPropertyE
  | .iri i => .iri i
  | .var v => .var v
def EntityRef.toDP : EntityRef → DataPropertyE
  | .iri i => .iri i
  | .var v => .var v

/-- OWL 2 Structural Specification §5.5: "The annotation properties with the IRIs
  listed below are available in OWL 2 as built-in annotation properties". -/
def builtinAnnotationProperties : List IRI :=
  [rdfs "label", rdfs "comment", rdfs "seeAlso", rdfs "isDefinedBy", owl "deprecated",
   owl "versionInfo", owl "priorVersion", owl "backwardCompatibleWith", owl "incompatibleWith"]

/-- §7.3 "Built-in entities such as owl:Thing are assumed to be present in any
  ontology (see Table 5 [OWL 2 Structural Specification]), i.e., O(SG)
  automatically includes declarations for these built-in entities."  OWL 2
  Structural Specification Table 5 "Declarations of Built-In Entities":
  owl:Thing, owl:Nothing (classes), owl:topObjectProperty,
  owl:bottomObjectProperty (object properties), owl:topDataProperty,
  owl:bottomDataProperty (data properties), rdfs:Literal and every datatype of
  the OWL 2 datatype map (datatypes; the names of Table 3.3 of the RDF-Based
  Semantics, which "equals the set of datatypes described in Section 4 of the
  OWL 2 Structural Specification"), and the built-in annotation properties. -/
def builtinDecls : List (EntityType × EntityRef) :=
  [(.class_, .iri (owl "Thing")), (.class_, .iri (owl "Nothing")),
   (.objectProperty, .iri (owl "topObjectProperty")), (.objectProperty, .iri (owl "bottomObjectProperty")),
   (.dataProperty, .iri (owl "topDataProperty")), (.dataProperty, .iri (owl "bottomDataProperty")),
   (.datatype, .iri (rdfs "Literal"))] ++
  owl2DatatypeNames.map (fun i => (.datatype, .iri i)) ++
  builtinAnnotationProperties.map (fun i => (.annotationProperty, .iri i))

/-- CP 4 for one triple of the fragment: "Analyze BGP and populate OE(BGP) by
  instantiating appropriate classes from the extended structural specification.
  Use the declarations in AllDecl(BGP) to disambiguate IRIs and variables if
  needed. It MUST be possible to disambiguate all IRIs and variables."
  `none` = cannot be parsed (illegal).  Ontology headers produce no axiom. -/
def parseTriple (decls : List (EntityType × EntityRef)) (tp : TriplePattern) : Option (List AxiomE) :=
  let d := decls ++ builtinDecls
  let isType := tp.p == .term (.iri (rdf "type"))
  if isType && tp.o == .term (.iri (owl "Ontology")) then some []
  else if isType then
    match tp.o with
    | .term (.iri T) => match declTypeOf T, tp.s.toRef with
      | some et, some r => some [.declaration et r]
      | some _, none => none
      | none, _ =>
        if isDeclared d .class_ (.iri T) then (tp.s.toIndividual).map fun a => [.classAssertion (.iri T) a]
        else none
    | .var v =>
        if isDeclared d .class_ (.var v) then (tp.s.toIndividual).map fun a => [.classAssertion (.var v) a]
        else none
    | _ => none
  else if tp.p == .term (.iri (rdfs "subClassOf")) || tp.p == .term (.iri (owl "equivalentClass"))
      || tp.p == .term (.iri (owl "disjointWith")) then
    match tp.s.toRef, tp.o.toRef with
    | some c, some e =>
      if isDeclared d .class_ c && isDeclared d .class_ e then
        if tp.p == .term (.iri (rdfs "subClassOf")) then some [.subClassOf c.toClass e.toClass]
        else if tp.p == .term (.iri (owl "equivalentClass")) then some [.equivalentClasses c.toClass e.toClass]
        else some [.disjointClasses c.toClass e.toClass]
      else none
    | _, _ => none
  else
    match tp.p.toRef with
    | some p =>
      if isDeclared d .objectProperty p then
        match tp.s.toIndividual, tp.o.toIndividual with
        | some a, some b => some [.objectPropertyAssertion p.toOP a b]
        | _, _ => none
      else if isDeclared d .dataProperty p then
        match tp.s.toIndividual, tp.o.toLiteralE with
        | some a, some l => some [.dataPropertyAssertion p.toDP a l]
        | _, _ => none
      else none
    | none => none

/-- Variables in individual positions / literal positions of parsed axioms. -/
def IndividualE.var? : IndividualE → Option Var
  | .var v => some v
  | _ => none
def LiteralE.var? : LiteralE → Option Var
  | .var v => some v
  | _ => none
def AxiomE.indVars : AxiomE → List Var
  | .classAssertion _ a => a.var?.toList
  | .objectPropertyAssertion _ a b => a.var?.toList ++ b.var?.toList
  | .dataPropertyAssertion _ a _ => a.var?.toList
  | _ => []
def AxiomE.litVars : AxiomE → List Var
  | .dataPropertyAssertion _ _ l => l.var?.toList
  | _ => []

/-- CP 4 "Variables that are not declared as being of some type occur either
  only in individual positions or only in literal positions; otherwise BGP is
  not legal for the regime." -/
def undeclaredVarsOK (decls : List (EntityType × EntityRef)) (axs : List AxiomE) (B : BGP) : Bool :=
  B.vars.all fun x =>
    decls.any (fun p => p.2 == .var x) ||
    !((axs.flatMap AxiomE.indVars).contains x && (axs.flatMap AxiomE.litVars).contains x)

/-- CP 1–CP 4 for the fragment: OE(BGP) given the declarations from O(SG), or
  `none` if the BGP is not legal (typing constraints, disambiguation, CP 4). -/
def parseFragment (fresh : BNode) (fromOSG : List (EntityType × IRI)) (B : BGP) : Option (List AxiomE) :=
  if satisfiesTyping B then
    let B1 := CP1 fresh B
    let decls := AllDecl B1 fromOSG
    match B1.mapM (parseTriple decls) with
    | some axss =>
      let axs := axss.flatten
      if undeclaredVarsOK decls axs B1 then some axs else none
    | none => none
  else none

/-- Appendix B.1 "Variables are not allowed in the mapping for facet
  restrictions in the last column of Table 12 for *:wi and the n that denotes a
  non-negative integer in cardinality restrictions is not redefined, i.e., it
  cannot be replaced by a variable." — a PARAMETER-level constraint on `OE`:
  objects of those kinds carry no variable.  `facetVars` and `cardVars` extract
  the variables in those positions. -/
def NoVarsInFacetsAndCardinalities {Axiom : Type} (facetVars cardVars : Axiom → List Var)
    (OE : List Axiom) : Prop :=
  ∀ ax ∈ OE, facetVars ax = [] ∧ cardVars ax = []

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
