import Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Basic

/-!
  Owl2Verify.SemWeb.Full.SparqlEntailmentFull.Regimes

  SPARQL 1.1 Entailment Regimes, Sections 2 (RDF), 3 (general notes), 4 (RDFS),
  5 (D-entailment, datatypes, canonical literals), 6 (OWL 2 RDF-Based Semantics,
  incl. 6.4 profiles and entailment checkers).

  All five regimes of Sections 2, 4, 5, 6 share one shape ("The entailment
  regimes defined in this document are all defined analogously to the RDF
  entailment regime", §3): possible solutions, condition (C1) via a
  Skolemization, a regime-specific condition (C2), and a multiplicity clause.
  The shared part is `Qualifies`/`Solution`/`Multiplicity`; the regimes differ
  in the entailment relation (a parameter) and in (C2).
-/

namespace Owl2Verify.SemWeb.Full.SparqlEntailmentFull

/-! ## Vocabularies (RDF Semantics 2004 §3.1, §4.1; OWL 2 RDF-Based Semantics §3) -/

/-- Local names of rdfV other than `rdf:_n` (RDF Semantics 2004 §3.1 "RDF
  vocabulary": rdf:type rdf:Property rdf:XMLLiteral rdf:nil rdf:List
  rdf:Statement rdf:subject rdf:predicate rdf:object rdf:first rdf:rest rdf:Seq
  rdf:Bag rdf:Alt rdf:_1 rdf:_2 ... rdf:value). -/
def rdfLocalNames : List String :=
  ["type", "Property", "XMLLiteral", "nil", "List", "Statement", "subject", "predicate",
   "object", "first", "rest", "Seq", "Bag", "Alt", "value"]

/-- §2 "rdfV-Minus is the set of URI references in rdfV minus URI references of
  the form rdf:_n with n in {1, 2, ... }". -/
def rdfVMinus : List IRI := rdfLocalNames.map rdf

/-- §2 "The set rdfV contains the URI references of the RDF vocabulary" (infinite). -/
def RdfV (i : IRI) : Prop := i ∈ rdfVMinus ∨ IsRdfMember i

theorem rdfLocalNames_no_underscore : ∀ l ∈ rdfLocalNames, l.toList.head? ≠ some '_' := by decide

/-- rdfV-Minus is exactly rdfV without the `rdf:_n`. -/
theorem mem_rdfVMinus_iff (i : IRI) : i ∈ rdfVMinus ↔ RdfV i ∧ ¬ IsRdfMember i := by
  constructor
  · intro h
    refine ⟨Or.inl h, ?_⟩
    simp only [rdfVMinus, List.mem_map] at h
    obtain ⟨l, hl, rfl⟩ := h
    exact not_isRdfMember_of_head l (rdfLocalNames_no_underscore l hl)
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h h'

/-- Local names of the RDFS vocabulary (RDF Semantics 2004 §4.1 "RDFS vocabulary"). -/
def rdfsLocalNames : List String :=
  ["domain", "range", "Resource", "Literal", "Datatype", "Class", "subClassOf",
   "subPropertyOf", "member", "Container", "ContainerMembershipProperty", "comment",
   "seeAlso", "isDefinedBy", "label"]

/-- §4 "The set rdfsV contains the URI references of the RDFS vocabulary".  RDF
  Semantics 2004 §4.1 defines rdfsV *without* rdfV; since §4 then removes the
  `rdf:_n` (which only occur in rdfV), we take the RDFS vocabulary to include
  rdfV (see Observations).  Strict reading: `rdfsVMinusStrict`. -/
def RdfsV (i : IRI) : Prop := RdfV i ∨ i ∈ rdfsLocalNames.map rdfs
/-- §4 "rdfsV-Minus is the set of URI references in rdfsV minus URI references of
  the form rdf:_n". -/
def rdfsVMinus : List IRI := rdfVMinus ++ rdfsLocalNames.map rdfs
/-- Strict reading (rdfsV exactly the 15 rdfs: IRIs of RDF Semantics §4.1). -/
def rdfsVMinusStrict : List IRI := rdfsLocalNames.map rdfs

/-- OWL 2 RDF-Based Semantics Table 3.2 (OWL 2 RDF-Based vocabulary, local names in owl:). -/
def owlLocalNames : List String :=
  ["AllDifferent", "AllDisjointClasses", "AllDisjointProperties", "allValuesFrom",
   "annotatedProperty", "annotatedSource", "annotatedTarget", "Annotation",
   "AnnotationProperty", "assertionProperty", "AsymmetricProperty", "Axiom",
   "backwardCompatibleWith", "bottomDataProperty", "bottomObjectProperty", "cardinality",
   "Class", "complementOf", "DataRange", "datatypeComplementOf", "DatatypeProperty",
   "deprecated", "DeprecatedClass", "DeprecatedProperty", "differentFrom", "disjointUnionOf",
   "disjointWith", "distinctMembers", "equivalentClass", "equivalentProperty",
   "FunctionalProperty", "hasKey", "hasSelf", "hasValue", "imports", "incompatibleWith",
   "intersectionOf", "InverseFunctionalProperty", "inverseOf", "IrreflexiveProperty",
   "maxCardinality", "maxQualifiedCardinality", "members", "minCardinality",
   "minQualifiedCardinality", "NamedIndividual", "NegativePropertyAssertion", "Nothing",
   "ObjectProperty", "onClass", "onDataRange", "onDatatype", "oneOf", "onProperty",
   "onProperties", "Ontology", "OntologyProperty", "priorVersion", "propertyChainAxiom",
   "propertyDisjointWith", "qualifiedCardinality", "ReflexiveProperty", "Restriction",
   "sameAs", "someValuesFrom", "sourceIndividual", "SymmetricProperty", "targetIndividual",
   "targetValue", "Thing", "topDataProperty", "topObjectProperty", "TransitiveProperty",
   "unionOf", "versionInfo", "versionIRI", "withRestrictions"]

/-- OWL 2 RDF-Based Semantics Table 3.3 (datatype names). -/
def owl2DatatypeNames : List IRI :=
  ["anyURI", "base64Binary", "boolean", "byte", "dateTime", "dateTimeStamp", "decimal",
   "double", "float", "hexBinary", "int", "integer", "language", "long", "Name", "NCName",
   "negativeInteger", "NMTOKEN", "nonNegativeInteger", "nonPositiveInteger",
   "normalizedString"].map xsd ++ [rdf "PlainLiteral"] ++
  ["positiveInteger"].map xsd ++ [owl "rational", owl "real"] ++
  ["short", "string", "token", "unsignedByte", "unsignedInt", "unsignedLong",
   "unsignedShort"].map xsd ++ [rdf "XMLLiteral"]

/-- OWL 2 RDF-Based Semantics Table 3.4 (facet names). -/
def owl2FacetNames : List IRI :=
  [rdf "langRange"] ++ ["length", "maxExclusive", "maxInclusive", "maxLength", "minExclusive",
   "minInclusive", "minLength", "pattern"].map xsd

/-- §6 "The set owl2V contains the URI references of the OWL 2 RDF-based
  vocabulary, which is taken to include the RDF and RDFS vocabularies and the
  OWL 2 datatype names and facet names". -/
def Owl2V (i : IRI) : Prop :=
  RdfsV i ∨ i ∈ owlLocalNames.map owl ∨ i ∈ owl2DatatypeNames ∨ i ∈ owl2FacetNames
/-- §6 "owl2V-Minus is the set of URI references in owl2V minus URI references of
  the form rdf:_n with n in {1, 2, ... }". -/
def owl2VMinus : List IRI :=
  rdfsVMinus ++ owlLocalNames.map owl ++ owl2DatatypeNames ++ owl2FacetNames

/-- §5.1 "The set dV contains the URI references of the RDFS vocabulary plus the
  datatype names, i.e., the URI references, for the datatypes in D";
  dV-Minus removes the rdf:_n.  `dtNames` = the IRIs of D. -/
def DV (dtNames : List IRI) (i : IRI) : Prop := RdfsV i ∨ i ∈ dtNames
def dVMinus (dtNames : List IRI) : List IRI := rdfsVMinus ++ dtNames

/-- RDF axiomatic triples (RDF Semantics 2004 §3.1 "RDF axiomatic triples"):
  X rdf:type rdf:Property for X ∈ {type, subject, predicate, object, first,
  rest, value, _1, _2, ...}, and rdf:nil rdf:type rdf:List. -/
def rdfAxiomaticPropertyNames : List String :=
  ["type", "subject", "predicate", "object", "first", "rest", "value"]

def typeT (s : Term) (c : IRI) : Triple := ⟨s, .iri (rdf "type"), .iri c⟩

def IsRdfAxiomatic (t : Triple) : Prop :=
  (∃ l ∈ rdfAxiomaticPropertyNames, t = typeT (.iri (rdf l)) (rdf "Property")) ∨
  (∃ n, 1 ≤ n ∧ t = typeT (.iri (rdfMember n)) (rdf "Property")) ∨
  t = typeT (.iri (rdf "nil")) (rdf "List")

/-! ## Skolemization (§2 Query Answers) -/

/-- A Skolem function: a partial map from blank nodes to IRIs. -/
abbrev SkolemMap := BNode → Option IRI

/-- §2 "Applying sk to a term t, written sk(t), yields sk(t) if sk is defined
  for t and t otherwise". -/
def Term.sk (sk : SkolemMap) : Term → Term
  | .bnode b => match sk b with
    | some i => .iri i
    | none => .bnode b
  | t => t
def Triple.sk (sk : SkolemMap) (t : Triple) : Triple := ⟨t.s.sk sk, t.p.sk sk, t.o.sk sk⟩
def Graph.sk (sk : SkolemMap) (G : Graph) : Graph := G.map (Triple.sk sk)
/-- §2 "applying sk to a BGP, written sk(BGP), replaces each blank node b in BGP
  for which sk is defined with sk(b)". -/
def PTerm.sk (sk : SkolemMap) : PTerm → PTerm
  | .term t => .term (t.sk sk)
  | .var v => .var v
def BGP.sk (sk : SkolemMap) (B : BGP) : BGP := B.map fun tp => ⟨tp.s.sk sk, tp.p.sk sk, tp.o.sk sk⟩

/-- §2 "sk(SG) a Skolemization of SG with respect to a vocabulary disjoint from
  the vocabulary of SG and BGP": sk is defined exactly on the blank nodes of SG,
  is injective, and its IRIs occur neither in SG nor in BGP. -/
def IsSkolemization (sk : SkolemMap) (SG : Graph) (B : BGP) : Prop :=
  (∀ b, (sk b).isSome ↔ b ∈ SG.bnodes) ∧
  (∀ b c i, sk b = some i → sk c = some i → b = c) ∧
  (∀ b i, sk b = some i → Term.iri i ∉ SG.vocab ∧ Term.iri i ∉ B.vocab)

/-! ## Solutions, (C1), multiplicity: shared by §§2, 4, 5.1, 6 -/

/-- §2 "A solution mapping μ is a possible solution for BGP from G under RDF
  entailment if dom(μ) = V(BGP) and there is an RDF instance mapping σ from
  B(BGP) to RDF-T such that dom(σ)=B(BGP) and the pattern instance mapping
  P=(μ, σ) is such that P(BGP) are well-formed RDF triples that are RDF entailed
  by SG." — the σ-specific part. -/
def PossibleWitness (E : EntailmentRelation) (SG : Graph) (B : BGP) (μ : SolMap) (σ : InstMap) : Prop :=
  InstDomEq σ B.bnodes ∧ ∃ G', InstGraph μ σ B G' ∧ G'.wellFormed = true ∧ E.entails SG G'

def PossibleSolution (E : EntailmentRelation) (SG : Graph) (B : BGP) (μ : SolMap) : Prop :=
  DomEq μ B.vars ∧ ∃ σ, PossibleWitness E SG B μ σ

/-- §2 "(C1) The RDF triples sk(P(BGP)) are ground and RDF entailed by sk(SG)." -/
def C1 (E : EntailmentRelation) (sk : SkolemMap) (SG : Graph) (B : BGP) (μ : SolMap) (σ : InstMap) : Prop :=
  ∃ G', InstGraph μ σ B G' ∧ (G'.sk sk).ground = true ∧ E.entails (SG.sk sk) (G'.sk sk)

/-- Condition (C2), regime-specific: a predicate on SG, BGP and μ. -/
abbrev C2Cond := Graph → BGP → SolMap → Prop

/-- A pattern instance mapping (μ, σ) for which μ is a solution: the possible
  solution witnessed by σ, (C1) for the same σ, and (C2). -/
def Qualifies (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) (SG : Graph) (B : BGP)
    (μ : SolMap) (σ : InstMap) : Prop :=
  DomEq μ B.vars ∧ PossibleWitness E SG B μ σ ∧ C1 E sk SG B μ σ ∧ c2 SG B μ

/-- §2 "A possible solution μ is a solution for BGP from SG under RDF entailment
  if: (C1) ... (C2) ..."  One σ witnesses both the possible solution and (C1):
  the text binds P = (μ, σ) once, in the possible-solution sentence, and (C1)
  refers to that P (the reading confirmed by the independent review, NSUE-13). -/
def Solution (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) (SG : Graph) (B : BGP)
    (μ : SolMap) : Prop := ∃ σ, Qualifies E c2 sk SG B μ σ

/-- A weaker formulation (possible solution, and some possibly different σ with
  (C1), and (C2)), implied by `Solution` (`Solution.toSplit`).  Kept for
  comparison only; it is not the document's definition. -/
def SolutionSplit (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) (SG : Graph) (B : BGP)
    (μ : SolMap) : Prop :=
  PossibleSolution E SG B μ ∧ (∃ σ, InstDomEq σ B.bnodes ∧ C1 E sk SG B μ σ) ∧ c2 SG B μ

theorem Solution.toSplit {E c2 sk SG B μ} (h : Solution E c2 sk SG B μ) :
    SolutionSplit E c2 sk SG B μ := by
  obtain ⟨σ, hd, hp, hc1, hc2⟩ := h
  exact ⟨⟨hd, σ, hp⟩, ⟨σ, hp.1, hc1⟩, hc2⟩

/-- `n` is the maximal number of distinct σ satisfying `q`. -/
def IsMaxCount (q : InstMap → Prop) (n : Nat) : Prop :=
  (∃ l : List InstMap, l.Nodup ∧ l.length = n ∧ ∀ σ ∈ l, q σ) ∧
  ∀ l : List InstMap, l.Nodup → (∀ σ ∈ l, q σ) → l.length ≤ n

/-- §2 "The multiplicity of μ in the multiset of solutions is the maximal number
  of distinct RDF instance mappings σ that yield a pattern instance mapping
  P = (μ, σ) for which μ is a solution." -/
def Multiplicity (E : EntailmentRelation) (c2 : C2Cond) (sk : SkolemMap) (SG : Graph) (B : BGP)
    (μ : SolMap) (n : Nat) : Prop :=
  IsMaxCount (Qualifies E c2 sk SG B μ) n

theorem IsMaxCount.unique {q : InstMap → Prop} {n m : Nat} (h1 : IsMaxCount q n) (h2 : IsMaxCount q m) :
    n = m := by
  obtain ⟨⟨l1, nd1, len1, q1⟩, max1⟩ := h1
  obtain ⟨⟨l2, nd2, len2, q2⟩, max2⟩ := h2
  have a := max1 l2 nd2 q2
  have b := max2 l1 nd1 q1
  omega

/-! ## (C2) variants -/

/-- "μ(x) occurs in SG or in V-Minus" for every x ∈ V(BGP) — §2 (C2) with
  `VMinus = rdfV-Minus`, §4 (C2) with `rdfsV-Minus`. -/
def C2Vocab (VMinus : List IRI) : C2Cond := fun SG B μ =>
  ∀ x ∈ B.vars, ∀ t, μ x = some t → t ∈ SG.terms ∨ ∃ i, t = .iri i ∧ i ∈ VMinus

/-! ## §5 Datatypes, datatype maps, canonical literals -/

/-- §5 "Formally, a datatype d is defined by three items: a non-empty set of
  character strings called the lexical space of d; a non-empty set called the
  value space of d; a mapping from the lexical space of d to the value space of
  d, called the lexical-to-value mapping of d."  Value spaces of all datatypes
  in one map are subsets of one type `Val`. -/
structure Datatype (Val : Type) where
  lexical : String → Prop
  value : Val → Prop
  l2v : String → Option Val
  l2v_dom : ∀ s, lexical s ↔ (l2v s).isSome
  l2v_range : ∀ s v, l2v s = some v → value v
  lexical_nonempty : ∃ s, lexical s
  value_nonempty : ∃ v, value v

/-- §5 "A datatype map D is a set of pairs consisting of a URI reference and a
  datatype such that no URI reference appears twice in the set". -/
structure DatatypeMap (Val : Type) where
  pairs : List (IRI × Datatype Val)
  nodup : (pairs.map Prod.fst).Nodup

/-- "D can be regarded as a function from a set of URI references to a set of datatypes." -/
def DatatypeMap.lookup {Val} (D : DatatypeMap Val) (i : IRI) : Option (Datatype Val) :=
  (D.pairs.find? (fun p => p.1 == i)).map Prod.snd

def DatatypeMap.names {Val} (D : DatatypeMap Val) : List IRI := D.pairs.map Prod.fst

/-- The value of a typed literal `"l"^^dt` with `dt ∈ D` (none if ill-typed or `dt ∉ D`). -/
def DatatypeMap.valueOf {Val} (D : DatatypeMap Val) : Literal → Option Val
  | .typed l dt => (D.lookup dt).bind fun d => d.l2v l
  | _ => none

/-- §5 "A canonical mapping is a prescribed subset of the inverse of a lexical
  mapping, which is one-to-one and whose domain (where possible) is the entire
  range of the lexical mapping (the value space)."  "(where possible)" is kept
  as the hypothesis-free part; totality is the separate `CanonicalMapping.Total`. -/
structure CanonicalMapping {Val} (d : Datatype Val) where
  canon : Val → Option String
  inverse : ∀ v s, canon v = some s → d.l2v s = some v
  one_to_one : ∀ v w s, canon v = some s → canon w = some s → v = w

def CanonicalMapping.Total {Val} {d : Datatype Val} (c : CanonicalMapping d) : Prop :=
  ∀ v, d.value v → (c.canon v).isSome

/-- Everything §5.1 assumes for the D-entailment regime: a datatype map, a
  canonical mapping per datatype, and "a canonical datatype mapping [that] maps
  each data value v that occurs in the data space of a datatype dt from D to a
  unique datatype dc such that the value space of dc contains v". -/
structure CanonicalSetup (Val : Type) where
  D : DatatypeMap Val
  canonOf : IRI → Val → Option String
  canonDt : Val → Option IRI
  canonOf_inverse : ∀ dt v s, canonOf dt v = some s →
    ∃ d, D.lookup dt = some d ∧ d.l2v s = some v
  canonDt_spec : ∀ v dc, canonDt v = some dc → ∃ d, D.lookup dc = some d ∧ d.value v

/-- §5.1 "Given a literal "l"^^dt, the canonical literal for "l"^^dt is
  "lc"^^dc, where lc is the canonical representation for the data value that
  "l" represents and dc is the canonical datatype for the data value."
  (lc is taken w.r.t. dc's canonical mapping, the only reading under which
  "lc"^^dc is a literal of dc.) -/
def CanonicalSetup.canonicalLiteral {Val} (C : CanonicalSetup Val) (l : Literal) : Option Literal :=
  match C.D.valueOf l with
  | none => none
  | some v => match C.canonDt v with
    | none => none
    | some dc => (C.canonOf dc v).map fun lc => .typed lc dc

/-- §5.1 Query Answers: "A canonical literal MUST be defined for all literals
  that use a datatype from the datatype map."  Literal reading (all literals,
  including ill-typed ones) — unsatisfiable as soon as D has an ill-typed
  literal; see `canonical_literal_requirement_unsatisfiable`. -/
def CanonicalSetup.CanonicalLiteralTotalLiteral {Val} (C : CanonicalSetup Val) : Prop :=
  ∀ l dt, dt ∈ C.D.names → (C.canonicalLiteral (.typed l dt)).isSome
/-- Repaired reading: for all *well-typed* literals of datatypes in D. -/
def CanonicalSetup.CanonicalLiteralTotal {Val} (C : CanonicalSetup Val) : Prop :=
  ∀ l, (C.D.valueOf l).isSome → (C.canonicalLiteral l).isSome

theorem canonical_literal_requirement_unsatisfiable {Val} (C : CanonicalSetup Val) (l dt : String)
    (hdt : dt ∈ C.D.names) (hill : C.D.valueOf (.typed l dt) = none) :
    ¬ C.CanonicalLiteralTotalLiteral := by
  intro h
  have := h l dt hdt
  simp [CanonicalSetup.canonicalLiteral, hill] at this

/-- Literals occurring in a graph. -/
def Graph.literals (G : Graph) : List Literal := G.terms.filterMap fun | .lit l => some l | _ => none

/-- §5.1 "The set Lit(SG) is the set of all literals "lc"^^dc such that "l"^^dt
  occurs in SG and "lc"^^dc is the canonical literal for "l"^^dt." -/
def LitSG {Val} (C : CanonicalSetup Val) (SG : Graph) : List Literal :=
  SG.literals.filterMap fun l => match l with
    | .typed _ _ => C.canonicalLiteral l
    | _ => none

/-- §5.1 "(C2) For each variable x in V(BGP), if μ(x) is a literal with "lc"^^dc
  the canonical literal for μ(x), then "lc"^^dc is in Lit(SG) and μ(x) occurs in
  SG or in dV-Minus otherwise."  Transcribed literally: the guard is "μ(x) is a
  literal that has a canonical literal"; otherwise μ(x) must occur in SG or in
  dV-Minus. -/
def C2D {Val} (C : CanonicalSetup Val) : C2Cond := fun SG B μ =>
  ∀ x ∈ B.vars, ∀ t, μ x = some t →
    match t with
    | .lit l => match C.canonicalLiteral l with
      | some lc => lc ∈ LitSG C SG
      | none => t ∈ SG.terms ∨ ∃ i, t = .iri i ∧ i ∈ dVMinus C.D.names
    | _ => t ∈ SG.terms ∨ ∃ i, t = .iri i ∧ i ∈ dVMinus C.D.names

/-- §5.1 prose: "Furthermore, all literals in solutions must be the canonical
  representation of the corresponding data value." -/
def LiteralsCanonical {Val} (C : CanonicalSetup Val) : C2Cond := fun _ B μ =>
  ∀ x ∈ B.vars, ∀ l, μ x = some (.lit l) → C.canonicalLiteral l = some l

/-- §6 "(C2) For each variable x in V(BGP), if μ(x) is a literal, then μ(x) is
  in Lit(SG) and μ(x) occurs in SG or in owl2V-Minus otherwise." (also §7.2,
  with O(SG) for SG). -/
def C2Lit {Val} (C : CanonicalSetup Val) (VMinus : List IRI) : C2Cond := fun SG B μ =>
  ∀ x ∈ B.vars, ∀ t, μ x = some t →
    match t with
    | .lit l => l ∈ LitSG C SG
    | _ => t ∈ SG.terms ∨ ∃ i, t = .iri i ∧ i ∈ VMinus

/-! ## Entailment relations of the regimes (PARAMETERS) -/

/-- Properties of RDF entailment (RDF Semantics 2004 §3) used by this document:
  every graph entails the RDF axiomatic triples (§1.3 "even the empty graph
  entails an infinite number of axiomatic triples"; §3.2), and rule rdf1 (§1.2
  "the RDF rule rdf1 can be used on (5) to derive the triple ex:publishes
  rdf:type rdf:Property"). -/
structure RdfBase extends EntailmentRelation where
  axiomatic : ∀ G t, IsRdfAxiomatic t → entails G [t]
  rdf1 : ∀ G (s o : Term) (p : IRI), ⟨s, .iri p, o⟩ ∈ G →
    entails G [typeT (.iri p) (rdf "Property")]

/-- RDF entailment [RDF Semantics] (§2 Entailment row).  §2 Inconsistency row:
  "RDF graphs are always RDF consistent". -/
structure RDFEntailment extends RdfBase where
  always_consistent : ∀ G, consistent G

/-- RDFS entailment [RDF Semantics] (§4 Entailment row).  Rule soundness used by
  the document's examples (RDF Semantics 2004 §7.3): rdfs2 (domain), rdfs3
  (range), rdfs7 (subPropertyOf), rdfs9 (subClassOf), and the §4.1 source of
  inconsistency (an ill-typed XML literal in the range of rdf:XMLLiteral).
  `illTypedXML` is a parameter (XML well-formedness is delegated). -/
structure RDFSEntailment extends RdfBase where
  illTypedXML : String → Prop
  rdfs2 : ∀ G (a : IRI) (x u v : Term), ⟨.iri a, .iri (rdfs "domain"), x⟩ ∈ G →
    ⟨u, .iri a, v⟩ ∈ G → entails G [⟨u, .iri (rdf "type"), x⟩]
  rdfs3 : ∀ G (a : IRI) (x u v : Term), ⟨.iri a, .iri (rdfs "range"), x⟩ ∈ G →
    ⟨u, .iri a, v⟩ ∈ G → entails G [⟨v, .iri (rdf "type"), x⟩]
  rdfs7 : ∀ G (a b : IRI) (u y : Term), ⟨.iri a, .iri (rdfs "subPropertyOf"), .iri b⟩ ∈ G →
    ⟨u, .iri a, y⟩ ∈ G → entails G [⟨u, .iri b, y⟩]
  rdfs9 : ∀ G (u v x : Term), ⟨u, .iri (rdfs "subClassOf"), x⟩ ∈ G →
    ⟨v, .iri (rdf "type"), u⟩ ∈ G → entails G [⟨v, .iri (rdf "type"), x⟩]
  xml_clash : ∀ G (s : Term) (p : IRI) (l : String),
    ⟨s, .iri p, .lit (.typed l (rdf "XMLLiteral"))⟩ ∈ G → illTypedXML l →
    ⟨.iri p, .iri (rdfs "range"), .iri (rdf "XMLLiteral")⟩ ∈ G → ¬ consistent G
  /-- §4.1 "'<' is not a valid lexical form for an RDF XML literal and has to be
    interpreted as some element that is NOT in rdfs:Literal, but at the same
    time it should be of type rdfs:Literal. The triple derived last is
    characteristic for an RDFS inconsistency": a graph that entails the
    (generalised) triple `"<"^^rdf:XMLLiteral rdf:type rdfs:Literal` for an
    ill-typed XML literal is RDFS-inconsistent. -/
  xml_not_literal : ∀ G (l : String), illTypedXML l →
    entails G [⟨.lit (.typed l (rdf "XMLLiteral")), .iri (rdf "type"), .iri (rdfs "Literal")⟩] →
    ¬ consistent G

/-- D-entailment [RDF Semantics] w.r.t. the datatype map of `C` (§5.1 Entailment
  row).  Property used (§5.1 "The graph D-entails any triple ex:s ex:p "l"^^dt
  where dt is a datatype for which the value space contains 1 and where l is a
  valid lexical form for the value 1"): replacing a well-typed literal object by
  another literal with the same value preserves entailment.  Plus the RDFS
  properties (D-interpretations are RDFS-interpretations). -/
structure DEntailment {Val : Type} (C : CanonicalSetup Val) extends RDFSEntailment where
  same_value : ∀ G (s p : Term) (l l' : Literal) (v : Val), ⟨s, p, .lit l⟩ ∈ G →
    C.D.valueOf l = some v → C.D.valueOf l' = some v → entails G [⟨s, p, .lit l'⟩]

/-- OWL 2 RDF-Based entailment w.r.t. a finite OWL 2 RDF-Based datatype map
  (§6 Entailment row) — PARAMETER.  Properties used by the document's examples:
  rule scm-eqc2 of OWL 2 RL/RDF (§6.4.5) and the datatype reasoning of §6.2
  (an individual equal to a literal is different from every literal with a
  different value). -/
structure OWLRDFBasedEntailment {Val : Type} (C : CanonicalSetup Val) extends RdfBase where
  scm_eqc2 : ∀ G (c d : Term), ⟨c, .iri (rdfs "subClassOf"), d⟩ ∈ G →
    ⟨d, .iri (rdfs "subClassOf"), c⟩ ∈ G → entails G [⟨c, .iri (owl "equivalentClass"), d⟩]
  different_value : ∀ G (x : Term) (l l' : Literal) (v v' : Val),
    ⟨x, .iri (owl "sameAs"), .lit l⟩ ∈ G → C.D.valueOf l = some v → C.D.valueOf l' = some v' →
    v ≠ v' → entails G [⟨x, .iri (owl "differentFrom"), .lit l'⟩]

/-! ## Regime tables -/

/-- "Legal Graphs: Any legal RDF graph." -/
def anyLegalRdfGraph : Graph → Prop := fun G => G.wellFormed = true
/-- "Legal Queries: Any legal SPARQL query." (at BGP level: predicates in I ∪ V). -/
def anyLegalQuery : List BGP → Graph → Prop := fun Q _ => ∀ B ∈ Q, ∀ tp ∈ B, tp.legal = true

/-! ### "Any legal RDF graph" in full (RDF Concepts 2004 §6)

  `anyLegalRdfGraph` (used in the regime tables) checks the positions of the
  terms.  `LegalRdfGraph` adds the remaining conditions of RDF Concepts 2004 on
  the terms themselves: language tags are RFC 3066 tags "normalized to
  lowercase" (§6.5), and IRIs (also datatype IRIs) are RDF URI references
  (§6.4), whose syntax (RFC 3987/2396) is a PARAMETER `iriOK`. -/

def isLowerAlpha (c : Char) : Bool := decide ('a' ≤ c) && decide (c ≤ 'z')
def isDigitC (c : Char) : Bool := decide ('0' ≤ c) && decide (c ≤ '9')

/-- Split a character list at every `-`. -/
def splitDash : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c = '-' then [] :: splitDash cs
    else match splitDash cs with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- RFC 3066 §2.1: "Language-Tag = Primary-subtag *( "-" Subtag );
  Primary-subtag = 1*8ALPHA; Subtag = 1*8(ALPHA / DIGIT)", in lower case
  (RDF Concepts 2004 §6.5 "normalized to lowercase"). -/
def langTagOK (tag : String) : Bool :=
  match splitDash tag.toList with
  | p :: subs =>
    (1 ≤ p.length && p.length ≤ 8 && p.all isLowerAlpha) &&
    subs.all fun w => 1 ≤ w.length && w.length ≤ 8 && w.all fun c => isLowerAlpha c || isDigitC c
  | [] => false

/-- Term-level legality: IRIs pass `iriOK`, language tags are legal, datatype
  IRIs pass `iriOK`. -/
def Term.legalWith (iriOK : IRI → Bool) : Term → Bool
  | .iri i => iriOK i
  | .lit (.plain _) => true
  | .lit (.lang _ tag) => langTagOK tag
  | .lit (.typed _ dt) => iriOK dt
  | .bnode _ => true

/-- "Any legal RDF graph": well-formed triples whose terms are legal. -/
def LegalRdfGraph (iriOK : IRI → Bool) (G : Graph) : Prop :=
  G.wellFormed = true ∧ G.terms.all (Term.legalWith iriOK) = true

theorem LegalRdfGraph.anyLegal {iriOK : IRI → Bool} {G : Graph} (h : LegalRdfGraph iriOK G) :
    anyLegalRdfGraph G := h.1

theorem langTagOK_examples :
    langTagOK "en" = true ∧ langTagOK "en-us" = true ∧ langTagOK "x-klingon" = true ∧
    langTagOK "EN" = false ∧ langTagOK "en-" = false ∧ langTagOK "" = false ∧
    langTagOK "abcdefghi" = false ∧ langTagOK "de-1996" = true := by decide

/-- The solution relation of an RDF-style regime, for *some* Skolemization
  ("sk(SG) a Skolemization of SG ..."). -/
def RegimeSolution (E : EntailmentRelation) (c2 : C2Cond) : Graph → BGP → SolMap → Prop :=
  fun SG B μ => ∃ sk, IsSkolemization sk SG B ∧ Solution E c2 sk SG B μ
def RegimeMultiplicity (E : EntailmentRelation) (c2 : C2Cond) : Graph → BGP → SolMap → Nat → Prop :=
  fun SG B μ n => ∃ sk, IsSkolemization sk SG B ∧ Multiplicity E c2 sk SG B μ n

/-- §2 RDF Entailment Regime table. -/
def rdfRegime (E : RDFEntailment) : EntailmentRegime where
  name := "RDF"
  iri := "http://www.w3.org/ns/entailment/RDF"
  legalGraph := anyLegalRdfGraph
  legalQuery := anyLegalQuery
  illegalHandling := standardIllegalHandling
  entailment := E.toEntailmentRelation
  inconsistency := noInconsistencyHandling
  solution := RegimeSolution E.toEntailmentRelation (C2Vocab rdfVMinus)
  multiplicity := RegimeMultiplicity E.toEntailmentRelation (C2Vocab rdfVMinus)

/-- §4 RDFS Entailment Regime table.  Inconsistency row: "The scoping graph is
  graph-equivalent to the active graph even if the active graph is
  RDFS-inconsistent" (our `IsScopingGraph` never mentions consistency) and the
  MAY/SHOULD rule `mayRefuseInconsistency`. -/
def rdfsRegime (E : RDFSEntailment) : EntailmentRegime where
  name := "RDFS"
  iri := "http://www.w3.org/ns/entailment/RDFS"
  legalGraph := anyLegalRdfGraph
  legalQuery := anyLegalQuery
  illegalHandling := standardIllegalHandling
  entailment := E.toEntailmentRelation
  inconsistency := mayRefuseInconsistency
  solution := RegimeSolution E.toEntailmentRelation (C2Vocab rdfsVMinus)
  multiplicity := RegimeMultiplicity E.toEntailmentRelation (C2Vocab rdfsVMinus)

/-- §5.1 D-Entailment Regime table ((C2) as written, `C2D`). -/
def dRegime {Val} (C : CanonicalSetup Val) (E : DEntailment C) : EntailmentRegime where
  name := "D-Entailment"
  iri := "http://www.w3.org/ns/entailment/D"
  legalGraph := anyLegalRdfGraph
  legalQuery := anyLegalQuery
  illegalHandling := standardIllegalHandling
  entailment := E.toEntailmentRelation
  inconsistency := mayRefuseInconsistency
  solution := RegimeSolution E.toEntailmentRelation (C2D C)
  multiplicity := RegimeMultiplicity E.toEntailmentRelation (C2D C)

/-- §5.1 regime with the prose requirement "all literals in solutions must be
  the canonical representation" added to (C2). -/
def C2DWithProse {Val} (C : CanonicalSetup Val) : C2Cond := fun SG B μ =>
  C2D C SG B μ ∧ LiteralsCanonical C SG B μ

/-- §6 "Let D be a finite OWL 2 RDF-Based datatype map".  OWL 2 RDF-Based
  Semantics, Definition 4.1: "A datatype map D is an OWL 2 RDF-Based datatype
  map, if and only if for every datatype name u listed in Section 3.3 and its
  respective set of constraining facets (Section 3.4) there is a name-datatype
  pair (u, d) in D with the specified lexical space LS(d), value space VS(d),
  lexical-to-value mapping L2V(d), facet space FS(d) and facet-to-value mapping
  F2V(d)." ... "Definition 4.1 does not prevent additional datatypes to be in an
  OWL 2 RDF-Based datatype map."  What "the specified" datatype is for each name
  (XSD 1.1, rdf:PlainLiteral, owl:real, ...) is the PARAMETER `specified`;
  finiteness holds because maps are lists.  (Corrected in the completion pass:
  the earlier version required the converse inclusion, names of D ⊆ Table 3.3.) -/
def IsOwl2RdfBasedDatatypeMap {Val} (C : CanonicalSetup Val) (specified : IRI → Datatype Val → Prop) : Prop :=
  ∀ u ∈ owl2DatatypeNames, ∃ d, C.D.lookup u = some d ∧ specified u d

/-- §6 OWL 2 RDF-Based Semantics Entailment Regime table. -/
def owlRdfBasedRegime {Val} (C : CanonicalSetup Val) (E : OWLRDFBasedEntailment C) : EntailmentRegime where
  name := "OWL 2 RDF-Based Semantics"
  iri := "http://www.w3.org/ns/entailment/OWL-RDF-Based"
  legalGraph := anyLegalRdfGraph
  legalQuery := anyLegalQuery
  illegalHandling := standardIllegalHandling
  entailment := E.toEntailmentRelation
  inconsistency := mayRefuseInconsistency
  solution := RegimeSolution E.toEntailmentRelation (C2Lit C owl2VMinus)
  multiplicity := RegimeMultiplicity E.toEntailmentRelation (C2Lit C owl2VMinus)

/-! ## §3.4 Boolean queries -/

/-- §3.4 "The query answer is yes (true) if there is at least one solution
  mapping ... and it is no (false) otherwise." -/
def AskAnswer (R : EntailmentRegime) (SG : Graph) (B : BGP) : Prop := ∃ μ, R.solution SG B μ

/-! ## §6.4 OWL 2 profiles and entailment checkers -/

/-- §6.4.4 "five different kinds of entailment checkers" / profile IRIs. -/
inductive OwlProfile where
  | full | dl | el | ql | rl
  deriving DecidableEq, Repr

/-- §6.4.4 profile IRIs ("http://www.w3.org/ns/owl-profile/Full" etc.). -/
def OwlProfile.iri : OwlProfile → IRI
  | .full => "http://www.w3.org/ns/owl-profile/Full"
  | .dl => "http://www.w3.org/ns/owl-profile/DL"
  | .el => "http://www.w3.org/ns/owl-profile/EL"
  | .ql => "http://www.w3.org/ns/owl-profile/QL"
  | .rl => "http://www.w3.org/ns/owl-profile/RL"

/-- Answers of an OWL 2 entailment checker (OWL 2 Conformance): True, False, Unknown. -/
inductive CheckerAnswer where
  | true_ | false_ | unknown
  deriving DecidableEq, Repr

/-- Syntactic classes of ontology documents (PARAMETERS: the OWL 2 Profiles and
  Structural Specification define them), and derivability by the OWL 2 RL/RDF rules. -/
structure ProfileClasses where
  isFull : Graph → Prop
  isDL : Graph → Prop
  isEL : Graph → Prop
  isQL : Graph → Prop
  /-- §6.4.4 "OWL 2 RL defines a syntactic subset of OWL 2 DL". -/
  isRL : Graph → Prop
  rlDerivable : Graph → Graph → Prop
  /-- §6.4.1 "Systems that support OWL 2 DL can also handle ontologies that
    satisfy the restrictions of the OWL 2 EL, QL, and RL profiles because these
    profiles are even more restrictive." -/
  el_dl : ∀ G, isEL G → isDL G
  ql_dl : ∀ G, isQL G → isDL G
  rl_dl : ∀ G, isRL G → isDL G

/-- §6.4.4 allowed input of each kind of checker: "OWL 2 Full entailment checkers,
  which take OWL 2 Full ontology documents as input; OWL 2 DL ...; OWL 2 EL ...;
  OWL 2 QL ...; OWL 2 RL entailment checkers, which takes OWL 2 Full ontology
  documents as input." -/
def ProfileClasses.allowed (P : ProfileClasses) : OwlProfile → Graph → Prop
  | .full => P.isFull
  | .dl => P.isDL
  | .el => P.isEL
  | .ql => P.isQL
  | .rl => P.isFull

/-- §6.4.4 "The first four entailment checkers should not return Unknown when
  checking entailment on the respective allowed inputs. OWL 2 RL entailment
  checkers should not return Unknown under the RDF-Based Semantics if it is
  possible to derive True using the OWL 2 RL/RDF rules." (SHOULD-level.) -/
def ProfileClasses.CheckerShouldBeDecisive (P : ProfileClasses) (k : OwlProfile)
    (check : Graph → Graph → CheckerAnswer) : Prop :=
  match k with
  | .rl => ∀ G H, P.isFull G → P.rlDerivable G H → check G H ≠ .unknown
  | k => ∀ G H, P.allowed k G → P.allowed k H → check G H ≠ .unknown

/-- §6.4.5 (informative) simplified possible solutions for OWL 2 RL: "The
  solution mapping μ is a possible solution for BGP from G if dom(μ) = V(BGP),
  dom(σ)=B(BGP) and FO(SG) union R entails FO(P(BGP)) under the standard
  first-order semantics."  `foRlEntails` (FO translation + OWL 2 RL/RDF rules)
  is a PARAMETER. -/
def RLPossibleSolution (foRlEntails : Graph → Graph → Prop) (SG : Graph) (B : BGP) (μ : SolMap) : Prop :=
  DomEq μ B.vars ∧ ∃ σ, InstDomEq σ B.bnodes ∧ ∃ G', InstGraph μ σ B G' ∧ foRlEntails SG G'

end Owl2Verify.SemWeb.Full.SparqlEntailmentFull
