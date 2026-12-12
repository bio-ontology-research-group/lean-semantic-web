import Owl2Verify.SemWeb.Full.Dol.Text
/-!
  Owl2Verify.SemWeb.Full.Dol.Conformance

  DOL 1.0, clause 2 "Conformance": conformance of OMS languages and logics (2.2), of language
  and logic translations (2.2.1), of serializations (2.3), machine-processable descriptions
  (2.4), documents (2.5) and applications (2.6).

  Most criteria in clause 2 concern artefacts outside the formal model (SMOF metamodels, XML
  schemas, media types, the registry of annex A). They are recorded as data or as
  parameters (assertions supplied by whoever claims conformance); the criteria with formal
  content (institutions, commuting translations, semantics-free annotations, explicit logics,
  defined semantics) are stated as propositions.
-/

namespace Owl2Verify.SemWeb.Full.Dol

/-! ## 2.2 Conformance of an OMS language / a logic -/

/-- 2.2 the levels of abstract syntax conformance, "listed from highest to lowest". -/
inductive IRIConformance where
  /-- "The abstract syntax specifies that IRIs be used for identifying all symbols and entities." -/
  | fullIRI
  /-- "The abstract syntax does not require IRIs to be used to identify entities." -/
  | noMandatoryIRI
  deriving DecidableEq, Repr

/-- The order of the levels (higher is better). -/
def IRIConformance.rank : IRIConformance → Nat
  | .fullIRI => 1 | .noMandatoryIRI => 0

/-- 2.2 the logical language aspect: "each logic corresponding to a profile (including the logic
    corresponding to the whole logical language aspect) is presented as an institution in the
    sense of Definition 2 in clause 10, and there is a mapping from the abstract syntax of the OMS
    language to signatures and sentences of the institution". `AS` is the abstract syntax of
    basic OMS. -/
structure LogicalAspect (AS : Type) where
  profiles : List Institution
  whole : Institution
  toTheory : AS → whole.Theory

/-- 2.2 "The annotation language aspect of an OMS language is conforming with DOL if its
    constructs have no impact on the semantics. The annotation language aspect shall be
    non-empty; it shall provide the facility to express comments." -/
structure AnnotationAspect (AS : Type) (Sem : Type) where
  sem : AS → Sem
  strip : AS → AS
  /-- some construct for comments -/
  addComment : AS → String → AS
  noImpact : ∀ a, sem (strip a) = sem a
  commentNoImpact : ∀ a c, sem (addComment a c) = sem a

/-- 2.2 an OMS language claiming conformance with DOL. Items 1, 2 and the structuring aspect
    concern artefacts outside the formal model and are recorded as assertions. -/
structure OMSLanguageConformance (AS : Type) where
  /-- 1a "specified as an SMOF compliant meta model or as an EBNF grammar" -/
  abstractSyntaxSpecified : Prop
  /-- 1b "an SMOF metaclass or an EBNF non-terminal has to be declared to be a subclass of
      NativeDocument" -/
  nativeDocumentDeclared : Prop
  iriLevel : IRIConformance
  /-- 2 "it has at least one serialization in the sense of section 2.3" -/
  serializationExists : Prop
  /-- 3 "either there exists a translation of it into a conforming language, or" a)-c) -/
  semantic : Sum (Σ' (AS' : Type), AS → AS') (LogicalAspect AS)
  /-- 3b "it can be mapped to DOL's structuring language in a semantics-preserving way" -/
  structuringPreserved : Prop
  /-- 3c -/
  annotation : AnnotationAspect AS Prop
  /-- 2.4 "Any conforming language and logic shall have a machine-processable description" -/
  description : Prop

/-- The conformance claim holds. -/
def OMSLanguageConformance.Conforms {AS : Type} (c : OMSLanguageConformance AS) : Prop :=
  c.abstractSyntaxSpecified ∧ c.nativeDocumentDeclared ∧ c.serializationExists ∧
    c.structuringPreserved ∧ c.description

/-! ## 2.2.1 Conformance of language/logic translations -/

/-- 2.2.1 "A logic translation is conforming with DOL if it is presented either as an
    institution morphism or as an institution comorphism." -/
inductive LogicTranslation (I J : Institution) where
  | morphism (μ : InstMorphism I J)
  | comorphism (ρ : Comorphism I J)

/-- 2.2.1 Figure 2.1: a language translation `t : L1 → L2` based on the comorphism `ρ`
    commutes: translating the abstract syntax and then mapping to `I2` gives the image under
    `ρ` of the theory of the source. -/
def LangTransCommutes {A1 A2 : Type} {I1 I2 : Institution} (L1 : LogicalAspect A1)
    (L2 : LogicalAspect A2) (h1 : L1.whole = I1) (h2 : L2.whole = I2) (t : A1 → A2)
    (ρ : Comorphism I1 I2) : Prop :=
  ∀ a, let T1 : I1.Theory := h1 ▸ L1.toTheory a
       let T2 : I2.Theory := h2 ▸ L2.toTheory (t a)
       ∃ e : T2.sig = ρ.Φ T1.sig, ∀ ψ, T2.ax ψ ↔ ∃ φ, T1.ax φ ∧ ρ.α T1.sig φ = e ▸ ψ

/-! ## 2.3 Conformance of a serialization -/

/-- 2.3 "There are seven levels of conformance of a serialization of an OMS language with DOL."
    (five are listed; the two CURIE levels below are "independently from the conformance levels
    given above"). -/
inductive SerializationLevel where
  | xmi | xml | rdf | text | standoff
  deriving DecidableEq, Repr

/-- 2.3 the conditions of each level, as assertions about the serialization. -/
structure SerializationClaims where
  /-- XMI: "automatically derived from the SMOF specification ... canonical MOF 2 XMI Mapping" -/
  xmiDerived : Prop
  /-- XML 1)-3) -/
  xmlNamespaces : Prop
  xmlStructuralElements : Prop
  xmlIdentifierInjection : Prop
  /-- RDF 1)-3) -/
  rdfNamespacesAbsolute : Prop
  rdfIRIsForAll : Prop
  rdfNoForeignBan : Prop
  /-- Text: text/plain (NR9 4.1.3) and a flexible comment construct -/
  textPlain : Prop
  textComments : Prop
  /-- Standoff: text/plain or XML -/
  isXML : Prop

/-- The conditions of a level. -/
def SerializationClaims.holds (c : SerializationClaims) : SerializationLevel → Prop
  | .xmi => c.xmiDerived
  | .xml => c.xmlNamespaces ∧ c.xmlStructuralElements ∧ c.xmlIdentifierInjection
  | .rdf => c.rdfNamespacesAbsolute ∧ c.rdfIRIsForAll ∧ c.rdfNoForeignBan
  | .text => c.textPlain ∧ c.textComments
  | .standoff => c.textPlain ∨ c.isXML

/-- 2.3 the CURIE conformance hierarchy, "listed from highest to lowest". -/
inductive CurieConformance where
  | prefixed
  | nonPrefixedOnly
  deriving DecidableEq, Repr

/-- 2.3 "Non-prefixed names only": the identifiers that the serialization accepts are CURIEs
    without a prefix. -/
def NonPrefixedOnly (ids : List IRI) : Bool :=
  ids.all fun | .curie none _ => true | _ => false

/-! ## 2.4 Machine-processable descriptions -/

/-- 2.4 "it is required that it be assigned an HTTP IRI, by which it can be identified". -/
def isHttpIRI (s : String) : Bool :=
  s.toList.take 7 == "http://".toList || s.toList.take 8 == "https://".toList

/-- 2.4 the remaining requirements (dereferenceable description, registration in the registry
    of annex A) are assertions. -/
structure DescriptionClaims where
  iri : String
  dereferenceable : Prop
  registered : Prop

def DescriptionClaims.holds (c : DescriptionClaims) : Prop :=
  isHttpIRI c.iri = true ∧ c.dereferenceable ∧ c.registered

theorem propLogic_iri_http : isHttpIRI propLogicIRI = true := by decide +kernel

/-! ## 2.5 Conformance of a document -/

/-- 2.5 "any information related to logics must be made explicit ... the logic of each OMS that
    is part of the DOL document": each OMS definition of a library is preceded by a logic
    qualification (of the library or of an earlier item), or its OMS is a qualified OMS with a
    logic. -/
def LibraryItem.logicExplicitFrom : Bool → List LibraryItem → Bool
  | _, [] => true
  | _, .qualification (.logic _) :: is => LibraryItem.logicExplicitFrom true is
  | seen, .definition (.oms d) :: is =>
    (seen || match d.oms with
      | .qualified qs _ => qs.any fun | .logic _ => true | _ => false
      | _ => false) && LibraryItem.logicExplicitFrom seen is
  | seen, _ :: is => LibraryItem.logicExplicitFrom seen is

/-- 2.5 the explicit-logic condition for a document (native documents name their logic via the
    file extension). -/
def Document.logicExplicit : Document → Bool
  | .native _ => true
  | .library l =>
    LibraryItem.logicExplicitFrom (match l.qualification with | .logic _ => true | _ => false) l.items

/-- The M.3 library fragment parsed in `Text` makes its logic explicit. -/
theorem engine_logic_explicit :
    ((parseLibrary "library Engine\nlogic log:Propositional\nspec EngineSymptoms = { props ping }\nend").map
      fun l => (Document.library l).logicExplicit) = some true := by
  decide +kernel

/-! ## 2.6 Conformance of an application -/

/-- 2.6 "A parser is DOL-conformant if it can parse the DOL textual syntax and produce the
    corresponding DOL abstract syntax. A printer is DOL-conformant if it can read DOL abstract
    syntax and produce DOL textual syntax." Read here as: printing and parsing back gives the
    same abstract syntax. -/
def PrintParseRoundTrip {A : Type} (print : A → String) (parse : String → Option A) (a : A) : Prop :=
  parse (print a) = some a

/-- 2.6 the capabilities of a static analyzer. -/
inductive AnalyzerCapability where
  | simple | full
  deriving DecidableEq, Repr

/-- 2.6 the capabilities of a reasoning tool. -/
inductive ReasoningCapability where
  | simpleConsequence | structuredConsequence | interpretation | simpleRefinement
  | fullRefinement | simpleConservativity | fullConservativity | moduleExtraction
  | approximation | fullReasoning
  deriving DecidableEq, Repr

/-- 2.6 "full DOL reasoning, i.e., checking whether an DOL document has a defined semantics":
    a reasoner decides `DocDefined`. -/
def FullReasoner {H : HetLogicEnv} (P : HetParams H) (check : Document → Bool) : Prop :=
  ∀ d, check d = true ↔ DocDefined P d

/-- 2.6 "they shall be able to expand CURIEs into IRIs when requested" (9.7). -/
def expandAll (pm : PrefixMap) (ids : List IRI) : Option (List String) :=
  ids.mapM (expandCurie pm (.structured ""))

end Owl2Verify.SemWeb.Full.Dol
