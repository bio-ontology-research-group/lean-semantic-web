/-
  OWL 2 Web Ontology Language: Conformance (Second Edition), W3C Recommendation, 11 Dec 2012
  https://www.w3.org/TR/owl2-conformance/

  Part 1: Section 2 (document conformance, tool conformance, entailment checkers, query
  answering) and Section 4 (the inconsistent ontology).

  Self-contained: nothing from the other OWL 2 documents is imported.  Every notion that the
  Conformance document takes from another document (ontology documents, canonical parsing, the
  Section 3 restrictions of the Structural Specification, the profile definitions, the two
  semantics, the datatype map, RDF/XML parsing, the RL/RDF rules, Theorem PR1) is a field of the
  structure `World` (the parameters) or of `Hyp` (the properties the Conformance document assumes
  of them).  No `axiom`, no `opaque`, no `sorry`.
-/
namespace Owl2Verify.SemWeb.Full.OwlConformance

/-! ## Shared vocabulary -/

/-- Section 2.2: "the semantics it applies (Direct ... or RDF-Based ...)". -/
inductive Semantics | direct | rdfBased
  deriving DecidableEq, Repr, BEq

/-- Sections 2.1.1 and 3.2.6: the three profiles `:EL`, `:QL`, `:RL`. -/
inductive Profile | EL | QL | RL
  deriving DecidableEq, Repr, BEq

/-- Section 2.1.1 / 2.2.1: the five classes "Full, DL, EL, QL or RL". -/
inductive DocClass
  | full | dl | prof (p : Profile)
  deriving DecidableEq, Repr, BEq

/-- Serializations named in Sections 2.1 and 2.2: RDF/XML, Turtle ("other RDF serializations"),
the XML serialization, and the functional-style syntax (Section 3.2.3 `:FUNCTIONAL`). -/
inductive Serialization | rdfXml | turtle | owlXml | functional
  deriving DecidableEq, Repr, BEq

/-- Section 2.2: "Alternative RDF serializations are treated in much the same way as RDF/XML". -/
def Serialization.isRdf : Serialization → Bool
  | .rdfXml | .turtle => true
  | .owlXml | .functional => false

/-- Section 3.2.3: the individuals of the class `:Syntax`. -/
inductive Syntax | FUNCTIONAL | OWLXML | RDFXML
  deriving DecidableEq, Repr, BEq

/-- The serialization a test-case syntax denotes. -/
def Syntax.toSerialization : Syntax → Serialization
  | .FUNCTIONAL => .functional
  | .OWLXML => .owlXml
  | .RDFXML => .rdfXml

/-- Section 2.2.1: "returns a single result, being True, False, Unknown or Error". -/
inductive Result | True | False | Unknown | Error
  deriving DecidableEq, Repr, BEq

/-- Section 2.2.1: "Unknown and Error are not desired responses for valid inputs". -/
def Result.desired (r : Result) : Prop := r = Result.True ∨ r = Result.False

/-- The class relation read off the definitions in Section 2.1.1: DL documents are Full
documents, EL/QL/RL documents are DL documents (and so Full documents). -/
def DocClass.sub : DocClass → DocClass → Bool
  | .full, .full => true
  | .full, _ => false
  | .dl, .dl => true
  | .dl, .full => true
  | .dl, _ => false
  | .prof p, .prof q => decide (p = q)
  | .prof _, _ => true

/-- Section 3.2.6: "if an ontology conforms to the restrictions of OWL 2 EL, OWL 2 QL, or OWL 2 RL
it also conforms to the restrictions of OWL 2 DL". -/
theorem DocClass.sub_refl (c : DocClass) : c.sub c = true := by
  cases c with
  | full => rfl
  | dl => rfl
  | prof p => cases p <;> rfl

theorem DocClass.sub_trans : ∀ a b c : DocClass, a.sub b = true → b.sub c = true → a.sub c = true := by
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [DocClass.sub] <;> (intros; simp_all)

/-! ## Section 4: the inconsistent ontology (data) -/

/-- Section 4: "`Namespace( owl = <http://www.w3.org/2002/07/owl#> )
Ontology(<http://example.com/inconsistentOntology> SubClassOf( owl:Thing owl:Nothing ) )`",
modelled as functional-style data (one axiom form is all that the appendix uses).  The field
`namespaces` holds the printed `Namespace( owl = ... )` line.  Review NOWLS-51: that line is not
functional-style syntax (the Recommendation grammar has only `Prefix( pn: = <...> )`, and Syntax 3.7
forbids declaring `owl:` at all); the text as printed is checked against the document grammar in
`Completion.lean` (`din_printed_not_fss`, `din_without_namespace_fss`). -/
structure FSOntology where
  namespaces : List (String × String)
  ontologyIRI : String
  subClassOfAxioms : List (String × String)
  deriving DecidableEq, Repr

/-- Section 4, the document `d_in` in functional-style syntax. -/
def inconsistentOntologyFS : FSOntology where
  namespaces := [("owl", "http://www.w3.org/2002/07/owl#")]
  ontologyIRI := "http://example.com/inconsistentOntology"
  subClassOfAxioms := [("owl:Thing", "owl:Nothing")]

/-! ## The parameters: notions delegated to other OWL 2 documents -/

/-- The abstract structure of an ontology document for a semantics: Direct Semantics uses
ontology structures, RDF-Based Semantics uses RDF graphs (Section 2.2). -/
def AbsOf (S G : Type) : Semantics → Type
  | .direct => S
  | .rdfBased => G

/-- Everything the Conformance document takes from other documents.  Every field is a
parameter; the properties the document assumes of them are in `Hyp`. -/
structure World where
  /-- ontology documents (any serialization) -/
  Doc : Type
  /-- ontology structures: instances of the `Ontology` class of the Structural Specification -/
  Struct : Type
  /-- RDF graphs -/
  Graph : Type
  /-- terms that may be substituted for variables (Section 2.2.2) -/
  Term : Type
  /-- datatype IRIs (the OWL 2 datatype map, Syntax Section 4) -/
  Dt : Type
  /-- interpretations of each semantics (Direct: Direct Semantics; RDF-Based: RDF-Based Semantics) -/
  Interp : Semantics → Type
  /-- the serialization a document uses -/
  ser : Doc → Serialization
  /-- "any RDF/XML document [RDF Syntax]" (resp. a well-formed document of another RDF serialization) -/
  isRdfDoc : Doc → Prop
  /-- "validates against the OWL 2 XML Schema [OWL 2 XML]" -/
  xsdValid : Doc → Prop
  /-- Full-ness of a document in a non-RDF serialization (text: "a direct consequence of the
  relevant serialization specification") -/
  fullNonRdf : Doc → Prop
  /-- "the RDF graph corresponding to d, as defined in the RDF/XML Syntax Specification" -/
  rdfGraph : Doc → Option Graph
  /-- "the canonical parsing process as defined in the OWL 2 Syntax specification", using for
  RDF serializations the mapping from RDF graphs to the structural specification -/
  canonicalParse : Doc → Option Struct
  /-- "all of the restrictions described in Section 3 of the OWL 2 Syntax specification" -/
  restrictions : Struct → Prop
  /-- "the definition of an OWL 2 EL (QL, RL) ontology given in the OWL 2 Profiles specification" -/
  inProfile : Profile → Struct → Prop
  /-- "the OWL 2 Mapping to RDF Graphs" applied to an ontology structure -/
  structToGraph : Struct → Graph
  /-- the model relation of the two semantics -/
  models : (s : Semantics) → Interp s → AbsOf Struct Graph s → Prop
  /-- structural equivalence (Syntax specification), used by syntax translation tests -/
  structEquiv : Struct → Struct → Prop
  /-- "provided that the ontology can be so serialized" (Section 2.1) -/
  serializableRdfXml : Struct → Prop
  /-- the OWL 2 datatype map -/
  owl2Dt : Dt → Prop
  /-- the reduced datatype set a profile supports (Section 2.1.1 note) -/
  profileDt : Profile → Dt → Prop
  /-- the datatypes a document uses -/
  dtUsed : Doc → Dt → Prop
  /-- "terms occurring in O" (Section 2.2.2) -/
  docTerms : Doc → List Term
  /-- the document of `Q[x/t]`, "derived from Q by substituting the variables x1, ..., xn with t1, ..., tn" -/
  substitute : Doc → List Term → Doc
  /-- "FO(Ont(d1)) ∪ R entails FO(Ont(d2)) under the standard first-order semantics", R the
  OWL 2 RL/RDF rules (Profiles Section 4.3) -/
  foDerives : Graph → Graph → Prop
  /-- "the constraints described in Theorem PR1" on a pair of ontology structures -/
  pr1Constraints : Struct → Struct → Prop
  /-- the document a test case gives as text in a syntax -/
  docOf : Syntax → String → Doc
  /-- the document d_in of Section 4 -/
  oinDoc : Doc

namespace World
variable (W : World)

/-- Section 2.2: the abstract structure for a semantics. -/
abbrev Abs : Semantics → Type := AbsOf W.Struct W.Graph

/-- Section 2.2: Ont(d), for a tool applying semantics `s`.  Direct: the ontology structure
from the canonical parsing process.  RDF-Based: the RDF graph of d for an RDF serialization,
and the mapping to RDF of the parsed structure for a non-RDF serialization. -/
def ont : (s : Semantics) → W.Doc → Option (W.Abs s)
  | .direct, d => (W.canonicalParse d : Option W.Struct)
  | .rdfBased, d =>
    match (W.ser d).isRdf with
    | true => (W.rdfGraph d : Option W.Graph)
    | false => ((W.canonicalParse d).map W.structToGraph : Option W.Graph)

/-- Section 2.2.1: "Ont(d1) entails Ont(d2)": every model of the first is a model of the second. -/
def entails (s : Semantics) (o₁ o₂ : W.Abs s) : Prop :=
  ∀ I : W.Interp s, W.models s I o₁ → W.models s I o₂

/-- consistency: "Ont(d) is consistent" (Section 3.1.2.3). -/
def consistent (s : Semantics) (o : W.Abs s) : Prop := ∃ I : W.Interp s, W.models s I o

/-- inconsistency (Section 3.1.2.4). -/
def inconsistent (s : Semantics) (o : W.Abs s) : Prop := ¬ W.consistent s o

/-- Section 2.2.1: "When using the Direct Semantics, Ont(d1) and Ont(d2) denote ontology
structures that satisfy all of the restrictions ... when using the RDF-Based Semantics, ...
denote RDF graphs": the inputs for which an entailment question is well posed.  Other inputs are
invalid, and "Error indicates that the checker encountered an error condition such as receiving an
invalid input" (review NOWLS-41; `Checker.ErrorOnInvalid` in `Completion.lean`). -/
def validInput : Semantics → W.Doc → Prop
  | .direct, d => ∃ o, W.canonicalParse d = some o ∧ W.restrictions o
  | .rdfBased, d => ∃ g, W.ont .rdfBased d = some g

/-- Section 2.2.1: the check `Ont(d1) entails Ont(d2)` on documents. -/
def entailsDocs (s : Semantics) (d₁ d₂ : W.Doc) : Prop :=
  ∃ o₁ o₂, W.ont s d₁ = some o₁ ∧ W.ont s d₂ = some o₂ ∧ W.entails s o₁ o₂

/-- Section 2.2.1: `Ont(d1)` does not entail `Ont(d2)`. -/
def nonEntailsDocs (s : Semantics) (d₁ d₂ : W.Doc) : Prop :=
  ∃ o₁ o₂, W.ont s d₁ = some o₁ ∧ W.ont s d₂ = some o₂ ∧ ¬ W.entails s o₁ o₂

/-- Section 3.1.2.3: `Ont(d)` is consistent. -/
def consistentDoc (s : Semantics) (d : W.Doc) : Prop :=
  ∃ o, W.ont s d = some o ∧ W.consistent s o

/-- Section 3.1.2.4: `Ont(d)` is inconsistent. -/
def inconsistentDoc (s : Semantics) (d : W.Doc) : Prop :=
  ∃ o, W.ont s d = some o ∧ W.inconsistent s o

/-! ## Section 2.1.1: syntactic conformance -/

/-- the parse step shared by the DL definitions: "successfully parsed using the canonical parsing
process ... to produce an instance of the OWL 2 ontology class satisfying all of the restrictions
described in Section 3". -/
def DLParse (d : W.Doc) : Prop := ∃ o, W.canonicalParse d = some o ∧ W.restrictions o

/-- Section 2.1.1 for documents using the RDF/XML serialization (and, Section 2.2, the other RDF
serializations): Full = "any RDF/XML document"; DL = a Full document that parses with the
restrictions; EL/QL/RL = "an OWL 2 DL ontology document where the corresponding instance ...
satisfies the definition ... given in the OWL 2 Profiles specification". -/
def ConformsRdf : DocClass → W.Doc → Prop
  | .full, d => W.isRdfDoc d
  | .dl, d => W.isRdfDoc d ∧ W.DLParse d
  | .prof p, d => (W.isRdfDoc d ∧ W.DLParse d) ∧ ∃ o, W.canonicalParse d = some o ∧ W.inProfile p o

/-- Section 2.1.1, last paragraph: "An XML document is an OWL 2 DL ontology document iff it
validates against the OWL 2 XML Schema, it can be successfully parsed ..., and the resulting
instance ... satisfies all of the restrictions ...; it is an OWL 2 EL (respectively QL, RL)
ontology document iff the resulting instance of the OWL 2 ontology class satisfies the definition
of an OWL 2 EL (respectively QL, RL) ontology".  The schema condition applies to the XML
serialization only; the functional-style syntax has no schema.  "Full" for these serializations
is a parameter (the text only says: "conformance is a direct consequence of the relevant
serialization specification").

Completion pass (review NOWLS-40): "the resulting instance" in the profile clause continues the DL
clause of the same sentence, so an EL/QL/RL document is one whose schema-valid, successful parse
(with the Section 3 restrictions, which the Profiles definitions also require) is in the profile.
That anaphoric reading is the one used here; the purely literal reading, which drops the schema
and parse conditions, is kept as `ConformsOtherLiteral`. -/
def ConformsOther : DocClass → W.Doc → Prop
  | .full, d => W.fullNonRdf d
  | .dl, d => (W.ser d = .owlXml → W.xsdValid d) ∧ W.DLParse d
  | .prof p, d => ((W.ser d = .owlXml → W.xsdValid d) ∧ W.DLParse d) ∧
      ∃ o, W.canonicalParse d = some o ∧ W.inProfile p o

/-- Section 2.1.1, XML paragraph, profile clause read without the anaphora ("iff the resulting
instance ... satisfies the definition of an OWL 2 EL ... ontology", with no schema or Section 3
condition).  This was the reading of the first translation; review NOWLS-40 reads the clause as
continuing the DL clause (`ConformsOther`). -/
def ConformsOtherLiteral : DocClass → W.Doc → Prop
  | .prof p, d => ∃ o, W.canonicalParse d = some o ∧ W.inProfile p o
  | c, d => W.ConformsOther c d

/-- Section 2.1.1: document `d` is an OWL 2 `c` ontology document. -/
def Conforms (c : DocClass) (d : W.Doc) : Prop :=
  match (W.ser d).isRdf with
  | true => W.ConformsRdf c d
  | false => W.ConformsOther c d

end World

/-- The links that the XML paragraph of Section 2.1.1 leaves implicit: a non-RDF DL document is a
Full document, and the profile definitions presuppose a DL document (valid, with the Section 3
restrictions).  Needed only for the class relations on non-RDF serializations.  Since the
completion pass `ConformsOther` reads the profile clause anaphorically (review NOWLS-40), so
`nonRdfProfileDL` always holds (`compat_nonRdfProfileDL`); only `nonRdfFull` is a real assumption. -/
structure Compat (W : World) : Prop where
  nonRdfFull : ∀ d, (W.ser d).isRdf = false → W.ConformsOther .dl d → W.fullNonRdf d
  nonRdfProfileDL : ∀ p d, (W.ser d).isRdf = false → W.ConformsOther (.prof p) d → W.ConformsOther .dl d

/-- What the Conformance document assumes of the delegated notions. -/
structure Hyp (W : World) : Prop where
  /-- Section 4: "The corresponding ontology Oin=Ont(din) is inconsistent with respect to both
  the Direct Semantics and the RDF-Based Semantics". -/
  oin_inconsistent : ∀ s, W.inconsistentDoc s W.oinDoc
  /-- Section 4: "compatible with all profiles" (a document of every class) and well posed. -/
  oin_conforms : ∀ c, W.Conforms c W.oinDoc
  oin_valid : ∀ s, W.validInput s W.oinDoc
  /-- structural equivalence is an equivalence (Syntax specification). -/
  structEquiv_equiv : Equivalence W.structEquiv
  /-- Section 2.1.1 note: profile datatype sets are subsets of the OWL 2 datatype map. -/
  profileDt_sub : ∀ p dt, W.profileDt p dt → W.owl2Dt dt
  /-- Section 2.1.1 note: documents of a profile use only datatypes of the profile. -/
  profile_dt : ∀ p o, W.inProfile p o → ∀ d, W.canonicalParse d = some o → ∀ dt, W.dtUsed d dt → W.profileDt p dt
  /-- Theorem PR1 (Profiles Section 4.3): for RL ontologies satisfying the constraints,
  `O1 entails O2` under the Direct Semantics iff `FO(RDF(O1)) ∪ R entails FO(RDF(O2))`. -/
  pr1 : ∀ o₁ o₂, W.inProfile .RL o₁ → W.inProfile .RL o₂ → W.pr1Constraints o₁ o₂ →
    (W.entails .direct o₁ o₂ ↔ W.foDerives (W.structToGraph o₁) (W.structToGraph o₂))

/-! ### Relations between the document classes -/

section DocClasses
variable {W : World}

/-- Every DL document is a Full document (RDF serializations). -/
theorem dl_full_rdf {d : W.Doc} (h : W.ConformsRdf .dl d) : W.ConformsRdf .full d := h.1

/-- Every EL/QL/RL document is a DL document (RDF serializations): Section 2.1.1 definition. -/
theorem prof_dl_rdf {p : Profile} {d : W.Doc} (h : W.ConformsRdf (.prof p) d) : W.ConformsRdf .dl d := h.1

theorem el_dl_rdf {d : W.Doc} (h : W.ConformsRdf (.prof .EL) d) : W.ConformsRdf .dl d := h.1
theorem ql_dl_rdf {d : W.Doc} (h : W.ConformsRdf (.prof .QL) d) : W.ConformsRdf .dl d := h.1
theorem rl_dl_rdf {d : W.Doc} (h : W.ConformsRdf (.prof .RL) d) : W.ConformsRdf .dl d := h.1

/-- The class relation on RDF serializations: `c ≤ c'` implies every c-document is a c'-document. -/
theorem conformsRdf_mono {c c' : DocClass} (h : c.sub c' = true) {d : W.Doc}
    (hd : W.ConformsRdf c d) : W.ConformsRdf c' d := by
  cases c <;> cases c' <;> simp [DocClass.sub] at h <;> first
    | exact hd
    | exact hd.1
    | exact hd.1.1
    | (subst h; exact hd)

theorem conforms_rdf_iff {d : W.Doc} (h : (W.ser d).isRdf = true) (c : DocClass) :
    W.Conforms c d ↔ W.ConformsRdf c d := by
  simp only [World.Conforms, h]

theorem conforms_other_iff {d : W.Doc} (h : (W.ser d).isRdf = false) (c : DocClass) :
    W.Conforms c d ↔ W.ConformsOther c d := by
  simp only [World.Conforms, h]

/-- Completion pass (review NOWLS-40): under the anaphoric reading of the XML paragraph an EL/QL/RL
document in a non-RDF serialization is a DL document, so the second field of `Compat` holds in
every world. -/
theorem compat_nonRdfProfileDL (W : World) : ∀ p d, (W.ser d).isRdf = false →
    W.ConformsOther (.prof p) d → W.ConformsOther .dl d :=
  fun _ _ _ h => h.1

/-- The anaphoric reading is the literal one plus the DL conditions: every profile document under
`ConformsOther` is one under `ConformsOtherLiteral` (the converse needs the schema and parse
conditions, which the literal profile clause does not give). -/
theorem conformsOther_prof_literal {W : World} {p : Profile} {d : W.Doc}
    (h : W.ConformsOther (.prof p) d) : W.ConformsOtherLiteral (.prof p) d := h.2

/-- The class relation for every serialization, given the implicit links of `Compat`. -/
theorem conforms_mono (hc : Compat W) {c c' : DocClass} (h : c.sub c' = true) {d : W.Doc}
    (hd : W.Conforms c d) : W.Conforms c' d := by
  cases hr : (W.ser d).isRdf
  · rw [conforms_other_iff hr] at hd ⊢
    have hdl : ∀ p, W.ConformsOther (.prof p) d → W.ConformsOther .dl d :=
      fun p hp => hc.nonRdfProfileDL p d hr hp
    cases c <;> cases c' <;> simp [DocClass.sub] at h <;> first
      | exact hd
      | exact hc.nonRdfFull d hr hd
      | (rename_i p; exact hdl p hd)
      | (rename_i p; exact hc.nonRdfFull d hr (hdl p hd))
      | (rename_i p q; subst h; exact hd)
  · rw [conforms_rdf_iff hr] at hd ⊢
    exact conformsRdf_mono h hd

/-- Section 2.1.1 consequence: `Conforms` is reflexive. -/
theorem conforms_refl {c : DocClass} {d : W.Doc} (h : W.Conforms c d) : W.Conforms c d := h

/-- Section 2.1.1, EL/QL/RL documents in RDF/XML are DL documents, hence Full documents. -/
theorem prof_full_rdf {p : Profile} {d : W.Doc} (h : W.ConformsRdf (.prof p) d) : W.ConformsRdf .full d :=
  (prof_dl_rdf h).1

/-- Section 2.1.1 note on datatypes: a profile document uses only the datatypes of the profile
and these are datatypes of the OWL 2 datatype map. -/
theorem profile_doc_datatypes (hy : Hyp W) {p : Profile} {d : W.Doc} (h : W.Conforms (.prof p) d)
    (dt : W.Dt) (hu : W.dtUsed d dt) : W.profileDt p dt ∧ W.owl2Dt dt := by
  have : ∃ o, W.canonicalParse d = some o ∧ W.inProfile p o := by
    cases hr : (W.ser d).isRdf
    · exact ((conforms_other_iff hr _).1 h).2
    · exact ((conforms_rdf_iff hr _).1 h).2
  obtain ⟨o, ho, hp⟩ := this
  exact ⟨hy.profile_dt p o hp d ho dt hu, hy.profileDt_sub p dt (hy.profile_dt p o hp d ho dt hu)⟩

end DocClasses


/-! ### Facts about `Ont` and entailment used below -/

section Semantic
variable {W : World}

theorem entails_inconsistent {s : Semantics} {o₁ : W.Abs s} (h : W.inconsistent s o₁) (o₂ : W.Abs s) :
    W.entails s o₁ o₂ := fun I hI => absurd ⟨I, hI⟩ h

theorem not_entails_of_consistent {s : Semantics} {o₁ o₂ : W.Abs s} (h₁ : W.consistent s o₁)
    (h₂ : W.inconsistent s o₂) : ¬ W.entails s o₁ o₂ := by
  intro he
  obtain ⟨I, hI⟩ := h₁
  exact h₂ ⟨I, he I hI⟩

theorem consistent_of_not_entails {s : Semantics} {o₁ o₂ : W.Abs s} (h : ¬ W.entails s o₁ o₂) :
    W.consistent s o₁ := by
  exact Classical.byContradiction fun hc => h (entails_inconsistent hc o₂)

/-- Entailment and non-entailment of two documents cannot both hold (Ont is a function). -/
theorem entailsDocs_not_nonEntails {s : Semantics} {d₁ d₂ : W.Doc}
    (h : W.entailsDocs s d₁ d₂) (h' : W.nonEntailsDocs s d₁ d₂) : False := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  obtain ⟨a', b', ha', hb', hne⟩ := h'
  rw [ha] at ha'; rw [hb] at hb'
  cases ha'; cases hb'
  exact hne he

/-- For valid inputs, "does not entail" is the negation of "entails". -/
theorem nonEntailsDocs_iff {s : Semantics} {d₁ d₂ : W.Doc} (h₁ : W.validInput s d₁)
    (h₂ : W.validInput s d₂) : W.nonEntailsDocs s d₁ d₂ ↔ ¬ W.entailsDocs s d₁ d₂ := by
  have ex : ∀ d, W.validInput s d → ∃ o, W.ont s d = some o := by
    intro d h
    cases s with
    | direct => obtain ⟨o, ho, _⟩ := h; exact ⟨o, ho⟩
    | rdfBased => exact h
  obtain ⟨a, ha⟩ := ex d₁ h₁
  obtain ⟨b, hb⟩ := ex d₂ h₂
  constructor
  · intro h he; exact entailsDocs_not_nonEntails he h
  · intro h
    refine ⟨a, b, ha, hb, fun he => h ⟨a, b, ha, hb, he⟩⟩

/-! ### Section 4 and Sections 3.1.2.3 / 3.1.2.4: consistency tests as entailment tests -/

/-- Section 3.1.2.3: "if the ontology Ont(d) is consistent, then Ont(d) does not entail the
inconsistent ontology Oin". -/
theorem consistent_nonEntails_oin (hy : Hyp W) (s : Semantics) {d : W.Doc}
    (h : W.consistentDoc s d) : W.nonEntailsDocs s d W.oinDoc := by
  obtain ⟨o, ho, hc⟩ := h
  obtain ⟨oo, hoo, hi⟩ := hy.oin_inconsistent s
  exact ⟨o, oo, ho, hoo, not_entails_of_consistent hc hi⟩

/-- Section 3.1.2.3, converse: a document that does not entail `Oin` is consistent. -/
theorem nonEntails_oin_consistent (_hy : Hyp W) (s : Semantics) {d : W.Doc}
    (h : W.nonEntailsDocs s d W.oinDoc) : W.consistentDoc s d := by
  obtain ⟨o, oo, ho, _, hne⟩ := h
  exact ⟨o, ho, consistent_of_not_entails hne⟩

/-- Section 3.1.2.4: "if the ontology Ont(d) is inconsistent, then Ont(d) entails any inconsistent
ontology – e.g., the inconsistent ontology Oin". -/
theorem inconsistent_entails_oin (hy : Hyp W) (s : Semantics) {d : W.Doc}
    (h : W.inconsistentDoc s d) : W.entailsDocs s d W.oinDoc := by
  obtain ⟨o, ho, hi⟩ := h
  obtain ⟨oo, hoo, _⟩ := hy.oin_inconsistent s
  exact ⟨o, oo, ho, hoo, entails_inconsistent hi oo⟩

/-- Section 3.1.2.4, converse: a document that entails `Oin` is inconsistent. -/
theorem entails_oin_inconsistent (hy : Hyp W) (s : Semantics) {d : W.Doc}
    (h : W.entailsDocs s d W.oinDoc) : W.inconsistentDoc s d := by
  obtain ⟨o, oo, ho, hoo, he⟩ := h
  obtain ⟨oo', hoo', hi⟩ := hy.oin_inconsistent s
  rw [hoo] at hoo'; cases hoo'
  refine ⟨o, ho, fun hc => not_entails_of_consistent hc hi he⟩

end Semantic

/-! ## Section 2.2: tools -/

/-- Section 2.2: "An OWL 2 tool takes one or more OWL 2 ontology documents ... A given tool is
characterized by ... the ontology documents it accepts (Full, DL, EL, QL or RL); the semantics it
applies".  Section 2.1: serializations accepted and published. -/
structure Tool (W : World) where
  docClass : DocClass
  sem : Semantics
  accepts : Serialization → Prop
  publishes : Serialization → Prop
  publish : W.Struct → Serialization → Option W.Doc

/-- Section 2.1: "conformant OWL 2 tools that take ontology documents as input(s) MUST accept
ontology documents using the RDF/XML serialization, and conformant OWL 2 tools that publish
ontology documents MUST be able to publish them in the RDF/XML serialization if asked to do so
..., provided that the ontology can be so serialized". -/
def Tool.Conformant {W : World} (t : Tool W) : Prop :=
  t.accepts .rdfXml ∧
    ((∃ s, t.publishes s) →
      t.publishes .rdfXml ∧ ∀ o, W.serializableRdfXml o → (t.publish o .rdfXml).isSome = true)

/-- Section 2.2: Ont(d) as seen by a tool. -/
def Tool.ont {W : World} (t : Tool W) (d : W.Doc) : Option (W.Abs t.sem) := W.ont t.sem d

/-! ### Section 2.2.1: entailment checkers -/

/-- Section 2.2.1: an OWL 2 entailment checker.  "MUST provide a means to determine any limits it
has on datatype lexical forms" is the field `limitExceeded` (with `supportsDt` for the datatype
map); "MUST provide a means to determine the semantics it uses" is `tool.sem`.  `parseFails` and
`sufficientResources` model the run-time conditions the Error clauses refer to ("the parsing
process fails (for example, due to network errors)", "the computation fails, for example as a
result of exceeding resource limits"). -/
structure Checker (W : World) where
  tool : Tool W
  run : W.Doc → W.Doc → Result
  limitExceeded : W.Doc → Prop
  supportsDt : W.Dt → Prop
  parseFails : W.Doc → Prop
  sufficientResources : W.Doc → W.Doc → Prop

namespace Checker
variable {W : World} (ch : Checker W)

/-- "uses datatypes that are not supported by its datatype map". -/
def usesUnsupported (d : W.Doc) : Prop := ∃ dt, W.dtUsed d dt ∧ ¬ ch.supportsDt dt

/-- "MUST return Error if the parsing process fails". -/
def MustErrorOnParse : Prop := ∀ d₁ d₂, (ch.parseFails d₁ ∨ ch.parseFails d₂) → ch.run d₁ d₂ = .Error

/-- "MUST return Error if an input document uses datatypes that are not supported by its datatype
map or datatype lexical forms that exceed any limits it has on datatype lexical forms". -/
def MustErrorOnDatatypes : Prop :=
  ∀ d₁ d₂, (ch.usesUnsupported d₁ ∨ ch.usesUnsupported d₂ ∨ ch.limitExceeded d₁ ∨ ch.limitExceeded d₂) →
    ch.run d₁ d₂ = .Error

/-- "MUST return Error if the computation fails, for example as a result of exceeding resource limits". -/
def MustErrorOnFailure : Prop := ∀ d₁ d₂, ¬ ch.sufficientResources d₁ d₂ → ch.run d₁ d₂ = .Error

/-- the inputs on which the entailment question is well posed, within document set `D`. -/
def ValidPair (D : W.Doc → Prop) (d₁ d₂ : W.Doc) : Prop :=
  D d₁ ∧ D d₂ ∧ W.validInput ch.tool.sem d₁ ∧ W.validInput ch.tool.sem d₂

/-- "It MUST return True only when Ont(d1) entails Ont(d2), and it MUST return False only when
Ont(d1) does not entail Ont(d2)", for inputs of document set `D`. -/
def MustSound (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, ch.ValidPair D d₁ d₂ →
    (ch.run d₁ d₂ = .True → W.entailsDocs ch.tool.sem d₁ d₂) ∧
    (ch.run d₁ d₂ = .False → W.nonEntailsDocs ch.tool.sem d₁ d₂)

/-- "It SHOULD NOT return Unknown." -/
def ShouldNotUnknown (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, ch.ValidPair D d₁ d₂ → ch.run d₁ d₂ ≠ .Unknown

/-- RL, RDF-Based Semantics: "it SHOULD NOT return Unknown if FO(Ont(d1)) ∪ R entails FO(Ont(d2))". -/
def ShouldNotUnknownRLRdf (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂ g₁ g₂, ch.ValidPair D d₁ d₂ → W.ont .rdfBased d₁ = some g₁ → W.ont .rdfBased d₂ = some g₂ →
    W.foDerives g₁ g₂ → ch.run d₁ d₂ ≠ .Unknown

end Checker

/-- Section 2.2.1: the documents each of the "five different conformance classes" takes as input,
as the text is written.  The RL clause says "An OWL 2 RL entailment checker is an OWL 2
entailment checker that takes OWL 2 Full ontology documents as input" (see Observations). -/
def DocClass.checkerInput : DocClass → DocClass
  | .prof .RL => .full
  | c => c

/-- The same, with the RL clause read as RL documents, like the EL and QL clauses.  The first
translation called this "the evident intent"; review NOWLS-37 rejects that for the RDF-Based
branch (Profiles 4.2: the RL/RDF rules "can also be used with arbitrary RDF graphs", and the Note
below conditions its claim on "d1 and d2 are OWL 2 RL ontology documents", which presupposes wider
input), so the literal `checkerInput` is the faithful reading.  This function is kept only as the
identity class map used to compare classes (`mustConformant_sub`, `literal_rl_implies_dl`). -/
def DocClass.checkerInputIntended : DocClass → DocClass := id

namespace Checker
variable {W : World} (ch : Checker W)

/-- Section 2.2.1: the MUST conditions of an entailment checker of class `k`, with `inp` giving
the input documents of the class. -/
def MustConformant (inp : DocClass → DocClass) (k : DocClass) : Prop :=
  ch.tool.Conformant ∧ ch.MustErrorOnParse ∧ ch.MustErrorOnDatatypes ∧ ch.MustErrorOnFailure ∧
    ch.MustSound (W.Conforms (inp k))

/-- Section 2.2.1: the SHOULD conditions.  Full, DL, EL, QL: "SHOULD NOT return Unknown".  RL:
"If applying the Direct Semantics, it SHOULD NOT return Unknown. If applying the RDF-Based
Semantics, it SHOULD NOT return Unknown if it is possible to derive True using the OWL 2 RL/RDF
rules". -/
def ShouldConformant (inp : DocClass → DocClass) (k : DocClass) : Prop :=
  match k with
  | .prof .RL =>
    match ch.tool.sem with
    | .direct => ch.ShouldNotUnknown (W.Conforms (inp k))
    | .rdfBased => ch.ShouldNotUnknownRLRdf (W.Conforms (inp k))
  | _ => ch.ShouldNotUnknown (W.Conforms (inp k))

/-- Section 2.2.1: "terminating if, given sufficient resources, it will always return True, False,
or Unknown in a finite amount of time on syntactically-valid inputs".  (In Lean `run` is total;
"finite time" is the Error-free answer, since Error is how a failed computation is reported.) -/
def Terminating (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, ch.ValidPair D d₁ d₂ → ch.sufficientResources d₁ d₂ → ch.run d₁ d₂ ≠ .Error

/-- Section 2.2.1: "complete if, given sufficient resources, it will always return True or False
on syntactically-valid inputs". -/
def Complete (D : W.Doc → Prop) : Prop :=
  ∀ d₁ d₂, ch.ValidPair D d₁ d₂ → ch.sufficientResources d₁ d₂ → (ch.run d₁ d₂).desired

end Checker

section CheckerTheorems
variable {W : World} (ch : Checker W)

/-- A larger class of input documents is a stronger MUST requirement: the Full checker conditions
imply the DL ones, and so on down the class relation. -/
theorem mustSound_antitone {D D' : W.Doc → Prop} (h : ∀ d, D' d → D d) (hm : ch.MustSound D) :
    ch.MustSound D' := by
  intro d₁ d₂ ⟨a, b, c, e⟩
  exact hm d₁ d₂ ⟨h _ a, h _ b, c, e⟩

theorem shouldNotUnknown_antitone {D D' : W.Doc → Prop} (h : ∀ d, D' d → D d)
    (hm : ch.ShouldNotUnknown D) : ch.ShouldNotUnknown D' := by
  intro d₁ d₂ ⟨a, b, c, e⟩
  exact hm d₁ d₂ ⟨h _ a, h _ b, c, e⟩

theorem shouldNotUnknownRLRdf_antitone {D D' : W.Doc → Prop} (h : ∀ d, D' d → D d)
    (hm : ch.ShouldNotUnknownRLRdf D) : ch.ShouldNotUnknownRLRdf D' := by
  intro d₁ d₂ g₁ g₂ ⟨a, b, c, e⟩ h1 h2 hf
  exact hm d₁ d₂ g₁ g₂ ⟨h _ a, h _ b, c, e⟩ h1 h2 hf

/-- If a checker is a conformant (MUST) checker for class `k`, it is a conformant checker for every
subclass `k'` of `k` on the intended reading of the input classes (a DL checker is an EL checker). -/
theorem mustConformant_sub (hc : Compat W) {k k' : DocClass} (h : k'.sub k = true)
    (hm : ch.MustConformant DocClass.checkerInputIntended k) :
    ch.MustConformant DocClass.checkerInputIntended k' := by
  obtain ⟨a, b, c, d, e⟩ := hm
  refine ⟨a, b, c, d, mustSound_antitone ch ?_ e⟩
  intro x hx
  exact conforms_mono hc h hx

/-- Complete checkers are terminating. -/
theorem complete_terminating {D : W.Doc → Prop} (h : ch.Complete D) : ch.Terminating D := by
  intro d₁ d₂ hv hs
  rcases h d₁ d₂ hv hs with e | e <;> rw [e] <;> intro c <;> cases c

/-- A sound and complete checker decides the entailment on valid inputs with sufficient resources:
it returns True exactly when `Ont(d1)` entails `Ont(d2)`. -/
theorem complete_sound_decides {D : W.Doc → Prop} (hc : ch.Complete D) (hs : ch.MustSound D)
    {d₁ d₂ : W.Doc} (hv : ch.ValidPair D d₁ d₂) (hr : ch.sufficientResources d₁ d₂) :
    ch.run d₁ d₂ = .True ↔ W.entailsDocs ch.tool.sem d₁ d₂ := by
  constructor
  · exact (hs d₁ d₂ hv).1
  · intro he
    rcases hc d₁ d₂ hv hr with e | e
    · exact e
    · exact (entailsDocs_not_nonEntails he ((hs d₁ d₂ hv).2 e)).elim

/-- Section 2.2.1: a checker that satisfies the MUST conditions never answers Error for the wrong
reason: if it returns True or False the answer is correct, and Error is forced by the three
error conditions. -/
theorem error_forced (hm : ch.MustConformant DocClass.checkerInput k) {d₁ d₂ : W.Doc}
    (h : ch.parseFails d₁ ∨ ch.parseFails d₂) : ch.run d₁ d₂ = .Error := hm.2.1 d₁ d₂ h

/-- Section 2.2.1 and the Section 2.1.1 datatype note: a checker satisfying the MUST conditions
returns Error on a document that uses a datatype outside its datatype map. -/
theorem error_on_unsupported_datatype {inp : DocClass → DocClass} {k : DocClass} (hm : ch.MustConformant inp k) {d₁ d₂ : W.Doc}
    (h : ch.usesUnsupported d₁ ∨ ch.usesUnsupported d₂) : ch.run d₁ d₂ = .Error :=
  hm.2.2.1 d₁ d₂ (by rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h))

/-- Section 2.1.1 note ("Unsupported datatypes cannot occur in conforming documents"): if the
checker's datatype map contains the datatypes of the profile, no profile document triggers the
datatype Error clause. -/
theorem profile_doc_no_unsupported (hy : Hyp W) {p : Profile} {d : W.Doc}
    (h : W.Conforms (.prof p) d) (hs : ∀ dt, W.profileDt p dt → ch.supportsDt dt) :
    ¬ ch.usesUnsupported d := by
  rintro ⟨dt, hu, hn⟩
  exact hn (hs dt (profile_doc_datatypes hy h dt hu).1)

/-- Read literally, the RL clause ("takes OWL 2 Full ontology documents") makes the MUST conditions
of an RL checker those of a Full checker: an RL checker as written is a DL checker. -/
theorem literal_rl_implies_dl (hc : Compat W)
    (hm : ch.MustConformant DocClass.checkerInput (.prof .RL)) :
    ch.MustConformant DocClass.checkerInputIntended .dl := by
  obtain ⟨a, b, c, d, e⟩ := hm
  refine ⟨a, b, c, d, mustSound_antitone ch ?_ e⟩
  intro x hx
  exact conforms_mono hc (c := .dl) (c' := .full) rfl hx

end CheckerTheorems

/-! ### Theorem PR1 and the RL clause -/

section RL
variable {W : World}

/-- The bridge that the Conformance note silently uses: on RL ontologies satisfying the PR1
constraints, RDF-Based entailment of the RDF translations implies Direct Semantics entailment
(a direction of the correspondence between the semantics; not part of Theorem PR1). -/
def RdfbImpliesDirect (W : World) : Prop :=
  ∀ o₁ o₂, W.inProfile .RL o₁ → W.inProfile .RL o₂ → W.pr1Constraints o₁ o₂ →
    W.entails .rdfBased (W.structToGraph o₁) (W.structToGraph o₂) → W.entails .direct o₁ o₂

/-- Section 2.2.1 Note: "it is always safe for an OWL 2 RL entailment checker using the RDF-Based
Semantics to return False if d1 and d2 are OWL 2 RL ontology documents; Ont(d1) and Ont(d2)
satisfy the constraints described in Theorem PR1; and it is not possible to derive True using the
OWL 2 RL/RDF rules".  Here "safe" is: the RDF-Based Semantics does not entail.  It follows from
PR1 only together with `RdfbImpliesDirect`. -/
theorem rl_false_safe (hy : Hyp W) (br : RdfbImpliesDirect W) {d₁ d₂ : W.Doc} {o₁ o₂ : W.Struct}
    (_h₁ : W.canonicalParse d₁ = some o₁) (_h₂ : W.canonicalParse d₂ = some o₂)
    (r₁ : W.inProfile .RL o₁) (r₂ : W.inProfile .RL o₂) (pr : W.pr1Constraints o₁ o₂)
    (g₁ : W.ont .rdfBased d₁ = some (W.structToGraph o₁))
    (g₂ : W.ont .rdfBased d₂ = some (W.structToGraph o₂))
    (hn : ¬ W.foDerives (W.structToGraph o₁) (W.structToGraph o₂)) :
    W.nonEntailsDocs .rdfBased d₁ d₂ := by
  refine ⟨_, _, g₁, g₂, fun he => hn ((hy.pr1 o₁ o₂ r₁ r₂ pr).1 (br o₁ o₂ r₁ r₂ pr he))⟩

/-- A checker that follows the Note: returns False whenever its three conditions hold. -/
def Checker.FollowsRlNote (ch : Checker W) : Prop :=
  ∀ d₁ d₂ o₁ o₂, W.Conforms (.prof .RL) d₁ → W.Conforms (.prof .RL) d₂ →
    W.canonicalParse d₁ = some o₁ → W.canonicalParse d₂ = some o₂ → W.pr1Constraints o₁ o₂ →
    ¬ W.foDerives (W.structToGraph o₁) (W.structToGraph o₂) → ch.run d₁ d₂ = .False

/-- Reproduces the audit finding PROF-1 against this model: if Theorem PR1 fails on some pair (the
RDF-Based Semantics entails although the rules do not derive it), a checker that follows the Note
violates "MUST return False only when Ont(d1) does not entail Ont(d2)". -/
theorem note_violates_must_if_pr1_fails (ch : Checker W) (hf : ch.FollowsRlNote)
    (hsem : ch.tool.sem = .rdfBased) {d₁ d₂ : W.Doc} {o₁ o₂ : W.Struct}
    (c₁ : W.Conforms (.prof .RL) d₁) (c₂ : W.Conforms (.prof .RL) d₂)
    (h₁ : W.canonicalParse d₁ = some o₁) (h₂ : W.canonicalParse d₂ = some o₂)
    (pr : W.pr1Constraints o₁ o₂) (hn : ¬ W.foDerives (W.structToGraph o₁) (W.structToGraph o₂))
    (v₁ : W.validInput ch.tool.sem d₁) (v₂ : W.validInput ch.tool.sem d₂)
    (he : W.entailsDocs .rdfBased d₁ d₂) :
    ¬ ch.MustSound (W.Conforms (.prof .RL)) := by
  intro hm
  have hr := hf d₁ d₂ o₁ o₂ c₁ c₂ h₁ h₂ pr hn
  have := (hm d₁ d₂ ⟨c₁, c₂, v₁, v₂⟩).2 hr
  rw [hsem] at this
  exact entailsDocs_not_nonEntails he this

end RL

/-! ### Section 2.2.2: query answering -/

section Query
variable {W : World}

/-- Section 2.2.2: "a tuple t = <t1, ..., tn> is an answer for Q with respect to O if O entails
Q[x/t]". -/
def World.IsAnswer (W : World) (s : Semantics) (dO dQ : W.Doc) (t : List W.Term) : Prop :=
  W.entailsDocs s dO (W.substitute dQ t)

/-- all `n`-tuples over a list of terms. -/
def allTuples {α : Type} (ts : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => ts.flatMap fun t => (allTuples ts n).map (t :: ·)

theorem mem_allTuples {α : Type} (ts : List α) : ∀ (n : Nat) (t : List α),
    t ∈ allTuples ts n ↔ t.length = n ∧ ∀ x ∈ t, x ∈ ts
  | 0, t => by
    cases t <;> simp [allTuples]
  | n + 1, t => by
    cases t with
    | nil => simp [allTuples]
    | cons a l =>
      have ih := mem_allTuples ts n l
      constructor
      · intro h
        simp only [allTuples, List.mem_flatMap, List.mem_map] at h
        obtain ⟨x, hx, l', hl', he⟩ := h
        cases he
        obtain ⟨h1, h2⟩ := (mem_allTuples ts n l).1 hl'
        refine ⟨by simp [h1], ?_⟩
        intro y hy
        cases hy with
        | head => exact hx
        | tail _ hy => exact h2 y hy
      · rintro ⟨h1, h2⟩
        simp only [allTuples, List.mem_flatMap, List.mem_map]
        refine ⟨a, h2 a (List.Mem.head _), l, ?_, rfl⟩
        exact (mem_allTuples ts n l).2 ⟨by simpa using h1, fun y hy => h2 y (List.Mem.tail _ hy)⟩

/-- Section 2.2.2: "query answering could be performed simply by iterating through all possible
n-tuples formed from terms occurring in O and checking the corresponding entailment using an OWL 2
entailment checker". -/
def bruteForceAnswers (ch : Checker W) (n : Nat) (dO dQ : W.Doc) : List (List W.Term) :=
  (allTuples (W.docTerms dO) n).filter fun t => decide (ch.run dO (W.substitute dQ t) = .True)

/-- Section 2.2.2: "the resulting answer will always be sound, i.e., every tuple occurring in the
answer set is an answer to the query" (for a checker satisfying the MUST conditions). -/
theorem bruteForce_sound (ch : Checker W) {D : W.Doc → Prop} (hs : ch.MustSound D) {n : Nat}
    {dO dQ : W.Doc}
    (hv : ∀ t, ch.ValidPair D dO (W.substitute dQ t)) {t : List W.Term}
    (ht : t ∈ bruteForceAnswers ch n dO dQ) : W.IsAnswer ch.tool.sem dO dQ t := by
  unfold bruteForceAnswers at ht
  rw [List.mem_filter] at ht
  exact (hs dO _ (hv t)).1 (of_decide_eq_true ht.2)

/-- Section 2.2.2: "If any one of the entailment checks might return Unknown, then the answer to
the query may be incomplete"; and conversely, if the checker is complete and sound on the inputs,
every answer built from terms of O occurs. -/
theorem bruteForce_complete (ch : Checker W) {D : W.Doc → Prop} (hs : ch.MustSound D)
    (hc : ch.Complete D) {n : Nat} {dO dQ : W.Doc}
    (hv : ∀ t, ch.ValidPair D dO (W.substitute dQ t))
    (hr : ∀ t, ch.sufficientResources dO (W.substitute dQ t)) {t : List W.Term}
    (hlen : t.length = n) (hterms : ∀ x ∈ t, x ∈ W.docTerms dO)
    (ha : W.IsAnswer ch.tool.sem dO dQ t) : t ∈ bruteForceAnswers ch n dO dQ := by
  unfold bruteForceAnswers
  rw [List.mem_filter]
  refine ⟨(mem_allTuples _ n t).2 ⟨hlen, hterms⟩, ?_⟩
  apply decide_eq_true
  exact (complete_sound_decides ch hc hs (hv t) (hr t)).2 ha

/-- Scope of the RL/RDF clause: "both O and Q are OWL 2 RL ontology documents, and Ont(O) and
Ont(Q) satisfy the constraints described in Theorem PR1" (read on the instantiated query, since
the PR1 constraints speak of assertions). -/
def rlScope (W : World) : W.Doc → W.Doc → List W.Term → Prop := fun dO dQ t =>
  W.Conforms (.prof .RL) dO ∧ W.Conforms (.prof .RL) dQ ∧
    ∃ o₁ o₂, W.canonicalParse dO = some o₁ ∧ W.canonicalParse (W.substitute dQ t) = some o₂ ∧
      W.pr1Constraints o₁ o₂

/-- Section 2.2.2: a query answering tool.  `answers dO dQ t` is "t is in the answer set the tool
returns". -/
structure QueryTool (W : World) where
  docClass : DocClass
  sem : Semantics
  /-- "an OWL 2 RL entailment checker using the RDF-Based Semantics and the OWL 2 RL/RDF rules" -/
  usesRLRules : Prop
  answers : W.Doc → W.Doc → List W.Term → Prop

namespace QueryTool
variable (T : QueryTool W)

/-- "SHOULD be sound": every returned tuple is an answer. -/
def Sound : Prop := ∀ dO dQ t, T.answers dO dQ t → W.IsAnswer T.sem dO dQ t

/-- completeness on the scope `sc`: every answer built from terms of O (the tuples the brute-force
procedure considers) is returned. -/
def CompleteOn (sc : W.Doc → W.Doc → List W.Term → Prop) : Prop :=
  ∀ dO dQ t, sc dO dQ t → (∀ x ∈ t, x ∈ W.docTerms dO) → W.IsAnswer T.sem dO dQ t → T.answers dO dQ t

/-- Section 2.2.2: the SHOULD requirements.  Full, DL, EL, QL: sound and complete.  RL: sound; also
complete when using the Direct Semantics; also complete under the RDF-Based Semantics with the
RL/RDF rules inside the PR1 scope. -/
def ShouldConform : Prop :=
  T.Sound ∧
  match T.docClass with
  | .prof .RL =>
    match T.sem with
    | .direct => T.CompleteOn (fun _ _ _ => True)
    | .rdfBased => T.usesRLRules → T.CompleteOn (rlScope W)
  | _ => T.CompleteOn (fun _ _ _ => True)

end QueryTool

end Query

end Owl2Verify.SemWeb.Full.OwlConformance
