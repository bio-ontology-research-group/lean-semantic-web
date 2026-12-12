import Owl2Verify.SemWeb.Full.Sssom.Rdf
/-!
  Owl2Verify.SemWeb.Full.Sssom.Owl

  "The OWL/RDF serialisation format" (spec-formats-owl): mappings as reified OWL axioms, with
  the mapping metadata as axiom annotations and the set metadata as ontology annotations, and
  the meaning the specification states for the common mapping predicates (spec-model "Allowed
  and common mapping predicates") where it is stated in OWL terms.

  * `owlAxiom`: the three cases (annotation property; object property between classes or
    between individuals; `owl:equivalentClass` / `rdfs:subClassOf`). Which case applies depends
    on whether the predicate is an annotation or an object property and whether subject and
    object are classes or individuals: the text does not say how this is known, so these are
    PARAMETERS (`Kinds`), overridden by `predicate_type`, `subject_type`, `object_type` when the
    record has them (choice).
  * A fragment of the OWL 2 Direct Semantics for the axioms produced (`Interp`, `Ax.sat`);
    annotations have no semantic effect.
  * Theorems: the generated axiom for `owl:equivalentClass` holds exactly when the two classes
    have the same extension, for `rdfs:subClassOf` exactly when the subject's extension is
    included in the object's (as the predicate table says); `negated_mapping_asserts` shows that
    the rules, applied to a record with `predicate_modifier: Not`, assert the non-negated axiom.
-/

namespace Owl2Verify.SemWeb.Full.Sssom

/-! ## OWL axioms -/

/-- An annotation `Annotation(Q, V)`. -/
structure Ann where
  prop : String
  val : Term
  deriving DecidableEq, Repr

/-- Class expressions used: a named class, or `ObjectSomeValuesFrom(P, C)`. -/
inductive CE
  | named (c : String)
  | some (p c : String)
  deriving DecidableEq, Repr

/-- The axioms the rules generate. -/
inductive Ax
  | annotationAssertion (anns : List Ann) (p s o : String)
  | subClassOf (anns : List Ann) (sub sup : CE)
  | equivalentClasses (anns : List Ann) (a b : String)
  | objectPropertyAssertion (anns : List Ann) (p s o : String)
  deriving DecidableEq, Repr

/-- Kind of the predicate. -/
inductive PredKind | annotation | object
  deriving DecidableEq, Repr

/-- Kind of the subject and object. -/
inductive EntKind | cls | individual
  deriving DecidableEq, Repr

/-- The knowledge the rules presuppose (parameters). -/
structure Kinds where
  predKind : String → PredKind
  entKind : String → EntKind

/-- Kind of the predicate of a record: `predicate_type` when present, else the parameter. -/
def predKindOf (k : Kinds) (r : Rec) (p : String) : PredKind :=
  match typeOf r .predicate_type with
  | some .owlAnnotationProperty => .annotation
  | some .owlObjectProperty => .object
  | _ => k.predKind p

/-- Kind of subject / object: the type slot when present, else the parameter. -/
def entKindOf (k : Kinds) (r : Rec) (s : Slot) (v : String) : EntKind :=
  match typeOf r s with
  | some .owlClass => .cls
  | some .owlNamedIndividual => .individual
  | _ => k.entKind v

/-- "All mapping level metadata (anns) gets converted into OWLAnnotation objects": every slot
other than subject, predicate and object, with property `sssom:` + slot name (as in the
examples, e.g. `sssom:creator_id`), "individual annotations are created for each" value of a
list. -/
def metaAnns (cm : PrefixMap) (r : Rec) : List Ann :=
  (r.slots.filter fun e => !([Slot.subject_id, .predicate_id, .object_id].contains e.1)).flatMap
    fun (s, vs) => vs.map fun a => ⟨sssomIri s.name, valueTerm cm s a⟩

/-- The case analysis of the page, on expanded IRIs: the table for `owl:equivalentClass` and
`rdfs:subClassOf`, then the annotation-property case, then the object-property cases. -/
def owlAxiomCore (k : Kinds) (r : Rec) (anns : List Ann) (s p o : String) : Option Ax :=
  if p == "http://www.w3.org/2002/07/owl#equivalentClass" then some (.equivalentClasses anns s o)
  else if p == "http://www.w3.org/2000/01/rdf-schema#subClassOf" then
    some (.subClassOf anns (.named s) (.named o))
  else match predKindOf k r p with
    | .annotation => some (.annotationAssertion anns p s o)
    | .object =>
      match entKindOf k r .subject_type s, entKindOf k r .object_type o with
      | .cls, .cls => some (.subClassOf anns (.named s) (.some p o))
      | .individual, .individual => some (.objectPropertyAssertion anns p s o)
      | _, _ => none

/-- The OWL/RDF axiom of one mapping record (identifiers expanded to IRIs). -/
def owlAxiom (k : Kinds) (cm : PrefixMap) (r : Rec) : Option Ax :=
  match r.str1 .subject_id, r.str1 .predicate_id, r.str1 .object_id with
  | some s0, some p0, some o0 =>
    let e (v : String) := (expandCurie (effectivePrefixes cm) v).getD v
    owlAxiomCore k r (metaAnns cm r) (e s0) (e p0) (e o0)
  | _, _, _ => none

/-- "Mapping set level annotations are manifested as Ontology annotation": every set slot except
`mappings`, `curie_map`, `extension_definitions` (choice: the text does not list exclusions). -/
def ontologyAnns (ms : MappingSet) : List Ann := metaAnns ms.curieMap ms.info

/-! ## Semantics (OWL 2 Direct Semantics, fragment) -/

/-- An interpretation: a domain, class and object-property extensions, individuals. -/
structure Interp where
  Δ : Type
  cls : String → Δ → Prop
  obj : String → Δ → Δ → Prop
  ind : String → Δ

/-- Extension of a class expression. -/
def CE.sem (I : Interp) : CE → I.Δ → Prop
  | .named c => I.cls c
  | .some p c => fun x => ∃ y, I.obj p x y ∧ I.cls c y

/-- Satisfaction of an axiom (annotations, and annotation assertions, impose nothing). -/
def Ax.sat (I : Interp) : Ax → Prop
  | .annotationAssertion _ _ _ _ => True
  | .subClassOf _ a b => ∀ x, a.sem I x → b.sem I x
  | .equivalentClasses _ a b => ∀ x, I.cls a x ↔ I.cls b x
  | .objectPropertyAssertion _ p s o => I.obj p (I.ind s) (I.ind o)

/-- The stated meaning of the common predicates that are described in OWL terms (spec-model
table): `owl:equivalentClass` "the two classes are the same"; `rdfs:subClassOf` "the subject is
a subclass of the object"; `owl:sameAs` "the two instances are the same". The SKOS and other
predicates are described informally and have no formal counterpart here. -/
def statedMeaning (I : Interp) (p s o : String) : Option Prop :=
  if p == "http://www.w3.org/2002/07/owl#equivalentClass" then some (∀ x, I.cls s x ↔ I.cls o x)
  else if p == "http://www.w3.org/2000/01/rdf-schema#subClassOf" then some (∀ x, I.cls s x → I.cls o x)
  else if p == "http://www.w3.org/2002/07/owl#sameAs" then some (I.ind s = I.ind o)
  else none

/-- For `owl:equivalentClass` the generated axiom holds exactly when the stated meaning holds. -/
theorem equivalentClass_meaning (k : Kinds) (I : Interp) (r : Rec) (anns : List Ann) (s o : String) :
    ∃ ax, owlAxiomCore k r anns s "http://www.w3.org/2002/07/owl#equivalentClass" o = some ax ∧
      (ax.sat I ↔ statedMeaning I "http://www.w3.org/2002/07/owl#equivalentClass" s o =
        some (∀ x, I.cls s x ↔ I.cls o x) ∧ ∀ x, I.cls s x ↔ I.cls o x) := by
  refine ⟨.equivalentClasses anns s o, by simp [owlAxiomCore], ?_⟩
  simp [Ax.sat, statedMeaning]

/-- For `rdfs:subClassOf` the generated axiom holds exactly when the subject's extension is
included in the object's, which is the stated meaning. -/
theorem subClassOf_meaning (k : Kinds) (I : Interp) (r : Rec) (anns : List Ann) (s o : String) :
    ∃ ax, owlAxiomCore k r anns s "http://www.w3.org/2000/01/rdf-schema#subClassOf" o = some ax ∧
      (ax.sat I ↔ ∀ x, I.cls s x → I.cls o x) ∧
      statedMeaning I "http://www.w3.org/2000/01/rdf-schema#subClassOf" s o =
        some (∀ x, I.cls s x → I.cls o x) := by
  refine ⟨.subClassOf anns (.named s) (.named o), ?_, ?_, ?_⟩
  · have : ("http://www.w3.org/2000/01/rdf-schema#subClassOf" ==
        "http://www.w3.org/2002/07/owl#equivalentClass") = false := by decide
    simp [owlAxiomCore, this]
  · simp [Ax.sat, CE.sem]
  · have : ("http://www.w3.org/2000/01/rdf-schema#subClassOf" ==
        "http://www.w3.org/2002/07/owl#equivalentClass") = false := by decide
    simp [statedMeaning, this]

/-- The rules have no case for `predicate_modifier: Not`: a record stating that A is NOT
equivalent to B is serialised as `EquivalentClasses(anns, A, B)` (the modifier survives only
as an annotation), whose meaning is that A and B ARE equivalent. -/
theorem negated_mapping_asserts :
    owlAxiom ⟨fun _ => .object, fun _ => .cls⟩ [] { slots := [(.subject_id, [.ref "http://example.org/A"]),
      (.predicate_id, [.ref "owl:equivalentClass"]), (.predicate_modifier, [.enum "Not"]),
      (.object_id, [.ref "http://example.org/B"]),
      (.mapping_justification, [.ref "semapv:ManualMappingCuration"])] } =
    some (.equivalentClasses
      [⟨sssomIri "predicate_modifier", .iri (sssomIri "NegatedPredicate")⟩,
       ⟨sssomIri "mapping_justification", .iri "https://w3id.org/semapv/vocab/ManualMappingCuration"⟩]
      "http://example.org/A" "http://example.org/B") := by
  decide +kernel

/-! ## The examples of the page -/

private def exKinds (pk : PredKind) (ek : EntKind) : Kinds := ⟨fun _ => pk, fun _ => ek⟩

/-- `AnnotationAssertion(Annotation(sssom:creator_id <https://orcid.org/0000-0002-7356-1779>)
Annotation(sssom:mapping_justification semapv:LexicalMatching) skos:exactMatch
<http://purl.obolibrary.org/obo/HP_0009894> <http://purl.obolibrary.org/obo/MP_0000019>)`. -/
theorem owl_example_annotation :
    owlAxiom (exKinds .annotation .cls) [] { slots := [
      (.subject_id, [.ref "http://purl.obolibrary.org/obo/HP_0009894"]),
      (.predicate_id, [.ref "skos:exactMatch"]),
      (.object_id, [.ref "http://purl.obolibrary.org/obo/MP_0000019"]),
      (.mapping_justification, [.ref "semapv:LexicalMatching"]),
      (.creator_id, [.ref "https://orcid.org/0000-0002-7356-1779"])] } =
    some (.annotationAssertion
      [⟨sssomIri "mapping_justification", .iri "https://w3id.org/semapv/vocab/LexicalMatching"⟩,
       ⟨sssomIri "creator_id", .iri "https://orcid.org/0000-0002-7356-1779"⟩]
      "http://www.w3.org/2004/02/skos/core#exactMatch" "http://purl.obolibrary.org/obo/HP_0009894"
      "http://purl.obolibrary.org/obo/MP_0000019") := by decide +kernel

/-- `SubClassOf(... <http://example.org/AA> ObjectSomeValuesFrom(<http://example.org/x>
<http://example.org/BB>))`. -/
theorem owl_example_some :
    owlAxiom (exKinds .object .cls) [] { slots := [
      (.subject_id, [.ref "http://example.org/AA"]), (.predicate_id, [.ref "http://example.org/x"]),
      (.object_id, [.ref "http://example.org/BB"]),
      (.mapping_justification, [.ref "semapv:LexicalMatching"])] } =
    some (.subClassOf [⟨sssomIri "mapping_justification", .iri "https://w3id.org/semapv/vocab/LexicalMatching"⟩]
      (.named "http://example.org/AA") (.some "http://example.org/x" "http://example.org/BB")) := by
  decide +kernel

/-- `ObjectPropertyAssertion(... <http://www.example.org/x> <http://www.example.org/a>
<http://www.example.org/b>)`. -/
theorem owl_example_individuals :
    owlAxiom (exKinds .object .individual) [] { slots := [
      (.subject_id, [.ref "http://www.example.org/a"]), (.predicate_id, [.ref "http://www.example.org/x"]),
      (.object_id, [.ref "http://www.example.org/b"]),
      (.mapping_justification, [.ref "semapv:LexicalMatching"])] } =
    some (.objectPropertyAssertion [⟨sssomIri "mapping_justification", .iri "https://w3id.org/semapv/vocab/LexicalMatching"⟩]
      "http://www.example.org/x" "http://www.example.org/a" "http://www.example.org/b") := by
  decide +kernel

/-- `SubClassOf(... <http://www.example.org/a> <http://www.example.org/b>)` for
`rdfs:subClassOf`, whatever the kinds. -/
theorem owl_example_subclass :
    owlAxiom ⟨fun _ => .annotation, fun _ => .individual⟩ [] { slots := [
      (.subject_id, [.ref "http://www.example.org/a"]), (.predicate_id, [.ref "rdfs:subClassOf"]),
      (.object_id, [.ref "http://www.example.org/b"]),
      (.mapping_justification, [.ref "semapv:LexicalMatching"])] } =
    some (.subClassOf [⟨sssomIri "mapping_justification", .iri "https://w3id.org/semapv/vocab/LexicalMatching"⟩]
      (.named "http://www.example.org/a") (.named "http://www.example.org/b")) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Sssom
