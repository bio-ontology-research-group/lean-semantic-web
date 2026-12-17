import LeanSemanticWeb.Specs.RdfSchema.Semantics
import LeanSemanticWeb.Specs.RdfSchema.Compare
import LeanSemanticWeb.Specs.RdfSchema.CompareClosed

/-!
  LeanSemanticWeb.Specs.RdfSchema.Claims

  The prose statements of RDF Schema 1.1 Sections 2, 3 and 5 that have formal content,
  proved as RDFS entailments (`Entails`, over the RDFS interpretations of RDF 1.1 Semantics),
  section by section; statements that do NOT follow are recorded as non-derivability by the
  rule engine.
-/

namespace LeanSemanticWeb.Specs.RdfSchema

open LeanSemanticWeb.Logic.RdfSemantics (V RdfsInterpS rdfsModel)

/-- Unpack a ground-graph satisfaction for a listed triple. -/
theorem sat_mem {I : RdfsInterpS} {G : List Tp} (h : satG I G) {t : Tp} (ht : t ∈ G) :
    gAtom I t := h t ht

/-- A triple of the stored closure of the axiomatic triples is true in every RDFS interpretation. -/
theorem ent_ax (t : Tp) (h : t ∈ clAx) : Entails [] [t] :=
  entails_empty_of_closure 2 3 t (clAx_eq ▸ h)

/-! ## Section 2: Classes -/

/-- 2.1 "All things described by RDF are called resources, and are instances of the class
    rdfs:Resource": subject and object of every true triple are instances of rdfs:Resource. -/
theorem S2_1_things_are_resources (s p o : N) :
    Entails [tp s p o] [tp s S.type S.Resource, tp o S.type S.Resource] := by
  intro I h t ht
  have h1 : ga I s.toV p.toV o.toV := h (tp s p o) (by simp)
  have hr := I.ext_dom _ _ _ h1.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ⟨ipType I, I.res_all _ hr.1⟩
  · exact ⟨ipType I, I.res_all _ hr.2⟩

/-- 2.1 "rdfs:Resource is an instance of rdfs:Class." -/
theorem S2_1_Resource_is_Class : Entails [] [tp S.Resource S.type S.Class] :=
  ent_ax _ (by decide +kernel)

/-- 2.1 "All other classes are subclasses of this class." -/
theorem S2_1_classes_sub_Resource (C : N) :
    Entails [tp C S.type S.Class] [tp C S.subClassOf S.Resource] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r8 I (h (tp C S.type S.Class) (by simp))

/-- 2.2 "rdfs:Class is an instance of rdfs:Class." (also: "A class may be a member of its own
    class extension and may be an instance of itself"). -/
theorem S2_2_Class_is_Class : Entails [] [tp S.Class S.type S.Class] :=
  ent_ax _ (by decide +kernel)

/-- 2.3 "rdfs:Literal is an instance of rdfs:Class. rdfs:Literal is a subclass of
    rdfs:Resource." -/
theorem S2_3_Literal :
    Entails [] [tp S.Literal S.type S.Class, tp S.Literal S.subClassOf S.Resource] := by
  intro I _ t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ent_ax (tp S.Literal S.type S.Class) (by decide +kernel) I
      (fun _ h => by simp at h) _ (by simp)
  · exact ent_ax (tp S.Literal S.subClassOf S.Resource) (by decide +kernel)
      I (fun _ h => by simp at h) _ (by simp)

/-- 2.4 "rdfs:Datatype is both an instance of and a subclass of rdfs:Class." -/
theorem S2_4_Datatype :
    Entails [] [tp S.Datatype S.type S.Class, tp S.Datatype S.subClassOf S.Class] := by
  intro I _ t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact ent_ax (tp S.Datatype S.type S.Class) (by decide +kernel) I
      (fun _ h => by simp at h) _ (by simp)
  · exact ent_ax (tp S.Datatype S.subClassOf S.Class) (by decide +kernel)
      I (fun _ h => by simp at h) _ (by simp)

/-- 2.4 "Each instance of rdfs:Datatype is a subclass of rdfs:Literal." and "All datatypes
    are classes." -/
theorem S2_4_datatype_instances (d : N) :
    Entails [tp d S.type S.Datatype] [tp d S.subClassOf S.Literal, tp d S.type S.Class] := by
  intro I h t ht
  have h1 : ga I d.toV V.type V.Datatype := h (tp d S.type S.Datatype) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r13 I h1
  · exact r9 I ⟨ipSc I, (I.axRdfs (V.Datatype, V.subClassOf, V.Class) (by decide)).2⟩ h1

/-- 2.4 "All instances of rdfs:Datatype correspond to the RDF model of a datatype described in
    the RDF Concepts and Abstract Syntax specification."  What is an RDF datatype is defined by
    RDF Concepts, so the test is an argument `isRdfDatatype`: every node a graph types as
    rdfs:Datatype must satisfy it. -/
def DatatypesCorrespond (isRdfDatatype : N → Prop) (G : List Tp) : Prop :=
  ∀ d, tp d S.type S.Datatype ∈ G → isRdfDatatype d

/-- The graph that types rdf:langString as a datatype satisfies the condition for the test "is
    rdf:langString", and not for the test that rejects everything. -/
theorem datatypesCorrespond_langString :
    DatatypesCorrespond (fun d => d = S.langString) [tp S.langString S.type S.Datatype] ∧
    ¬ DatatypesCorrespond (fun _ => False) [tp S.langString S.type S.Datatype] := by
  constructor
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false, tp, Tp.mk.injEq] at hd
    exact hd.1
  · intro h
    exact h S.langString (by simp)

/-- 2.5 "rdf:langString is an instance of rdfs:Datatype and a subclass of rdfs:Literal." (in
    every RDFS interpretation recognizing D = {rdf:langString, xsd:string}). -/
theorem S2_5_langString :
    Entails [] [tp S.langString S.type S.Datatype, tp S.langString S.subClassOf S.Literal] := by
  intro I _ t ht
  have h1 : ga I V.langString V.type V.Datatype := ⟨ipType I, I.dt V.langString (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact h1
  · exact r13 I h1

/-- 2.8 "rdf:Property is an instance of rdfs:Class." -/
theorem S2_8_Property_is_Class : Entails [] [tp S.Property S.type S.Class] :=
  ent_ax _ (by decide +kernel)

/-- 2 "RDF distinguishes between a class and the set of its instances ... Two classes may have
    the same set of instances but be different classes": an RDFS interpretation in which two
    distinct classes have the same class extension. -/
theorem S2_classes_same_extension_differ :
    ∃ I : RdfsInterpS, I.IS (V.ex 1) ≠ I.IS (V.ex 2) ∧
      ∀ x, I.IEXT (I.IS V.type) x (I.IS (V.ex 1)) ↔ I.IEXT (I.IS V.type) x (I.IS (V.ex 2)) := by
  open LeanSemanticWeb.Logic.RdfSemantics in
  have h1 : ∀ x : Val, IEXTr (Val.nm V.type) x (Val.nm (V.ex 1)) := fun x => by
    rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])
  open LeanSemanticWeb.Logic.RdfSemantics in
  have h2 : ∀ x : Val, IEXTr (Val.nm V.type) x (Val.nm (V.ex 2)) := fun x => by
    rw [IEXTr_type]; exact typeRel_ns _ _ (by simp [special])
  exact ⟨rdfsModel, by simp [rdfsModel], fun x => ⟨fun _ => h2 x, fun _ => h1 x⟩⟩

/-- 2.6, 2.7 (non-normative): `rdf:HTML` and `rdf:XMLLiteral` as instances of `rdfs:Datatype`
    and subclasses of `rdfs:Literal` are NOT derivable by the rules from the axiomatic triples
    of RDF 1.1 Semantics (D = {rdf:langString, xsd:string}); the closure is certified closed
    (`clAx_closed`).  This is a non-derivability result for the rule engine; the countermodel
    for the instance-of-rdfs:Datatype part is `S2_6_7_HTML_XMLLiteral_not_entailed`
    (`Completion.lean`). -/
theorem S2_6_7_HTML_XMLLiteral_not_derived :
    tp S.HTML S.type S.Datatype ∉ clAx ∧ tp S.HTML S.subClassOf S.Literal ∉ clAx ∧
    tp S.XMLLiteral S.type S.Datatype ∉ clAx ∧ tp S.XMLLiteral S.subClassOf S.Literal ∉ clAx := by
  decide +kernel

/-! ## Section 3: Properties -/

/-- 3 "If a property P is a subproperty of property P', then all pairs of resources which are
    related by P are also related by P'." -/
theorem S3_subproperty_pairs (P Q x y : N) :
    Entails [tp P S.subPropertyOf Q, tp x P y] [tp x Q y] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r7 I (h (tp P S.subPropertyOf Q) (by simp)) (h (tp x P y) (by simp))

/-- 3 "If a class C is a subclass of a class C', then all instances of C will also be
    instances of C'." (Section 2) -/
theorem S2_subclass_instances (C D x : N) :
    Entails [tp C S.subClassOf D, tp x S.type C] [tp x S.type D] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r9 I (h (tp C S.subClassOf D) (by simp)) (h (tp x S.type C) (by simp))

/-- 3.1 "P rdfs:range C ... the resources denoted by the objects of triples whose predicate is
    P are instances of the class C." -/
theorem S3_1_range_values (P C x y : N) :
    Entails [tp P S.range C, tp x P y] [tp y S.type C] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r3 I (h (tp P S.range C) (by simp)) (h (tp x P y) (by simp))

/-- 3.1 "states that P is an instance of the class rdf:Property, that C is an instance of the
    class rdfs:Class". -/
theorem S3_1_range_typing (P C : N) :
    Entails [tp P S.range C] [tp P S.type S.Property, tp C S.type S.Class] := by
  intro I h t ht
  have h1 : ga I P.toV V.range C.toV := h (tp P S.range C) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.range, V.domain, V.Property) (by decide)) h1
  · exact r3 I (I.axRdfs (V.range, V.range, V.Class) (by decide)) h1

/-- 3.1 "Where P has more than one rdfs:range property, then the resources denoted by the
    objects of triples with predicate P are instances of all the classes stated". -/
theorem S3_1_several_ranges (P C1 C2 x y : N) :
    Entails [tp P S.range C1, tp P S.range C2, tp x P y] [tp y S.type C1, tp y S.type C2] := by
  intro I h t ht
  have h1 : ga I P.toV V.range C1.toV := h (tp P S.range C1) (by simp)
  have h2 : ga I P.toV V.range C2.toV := h (tp P S.range C2) (by simp)
  have h3 : ga I x.toV P.toV y.toV := h (tp x P y) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r3 I h1 h3
  · exact r3 I h2 h3

/-- 3.1 "The rdfs:range of rdfs:range is the class rdfs:Class" and "The rdfs:domain of
    rdfs:range is the class rdf:Property"; 3.1 "rdfs:range is an instance of rdf:Property". -/
theorem S3_1_range_vocabulary :
    Entails [] [tp S.range S.range S.Class, tp S.range S.domain S.Property,
                tp S.range S.type S.Property] := by
  intro I _ t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact I.axRdfs (V.range, V.range, V.Class) (by decide)
  · exact I.axRdfs (V.range, V.domain, V.Property) (by decide)
  · exact ent_ax (tp S.range S.type S.Property) (by decide +kernel) I
      (fun _ h => by simp at h) _ (by simp)

/-- 3.2 "P rdfs:domain C ... the resources denoted by the subjects of triples whose predicate
    is P are instances of the class C." -/
theorem S3_2_domain_values (P C x y : N) :
    Entails [tp P S.domain C, tp x P y] [tp x S.type C] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r2 I (h (tp P S.domain C) (by simp)) (h (tp x P y) (by simp))

/-- 3.2 "states that P is an instance of the class rdf:Property, that C is a instance of the
    class rdfs:Class". -/
theorem S3_2_domain_typing (P C : N) :
    Entails [tp P S.domain C] [tp P S.type S.Property, tp C S.type S.Class] := by
  intro I h t ht
  have h1 : ga I P.toV V.domain C.toV := h (tp P S.domain C) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.domain, V.domain, V.Property) (by decide)) h1
  · exact r3 I (I.axRdfs (V.domain, V.range, V.Class) (by decide)) h1

/-- 3.2 "Where a property P has more than one rdfs:domain property, then the resources denoted
    by subjects of triples with predicate P are instances of all the classes stated". -/
theorem S3_2_several_domains (P C1 C2 x y : N) :
    Entails [tp P S.domain C1, tp P S.domain C2, tp x P y] [tp x S.type C1, tp x S.type C2] := by
  intro I h t ht
  have h1 : ga I P.toV V.domain C1.toV := h (tp P S.domain C1) (by simp)
  have h2 : ga I P.toV V.domain C2.toV := h (tp P S.domain C2) (by simp)
  have h3 : ga I x.toV P.toV y.toV := h (tp x P y) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I h1 h3
  · exact r2 I h2 h3

/-- 3.2 "The rdfs:domain of rdfs:domain is the class rdf:Property" and "The rdfs:range of
    rdfs:domain is the class rdfs:Class". -/
theorem S3_2_domain_vocabulary :
    Entails [] [tp S.domain S.domain S.Property, tp S.domain S.range S.Class] := by
  intro I _ t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact I.axRdfs (V.domain, V.domain, V.Property) (by decide)
  · exact I.axRdfs (V.domain, V.range, V.Class) (by decide)

/-- 3.3 "A triple of the form R rdf:type C states that C is an instance of rdfs:Class and R is
    an instance of C", with domain rdfs:Resource and range rdfs:Class. -/
theorem S3_3_type (R C : N) :
    Entails [tp R S.type C] [tp C S.type S.Class, tp R S.type S.Resource] := by
  intro I h t ht
  have h1 : ga I R.toV V.type C.toV := h (tp R S.type C) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r3 I (I.axRdfs (V.type, V.range, V.Class) (by decide)) h1
  · exact r2 I (I.axRdfs (V.type, V.domain, V.Resource) (by decide)) h1

/-- 3.4 "C1 rdfs:subClassOf C2 states that C1 is an instance of rdfs:Class, C2 is an instance
    of rdfs:Class" (domain and range rdfs:Class). -/
theorem S3_4_subClassOf_typing (C1 C2 : N) :
    Entails [tp C1 S.subClassOf C2] [tp C1 S.type S.Class, tp C2 S.type S.Class] := by
  intro I h t ht
  have h1 : ga I C1.toV V.subClassOf C2.toV := h (tp C1 S.subClassOf C2) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.subClassOf, V.domain, V.Class) (by decide)) h1
  · exact r3 I (I.axRdfs (V.subClassOf, V.range, V.Class) (by decide)) h1

/-- 3.4 "The rdfs:subClassOf property is transitive." -/
theorem S3_4_subClassOf_transitive (C1 C2 C3 : N) :
    Entails [tp C1 S.subClassOf C2, tp C2 S.subClassOf C3] [tp C1 S.subClassOf C3] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r11 I (h (tp C1 S.subClassOf C2) (by simp)) (h (tp C2 S.subClassOf C3) (by simp))

/-- 3.5 "P1 rdfs:subPropertyOf P2 states that P1 is an instance of rdf:Property, P2 is an
    instance of rdf:Property". -/
theorem S3_5_subPropertyOf_typing (P1 P2 : N) :
    Entails [tp P1 S.subPropertyOf P2] [tp P1 S.type S.Property, tp P2 S.type S.Property] := by
  intro I h t ht
  have h1 : ga I P1.toV V.subPropertyOf P2.toV := h (tp P1 S.subPropertyOf P2) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.subPropertyOf, V.domain, V.Property) (by decide)) h1
  · exact r3 I (I.axRdfs (V.subPropertyOf, V.range, V.Property) (by decide)) h1

/-- 3.5 "The rdfs:subPropertyOf property is transitive." -/
theorem S3_5_subPropertyOf_transitive (P1 P2 P3 : N) :
    Entails [tp P1 S.subPropertyOf P2, tp P2 S.subPropertyOf P3] [tp P1 S.subPropertyOf P3] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r5 I (h (tp P1 S.subPropertyOf P2) (by simp)) (h (tp P2 S.subPropertyOf P3) (by simp))

/-- 3.6 "R rdfs:label L": domain rdfs:Resource, range rdfs:Literal. -/
theorem S3_6_label (R L : N) :
    Entails [tp R S.label L] [tp R S.type S.Resource, tp L S.type S.Literal] := by
  intro I h t ht
  have h1 : ga I R.toV V.label L.toV := h (tp R S.label L) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.label, V.domain, V.Resource) (by decide)) h1
  · exact r3 I (I.axRdfs (V.label, V.range, V.Literal) (by decide)) h1

/-- 3.7 "R rdfs:comment L": domain rdfs:Resource, range rdfs:Literal. -/
theorem S3_7_comment (R L : N) :
    Entails [tp R S.comment L] [tp R S.type S.Resource, tp L S.type S.Literal] := by
  intro I h t ht
  have h1 : ga I R.toV V.comment L.toV := h (tp R S.comment L) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.comment, V.domain, V.Resource) (by decide)) h1
  · exact r3 I (I.axRdfs (V.comment, V.range, V.Literal) (by decide)) h1

/-! ## Section 5 -/

/-- 5.1.1-5.1.4 `rdf:Bag`, `rdf:Seq`, `rdf:Alt` are subclasses of `rdfs:Container`: their
    instances are containers. -/
theorem S5_1_containers (x : N) :
    Entails [tp x S.type S.Bag] [tp x S.type S.Container] ∧
    Entails [tp x S.type S.Seq] [tp x S.type S.Container] ∧
    Entails [tp x S.type S.Alt] [tp x S.type S.Container] := by
  refine ⟨?_, ?_, ?_⟩
  · intro I h t ht
    rw [List.mem_singleton] at ht; subst ht
    exact r9 I (I.axRdfs (V.Bag, V.subClassOf, V.Container) (by decide)) (h (tp x S.type S.Bag) (by simp))
  · intro I h t ht
    rw [List.mem_singleton] at ht; subst ht
    exact r9 I (I.axRdfs (V.Seq, V.subClassOf, V.Container) (by decide)) (h (tp x S.type S.Seq) (by simp))
  · intro I h t ht
    rw [List.mem_singleton] at ht; subst ht
    exact r9 I (I.axRdfs (V.Alt, V.subClassOf, V.Container) (by decide)) (h (tp x S.type S.Alt) (by simp))

/-- 5.1.5 "rdfs:ContainerMembershipProperty is a subclass of rdf:Property." -/
theorem S5_1_5_CMP_sub_Property (x : N) :
    Entails [tp x S.type S.CMP] [tp x S.type S.Property] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r9 I (I.axRdfs (V.CMP, V.subClassOf, V.Property) (by decide)) (h (tp x S.type S.CMP) (by simp))

/-- 5.1.5 and Section 6: "rdf:_1, rdf:_2, rdf:_3 ... each of which is both a sub-property of
    rdfs:member and an instance of the class rdfs:ContainerMembershipProperty" (n ≥ 1). -/
theorem S5_1_5_cmp_instance (n : Nat) (hn : 1 ≤ n) :
    Entails [] [tp (S.cmp n) S.type S.CMP, tp (S.cmp n) S.subPropertyOf S.member] := by
  intro I _ t ht
  have h1 : ga I (V.cmp n) V.type V.CMP :=
    I.axRdfsCmp n hn (V.cmp n, V.type, V.CMP) (by simp [LeanSemanticWeb.Logic.RdfSemantics.rdfsAxCmpV])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact h1
  · exact r12 I h1

/-- 5.1.5 "C rdf:_nnn O states that O is a member of the container C" and "Container
    membership properties may be applied to resources other than containers": for every
    C and O (no condition on C), n ≥ 1. -/
theorem S5_1_5_member (n : Nat) (hn : 1 ≤ n) (C O : N) :
    Entails [tp C (S.cmp n) O] [tp C S.member O] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  have h1 : ga I (V.cmp n) V.type V.CMP :=
    I.axRdfsCmp n hn (V.cmp n, V.type, V.CMP) (by simp [LeanSemanticWeb.Logic.RdfSemantics.rdfsAxCmpV])
  exact r7 I (r12 I h1) (h (tp C (S.cmp n) O) (by simp))

/-- 5.1.6 "The rdfs:domain of rdfs:member is rdfs:Resource. The rdfs:range of rdfs:member is
    rdfs:Resource." -/
theorem S5_1_6_member :
    Entails [] [tp S.member S.domain S.Resource, tp S.member S.range S.Resource] := by
  intro I _ t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact I.axRdfs (V.member, V.domain, V.Resource) (by decide)
  · exact I.axRdfs (V.member, V.range, V.Resource) (by decide)

/-- 5.2.2, 5.2.3, 5.2.4 lists: `rdf:first` (domain rdf:List, range rdfs:Resource), `rdf:rest`
    (domain and range rdf:List), `rdf:nil` an instance of `rdf:List`; "L rdf:rest rdf:nil states
    that L is an instance of rdf:List". -/
theorem S5_2_lists (L O : N) :
    Entails [tp L S.first O] [tp L S.type S.RList, tp O S.type S.Resource] ∧
    Entails [tp L S.rest O] [tp L S.type S.RList, tp O S.type S.RList] ∧
    Entails [] [tp S.nil S.type S.RList] ∧
    Entails [tp L S.rest S.nil] [tp L S.type S.RList, tp S.nil S.type S.RList] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I h t ht
    have h1 : ga I L.toV V.first O.toV := h (tp L S.first O) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact r2 I (I.axRdfs (V.first, V.domain, V.RList) (by decide)) h1
    · exact r3 I (I.axRdfs (V.first, V.range, V.Resource) (by decide)) h1
  · intro I h t ht
    have h1 : ga I L.toV V.rest O.toV := h (tp L S.rest O) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact r2 I (I.axRdfs (V.rest, V.domain, V.RList) (by decide)) h1
    · exact r3 I (I.axRdfs (V.rest, V.range, V.RList) (by decide)) h1
  · intro I _ t ht
    rw [List.mem_singleton] at ht; subst ht
    exact I.ax (V.nil, V.type, V.RList) (by decide)
  · intro I h t ht
    have h1 : ga I L.toV V.rest V.nil := h (tp L S.rest S.nil) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact r2 I (I.axRdfs (V.rest, V.domain, V.RList) (by decide)) h1
    · exact I.ax (V.nil, V.type, V.RList) (by decide)

/-- 5.3.2-5.3.4 reification: "S rdf:subject R states that S is an instance of rdf:Statement";
    likewise for `rdf:predicate` and `rdf:object`; the range of each is rdfs:Resource. -/
theorem S5_3_reification (S0 R : N) :
    Entails [tp S0 S.subject R] [tp S0 S.type S.Statement, tp R S.type S.Resource] ∧
    Entails [tp S0 S.predicate R] [tp S0 S.type S.Statement, tp R S.type S.Resource] ∧
    Entails [tp S0 S.object R] [tp S0 S.type S.Statement, tp R S.type S.Resource] := by
  refine ⟨?_, ?_, ?_⟩
  · intro I h t ht
    have h1 : ga I S0.toV V.subject R.toV := h (tp S0 S.subject R) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact r2 I (I.axRdfs (V.subject, V.domain, V.Statement) (by decide)) h1
    · exact r3 I (I.axRdfs (V.subject, V.range, V.Resource) (by decide)) h1
  · intro I h t ht
    have h1 : ga I S0.toV V.predicate R.toV := h (tp S0 S.predicate R) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact r2 I (I.axRdfs (V.predicate, V.domain, V.Statement) (by decide)) h1
    · exact r3 I (I.axRdfs (V.predicate, V.range, V.Resource) (by decide)) h1
  · intro I h t ht
    have h1 : ga I S0.toV V.object R.toV := h (tp S0 S.object R) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact r2 I (I.axRdfs (V.object, V.domain, V.Statement) (by decide)) h1
    · exact r3 I (I.axRdfs (V.object, V.range, V.Resource) (by decide)) h1

/-- 5.3.3 "S rdf:predicate P states ... that P is an instance of rdf:Property": the rules do
    NOT derive `P rdf:type rdf:Property` from `S rdf:predicate P` (the range of `rdf:predicate`
    is `rdfs:Resource`).  Closure certified closed; non-derivability.  The countermodel (proof of
    non-entailment) is `S5_3_3_predicate_not_Property_entailed` in `Completion.lean`.  This is
    RDF 1.1 erratum 31 (review NRDFM-1, KNOWN), fixed in RDF 1.2 Schema ("P is an instance of
    rdfs:Resource"). -/
theorem S5_3_3_predicate_not_Property :
    tp (.ext "P") S.type S.Property ∉
      closure 3 (mtAxioms 2 ++ [tp (.ext "S") S.predicate (.ext "P")]) ∧
    isClosed (closure 3 (mtAxioms 2 ++ [tp (.ext "S") S.predicate (.ext "P")])) = true := by
  decide +kernel

/-- 5.2.4 "L rdf:rest rdf:nil states that L is an instance of rdf:List that has one item; that
    item can be indicated using the rdf:first property" and the Note in 5.2 ("RDFS does not
    require ... that a list-like structure have a first element"): the rules derive no
    `rdf:first` triple from `L rdf:rest rdf:nil`.  "has one item" is informal intent, not a
    defect (review NRDFM-2 refuted the observation); the countermodel for the Note is
    `S5_2_note_first_not_required` in `Completion.lean`. -/
theorem S5_2_4_rest_nil_no_first :
    (closure 3 (mtAxioms 2 ++ [tp (.ext "L") S.rest S.nil])).all (fun t => t.p != S.first) = true ∧
    isClosed (closure 3 (mtAxioms 2 ++ [tp (.ext "L") S.rest S.nil])) = true := by
  decide +kernel

/-- 5.4.2 "rdfs:isDefinedBy is a subproperty of rdfs:seeAlso." -/
theorem S5_4_2_isDefinedBy (S0 O : N) :
    Entails [tp S0 S.isDefinedBy O] [tp S0 S.seeAlso O] := by
  intro I h t ht
  rw [List.mem_singleton] at ht; subst ht
  exact r7 I (I.axRdfs (V.isDefinedBy, V.subPropertyOf, V.seeAlso) (by decide)) (h (tp S0 S.isDefinedBy O) (by simp))

/-- 5.4.1, 5.4.2, 5.4.3: `rdfs:seeAlso`, `rdfs:isDefinedBy`, `rdf:value` have domain and range
    `rdfs:Resource`. -/
theorem S5_4_utility :
    Entails [] [tp S.seeAlso S.domain S.Resource, tp S.seeAlso S.range S.Resource,
                tp S.isDefinedBy S.domain S.Resource, tp S.isDefinedBy S.range S.Resource,
                tp S.value S.domain S.Resource, tp S.value S.range S.Resource] := by
  intro I _ t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact I.axRdfs (V.seeAlso, V.domain, V.Resource) (by decide)
  · exact I.axRdfs (V.seeAlso, V.range, V.Resource) (by decide)
  · exact I.axRdfs (V.isDefinedBy, V.domain, V.Resource) (by decide)
  · exact I.axRdfs (V.isDefinedBy, V.range, V.Resource) (by decide)
  · exact I.axRdfs (V.value, V.domain, V.Resource) (by decide)
  · exact I.axRdfs (V.value, V.range, V.Resource) (by decide)

/-- 5.4.3 Example 1: `item10245 weight [rdf:value 2.4; units kilograms]` (blank node and literal
    read as arbitrary nodes); the node with an `rdf:value` and the value are resources. -/
theorem example1_resources :
    Entails [tp (.ext "http://www.example.com/2002/04/products#item10245")
                (.ext "http://www.example.org/terms/weight") (.ext "b"),
             tp (.ext "b") S.value (.lit "2.4"),
             tp (.ext "b") (.ext "http://www.example.org/terms/units")
                (.ext "http://www.example.org/units/kilograms")]
      [tp (.ext "b") S.type S.Resource, tp (.lit "2.4") S.type S.Resource] := by
  intro I h t ht
  have h1 : ga I (N.ext "b").toV V.value (N.lit "2.4").toV := h (tp (.ext "b") S.value (.lit "2.4")) (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact r2 I (I.axRdfs (V.value, V.domain, V.Resource) (by decide)) h1
  · exact r3 I (I.axRdfs (V.value, V.range, V.Resource) (by decide)) h1

/-! ## Every fixed-triple statement of the document, against the model theory -/

/-- Every explicit statement of Sections 2, 3, 5 and Tables 6.1, 6.2 (with `rdf:_1`, `rdf:_2`)
    is a consequence of the axiomatic triples by the rules, except the six rows about
    `rdf:HTML` and `rdf:XMLLiteral`. -/
theorem specAll_in_closure_or_html_xml :
    ∀ t ∈ specAll 2, t ∈ clAx ∨ t ∈ [tp S.HTML S.type S.Datatype, tp S.HTML S.subClassOf S.Literal,
       tp S.XMLLiteral S.type S.Datatype, tp S.XMLLiteral S.subClassOf S.Literal,
       tp S.HTML S.type S.Class, tp S.XMLLiteral S.type S.Class] := by
  decide +kernel

/-- Hence all those statements are true in every RDFS interpretation (entailed by the empty
    graph). -/
theorem specAll_valid_except_html_xml :
    ∀ t ∈ specAll 2, t ∈ clAx → Entails [] [t] := fun t _ h =>
  ent_ax t h

/-- RDF 1.1 Semantics Section 9, "Some rdfs-valid triples": the 21 rows other than
    `rdf:XMLLiteral` and `rdf:HTML` are true in every RDFS interpretation. -/
theorem mtValid_21 : ∀ t ∈ mtValid, t ∈ clAx → Entails [] [t] := fun t _ h =>
  ent_ax t h

end LeanSemanticWeb.Specs.RdfSchema
