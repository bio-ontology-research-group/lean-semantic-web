import LeanSemanticWeb.Logic.RdfSemantics
import LeanSemanticWeb.Specs.RdfSchema.Closure

/-!
  LeanSemanticWeb.Specs.RdfSchema.Semantics

  The model-theoretic content of RDF Schema 1.1, against the RDFS interpretations of
  RDF 1.1 Semantics.  RDF Schema 1.1 has no semantics of its own: "Where there is disagreement
  between this document and the RDF Semantics specification, the RDF Semantics specification
  should be taken to be correct" (Section 1).  We therefore take the structure
  `RdfsInterpS` of the earlier fragment `LeanSemanticWeb.Logic.RdfSemantics` (every RDFS semantic
  condition of RDF 1.1 Semantics Section 9, for D = {rdf:langString, xsd:string}; datatypes
  abstract) as the definition of "RDFS interpretation" (imported, not edited), and prove that
  the statements of the Schema document hold in it (or record that they do not follow).

  Ground triples over this module's nodes `N` are read as ground triples over `V` through
  `N.toV` (a function, so soundness arguments transfer along it).
-/

namespace LeanSemanticWeb.Specs.RdfSchema

open LeanSemanticWeb.Logic.RdfSemantics (V RdfsInterpS Triple Term rdfAxV rdfsAxV rdfAxCmpV
  rdfsAxCmpV D11 sat RdfsEntails)
open LeanSemanticWeb.Logic.RdfSemantics (Triple)

/-! ## Reading nodes as RDF Semantics IRIs -/

def RdfName.toV : RdfName → V
  | .langString => .langString | .HTML => .HTML | .XMLLiteral => .XMLLiteral
  | .Property => .Property | .type => .type | .Bag => .Bag | .Seq => .Seq | .Alt => .Alt
  | .List => .RList | .first => .first | .rest => .rest | .nil => .nil
  | .Statement => .Statement | .subject => .subject | .predicate => .predicate
  | .object => .object | .value => .value
  | .PlainLiteral => .ex 1 | .JSON => .ex 2 | .CompoundLiteral => .ex 3 | .language => .ex 4
  | .direction => .ex 5

def RdfsName.toV : RdfsName → V
  | .Resource => .Resource | .Class => .Class | .Literal => .Literal | .Datatype => .Datatype
  | .range => .range | .domain => .domain | .subClassOf => .subClassOf
  | .subPropertyOf => .subPropertyOf | .label => .label | .comment => .comment
  | .Container => .Container | .ContainerMembershipProperty => .CMP | .member => .member
  | .seeAlso => .seeAlso | .isDefinedBy => .isDefinedBy

/-- Terms of the two namespaces go to the IRI constructors of `V`; the five namespace-document
    extras, other IRIs and literals go to arbitrary `ex k` (this is a function, which is all
    that soundness needs). -/
def N.toV : N → V
  | .rdf x => x.toV
  | .rdfs x => x.toV
  | .rdfn n => .cmp n
  | .ext i => .ex (100 + i.length)
  | .lit s => .ex (10000 + s.length)

/-- A triple of this module as a ground (generalised) triple of RDF Semantics. -/
def Tp.toTriple (t : Tp) : Triple := ⟨Term.iri t.s.toV, Term.iri t.p.toV, Term.iri t.o.toV⟩

/-- `<s,o> ∈ IEXT(p)` with `p ∈ IP`: the ground triple `s p o` is true under `I`. -/
def ga (I : RdfsInterpS) (s p o : V) : Prop := I.IP (I.IS p) ∧ I.IEXT (I.IS p) (I.IS s) (I.IS o)

def gAtom (I : RdfsInterpS) (t : Tp) : Prop := ga I t.s.toV t.p.toV t.o.toV

/-- `I` satisfies the ground graph `G`. -/
def satG (I : RdfsInterpS) (G : List Tp) : Prop := ∀ t ∈ G, gAtom I t

/-- RDFS entailment between ground graphs of this module. -/
def Entails (G H : List Tp) : Prop := ∀ I : RdfsInterpS, satG I G → satG I H

theorem Entails.trans {G H K : List Tp} (h1 : Entails G H) (h2 : Entails (G ++ H) K) :
    Entails G K := fun I hG =>
  h2 I (fun t ht => by
    rcases List.mem_append.1 ht with h | h
    · exact hG t h
    · exact h1 I hG t h)

/-- Bridge: satisfaction in the sense of RDF Semantics Section 5 coincides with `satG`
    on ground triples. -/
theorem sat_iff_satG (I : RdfsInterpS) (G : List Tp) :
    sat I.toInterp (G.map Tp.toTriple) ↔ satG I G := by
  constructor
  · rintro ⟨A, _, h⟩ t ht
    obtain ⟨s, p, o, hs, hp, ho, hip, hex⟩ := h _ (List.mem_map_of_mem ht)
    simp only [Tp.toTriple, LeanSemanticWeb.Logic.RdfSemantics.den, Option.some.injEq] at hs hp ho
    subst hs; subst hp; subst ho
    exact ⟨hip, hex⟩
  · intro h
    obtain ⟨x, hx⟩ := I.ne
    refine ⟨fun _ => x, fun _ => hx, ?_⟩
    intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
    exact ⟨_, _, _, rfl, rfl, rfl, (h t ht).1, (h t ht).2⟩

/-- `Entails` is RDFS entailment of RDF Semantics (same structure `RdfsInterpS`) on the
    translated graphs. -/
theorem entails_iff (G H : List Tp) :
    Entails G H ↔ RdfsEntails (G.map Tp.toTriple) (H.map Tp.toTriple) := by
  unfold Entails RdfsEntails
  constructor
  · intro h I hs; exact (sat_iff_satG I H).2 (h I ((sat_iff_satG I G).1 hs))
  · intro h I hs; exact (sat_iff_satG I H).1 (h I ((sat_iff_satG I G).2 hs))

/-! ## Facts about every RDFS interpretation -/

section Facts
variable (I : RdfsInterpS)

theorem ipType : I.IP (I.IS V.type) :=
  (I.ax (V.type, V.type, V.Property) (by decide)).1

theorem ipDomain : I.IP (I.IS V.domain) :=
  (I.axRdfs (V.type, V.domain, V.Resource) (by decide)).1

theorem ipRange : I.IP (I.IS V.range) :=
  (I.axRdfs (V.type, V.range, V.Class) (by decide)).1

theorem ipSub : I.IP (I.IS V.subPropertyOf) :=
  (I.axRdfs (V.isDefinedBy, V.subPropertyOf, V.seeAlso) (by decide)).1

theorem ipSc : I.IP (I.IS V.subClassOf) :=
  (I.axRdfs (V.Alt, V.subClassOf, V.Container) (by decide)).1

/-- Rule rdfs2 (domain). -/
theorem r2 {a x y z : V} (h1 : ga I a V.domain x) (h2 : ga I y a z) : ga I y V.type x :=
  ⟨ipType I, I.dom _ _ _ _ h1.2 h2.1 h2.2⟩

/-- Rule rdfs3 (range). -/
theorem r3 {a x y z : V} (h1 : ga I a V.range x) (h2 : ga I y a z) : ga I z V.type x :=
  ⟨ipType I, I.rng _ _ _ _ h1.2 h2.1 h2.2⟩

/-- Rule rdfs5. -/
theorem r5 {x y z : V} (h1 : ga I x V.subPropertyOf y) (h2 : ga I y V.subPropertyOf z) :
    ga I x V.subPropertyOf z :=
  ⟨ipSub I, I.sp_trans _ _ _ (I.sub_prop _ _ h1.2).1 (I.sub_prop _ _ h1.2).2.1
    (I.sub_prop _ _ h2.2).2.1 h1.2 h2.2⟩

/-- Rule rdfs6. -/
theorem r6 {x : V} (h : ga I x V.type V.Property) : ga I x V.subPropertyOf x :=
  ⟨ipSub I, I.sp_refl _ ((I.ip_iff _).2 h.2)⟩

/-- Rule rdfs7. -/
theorem r7 {a b x y : V} (h1 : ga I a V.subPropertyOf b) (h2 : ga I x a y) : ga I x b y :=
  ⟨(I.sub_prop _ _ h1.2).2.1, (I.sub_prop _ _ h1.2).2.2 _ _ h2.2⟩

/-- Rule rdfs8. -/
theorem r8 {x : V} (h : ga I x V.type V.Class) : ga I x V.subClassOf V.Resource :=
  ⟨ipSc I, I.class_res _ h.2⟩

/-- Rule rdfs9. -/
theorem r9 {x y z : V} (h1 : ga I x V.subClassOf y) (h2 : ga I z V.type x) :
    ga I z V.type y :=
  ⟨ipType I, (I.sc_sub _ _ h1.2).2.2 _ h2.2⟩

/-- Rule rdfs10. -/
theorem r10 {x : V} (h : ga I x V.type V.Class) : ga I x V.subClassOf x :=
  ⟨ipSc I, I.sc_refl _ h.2⟩

/-- Rule rdfs11. -/
theorem r11 {x y z : V} (h1 : ga I x V.subClassOf y) (h2 : ga I y V.subClassOf z) :
    ga I x V.subClassOf z :=
  ⟨ipSc I, I.sc_trans _ _ _ (I.sc_sub _ _ h1.2).1 (I.sc_sub _ _ h1.2).2.1
    (I.sc_sub _ _ h2.2).2.1 h1.2 h2.2⟩

/-- Rule rdfs12. -/
theorem r12 {x : V} (h : ga I x V.type V.CMP) : ga I x V.subPropertyOf V.member :=
  ⟨ipSub I, I.cmp_sub _ h.2⟩

/-- Rule rdfs13. -/
theorem r13 {x : V} (h : ga I x V.type V.Datatype) : ga I x V.subClassOf V.Literal :=
  ⟨ipSc I, I.dt_lit _ h.2⟩

end Facts

/-! ## Soundness of the rule engine -/

theorem derive_sound (I : RdfsInterpS) (G : List Tp) (h : satG I G) : satG I (derive G) := by
  intro t ht
  simp only [derive, byP, byS, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    beq_iff_eq, bne_iff_ne, ne_eq] at ht
  rcases ht with (((((((((ht | ht) | ht) | ht) | ht) | ht) | ht) | ht) | ht) | ht) | ht
  · -- rdfs2
    obtain ⟨d, ⟨hd, hdp⟩, u, ⟨hu, hup⟩, rfl⟩ := ht
    have h1 := h d hd; have h2 := h u hu
    unfold gAtom at h1 h2 ⊢; rw [hdp] at h1; rw [hup] at h2
    exact r2 I h1 h2
  · -- rdfs3
    obtain ⟨d, ⟨hd, hdp⟩, u, ⟨hu, hup⟩, rfl⟩ := ht
    have h1 := h d hd; have h2 := h u hu
    unfold gAtom at h1 h2 ⊢; rw [hdp] at h1; rw [hup] at h2
    exact r3 I h1 h2
  · -- rdfs5
    obtain ⟨a, ⟨⟨ha, hap⟩, -⟩, b, ⟨⟨⟨hb, hbp⟩, hbs⟩, -⟩, rfl⟩ := ht
    have h1 := h a ha; have h2 := h b hb
    unfold gAtom at h1 h2 ⊢; rw [hap] at h1; rw [hbp, hbs] at h2
    exact r5 I h1 h2
  · -- rdfs6
    obtain ⟨a, ⟨⟨ha, hap⟩, hao⟩, rfl⟩ := ht
    have h1 := h a ha
    unfold gAtom at h1 ⊢; rw [hap, hao] at h1
    exact r6 I h1
  · -- rdfs7
    obtain ⟨a, ⟨⟨ha, hap⟩, -⟩, u, ⟨hu, hup⟩, rfl⟩ := ht
    have h1 := h a ha; have h2 := h u hu
    unfold gAtom at h1 h2 ⊢; rw [hap] at h1; rw [hup] at h2
    exact r7 I h1 h2
  · -- rdfs8
    obtain ⟨a, ⟨⟨ha, hap⟩, hao⟩, rfl⟩ := ht
    have h1 := h a ha
    unfold gAtom at h1 ⊢; rw [hap, hao] at h1
    exact r8 I h1
  · -- rdfs9
    obtain ⟨a, ⟨⟨ha, hap⟩, -⟩, u, ⟨⟨hu, hup⟩, huo⟩, rfl⟩ := ht
    have h1 := h a ha; have h2 := h u hu
    unfold gAtom at h1 h2 ⊢; rw [hap] at h1; rw [hup, huo] at h2
    exact r9 I h1 h2
  · -- rdfs10
    obtain ⟨a, ⟨⟨ha, hap⟩, hao⟩, rfl⟩ := ht
    have h1 := h a ha
    unfold gAtom at h1 ⊢; rw [hap, hao] at h1
    exact r10 I h1
  · -- rdfs11
    obtain ⟨a, ⟨⟨ha, hap⟩, -⟩, b, ⟨⟨⟨hb, hbp⟩, hbs⟩, -⟩, rfl⟩ := ht
    have h1 := h a ha; have h2 := h b hb
    unfold gAtom at h1 h2 ⊢; rw [hap] at h1; rw [hbp, hbs] at h2
    exact r11 I h1 h2
  · -- rdfs12
    obtain ⟨a, ⟨⟨ha, hap⟩, hao⟩, rfl⟩ := ht
    have h1 := h a ha
    unfold gAtom at h1 ⊢; rw [hap, hao] at h1
    exact r12 I h1
  · -- rdfs13
    obtain ⟨a, ⟨⟨ha, hap⟩, hao⟩, rfl⟩ := ht
    have h1 := h a ha
    unfold gAtom at h1 ⊢; rw [hap, hao] at h1
    exact r13 I h1

theorem addNew_sound (I : RdfsInterpS) (G new : List Tp) (hG : satG I G) (hn : satG I new) :
    satG I (addNew G new) := by
  unfold addNew
  suffices H : ∀ (l acc : List Tp), satG I acc → satG I l →
      satG I (l.foldl (fun acc t => if acc.contains t then acc else acc ++ [t]) acc) from
    H new G hG hn
  intro l
  induction l with
  | nil => intro acc ha _; exact ha
  | cons x xs ih =>
    intro acc ha hl
    simp only [List.foldl]
    apply ih
    · split
      · exact ha
      · intro t ht
        rcases List.mem_append.1 ht with h | h
        · exact ha t h
        · rw [List.mem_singleton] at h; subst h; exact hl _ (by simp)
    · intro t ht; exact hl t (by simp [ht])

/-- Every triple the engine derives in `n` rounds is RDFS-entailed by the start graph. -/
theorem closureAux_sound (I : RdfsInterpS) (n : Nat) : ∀ G : List Tp, satG I G →
    satG I (closureAux n G) := by
  induction n with
  | zero => intro G h; exact h
  | succ n ih =>
    intro G h
    exact ih _ (addNew_sound I G _ h (derive_sound I G h))

theorem closure_sound (I : RdfsInterpS) (n : Nat) (G : List Tp) (h : satG I G) :
    satG I (closure n G) :=
  closureAux_sound I n _ (addNew_sound I [] G (fun _ h => by simp at h) h)

/-! ## The axiomatic triples hold in every RDFS interpretation -/

theorem mtAxioms_sat (I : RdfsInterpS) (k : Nat) : satG I (mtAxioms k) := by
  intro t ht
  simp only [mtAxioms, List.mem_append, List.mem_flatMap, List.mem_range] at ht
  rcases ht with ((ht | ht) | ht) | ⟨i, hi, ht⟩
  · have key : ∀ t ∈ mtRdfAx, (t.s.toV, t.p.toV, t.o.toV) ∈ rdfAxV := by decide
    exact I.ax _ (key t ht)
  · have key : ∀ t ∈ mtRdfsAx, (t.s.toV, t.p.toV, t.o.toV) ∈ rdfsAxV := by decide
    exact I.axRdfs _ (key t ht)
  · simp only [mtDatatypeCond, List.mem_singleton] at ht
    subst ht
    exact ⟨ipType I, I.dt V.langString (by decide)⟩
  · rcases ht with ht | ht
    · simp only [mtRdfCmp, List.mem_singleton] at ht
      subst ht
      exact I.axCmp (i + 1) (by omega) (V.cmp (i + 1), V.type, V.Property) (by simp [rdfAxCmpV])
    · simp only [mtRdfsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact I.axRdfsCmp (i + 1) (by omega) (V.cmp (i + 1), V.type, V.CMP) (by simp [rdfsAxCmpV])
      · exact I.axRdfsCmp (i + 1) (by omega) (V.cmp (i + 1), V.domain, V.Resource)
          (by simp [rdfsAxCmpV])
      · exact I.axRdfsCmp (i + 1) (by omega) (V.cmp (i + 1), V.range, V.Resource)
          (by simp [rdfsAxCmpV])

/-- Triples the engine derives from the axioms are true in every RDFS interpretation, i.e.
    entailed by the empty graph. -/
theorem entails_empty_of_closure (k n : Nat) (t : Tp) (h : t ∈ closure n (mtAxioms k)) :
    Entails [] [t] := by
  intro I _ t' ht'
  rw [List.mem_singleton] at ht'; subst ht'
  exact closure_sound I n _ (mtAxioms_sat I k) _ h

/-- Triples of `G` derived by the engine are entailed by `G`. -/
theorem entails_of_closure (G : List Tp) (n : Nat) (t : Tp) (h : t ∈ closure n G) :
    Entails G [t] := by
  intro I hs t' ht'
  rw [List.mem_singleton] at ht'; subst ht'
  exact closure_sound I n _ hs _ h

end LeanSemanticWeb.Specs.RdfSchema
