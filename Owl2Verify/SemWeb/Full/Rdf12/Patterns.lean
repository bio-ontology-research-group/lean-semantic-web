import Owl2Verify.SemWeb.Full.Rdf12.Interpolation

/-!
  Owl2Verify.SemWeb.Full.Rdf12.Patterns: Part IV of the Lean translation of RDF 1.2 Semantics
  (CRD 10 December 2026).  Completion pass, December 2026: the consequences stated in Sections 7,
  8 and 9 (ill-typed literals, IP = ICEXT(rdf:Property), datatypes as classes, the RDFS-valid
  triples), every worked example of 7.2.1, 8.1.1, 9.2.1 and Appendix A, the RDFS variant of the
  Appendix A completeness statement, and the full RDF dataset merge of Section 10.
-/

namespace Owl2Verify.SemWeb.Full.Rdf12

/-! ## Helpers -/

theorem den_exI {I : SimpleInterp} {A : BNode → I.U} {n : String} {u : I.U}
    (h : I.Den A (exI n) u) : u = I.IS ⟨"http://example.org/" ++ n⟩ :=
  SimpleInterp.Den.iri_inv h

theorem den_exI_any {I : SimpleInterp} {A : BNode → I.U} {n : String} {u : I.U}
    (h : I.Den A (exI n) u) (A' : BNode → I.U) : I.Den A' (exI n) u := by
  rw [den_exI h]; exact .iri

/-- A literal without tag and direction whose datatype IRI is neither rdf:langString nor
rdf:dirLangString is well formed. -/
theorem Literal.wellFormed_plain (B : LangSyntax) (s : RdfString) (d : Iri) (h1 : d ≠ rdfLangString)
    (h2 : d ≠ rdfDirLangString) : (⟨s, d, none, none⟩ : Literal).WellFormed B :=
  ⟨fun h => by rcases h with h | h <;> contradiction, fun _ => rfl, fun h => absurd h h2, fun _ => rfl⟩

/-- The value of a plain literal with a recognized datatype IRI other than the two string types
(Semantics 7.1, third condition). -/
theorem DInterp.IL_other {env : DtEnv} {D : Iri → Prop} (I : DInterp env D) {aaa : Iri} (hD : D aaa)
    (h1 : aaa ≠ rdfLangString) (h2 : aaa ≠ rdfDirLangString) {d : env.Dty}
    (hid : env.identifies aaa = some d) (s : RdfString) :
    I.IL ⟨s, aaa, none, none⟩ = (env.L2V d s).map I.emb := by
  obtain ⟨d', hid', _, hl⟩ := I.d_other aaa hD h1 h2
  rw [hid] at hid'
  cases hid'
  exact hl s

/-- The value space of an "other" datatype IRI. -/
theorem DInterp.valueSpace_other {env : DtEnv} {D : Iri → Prop} (I : DInterp env D) {aaa : Iri}
    (h1 : aaa ≠ rdfLangString) (h2 : aaa ≠ rdfDirLangString) {d : env.Dty}
    (hid : env.identifies aaa = some d) {u : I.U} (h : I.ValueSpace aaa u) :
    ∃ s v, env.L2V d s = some v ∧ u = I.emb v := by
  unfold DInterp.ValueSpace at h
  rw [if_neg h1, if_neg h2] at h
  obtain ⟨d', hid', s, v, hv, rfl⟩ := h
  rw [hid] at hid'
  cases hid'
  exact ⟨s, v, hv, rfl⟩

/-! ## 7.1 Ill-typed literals and the two string datatypes -/

/-- Semantics 7.1: "If the literal is ill-typed then the L2V(I(aaa)) mapping has no value, and so
the literal cannot denote anything.  In this case, any triple containing the literal must be false.
Thus, any triple, and hence any graph, containing an ill-typed literal will be D-unsatisfiable" (and
5.3: "a graph containing an ill-typed literal is D-unsatisfiable"). -/
theorem illTyped_unsat {env : DtEnv} {D : Iri → Prop} {aaa : Iri} (hD : D aaa)
    (h1 : aaa ≠ rdfLangString) (h2 : aaa ≠ rdfDirLangString) {d : env.Dty}
    (hid : env.identifies aaa = some d) {s : RdfString} (hs : env.L2V d s = none)
    {G : Graph} {t : Triple} (hG : G t)
    (hocc : Term.Occurs (.lit ⟨s, aaa, none, none⟩) t.s ∨ Term.Occurs (.lit ⟨s, aaa, none, none⟩) t.p ∨
      Term.Occurs (.lit ⟨s, aaa, none, none⟩) t.o) :
    ¬ DSatisfiable env D G := by
  rintro ⟨I, A, _, hA⟩
  obtain ⟨x, y, z, h1', h2', h3', _, _⟩ := hA t hG
  have hden : ∃ u, I.Den A (.lit ⟨s, aaa, none, none⟩) u := by
    rcases hocc with h | h | h
    · exact I.occurs_den h h1'
    · exact I.occurs_den h h2'
    · exact I.occurs_den h h3'
  obtain ⟨u, hu⟩ := hden
  cases hu with
  | lit hl =>
    rw [I.IL_other hD h1 h2 hid s, hs] at hl
    cases hl

/-- Semantics 7.1: "The special datatypes rdf:langString and rdf:dirLangString have no ill-typed
literals.  Any syntactically legal literal with one of these types will denote a value in every
D-interpretation where D includes rdf:langString or rdf:dirLangString." -/
theorem langString_denotes {env : DtEnv} {D : Iri → Prop} (I : DInterp env D) (l : Literal)
    (hwf : l.WellFormed env.lang) (hD : D l.dt) (h : l.dt = rdfLangString ∨ l.dt = rdfDirLangString) :
    ∃ u, I.IL l = some u := by
  obtain ⟨wf1, _, wf3, wf4⟩ := hwf
  obtain ⟨t, ht, _, _⟩ := wf1 h
  rcases h with h | h
  · have hdir : l.dir = none := wf4 (by rw [h]; decide +kernel)
    exact ⟨_, I.d_lang (h ▸ hD) l t h ht hdir⟩
  · obtain ⟨b, hb⟩ := wf3 h
    exact ⟨_, I.d_dir (h ▸ hD) l t b h ht hb⟩

/-! ## A toy datatype environment for the worked examples -/

/-- Values: Booleans, integers (also the values of the decimal literals of the examples, as in
XSD where xsd:integer is derived from xsd:decimal), strings. -/
inductive XVal | bool (b : Bool) | int (i : Int) | str (s : String)
  deriving DecidableEq

inductive XDty | string | integer | decimal | boolean
  deriving DecidableEq

def xIdent (i : Iri) : Option XDty :=
  if i = xsdString then some .string else if i = xsdInteger then some .integer
  else if i = xsdDecimal then some .decimal else if i = xsdBoolean then some .boolean else none

/-- Lexical-to-value mappings, restricted to the lexical forms used by the examples (xsd:boolean
in full, Concepts 5). -/
def xL2V : XDty → RdfString → Option XVal
  | .string, s => some (.str s)
  | .boolean, s => if s = "true" ∨ s = "1" then some (.bool true)
      else if s = "false" ∨ s = "0" then some (.bool false) else none
  | .integer, s => if s = "123" then some (.int 123) else if s = "25" then some (.int 25) else none
  | .decimal, s => if s = "25.0" ∨ s = "25" then some (.int 25) else none

def xEnv : DtEnv where
  Val := XVal
  Dty := XDty
  identifies := xIdent
  L2V := xL2V
  lang := ⟨fun _ => True⟩
  xmlChar := fun _ => True
  str_ident := ⟨.string, by decide +kernel⟩
  str_lex := by
    intro d hd s
    have : d = .string := by
      have h0 : xIdent xsdString = some .string := by decide +kernel
      exact Option.some.inj ((hd : xIdent xsdString = some d).symm.trans h0)
    subst this
    simp [xL2V]

theorem xsdDecimal_ne1 : xsdDecimal ≠ rdfLangString := by decide +kernel
theorem xsdDecimal_ne2 : xsdDecimal ≠ rdfDirLangString := by decide +kernel
theorem xsdInteger_ne1 : xsdInteger ≠ rdfLangString := by decide +kernel
theorem xsdInteger_ne2 : xsdInteger ≠ rdfDirLangString := by decide +kernel
theorem xsdBoolean_ne1 : xsdBoolean ≠ rdfLangString := by decide +kernel
theorem xsdBoolean_ne2 : xsdBoolean ≠ rdfDirLangString := by decide +kernel
theorem xsdString_ne1 : xsdString ≠ rdfLangString := by decide +kernel
theorem xsdString_ne2 : xsdString ≠ rdfDirLangString := by decide +kernel
theorem xIdent_dec : xIdent xsdDecimal = some .decimal := by decide +kernel
theorem xIdent_int : xIdent xsdInteger = some .integer := by decide +kernel
theorem xIdent_bool : xIdent xsdBoolean = some .boolean := by decide +kernel

def xLit (s : String) (d : Iri) : Literal := ⟨s, d, none, none⟩

/-! ## 7.2.1 Patterns of datatype entailment -/

def D_decInt : Iri → Prop := fun i => i = xsdDecimal ∨ i = xsdInteger

/-- Semantics 7.2.1: "if D contains xsd:decimal then `ex:a ex:p "25.0"^^xsd:decimal .` D-entails
`ex:a ex:p "25"^^xsd:decimal .`" and "the above also D-entails `ex:a ex:p "25"^^xsd:integer .`
when D also contains xsd:integer" (one value shared by two datatypes). -/
theorem ex_7_2_1 : DEntails xEnv D_decInt
    (Triple.single ⟨exI "a", exI "p", .lit (xLit "25.0" xsdDecimal)⟩)
    (fun t => t = ⟨exI "a", exI "p", .lit (xLit "25" xsdDecimal)⟩ ∨
      t = ⟨exI "a", exI "p", .lit (xLit "25" xsdInteger)⟩) := by
  intro I ⟨A, hA, h⟩
  obtain ⟨x, y, z, hx, hy, hz, hp, hext⟩ := h _ rfl
  have e1 := I.IL_other (Or.inl rfl) xsdDecimal_ne1 xsdDecimal_ne2 xIdent_dec "25.0"
  have e2 := I.IL_other (Or.inl rfl) xsdDecimal_ne1 xsdDecimal_ne2 xIdent_dec "25"
  have e3 := I.IL_other (Or.inr rfl) xsdInteger_ne1 xsdInteger_ne2 xIdent_int "25"
  have v1 : (xL2V .decimal "25.0").map I.emb = some (I.emb (XVal.int 25)) := rfl
  have v2 : (xL2V .decimal "25").map I.emb = some (I.emb (XVal.int 25)) := rfl
  have v3 : (xL2V .integer "25").map I.emb = some (I.emb (XVal.int 25)) := rfl
  have f1 : I.IL (xLit "25.0" xsdDecimal) = some (I.emb (XVal.int 25)) := e1.trans v1
  have hz' : z = I.emb (XVal.int 25) := by
    cases hz with
    | lit h => rw [f1] at h; exact (Option.some.inj h).symm
  subst hz'
  refine ⟨A, hA, fun t ht => ?_⟩
  rcases ht with rfl | rfl
  · exact ⟨x, y, _, hx, hy, .lit (e2.trans v2), hp, hext⟩
  · exact ⟨x, y, _, hx, hy, .lit (e3.trans v3), hp, hext⟩

/-! ## 8.1.1 Patterns of RDF entailment: the worked examples -/

def D_int : Iri → Prop := fun i => rdfD i ∨ i = xsdInteger
def D_bool : Iri → Prop := fun i => rdfD i ∨ i = xsdBoolean
def D_intBool : Iri → Prop := fun i => rdfD i ∨ i = xsdInteger ∨ i = xsdBoolean

/-- Semantics 8.1.1: "`ex:a ex:p "123"^^xsd:integer .` RDF entails recognizing {xsd:integer}
`ex:a ex:p _:x . _:x rdf:type xsd:integer .`" (an instance of rdfD1). -/
theorem ex_rdfD1 : RdfEntails xEnv D_int
    (Triple.single ⟨exI "a", exI "p", .lit (xLit "123" xsdInteger)⟩)
    (fun t => t = ⟨exI "a", exI "p", .bnode ⟨0⟩⟩ ∨ t = ⟨.bnode ⟨0⟩, .iri rdfType, .iri xsdInteger⟩) := by
  have := rdfD1 (env := xEnv) (D := D_int) (Triple.single ⟨exI "a", exI "p", .lit (xLit "123" xsdInteger)⟩)
    ⟨exI "a", exI "p", .lit (xLit "123" xsdInteger)⟩
    (xLit "123" xsdInteger) ⟨0⟩ rfl (Or.inr (Or.inr (.refl _))) (Or.inr rfl)
    (Literal.wellFormed_plain _ _ _ xsdInteger_ne1 xsdInteger_ne2)
    (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
  have e : Triple.subst (.lit (xLit "123" xsdInteger)) (.bnode ⟨0⟩)
      ⟨exI "a", exI "p", .lit (xLit "123" xsdInteger)⟩ = ⟨exI "a", exI "p", .bnode ⟨0⟩⟩ := by
    decide +kernel
  rw [e] at this
  exact this

/-- Semantics 8.1.1: "So that the above example also RDF entails `ex:p rdf:type rdf:Property .`
recognizing {xsd:integer}" (rdfD2). -/
theorem ex_rdfD2 : RdfEntails xEnv D_int
    (Triple.single ⟨exI "a", exI "p", .lit (xLit "123" xsdInteger)⟩)
    (Triple.single ⟨exI "p", .iri rdfType, .iri rdfProperty⟩) :=
  rdfD2_entails _ _ _ _ rfl

theorem bool_values {s : RdfString} {v : XVal} (h : xL2V .boolean s = some v) :
    v = .bool true ∨ v = .bool false := by
  have h' : (if s = "true" ∨ s = "1" then some (XVal.bool true)
      else if s = "false" ∨ s = "0" then some (XVal.bool false) else none) = some v := h
  by_cases c1 : s = "true" ∨ s = "1"
  · rw [if_pos c1] at h'; exact .inl (Option.some.inj h').symm
  · rw [if_neg c1] at h'
    by_cases c2 : s = "false" ∨ s = "0"
    · rw [if_pos c2] at h'; exact .inr (Option.some.inj h').symm
    · rw [if_neg c2] at h'; cases h'

/-- Semantics 8.1.1: "`ex:a ex:p "true"^^xsd:boolean .  ex:a ex:p "false"^^xsd:boolean .  ex:v
rdf:type xsd:boolean .` together RDF entail `ex:a ex:p ex:v .` recognizing {xsd:boolean}". -/
theorem ex_boolean : RdfEntails xEnv D_bool
    (fun t => t = ⟨exI "a", exI "p", .lit (xLit "true" xsdBoolean)⟩ ∨
      t = ⟨exI "a", exI "p", .lit (xLit "false" xsdBoolean)⟩ ∨
      t = ⟨exI "v", .iri rdfType, .iri xsdBoolean⟩)
    (Triple.single ⟨exI "a", exI "p", exI "v"⟩) := by
  intro I ⟨A, hA, h⟩
  have hDb : D_bool xsdBoolean := Or.inr rfl
  obtain ⟨xv, zb, dv, db, _, ev⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inr (Or.inr rfl)))
  have := db.iri_inv; subst this
  obtain ⟨s, v, hv, rfl⟩ := I.toDInterp.valueSpace_other xsdBoolean_ne1 xsdBoolean_ne2 xIdent_bool
    ((I.rdf_vs xsdBoolean hDb _).1 ev)
  have key : ∀ (lex : String) (b : Bool), xL2V .boolean lex = some (.bool b) →
      I.TrueUnder A ⟨exI "a", exI "p", .lit (xLit lex xsdBoolean)⟩ →
      I.TrueUnder A ⟨exI "a", exI "p", exI "v"⟩ ∨ v ≠ .bool b := by
    intro lex b hl ht
    by_cases hvb : v = .bool b
    · left
      subst hvb
      obtain ⟨x, y, z, hx, hy, hz, hp, hext⟩ := ht
      have e : I.IL (xLit lex xsdBoolean) = (xL2V .boolean lex).map I.emb :=
        I.IL_other hDb xsdBoolean_ne1 xsdBoolean_ne2 xIdent_bool lex
      cases hz with
      | lit hz =>
        rw [e, hl] at hz
        have hz := (Option.some.inj hz)
        subst hz
        exact ⟨x, y, _, hx, hy, dv, hp, hext⟩
    · exact .inr hvb
  rcases bool_values hv with rfl | rfl
  · rcases key "true" true rfl (h _ (Or.inl rfl)) with h' | h'
    · exact ⟨A, hA, fun t ht => by subst ht; exact h'⟩
    · exact absurd rfl h'
  · rcases key "false" false rfl (h _ (Or.inr (Or.inl rfl))) with h' | h'
    · exact ⟨A, hA, fun t ht => by subst ht; exact h'⟩
    · exact absurd rfl h'

theorem int_values {s : RdfString} {v : XVal} (h : xL2V .integer s = some v) : ∃ i, v = .int i := by
  have h' : (if s = "123" then some (XVal.int 123) else if s = "25" then some (XVal.int 25)
      else none) = some v := h
  by_cases c1 : s = "123"
  · rw [if_pos c1] at h'; exact ⟨_, (Option.some.inj h').symm⟩
  · rw [if_neg c1] at h'
    by_cases c2 : s = "25"
    · rw [if_pos c2] at h'; exact ⟨_, (Option.some.inj h').symm⟩
    · rw [if_neg c2] at h'; cases h'

/-- Semantics 8.1.1: "when D contains xsd:integer and xsd:boolean, then the following is RDF
unsatisfiable recognizing D: `_:x rdf:type xsd:boolean .  _:x rdf:type xsd:integer .`" -/
theorem ex_unsat_rdf : RdfUnsat xEnv D_intBool
    (fun t => t = ⟨.bnode ⟨0⟩, .iri rdfType, .iri xsdBoolean⟩ ∨
      t = ⟨.bnode ⟨0⟩, .iri rdfType, .iri xsdInteger⟩) := by
  intro I ⟨A, _, h⟩
  obtain ⟨x1, z1, d1, e1, _, h1⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inl rfl))
  obtain ⟨x2, z2, d2, e2, _, h2⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inr rfl))
  cases d1; cases d2; cases e1; cases e2
  obtain ⟨_, v1, hv1, e1⟩ := I.toDInterp.valueSpace_other xsdBoolean_ne1 xsdBoolean_ne2 xIdent_bool
    ((I.rdf_vs xsdBoolean (Or.inr (Or.inr rfl)) _).1 h1)
  obtain ⟨_, v2, hv2, e2⟩ := I.toDInterp.valueSpace_other xsdInteger_ne1 xsdInteger_ne2 xIdent_int
    ((I.rdf_vs xsdInteger (Or.inr (Or.inl rfl)) _).1 h2)
  have := I.emb_inj _ _ (e1.symm.trans e2)
  subst this
  obtain ⟨i, rfl⟩ := int_values hv2
  rcases bool_values hv1 with h | h <;> cases h

/-! ## 8.1 "contradicting interpolation for RDF entailment" -/

/-- Semantics 8.1: "all the RDF axioms are true in every RDF interpretation, and so are RDF
entailed by the empty graph, contradicting interpolation for RDF entailment." -/
theorem rdf_axiom_from_empty (env : DtEnv) (D : Iri → Prop) :
    RdfEntails env D Graph.empty (Triple.single ⟨.iri rdfType, .iri rdfType, .iri rdfProperty⟩) ∧
    ¬ SimpleEntails Graph.empty (Triple.single ⟨.iri rdfType, .iri rdfType, .iri rdfProperty⟩) := by
  refine ⟨fun I ⟨A, hA, _⟩ => ⟨A, hA, fun t ht => ?_⟩, fun h => ?_⟩
  · subst ht
    have := I.toSimpleInterp.sat_axiom I.rdf_axioms rdfType_axiom
    exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .iri, .iri, this.1, this.2⟩
  · exact (empty_entails_iff (fun t ht => by subst ht; exact ⟨rfl, rfl, rfl⟩)).1 h _ rfl

/-- Observation 15: in RDF 1.2 every graph, even the empty one, RDF-entails `rdf:reifies rdf:type
rdf:Property .` (a new RDF axiom).  In RDF 1.1 `rdf:reifies` is an ordinary IRI with no axiom, so
the empty graph does not RDF-entail this triple there; this bears on Concepts 2.1 "Data conforming
to version "1.1" has the same semantics under RDF 1.1 Semantics and under RDF 1.2 Semantics" (the
RDF 1.1 half is argued, not formalised here). -/
theorem rdf_reifies_from_empty (env : DtEnv) (D : Iri → Prop) :
    RdfEntails env D Graph.empty (Triple.single ⟨.iri rdfReifies, .iri rdfType, .iri rdfProperty⟩) := by
  intro I ⟨A, hA, _⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  subst ht
  have hax : rdfAxioms ⟨.iri rdfReifies, .iri rdfType, .iri rdfProperty⟩ :=
    Or.inl ⟨("rdf:reifies", "rdf:type", "rdf:Property"), by simp [rdfAxList], by decide +kernel⟩
  have := I.toSimpleInterp.sat_axiom I.rdf_axioms hax
  exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .iri, .iri, this.1, this.2⟩

/-- Observation 15, the witness of review XRDF-10: the graph `ex:a rdf:reifies ex:b .` (valid
"1.1" data, where `rdf:reifies` is an ordinary IRI) RDFS-entails `ex:b rdf:type rdfs:Proposition .`
under RDF 1.2 (axiom `rdf:reifies rdfs:range rdfs:Proposition`).  Under RDF 1.1 RDFS it does not
(argued: no RDF 1.1 axiom or condition mentions either IRI; the RDF 1.1 half is not formalised
here). -/
theorem reifies_data_entails_proposition (env : DtEnv) (D : Iri → Prop) :
    RdfsEntails env D (Triple.single ⟨exI "a", .iri rdfReifies, exI "b"⟩)
      (Triple.single ⟨exI "b", .iri rdfType, .iri rdfsProposition⟩) :=
  reifies_object_proposition _ _ _ rfl

/-! ## 9 Consequences stated in the RDFS section -/

section Rdfs
variable {env : DtEnv} {D : Iri → Prop}

/-- Semantics 9: "Since I is an RDF interpretation, the first condition implies that
IP = ICEXT(I(rdf:Property))." -/
theorem RdfsInterp.IP_eq (I : RdfsInterp env D) (x : I.U) :
    I.IP x ↔ I.ICEXT (I.IS rdfProperty) x := I.rdf_prop x

/-- Semantics 9: "every recognized datatype can be treated as a class whose extension is the value
space of the datatype". -/
theorem RdfsInterp.datatype_class (I : RdfsInterp env D) (aaa : Iri) (h : D aaa) (x : I.U) :
    I.ICEXT (I.IS aaa) x ↔ I.toDInterp.ValueSpace aaa x := I.rdf_vs aaa h x

/-- Semantics 9: "... and every literal with that datatype either fails to denote, or denotes a
value in that class." -/
theorem RdfsInterp.literal_in_class (I : RdfsInterp env D) (l : Literal) (hwf : l.WellFormed env.lang)
    (hD : D l.dt) {u : I.U} (h : I.IL l = some u) : I.ICEXT (I.IS l.dt) u :=
  (I.rdf_vs l.dt hD u).2 (lit_in_valueSpace I.toRdfInterp l hwf hD h)

/-- Semantics 9: "When using RDFS semantics, the referents of all recognized datatype IRIs can be
considered to be in the class rdfs:Datatype." -/
theorem RdfsInterp.datatype_in_Datatype (I : RdfsInterp env D) (aaa : Iri) (h : D aaa) :
    I.ICEXT (I.IS rdfsDatatype) (I.IS aaa) := I.s_datatype aaa h

/-- Semantics 9.2: "all triples of the form `aaa rdf:type rdfs:Resource .` where aaa is an IRI,
are true in all RDFS interpretations" (entailed by the empty graph). -/
theorem rdfs_resource_valid (i : Iri) :
    RdfsEntails env D Graph.empty (Triple.single ⟨.iri i, .iri rdfType, .iri rdfsResource⟩) := by
  intro I ⟨A, hA, _⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  subst ht
  have hIR : I.IR (I.IS i) := (I.IS_mem i).elim id (fun h => I.toRdfInterp.ip_ir h)
  exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .iri, .iri, I.toRdfInterp.ip_type, (I.s_resource _).2 hIR⟩

/-! ### "Some rdfs-valid triples" (Section 9 table) -/

/-- A ground triple is RDFS-valid (recognizing D): true in every RDFS interpretation. -/
def RdfsValid (env : DtEnv) (D : Iri → Prop) (t : Triple) : Prop :=
  RdfsEntails env D Graph.empty (Triple.single t)

/-- The table "Some rdfs-valid triples" of Section 9, as written (24 rows). -/
def rdfsValidTable : List (String × String × String) :=
  [("rdfs:Resource", "rdf:type", "rdfs:Class"), ("rdfs:Class", "rdf:type", "rdfs:Class"),
   ("rdfs:Literal", "rdf:type", "rdfs:Class"), ("rdf:XMLLiteral", "rdf:type", "rdfs:Class"),
   ("rdf:HTML", "rdf:type", "rdfs:Class"), ("rdfs:Datatype", "rdf:type", "rdfs:Class"),
   ("rdf:Seq", "rdf:type", "rdfs:Class"), ("rdf:Bag", "rdf:type", "rdfs:Class"),
   ("rdf:Alt", "rdf:type", "rdfs:Class"), ("rdfs:Container", "rdf:type", "rdfs:Class"),
   ("rdf:List", "rdf:type", "rdfs:Class"), ("rdfs:ContainerMembershipProperty", "rdf:type", "rdfs:Class"),
   ("rdf:Property", "rdf:type", "rdfs:Class"), ("rdf:Statement", "rdf:type", "rdfs:Class"),
   ("rdfs:Proposition", "rdf:type", "rdfs:Class"), ("rdfs:domain", "rdf:type", "rdf:Property"),
   ("rdfs:range", "rdf:type", "rdf:Property"), ("rdfs:subPropertyOf", "rdf:type", "rdf:Property"),
   ("rdfs:subClassOf", "rdf:type", "rdf:Property"), ("rdfs:member", "rdf:type", "rdf:Property"),
   ("rdfs:seeAlso", "rdf:type", "rdf:Property"), ("rdfs:isDefinedBy", "rdf:type", "rdf:Property"),
   ("rdfs:comment", "rdf:type", "rdf:Property"), ("rdfs:label", "rdf:type", "rdf:Property")]

theorem rdfsAx {a : String × String × String} (h : a ∈ rdfsAxList) : rdfsAxioms (axTriple a) :=
  Or.inl ⟨a, h, rfl⟩

theorem curie_type : curie "rdf:type" = rdfType := by decide +kernel

/-- A fact of an RDFS axiom. -/
theorem RdfsInterp.ax (I : RdfsInterp env D) {a b c : String} (h : (a, b, c) ∈ rdfsAxList) :
    I.IEXT (I.IS (curie b)) (I.IS (curie a)) (I.IS (curie c)) :=
  (I.toSimpleInterp.sat_axiom I.s_axioms (rdfsAx h)).2

theorem valid_of_fact {X Y : String}
    (h : ∀ I : RdfsInterp env D, I.IEXT (I.IS rdfType) (I.IS (curie X)) (I.IS (curie Y))) :
    RdfsValid env D (axTriple (X, "rdf:type", Y)) := by
  intro I ⟨A, hA, _⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  subst ht
  show I.TrueUnder A ⟨.iri (curie X), .iri (curie "rdf:type"), .iri (curie Y)⟩
  rw [curie_type]
  exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .iri, .iri, I.toRdfInterp.ip_type, h I⟩

theorem mem_ax_range_class : ("rdfs:range", "rdfs:range", "rdfs:Class") ∈ rdfsAxList := by
  simp [rdfsAxList]
theorem mem_ax_domain_class : ("rdfs:domain", "rdfs:range", "rdfs:Class") ∈ rdfsAxList := by
  simp [rdfsAxList]
theorem mem_ax_domain_prop : ("rdfs:domain", "rdfs:domain", "rdf:Property") ∈ rdfsAxList := by
  simp [rdfsAxList]

/-- A class row from an axiom `P rdfs:range X`. -/
theorem classRow_range {P X : String} (h : (P, "rdfs:range", X) ∈ rdfsAxList) :
    RdfsValid env D (axTriple (X, "rdf:type", "rdfs:Class")) :=
  valid_of_fact fun I => by
    have e := I.s_range _ _ _ _ (I.ax mem_ax_range_class) (I.ax h)
    exact e

/-- A class row from an axiom `P rdfs:domain X`. -/
theorem classRow_domain {P X : String} (h : (P, "rdfs:domain", X) ∈ rdfsAxList) :
    RdfsValid env D (axTriple (X, "rdf:type", "rdfs:Class")) :=
  valid_of_fact fun I => by
    have e := I.s_range _ _ _ _ (I.ax mem_ax_domain_class) (I.ax h)
    exact e

/-- Class rows from an axiom `X rdfs:subClassOf Y`. -/
theorem classRow_subS {X Y : String} (h : (X, "rdfs:subClassOf", Y) ∈ rdfsAxList) :
    RdfsValid env D (axTriple (X, "rdf:type", "rdfs:Class")) :=
  valid_of_fact fun I => by
    have e := (I.s_sc_sub _ _ (I.ax h)).1
    exact e
theorem classRow_subO {X Y : String} (h : (X, "rdfs:subClassOf", Y) ∈ rdfsAxList) :
    RdfsValid env D (axTriple (Y, "rdf:type", "rdfs:Class")) :=
  valid_of_fact fun I => by
    have e := (I.s_sc_sub _ _ (I.ax h)).2.1
    exact e

/-- A property row from an axiom `P rdfs:domain Y`. -/
theorem propRow {P Y : String} (h : (P, "rdfs:domain", Y) ∈ rdfsAxList) :
    RdfsValid env D (axTriple (P, "rdf:type", "rdf:Property")) :=
  valid_of_fact fun I => by
    have e := I.s_domain _ _ _ _ (I.ax mem_ax_domain_prop) (I.ax h)
    exact e

/-- Section 9 table: the rows for rdf:XMLLiteral and rdf:HTML hold when the datatype IRI is
recognized (in D).  (When it is not, the rows need not hold: review finding NRDF-1, carried over
from RDF 1.1; Observation 16.) -/
theorem classRow_recognized {X : String} (hD : D (curie X)) :
    RdfsValid env D (axTriple (X, "rdf:type", "rdfs:Class")) :=
  valid_of_fact fun I => by
    have h1 := I.s_datatype _ hD
    have hsc : ("rdfs:Datatype", "rdfs:subClassOf", "rdfs:Class") ∈ rdfsAxList := by simp [rdfsAxList]
    have e := (I.s_sc_sub _ _ (I.ax hsc)).2.2 _ h1
    exact e

/-- Section 9 "Some rdfs-valid triples": every row of the table except the rdf:XMLLiteral and
rdf:HTML rows is true in every RDFS interpretation (whatever D is); those two rows are when the
datatype IRI is recognized. -/
theorem rdfsValidTable_sound (a : String × String × String) (ha : a ∈ rdfsValidTable)
    (hx : a.1 = "rdf:XMLLiteral" ∨ a.1 = "rdf:HTML" → D (curie a.1)) : RdfsValid env D (axTriple a) := by
  simp only [rdfsValidTable, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact classRow_domain (P := "rdf:type") (by simp [rdfsAxList])
  · exact classRow_range (P := "rdf:type") (by simp [rdfsAxList])
  · exact classRow_range (P := "rdfs:comment") (by simp [rdfsAxList])
  · exact classRow_recognized (hx (.inl rfl))
  · exact classRow_recognized (hx (.inr rfl))
  · exact classRow_subS (Y := "rdfs:Class") (by simp [rdfsAxList])
  · exact classRow_subS (Y := "rdfs:Container") (by simp [rdfsAxList])
  · exact classRow_subS (Y := "rdfs:Container") (by simp [rdfsAxList])
  · exact classRow_subS (Y := "rdfs:Container") (by simp [rdfsAxList])
  · exact classRow_subO (X := "rdf:Alt") (by simp [rdfsAxList])
  · exact classRow_domain (P := "rdf:first") (by simp [rdfsAxList])
  · exact classRow_subS (Y := "rdf:Property") (by simp [rdfsAxList])
  · exact classRow_domain (P := "rdfs:domain") (by simp [rdfsAxList])
  · exact classRow_domain (P := "rdf:subject") (by simp [rdfsAxList])
  · exact classRow_range (P := "rdf:reifies") (by simp [rdfsAxList])
  · exact propRow (Y := "rdf:Property") (by simp [rdfsAxList])
  · exact propRow (Y := "rdf:Property") (by simp [rdfsAxList])
  · exact propRow (Y := "rdf:Property") (by simp [rdfsAxList])
  · exact propRow (Y := "rdfs:Class") (by simp [rdfsAxList])
  · exact propRow (Y := "rdfs:Resource") (by simp [rdfsAxList])
  · exact propRow (Y := "rdfs:Resource") (by simp [rdfsAxList])
  · exact propRow (Y := "rdfs:Resource") (by simp [rdfsAxList])
  · exact propRow (Y := "rdfs:Resource") (by simp [rdfsAxList])
  · exact propRow (Y := "rdfs:Resource") (by simp [rdfsAxList])

/-! ### 9.2.1 worked examples -/

/-- Semantics 9.2.1, the rdfs14 example in full: `ex:a ex:b <<( ex:c ex:d <<(ex:e ex:f ex:g)>> )>> .`
RDFS entails `ex:a ex:b <<( ex:c ex:d _:b1 )>> .  ex:a ex:b _:b2 .  _:b1 rdf:type rdfs:Proposition .
_:b2 rdf:type rdfs:Proposition .` -/
theorem ex_rdfs14_full (S : Graph)
    (hS : S ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.tt (exI "e") (exI "f") (exI "g"))⟩) :
    RdfsEntails env D S (fun t =>
      t = ⟨exI "a", exI "b", .tt (exI "c") (exI "d") (.bnode ⟨1⟩)⟩ ∨
      t = ⟨exI "a", exI "b", .bnode ⟨2⟩⟩ ∨
      t = ⟨.bnode ⟨1⟩, .iri rdfType, .iri rdfsProposition⟩ ∨
      t = ⟨.bnode ⟨2⟩, .iri rdfType, .iri rdfsProposition⟩) := by
  intro I ⟨A, hA, h⟩
  obtain ⟨x, y, z, hx, hy, hz, hp, hext⟩ := h _ hS
  cases hz with
  | tt hc hd hw hxc hyd hw' =>
    rename_i xc yd w
    cases hw with
    | tt he hf hg hxe hyf hxg =>
      rename_i xe yf xg
      let A' := updA (updA A ⟨1⟩ (I.IT xe yf xg)) ⟨2⟩ (I.IT xc yd (I.IT xe yf xg))
      have hA1 : A' ⟨1⟩ = I.IT xe yf xg := by simp [A', updA]
      have hA2 : A' ⟨2⟩ = I.IT xc yd (I.IT xe yf xg) := by simp [A', updA]
      have hIR1 : I.IR (I.IT xe yf xg) := I.IT_mem _ _ _ hxe hyf hxg
      have hIR2 : I.IR (I.IT xc yd (I.IT xe yf xg)) := I.IT_mem _ _ _ hxc hyd hIR1
      refine ⟨A', ?_, fun t ht => ?_⟩
      · intro b
        simp only [A', updA]
        split
        · exact hIR2
        · split
          · exact hIR1
          · exact hA b
      have d1 : I.Den A' (.bnode ⟨1⟩) (I.IT xe yf xg) := hA1 ▸ .bnode
      have d2 : I.Den A' (.bnode ⟨2⟩) (I.IT xc yd (I.IT xe yf xg)) := hA2 ▸ .bnode
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨x, y, _, den_exI_any hx A', den_exI_any hy A',
          .tt (den_exI_any hc A') (den_exI_any hd A') d1 hxc hyd hIR1, hp, hext⟩
      · exact ⟨x, y, _, den_exI_any hx A', den_exI_any hy A', d2, hp, hext⟩
      · exact SimpleInterp.trueUnder_iri.2 ⟨_, _, d1, .iri, I.toRdfInterp.ip_type,
          I.s_prop xe xg yf hxe hyf hxg⟩
      · exact SimpleInterp.trueUnder_iri.2 ⟨_, _, d2, .iri, I.toRdfInterp.ip_type,
          I.s_prop xc (I.IT xe yf xg) yd hxc hyd hIR1⟩

/-- Semantics 9.2.1: "the following graph is RDFS unsatisfiable recognizing {xsd:integer,
xsd:boolean}: `ex:p rdfs:domain xsd:boolean .  ex:a rdf:type xsd:integer .  ex:a ex:p ex:c .`" -/
theorem ex_unsat_rdfs (I : RdfsInterp xEnv D_intBool) :
    ¬ I.toSimpleInterp.Satisfies (fun t => t = ⟨exI "p", .iri rdfsDomain, .iri xsdBoolean⟩ ∨
      t = ⟨exI "a", .iri rdfType, .iri xsdInteger⟩ ∨ t = ⟨exI "a", exI "p", exI "c"⟩) := by
  rintro ⟨A, _, h⟩
  obtain ⟨xp, zb, d1, e1, _, h1⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inl rfl))
  obtain ⟨xa, zi, d2, e2, _, h2⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inr (Or.inl rfl)))
  obtain ⟨xa', yp, xc, d3, d4, d5, _, h3⟩ := h _ (Or.inr (Or.inr rfl))
  cases e1; cases e2
  have := den_exI d1; subst this
  have := den_exI d2; subst this
  have := den_exI d3; subst this
  have := den_exI d4; subst this
  have hb := I.s_domain _ _ _ _ h1 h3
  obtain ⟨_, v1, hv1, e1⟩ := I.toDInterp.valueSpace_other xsdBoolean_ne1 xsdBoolean_ne2 xIdent_bool
    ((I.rdf_vs xsdBoolean (Or.inr (Or.inr rfl)) _).1 hb)
  obtain ⟨_, v2, hv2, e2⟩ := I.toDInterp.valueSpace_other xsdInteger_ne1 xsdInteger_ne2 xIdent_int
    ((I.rdf_vs xsdInteger (Or.inr (Or.inl rfl)) _).1 h2)
  have := I.emb_inj _ _ (e1.symm.trans e2)
  subst this
  obtain ⟨i, rfl⟩ := int_values hv2
  rcases bool_values hv1 with h | h <;> cases h

/-! ### Appendix A: the three examples of incompleteness of the RDF-syntax rules -/

/-- Appendix A, first example: `ex:a ex:p "string"^^xsd:string .  ex:b ex:q "string"^^xsd:string .`
RDF entails `ex:a ex:p _:b .  ex:b ex:q _:b .  _:b rdf:type xsd:string .` -/
theorem ex_appA_1 (env : DtEnv) :
    RdfEntails env rdfD
      (fun t => t = ⟨exI "a", exI "p", .lit (xLit "string" xsdString)⟩ ∨
        t = ⟨exI "b", exI "q", .lit (xLit "string" xsdString)⟩)
      (fun t => t = ⟨exI "a", exI "p", .bnode ⟨0⟩⟩ ∨ t = ⟨exI "b", exI "q", .bnode ⟨0⟩⟩ ∨
        t = ⟨.bnode ⟨0⟩, .iri rdfType, .iri xsdString⟩) := by
  intro I ⟨A, hA, h⟩
  obtain ⟨x1, y1, u, h11, h12, h13, hp1, he1⟩ := h _ (Or.inl rfl)
  obtain ⟨x2, y2, u', h21, h22, h23, hp2, he2⟩ := h _ (Or.inr rfl)
  have := SimpleInterp.den_unique h13 h23; subst this
  have hl : I.IL (xLit "string" xsdString) = some u := by cases h13; assumption
  have hD : rdfD xsdString := Or.inr (Or.inr rfl)
  have hvs := lit_in_valueSpace I (xLit "string" xsdString)
    (Literal.wellFormed_plain _ _ _ xsdString_ne1 xsdString_ne2) hD hl
  refine ⟨fun _ => u, fun _ => I.IL_mem _ _ hl, fun t ht => ?_⟩
  rcases ht with rfl | rfl | rfl
  · exact ⟨x1, y1, u, den_exI_any h11 _, den_exI_any h12 _, .bnode, hp1, he1⟩
  · exact ⟨x2, y2, u, den_exI_any h21 _, den_exI_any h22 _, .bnode, hp2, he2⟩
  · exact SimpleInterp.trueUnder_iri.2 ⟨u, _, .bnode, .iri, I.ip_type, (I.rdf_vs _ hD u).2 hvs⟩

/-- Appendix A, second example: `ex:a rdfs:subPropertyOf _:b .  _:b rdfs:domain ex:c .
ex:d ex:a ex:e .` RDFS entails `ex:d rdf:type ex:c .` -/
theorem ex_appA_2 :
    RdfsEntails env D
      (fun t => t = ⟨exI "a", .iri rdfsSubPropertyOf, .bnode ⟨0⟩⟩ ∨
        t = ⟨.bnode ⟨0⟩, .iri rdfsDomain, exI "c"⟩ ∨ t = ⟨exI "d", exI "a", exI "e"⟩)
      (Triple.single ⟨exI "d", .iri rdfType, exI "c"⟩) := by
  intro I ⟨A, hA, h⟩
  obtain ⟨xa, yb, d1, d2, _, e1⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inl rfl))
  obtain ⟨yb', xc, d3, d4, _, e2⟩ := SimpleInterp.trueUnder_iri.1 (h _ (Or.inr (Or.inl rfl)))
  obtain ⟨xd, xa', xe, d5, d6, d7, _, e3⟩ := h _ (Or.inr (Or.inr rfl))
  have := SimpleInterp.den_unique d2 d3; subst this
  have := SimpleInterp.den_unique d1 d6; subst this
  have e4 := (I.s_sp_sub _ _ e1).2.2 _ _ e3
  refine ⟨A, hA, fun t ht => ?_⟩
  subst ht
  exact SimpleInterp.trueUnder_iri.2 ⟨xd, xc, d5, d4, I.toRdfInterp.ip_type, I.s_domain _ _ _ _ e2 e4⟩

/-- Appendix A, third example: `ex:a ex:b ex:c .` RDFS entails `<<(ex:a ex:b ex:c)>> rdf:type
rdfs:Proposition .` -/
theorem ex_appA_3 :
    RdfsEntails env D (Triple.single ⟨exI "a", exI "b", exI "c"⟩)
      (Triple.single ⟨.tt (exI "a") (exI "b") (exI "c"), .iri rdfType, .iri rdfsProposition⟩) := by
  intro I ⟨A, hA, h⟩
  obtain ⟨x, y, z, hx, hy, hz, hp, he⟩ := h _ rfl
  obtain ⟨_, hxr, hzr⟩ := I.IEXT_prop _ _ _ he
  refine ⟨A, hA, fun t ht => ?_⟩
  subst ht
  exact SimpleInterp.trueUnder_iri.2 ⟨_, _, .tt hx hy hz hxr hp hzr, .iri, I.toRdfInterp.ip_type,
    I.s_prop x z y hxr hp hzr⟩

/-- Appendix A: "`"string"^^xsd:string rdf:type xsd:string .` by GrdfD1" in the generalized RDF
closure. -/
example (S E : Graph) (h : S ⟨exI "a", exI "p", .lit (xLit "string" xsdString)⟩) :
    GClosure false S E ⟨.lit (xLit "string" xsdString), .iri rdfType, .iri xsdString⟩ :=
  GClosure.grdfD1 (GClosure.src h)
    (Triple.Appears.obj (t := ⟨exI "a", exI "p", .lit (xLit "string" xsdString)⟩)) (Or.inr (Or.inr rfl))

/-- Appendix A: the second example derived with the rules: "ex:d _:b ex:e . by rdfs7",
"ex:d rdf:type ex:c . by rdfs2". -/
example (E : Graph) :
    GClosure true (fun t => t = ⟨exI "a", .iri rdfsSubPropertyOf, .bnode ⟨0⟩⟩ ∨
        t = ⟨.bnode ⟨0⟩, .iri rdfsDomain, exI "c"⟩ ∨ t = ⟨exI "d", exI "a", exI "e"⟩) E
      ⟨exI "d", .iri rdfType, exI "c"⟩ :=
  GClosure.rdfs2 rfl (GClosure.src (Or.inr (Or.inl rfl)))
    (GClosure.rdfs7 rfl (GClosure.src (Or.inl rfl)) (GClosure.src (Or.inr (Or.inr rfl))))

end Rdfs

/-! ## Appendix A: the RDFS form of the completeness statement -/

/-- Appendix A: "If S is RDF consistent (RDFS consistent), then S RDF entails (RDFS entails) E just
when the generalized RDF (RDFS) closure of S towards E simply entails E" -- RDFS case.  The
document says "If these rules are complete, they would give rise to" this: a conditional claim,
STATED, NOT PROVED. -/
def RdfsCompletenessConjecture (env : DtEnv) : Prop :=
  ∀ S E : Graph, (∃ I : RdfsInterp env rdfD, I.toSimpleInterp.Satisfies S) →
    (RdfsEntails env rdfD S E ↔ GClosure.Entails true S E)

/-! ## 10 RDF dataset merge, with step 1 -/

/-- Semantics 10, "Definition of RDF dataset merge", all four steps: step 1 "Standardize apart any
blank nodes that are shared between the datasets, to be unique in each dataset" replaces each
dataset by a dataset-isomorphic copy (Concepts 4.1) such that the copies are standardized apart;
steps 2-4 are `datasetMerge`. -/
def IsDatasetMerge (Ds : List Dataset) (R : Dataset) : Prop :=
  ∃ Ds' : List Dataset, ∃ hl : Ds'.length = Ds.length,
    (∀ i (h : i < Ds.length), Dataset.Isomorphic Ds[i] (Ds'[i]'(hl ▸ h))) ∧
    StandardizedApart Ds' ∧ R = datasetMerge Ds'

/-- Datasets that are already standardized apart are merged without renaming (dataset
isomorphism is reflexive). -/
theorem Dataset.isomorphic_refl (D : Dataset) : D.Isomorphic D :=
  ⟨fun t => t, IsoTermMap.id, fun _ _ => Iff.rfl, fun _ g h => ⟨g, h, fun _ _ => Iff.rfl⟩⟩

theorem isDatasetMerge_of_apart (Ds : List Dataset) (h : StandardizedApart Ds) :
    IsDatasetMerge Ds (datasetMerge Ds) :=
  ⟨Ds, rfl, fun _ _ => Dataset.isomorphic_refl _, h, rfl⟩

/-! ## 4.1 Union and merge (second correction pass, December 2026) -/

/-- The blank-node renaming used by `Graph.rename`, as an instance mapping. -/
def renameMap (f : BNode → BNode) : BNode → Option Term := fun b => some (.bnode (f b))

theorem Term.Occurs.rename {b : BNode} {x : Term} (f : BNode → BNode)
    (h : Term.Occurs (.bnode b) x) : Term.Occurs (.bnode (f b)) (x.inst (renameMap f)) := by
  induction h with
  | refl => exact .refl _
  | subS _ ih => exact .subS ih
  | subP _ ih => exact .subP ih
  | subO _ ih => exact .subO ih

/-- An instance mapping that fixes every blank node occurring in `t` leaves `t` unchanged. -/
theorem Term.inst_eq_self (M : BNode → Option Term) :
    ∀ t : Term, (∀ b, Term.Occurs (.bnode b) t → M b = some (.bnode b)) → t.inst M = t
  | .iri _, _ => rfl
  | .lit _, _ => rfl
  | .bnode b, h => by simp [Term.inst, h b (.refl _)]
  | .tt s p o, h => by
    simp only [Term.inst]
    rw [Term.inst_eq_self M s (fun b hb => h b (.subS hb)),
      Term.inst_eq_self M p (fun b hb => h b (.subP hb)),
      Term.inst_eq_self M o (fun b hb => h b (.subO hb))]

theorem Graph.rename_id (G : Graph) : G.rename (fun b => b) = G := by
  funext t
  apply propext
  constructor
  · rintro ⟨t0, h0, rfl⟩
    have e : ∀ x : Term, x.inst (fun b => some (.bnode b)) = x :=
      fun x => Term.inst_eq_self _ x (fun _ _ => rfl)
    simpa [Triple.inst, e] using h0
  · intro h
    refine ⟨t, h, ?_⟩
    have e : ∀ x : Term, x.inst (fun b => some (.bnode b)) = x :=
      fun x => Term.inst_eq_self _ x (fun _ _ => rfl)
    simp [Triple.inst, e]

/-- Semantics 4.1: "If graphs have no blank nodes in common, then their merge and union are
identical": the union of two graphs without a common blank node is a merge of them. -/
theorem Graph.union_isMerge {G H : Graph} (h : ∀ b, ¬ (G.HasBNode b ∧ H.HasBNode b)) :
    Graph.IsMerge G H (G.union H) :=
  ⟨fun b => b, fun b => b, fun _ _ e => e, fun _ _ e => e,
    by rw [Graph.rename_id, Graph.rename_id]; exact h,
    by rw [Graph.rename_id, Graph.rename_id]⟩

theorem Term.occurs_basic {x y : Term} (h : Term.Occurs x y) (hy : y.IsBasic = true) : x = y := by
  cases h with
  | refl => rfl
  | _ => simp [Term.IsBasic] at hy

theorem Term.isBasic_of_isIri {t : Term} (h : t.isIri = true) : t.IsBasic = true := by
  cases t <;> simp_all [Term.isIri, Term.IsBasic]

/-- In an RDF triple every blank node that occurs (at any depth) appears (Concepts 3.2). -/
theorem Triple.IsRdf.appears_of_occurs {t : Triple} (ht : t.IsRdf) {b : BNode}
    (h : Term.Occurs (.bnode b) t.s ∨ Term.Occurs (.bnode b) t.p ∨ Term.Occurs (.bnode b) t.o) :
    t.Appears (.bnode b) := by
  induction ht with
  | basic hs hp ho =>
    rcases h with h | h | h
    · rw [Term.occurs_basic h (Term.isBasic_of_iriOrBnode hs)]; exact .subj
    · dsimp only at h
      have e := Term.occurs_basic h (Term.isBasic_of_isIri hp)
      subst e; simp [Term.isIri] at hp
    · rw [Term.occurs_basic h ho]; exact .obj
  | nested hs hp _ ih =>
    rcases h with h | h | h
    · rw [Term.occurs_basic h (Term.isBasic_of_iriOrBnode hs)]; exact .subj
    · dsimp only at h
      have e := Term.occurs_basic h (Term.isBasic_of_isIri hp)
      subst e; simp [Term.isIri] at hp
    · cases h with
      | subS h => exact .nested (ih (.inl h))
      | subP h => exact .nested (ih (.inr (.inl h)))
      | subO h => exact .nested (ih (.inr (.inr h)))

/-- Renaming blank nodes keeps RDF triples RDF triples. -/
theorem Triple.IsRdf.rename {t : Triple} (ht : t.IsRdf) (f : BNode → BNode) :
    (t.inst (renameMap f)).IsRdf := by
  induction ht with
  | basic hs hp ho =>
    rename_i s p o
    refine .basic ?_ ?_ ?_
    · cases s <;> simp_all [Term.inst, Term.isIriOrBnode, renameMap]
    · cases p <;> simp_all [Term.inst, Term.isIri]
    · cases o <;> simp_all [Term.inst, Term.IsBasic, renameMap]
  | nested hs hp _ ih =>
    rename_i s p a b c _
    refine .nested ?_ ?_ ih
    · cases s <;> simp_all [Term.inst, Term.isIriOrBnode, renameMap]
    · cases p <;> simp_all [Term.inst, Term.isIri]

theorem Graph.IsRdf.hasBNode_of_occ {G : Graph} (hG : G.IsRdf) {b : BNode}
    (h : G.Occ (.bnode b)) : G.HasBNode b := by
  obtain ⟨t, ht, ho⟩ := h
  exact ⟨t, ht, (hG t ht).appears_of_occurs ho⟩

theorem Graph.IsRdf.rename {G : Graph} (hG : G.IsRdf) (f : BNode → BNode) :
    (G.rename f).IsRdf := by
  rintro _ ⟨t, ht, rfl⟩
  exact (hG t ht).rename f

theorem Graph.occ_rename {G : Graph} {t : Triple} (ht : G t) (f : BNode → BNode) {b : BNode}
    (h : Term.Occurs (.bnode b) t.s ∨ Term.Occurs (.bnode b) t.p ∨ Term.Occurs (.bnode b) t.o) :
    (G.rename f).Occ (.bnode (f b)) :=
  ⟨t.inst (renameMap f), ⟨t, ht, rfl⟩, by
    rcases h with h | h | h
    · exact .inl (Term.Occurs.rename f h)
    · exact .inr (.inl (Term.Occurs.rename f h))
    · exact .inr (.inr (Term.Occurs.rename f h))⟩

/-- Semantics 4.1: "The union is always an instance of the merge."  Proved for RDF graphs (the
standardizing apart of `Graph.IsMerge` is stated with "appears", which for RDF graphs covers every
blank node, `Triple.IsRdf.appears_of_occurs`). -/
theorem Graph.union_instance_merge {G H M : Graph} (hG : G.IsRdf) (hH : H.IsRdf)
    (hM : Graph.IsMerge G H M) : (G.union H).IsInstance M := by
  classical
  obtain ⟨f, g, hf, hg, hd, rfl⟩ := hM
  let N : BNode → Option Term := fun b' =>
    if h1 : ∃ b, f b = b' ∧ (G.rename f).HasBNode b' then some (.bnode (Classical.choose h1))
    else if h2 : ∃ c, g c = b' then some (.bnode (Classical.choose h2)) else none
  have NG : ∀ b, (G.rename f).HasBNode (f b) → N (f b) = some (.bnode b) := by
    intro b hb
    have h1 : ∃ b0, f b0 = f b ∧ (G.rename f).HasBNode (f b) := ⟨b, rfl, hb⟩
    simp only [N, dif_pos h1]
    exact congrArg (fun x => some (Term.bnode x)) (hf (Classical.choose_spec h1).1)
  have NH : ∀ c, (H.rename g).HasBNode (g c) → N (g c) = some (.bnode c) := by
    intro c hc
    have h1 : ¬ ∃ b0, f b0 = g c ∧ (G.rename f).HasBNode (g c) :=
      fun ⟨_, _, hb⟩ => hd (g c) ⟨hb, hc⟩
    have h2 : ∃ c0, g c0 = g c := ⟨c, rfl⟩
    simp only [N, dif_neg h1, dif_pos h2]
    exact congrArg (fun x => some (Term.bnode x)) (hg (Classical.choose_spec h2))
  have backG : ∀ t, G t → (t.inst (renameMap f)).inst N = t := by
    intro t ht
    have key : ∀ x : Term, (x = t.s ∨ x = t.p ∨ x = t.o) → (x.inst (renameMap f)).inst N = x := by
      intro x hx
      rw [Term.inst_comp]
      apply Term.inst_eq_self
      intro b hb
      have ho : Term.Occurs (.bnode b) t.s ∨ Term.Occurs (.bnode b) t.p ∨
          Term.Occurs (.bnode b) t.o := by
        rcases hx with rfl | rfl | rfl
        · exact .inl hb
        · exact .inr (.inl hb)
        · exact .inr (.inr hb)
      have := NG b ((hG.rename f).hasBNode_of_occ (Graph.occ_rename ht f ho))
      simp [instComp, renameMap, Term.inst, this]
    obtain ⟨s, p, o⟩ := t
    simp only [Triple.inst, key s (.inl rfl), key p (.inr (.inl rfl)), key o (.inr (.inr rfl))]
  have backH : ∀ t, H t → (t.inst (renameMap g)).inst N = t := by
    intro t ht
    have key : ∀ x : Term, (x = t.s ∨ x = t.p ∨ x = t.o) → (x.inst (renameMap g)).inst N = x := by
      intro x hx
      rw [Term.inst_comp]
      apply Term.inst_eq_self
      intro b hb
      have ho : Term.Occurs (.bnode b) t.s ∨ Term.Occurs (.bnode b) t.p ∨
          Term.Occurs (.bnode b) t.o := by
        rcases hx with rfl | rfl | rfl
        · exact .inl hb
        · exact .inr (.inl hb)
        · exact .inr (.inr hb)
      have := NH b ((hH.rename g).hasBNode_of_occ (Graph.occ_rename ht g ho))
      simp [instComp, renameMap, Term.inst, this]
    obtain ⟨s, p, o⟩ := t
    simp only [Triple.inst, key s (.inl rfl), key p (.inr (.inl rfl)), key o (.inr (.inr rfl))]
  refine ⟨N, ?_⟩
  funext t
  apply propext
  constructor
  · rintro (h | h)
    · exact ⟨t.inst (renameMap f), .inl ⟨t, h, rfl⟩, backG t h⟩
    · exact ⟨t.inst (renameMap g), .inr ⟨t, h, rfl⟩, backH t h⟩
  · rintro ⟨_, (⟨t0, h0, rfl⟩ | ⟨t0, h0, rfl⟩), rfl⟩
    · exact (congrArg (G.union H) (backG t0 h0)).mpr (.inl h0)
    · exact (congrArg (G.union H) (backH t0 h0)).mpr (.inr h0)

end Owl2Verify.SemWeb.Full.Rdf12
