import Owl2Verify.SemWeb.Full.RdfMisc.Semantics

/-!
  Owl2Verify.SemWeb.Full.RdfMisc.DatasetModels

  Support for checking the examples of "RDF 1.1: On Semantics of RDF Datasets": the
  vocabulary IRIs of the examples (Section 3 prefix table), a concrete entailment regime for
  the RDFS examples, and small interpretations used as counter-models.

  Modelling notes.
  * `rdfsIntRegime` is NOT full RDFS: it is the part of the RDFS semantic conditions (RDF 1.1
    Semantics 9.1) that the examples of the note use, with `xsd:integer` and `xsd:string` as
    recognised datatypes: `rdf:type`, `rdfs:subClassOf` and `rdfs:range` are properties; the
    subClassOf and range conditions; the class extension of `xsd:integer` is its value space;
    `xsd:string` and `xsd:integer` literals denote their values; integers and strings are
    distinct literal values.  The examples' entailments only use these conditions, and the
    counter-models satisfy them, so each verdict checked here is the verdict for this regime.
  * `factI F` interprets every IRI as itself and a property as the set of facts `F` (plus
    the integers as instances of `xsd:integer`).  `RdfsOk F` is a decidable test under which
    `factI F` is an `rdfsIntRegime`-interpretation.
-/

namespace Owl2Verify.SemWeb.Full.RdfMisc

/-! ## Prefixes of Section 3 -/

/-- `ex:` = `http://example.org/voc#`. -/
def ex (n : String) : String := "http://example.org/voc#" ++ n
def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def rdfsSubClassOf : String := "http://www.w3.org/2000/01/rdf-schema#subClassOf"
def rdfsRange : String := "http://www.w3.org/2000/01/rdf-schema#range"
def xsdInteger : String := "http://www.w3.org/2001/XMLSchema#integer"
def xsdString : String := "http://www.w3.org/2001/XMLSchema#string"
def xsdDate : String := "http://www.w3.org/2001/XMLSchema#date"
def xsdGYear : String := "http://www.w3.org/2001/XMLSchema#gYear"

/-- An `ex:` IRI as a term. -/
abbrev exN (n : String) : Term := .iri (ex n)

/-- A ground graph of IRI triples. -/
def gr (l : List (String × String × String)) : Graph :=
  l.map fun x => ⟨.iri x.1, .iri x.2.1, .iri x.2.2⟩

/-- A simple literal (`xsd:string`). -/
def strLit (s : String) : Term := .lit ⟨s, xsdString, none⟩

/-! ## Reading off truth of ground triples -/

theorem tripleTrue_iri (I : Interp) (A : Nat → I.U) (a b c : String) :
    tripleTrue I A ⟨.iri a, .iri b, .iri c⟩ ↔ I.IP (I.IS b) ∧ I.IEXT (I.IS b) (I.IS a) (I.IS c) := by
  simp [tripleTrue, den]

theorem tripleTrue_lit (I : Interp) (A : Nat → I.U) (a b : String) (l : Lit) :
    tripleTrue I A ⟨.iri a, .iri b, .lit l⟩ ↔
      ∃ v, I.IL l = some v ∧ I.IP (I.IS b) ∧ I.IEXT (I.IS b) (I.IS a) v := by
  simp only [tripleTrue, den, Option.some.injEq]
  constructor
  · rintro ⟨s, p, o, rfl, rfl, ho, h1, h2⟩
    exact ⟨o, ho, h1, h2⟩
  · rintro ⟨v, hv, h1, h2⟩
    exact ⟨_, _, v, rfl, rfl, hv, h1, h2⟩

theorem graphTrue_gr (I : Interp) (l : List (String × String × String)) :
    graphTrue I (gr l) ↔ ∀ x ∈ l, I.IP (I.IS x.2.1) ∧ I.IEXT (I.IS x.2.1) (I.IS x.1) (I.IS x.2.2) := by
  constructor
  · rintro ⟨A, h⟩ x hx
    exact (tripleTrue_iri I A.1 _ _ _).1 (h _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  · intro h
    obtain ⟨u, hu⟩ := I.ne
    refine ⟨⟨fun _ => u, fun _ => hu⟩, fun t ht => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact (tripleTrue_iri I _ _ _ _).2 (h x hx)

/-! ## The RDFS fragment used by the examples -/

/-- Class extension: `ICEXT(c) = { x | (x,c) ∈ IEXT(I(rdf:type)) }`. -/
def ICEXT (I : Interp) (x c : I.U) : Prop := I.IEXT (I.IS rdfType) x c

/-- Digits to a natural number (`none` on a non-digit). -/
def digitsVal : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc => if c.isDigit then digitsVal cs (acc * 10 + (c.toNat - 48)) else none

/-- The lexical space of `xsd:integer`, `[\-+]?[0-9]+`, and its lexical-to-value map. -/
def parseIntLex (s : String) : Option Int :=
  match s.toList with
  | [] => none
  | ['-'] => none
  | ['+'] => none
  | '-' :: cs => (digitsVal cs 0).map (fun n => -(n : Int))
  | '+' :: cs => (digitsVal cs 0).map (fun n => (n : Int))
  | cs => (digitsVal cs 0).map (fun n => (n : Int))

/-- The RDFS semantic conditions used by the examples, with recognised datatypes
    `xsd:integer` and `xsd:string` (see the module notes: a fragment of RDFS). -/
def rdfsIntRegime : Regime := ⟨fun I =>
  I.IP (I.IS rdfType) ∧ I.IP (I.IS rdfsSubClassOf) ∧ I.IP (I.IS rdfsRange) ∧
  (∀ c d, I.IEXT (I.IS rdfsSubClassOf) c d → ∀ x, ICEXT I x c → ICEXT I x d) ∧
  (∀ p c, I.IEXT (I.IS rdfsRange) p c → ∀ x y, I.IEXT p x y → ICEXT I y c) ∧
  ∃ (vi : Int → I.U) (vs : String → I.U),
    (∀ n s, vi n ≠ vs s) ∧ (∀ n, I.LV (vi n)) ∧ (∀ s, I.LV (vs s)) ∧
    (∀ x, ICEXT I x (I.IS xsdInteger) ↔ ∃ n, x = vi n) ∧
    (∀ s, I.IL ⟨s, xsdString, none⟩ = some (vs s)) ∧
    (∀ s, I.IL ⟨s, xsdInteger, none⟩ = (parseIntLex s).map vi)⟩

/-- The subclass entailment used by Examples 15-16 and 22-23: `{x type c . c subClassOf d}`
    RDFS-entails `{x type d}`. -/
theorem rdfsInt_sc (x c d : String) :
    rdfsIntRegime.Entails (gr [(x, rdfType, c), (c, rdfsSubClassOf, d)]) (gr [(x, rdfType, d)]) := by
  intro I hI h
  rw [graphTrue_gr] at h ⊢
  have h1 := h _ (List.mem_cons_self ..)
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  intro y hy
  rw [List.mem_singleton.1 hy]
  exact ⟨hI.1, hI.2.2.2.1 _ _ h2.2 _ h1.2⟩

/-- Same, with the two triples in the other order (Example 15). -/
theorem rdfsInt_sc' (x c d : String) :
    rdfsIntRegime.Entails (gr [(c, rdfsSubClassOf, d), (x, rdfType, c)]) (gr [(x, rdfType, d)]) := by
  refine rdfsIntRegime.entails_trans ?_ (rdfsInt_sc x c d)
  intro I _ h
  rw [graphTrue_gr] at h ⊢
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hy
  · exact h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rw [List.mem_singleton.1 hy]; exact h _ (List.mem_cons_self ..)

/-! ## Counter-model carrier -/

/-- Elements of the counter-models: IRIs as themselves, integers, strings, other literal
    values, and quoted named-graph pairs (name and set of triples). -/
inductive MU where
  | iri (s : String)
  | int (z : Int)
  | str (s : String)
  | lv (l : Lit)
  | q (n : Term) (P : Triple → Prop)

/-- Literal values among `MU`. -/
def MU.isLV : MU → Prop
  | .int _ => True
  | .str _ => True
  | .lv _ => True
  | _ => False

/-- The fact interpretation: IRIs denote themselves unless `nm` says otherwise, a property
    extension is the list of facts `F`, integers are instances of `xsd:integer`. -/
def factInterp (F : List (String × String × String)) (nm : String → Option MU) : Interp where
  U := MU
  IR := fun _ => True
  IP := fun _ => True
  IEXT p x y := (∃ a b c, (a, b, c) ∈ F ∧ p = .iri b ∧ x = .iri a ∧ y = .iri c) ∨
    (p = .iri rdfType ∧ y = .iri xsdInteger ∧ ∃ n, x = .int n)
  IS s := (nm s).getD (.iri s)
  IL l := if l.lang = none ∧ l.dt = xsdString then some (.str l.lex)
    else if l.lang = none ∧ l.dt = xsdInteger then (parseIntLex l.lex).map .int
    else some (.lv l)
  LV := MU.isLV
  ne := ⟨.iri "", trivial⟩
  il_ir := fun _ _ _ => trivial
  iext_ir := fun _ _ _ _ => ⟨trivial, trivial⟩

/-- The fact interpretation with every IRI denoting itself. -/
abbrev factI (F : List (String × String × String)) : Interp := factInterp F (fun _ => none)

/-- The property extensions of a fact interpretation, unfolded. -/
def factExt (F : List (String × String × String)) (p x y : MU) : Prop :=
  (∃ a b c, (a, b, c) ∈ F ∧ p = .iri b ∧ x = .iri a ∧ y = .iri c) ∨
    (p = .iri rdfType ∧ y = .iri xsdInteger ∧ ∃ n, x = .int n)

theorem factI_iext (F : List (String × String × String)) (a b c : String) :
    (factI F).IEXT ((factI F).IS b) ((factI F).IS a) ((factI F).IS c) ↔ (a, b, c) ∈ F := by
  change factExt F (.iri b) (.iri a) (.iri c) ↔ _
  unfold factExt
  constructor
  · rintro (⟨a', b', c', h, h1, h2, h3⟩ | ⟨_, _, n, h⟩)
    · cases h1; cases h2; cases h3; exact h
    · cases h
  · intro h; exact Or.inl ⟨a, b, c, h, rfl, rfl, rfl⟩

/-- Truth of a ground graph in a fact interpretation: all its triples are facts. -/
theorem factI_gr (F l : List (String × String × String)) :
    graphTrue (factI F) (gr l) ↔ ∀ x ∈ l, x ∈ F := by
  rw [graphTrue_gr]
  constructor
  · intro h x hx; exact (factI_iext F _ _ _).1 (h x hx).2
  · intro h x hx; exact ⟨trivial, (factI_iext F _ _ _).2 (h x hx)⟩

/-- A decidable sufficient condition for `factI F` to be an `rdfsIntRegime`-interpretation:
    no range facts, no subclass facts about `xsd:integer`, no explicit `xsd:integer`
    instances, and the facts closed under the subclass rule. -/
def RdfsOk (F : List (String × String × String)) : Prop :=
  (∀ f ∈ F, f.2.1 ≠ rdfsRange) ∧
  (∀ f ∈ F, f.2.1 = rdfsSubClassOf → f.1 ≠ xsdInteger) ∧
  (∀ f ∈ F, f.2.1 = rdfType → f.2.2 ≠ xsdInteger) ∧
  (∀ f ∈ F, f.2.1 = rdfsSubClassOf → ∀ g ∈ F, g.2.1 = rdfType → g.2.2 = f.1 →
    (g.1, rdfType, f.2.2) ∈ F)

instance (F : List (String × String × String)) : Decidable (RdfsOk F) := by
  unfold RdfsOk; exact inferInstance

theorem rdfType_ne_sc : rdfType ≠ rdfsSubClassOf := by decide
theorem rdfType_ne_range : rdfType ≠ rdfsRange := by decide

/-- `factI F` is an `rdfsIntRegime`-interpretation when `RdfsOk F`. -/
theorem factI_rdfsInt (F : List (String × String × String)) (hF : RdfsOk F) :
    rdfsIntRegime.isInterp (factI F) := by
  obtain ⟨hr, hsi, hti, hcl⟩ := hF
  refine ⟨trivial, trivial, trivial, ?_, ?_, MU.int, MU.str, ?_, fun _ => trivial,
    fun _ => trivial, ?_, ?_, ?_⟩
  · intro c d hcd x hx
    change factExt F (.iri rdfsSubClassOf) c d at hcd
    change factExt F (.iri rdfType) x c at hx
    change factExt F (.iri rdfType) x d
    rcases hcd with ⟨a, b, c', hf, hb, rfl, rfl⟩ | ⟨hb, _⟩
    · cases hb
      rcases hx with ⟨a2, b2, c2, hf2, hb2, rfl, hc2⟩ | ⟨_, hc2, n, rfl⟩
      · cases hb2; cases hc2
        exact Or.inl ⟨a2, _, c', hcl _ hf rfl _ hf2 rfl rfl, rfl, rfl, rfl⟩
      · cases hc2
        exact absurd rfl (hsi _ hf rfl)
    · exact absurd (MU.iri.inj hb) (fun h => rdfType_ne_sc h.symm)
  · intro p c hpc x y _
    change factExt F (.iri rdfsRange) p c at hpc
    rcases hpc with ⟨a, b, c', hf, hb, _, _⟩ | ⟨hb, _⟩
    · cases hb; exact absurd rfl (hr _ hf)
    · exact absurd (MU.iri.inj hb) (fun h => rdfType_ne_range h.symm)
  · intro n s h; cases h
  · intro x
    change factExt F (.iri rdfType) x (.iri xsdInteger) ↔ ∃ n, x = MU.int n
    constructor
    · rintro (⟨a, b, c, hf, hb, rfl, hc⟩ | ⟨_, _, n, rfl⟩)
      · cases hb; cases hc; exact absurd rfl (hti _ hf rfl)
      · exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩; exact Or.inr ⟨rfl, rfl, n, rfl⟩
  · intro s
    show (if (none : Option String) = none ∧ xsdString = xsdString then some (MU.str s)
      else if (none : Option String) = none ∧ xsdString = xsdInteger then
        (parseIntLex s).map MU.int else some (MU.lv ⟨s, xsdString, none⟩)) = some (MU.str s)
    simp
  · intro s
    have : xsdInteger ≠ xsdString := by decide
    show (if (none : Option String) = none ∧ xsdInteger = xsdString then some (MU.str s)
      else if (none : Option String) = none ∧ xsdInteger = xsdInteger then
        (parseIntLex s).map MU.int else some (MU.lv ⟨s, xsdInteger, none⟩)) =
      (parseIntLex s).map MU.int
    simp [this]

/-! ## Pair models (3.3) -/

/-- The quotation of a named-graph pair in `MU`. -/
def quoteMU (p : NamedGraph) : MU := .q p.1 (fun t => t ∈ p.2)

/-- Names interpreted as quoted pairs: IRI `u` listed with graph `g` denotes `(u, g)`. -/
def pairNames (names : List (String × Graph)) (s : String) : Option MU :=
  (names.find? (fun x => x.1 == s)).map (fun x => quoteMU (.iri x.1, x.2))

/-- A 3.3 dataset-interpretation over the fact interpretation. -/
def pairModel (E : Regime) (F : List (String × String × String)) (names : List (String × Graph))
    (hE : E.isInterp (factInterp F (pairNames names))) : PairInterp E where
  I := factInterp F (pairNames names)
  isE := hE
  quote := quoteMU
  quote_inj p q h := by
    simp only [quoteMU] at h
    injection h with h1 h2
    exact ⟨h1, fun t => Iff.of_eq (congrFun h2 t)⟩
  quote_set p q h1 h2 := by
    simp only [quoteMU]
    rw [h1]
    congr 1
    funext t
    exact propext (h2 t)
  quote_ir _ := trivial
  quote_not_lv _ h := h

theorem pairNames_vocab (names : List (String × Graph)) (s : String)
    (h : ∀ x ∈ names, x.1 ≠ s) : pairNames names s = none := by
  unfold pairNames
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx
  simpa using h x hx

/-- With no name of `names` among the RDFS vocabulary, the pair model over `factI` facts is an
    `rdfsIntRegime`-interpretation. -/
theorem pairNames_rdfsInt (F : List (String × String × String)) (names : List (String × Graph))
    (hF : RdfsOk F) (hv : ∀ x ∈ names, x.1 ≠ rdfType ∧ x.1 ≠ rdfsSubClassOf ∧ x.1 ≠ rdfsRange ∧
      x.1 ≠ xsdInteger) :
    rdfsIntRegime.isInterp (factInterp F (pairNames names)) := by
  have e1 := pairNames_vocab names rdfType (fun x hx => (hv x hx).1)
  have e2 := pairNames_vocab names rdfsSubClassOf (fun x hx => (hv x hx).2.1)
  have e3 := pairNames_vocab names rdfsRange (fun x hx => (hv x hx).2.2.1)
  have e4 := pairNames_vocab names xsdInteger (fun x hx => (hv x hx).2.2.2)
  have h := factI_rdfsInt F hF
  -- the regime only mentions the four vocabulary IRIs through `IS`, and the IEXT, IL, LV
  -- fields are those of `factI F`
  simp only [rdfsIntRegime, ICEXT] at h ⊢
  simp only [factInterp, e1, e2, e3, e4] at h ⊢
  exact h

/-! ## The all-true interpretation -/

/-- One element; every triple true. -/
def allTrueI : Interp where
  U := Unit
  IR := fun _ => True
  IP := fun _ => True
  IEXT := fun _ _ _ => True
  IS := fun _ => ()
  IL := fun _ => some ()
  LV := fun _ => True
  ne := ⟨(), trivial⟩
  il_ir := fun _ _ _ => trivial
  iext_ir := fun _ _ _ _ => ⟨trivial, trivial⟩

theorem den_allTrueI (A : Nat → Unit) (x : Term) : den allTrueI A x = some () := by
  cases x <;> rfl

theorem allTrueI_graph (A : Nat → Unit) (g : Graph) : graphTrueA allTrueI A g :=
  fun _ _ => ⟨(), (), (), den_allTrueI _ _, den_allTrueI _ _, den_allTrueI _ _, trivial, trivial⟩

end Owl2Verify.SemWeb.Full.RdfMisc
