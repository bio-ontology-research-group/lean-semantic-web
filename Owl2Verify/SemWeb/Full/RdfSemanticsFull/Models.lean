import Owl2Verify.SemWeb.Full.RdfSemanticsFull.Interp

/-!
  Owl2Verify.SemWeb.Full.RdfSemanticsFull.Models

  RDF 1.1 Semantics, part 5 of 6: validation.  An example datatype theory (xsd:string,
  rdf:langString and simplified xsd:integer, xsd:decimal, xsd:boolean), the document's own
  examples from Sections 7, 7.2.1, 8.1.1, 9.2.1 checked against the definitions, one RDF
  interpretation and one RDFS interpretation built explicitly, and the consequences:
  * the monotonicity sentences of Sections 7.2 and 9.2 are reversed (earlier audit RS-5);
  * two entries of the table "Some rdfs-valid triples" (rdf:XMLLiteral, rdf:HTML) are not
    valid in RDFS interpretations that do not recognize these datatypes.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace Owl2Verify.SemWeb.Full.RdfSemanticsFull

/-! ## An example datatype theory -/

/-- Literal values of the example theory: strings, language-tagged pairs, decimal numbers
    `m / 10^k` in lowest terms, booleans. -/
inductive XVal where
  | str (s : String)
  | lang (s t : String)
  | num (m k : Nat)
  | bool (b : Bool)
  deriving DecidableEq

def digitVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Value of a non-empty digit string. -/
def digitsVal? : List Char → Option Nat
  | [] => none
  | cs => cs.foldl (fun acc c => acc.bind fun a => (digitVal? c).map fun d => 10 * a + d) (some 0)

def splitDot : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | '.' :: r => ([], some r)
  | c :: r => let p := splitDot r; (c :: p.1, p.2)

/-- Simplified xsd:integer lexical map: unsigned digit strings only. -/
def parseInteger (s : String) : Option XVal := (digitsVal? s.toList).map (XVal.num · 0)

/-- Simplified xsd:decimal lexical map: `d+` or `d+.d*`, normalised by dropping trailing
    zeros of the fraction (so "25.0" and "25" have the same value). -/
def parseDecimal (s : String) : Option XVal :=
  match splitDot s.toList with
  | (ip, none) => (digitsVal? ip).map (XVal.num · 0)
  | (ip, some fp) =>
    let fp' := (fp.reverse.dropWhile (· = '0')).reverse
    match digitsVal? ip, (if fp'.isEmpty then some 0 else digitsVal? fp') with
    | some a, some b =>
      if fp.all (fun c => (digitVal? c).isSome) then some (.num (a * 10 ^ fp'.length + b) fp'.length)
      else none
    | _, _ => none

/-- Simplified xsd:boolean lexical map. -/
def parseBoolean (s : String) : Option XVal :=
  if s = "true" ∨ s = "1" then some (.bool true)
  else if s = "false" ∨ s = "0" then some (.bool false) else none

/-- The example datatype theory: datatypes are their IRIs. -/
def ExT : DatatypeTheory where
  Val := XVal
  Dt := Iri
  ident := fun a => match a with
    | .xsdString | .langString | .xsdInteger | .xsdDecimal | .xsdBoolean => some a
    | _ => none
  L2V := fun d s => match d with
    | .xsdString => if xmlValid s then some (.str s) else none
    | .xsdInteger => parseInteger s
    | .xsdDecimal => parseDecimal s
    | .xsdBoolean => parseBoolean s
    | _ => none
  langPair := XVal.lang
  langPair_inj := fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩

instance : DecidableEq ExT.Val := inferInstanceAs (DecidableEq XVal)

theorem ExT_stringConforms : ExT.StringConforms :=
  ⟨⟨.langString, rfl⟩, .xsdString, rfl, fun s => by
    show (if xmlValid s then some (XVal.str s) else none).isSome = xmlValid s
    cases xmlValid s <;> rfl⟩

example : ExT.L2V .xsdDecimal "25.0" = some (.num 25 0) := by decide
example : ExT.L2V .xsdDecimal "25" = some (.num 25 0) := by decide
example : ExT.L2V .xsdInteger "25" = some (.num 25 0) := by decide
example : ExT.L2V .xsdDecimal "20.0000" = ExT.L2V .xsdDecimal "20.0" := by decide

/-! ## Section 7 / 7.2.1: datatype entailments -/

def exA : Term := exI "ex:a"
def exP : Term := exI "ex:p"

def litT (s : String) (d : Iri) : Term := .lit (.typed s d)

/-- In a D-interpretation, a literal with a recognized datatype other than rdf:langString
    denotes its L2V value. -/
theorem DInterp.IL_typed {T : DatatypeTheory} {D : Iri → Prop} (I : DInterp T D) (a : Iri)
    (ha : D a) (hne : a ≠ .langString) (d : T.Dt) (hd : T.ident a = some d) (s : String) :
    I.IL (.typed s a) = (T.L2V d s).map I.val := by
  obtain ⟨d', hd', _, h⟩ := I.dt_cond a ha hne
  rw [hd] at hd'; cases hd'; exact h s

/-- Two literals of recognized datatypes with the same value are interchangeable: any graph
    `x p l1` D-entails `x p l2` (Section 7.2.1: "any triple containing a literal with a
    recognized datatype IRI D-entails another literal when the lexical strings of the
    literals map to the same value"). -/
theorem same_value_entails (D : Iri → Prop) (x p : Term) (s1 s2 : String) (a1 a2 : Iri)
    (h1 : D a1) (h2 : D a2) (n1 : a1 ≠ .langString) (n2 : a2 ≠ .langString)
    (hv : ∃ v, ExT.L2V a1 s1 = some v ∧ ExT.L2V a2 s2 = some v)
    (hi1 : ExT.ident a1 = some a1) (hi2 : ExT.ident a2 = some a2) :
    DEntails ExT D (ofList [⟨x, p, litT s1 a1⟩]) (ofList [⟨x, p, litT s2 a2⟩]) := by
  rintro I ⟨A, hA, hS⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
  obtain ⟨sv, pv, ov, hs, hp, ho, hip, hext⟩ := hS ⟨x, p, litT s1 a1⟩ (by simp [ofList])
  obtain ⟨v, e1, e2⟩ := hv
  refine ⟨sv, pv, ov, hs, hp, ?_, hip, hext⟩
  have l1 := I.IL_typed a1 h1 n1 a1 hi1 s1
  have l2 := I.IL_typed a2 h2 n2 a2 hi2 s2
  change I.IL (.typed s1 a1) = some ov at ho
  change I.IL (.typed s2 a2) = some ov
  rw [l1, e1] at ho; rw [l2, e2]; exact ho

/-- Section 7: "ex:a ex:p "20.0000"^^xsd:decimal . entails ex:a ex:p "20.0"^^xsd:decimal ."
    (recognizing xsd:decimal). -/
theorem sec7_example :
    DEntails ExT (· = .xsdDecimal) (ofList [⟨exA, exP, litT "20.0000" .xsdDecimal⟩])
      (ofList [⟨exA, exP, litT "20.0" .xsdDecimal⟩]) :=
  same_value_entails _ _ _ _ _ _ _ rfl rfl (by decide) (by decide) ⟨(XVal.num 20 0 : XVal), by decide, by decide⟩ rfl rfl

/-- Section 7.2.1: "if D contains xsd:decimal then ex:a ex:p "25.0"^^xsd:decimal .
    D-entails ex:a ex:p "25"^^xsd:decimal ." -/
theorem sec721_example1 :
    DEntails ExT (· = .xsdDecimal) (ofList [⟨exA, exP, litT "25.0" .xsdDecimal⟩])
      (ofList [⟨exA, exP, litT "25" .xsdDecimal⟩]) :=
  same_value_entails _ _ _ _ _ _ _ rfl rfl (by decide) (by decide) ⟨(XVal.num 25 0 : XVal), by decide, by decide⟩ rfl rfl

/-- Section 7.2.1: "the above also D-entails ex:a ex:p "25"^^xsd:integer . when D also
    contains xsd:integer." -/
theorem sec721_example2 :
    DEntails ExT (fun a => a = .xsdDecimal ∨ a = .xsdInteger)
      (ofList [⟨exA, exP, litT "25.0" .xsdDecimal⟩]) (ofList [⟨exA, exP, litT "25" .xsdInteger⟩]) :=
  same_value_entails _ _ _ _ _ _ _ (Or.inl rfl) (Or.inr rfl) (by decide) (by decide)
    ⟨(XVal.num 25 0 : XVal), by decide, by decide⟩ rfl rfl

/-- The 7.2.1 entailment is not a simple entailment (decided by the Section 5.3 procedure). -/
theorem sec721_not_simple :
    ¬ SimpleEntails (ofList [⟨exA, exP, litT "25.0" .xsdDecimal⟩])
      (ofList [⟨exA, exP, litT "25" .xsdDecimal⟩]) := by
  intro h
  have hn : (ofList [⟨exA, exP, litT "25" .xsdDecimal⟩]).NoBNodePred := by
    intro t ht b hb; simp [ofList] at ht; subst ht; cases hb
  have := (simpleEntailsB_correct _ _ hn).2 h
  revert this; decide

/-- Earlier audit RS-5 (first half), reproduced: Section 7.2's "if D ⊂ E and S E-entails G
    then S must D-entail G" and "if S D-entails G then S simply entails G" are false. -/
theorem rs5_claim72_false : ¬ Claim72Simple ExT ∧ ¬ Claim72Mono ExT := by
  refine ⟨fun h => sec721_not_simple (h _ _ _ sec721_example1), fun h => ?_⟩
  apply sec721_not_simple
  apply (simple_iff_empty_D ExT _ _).1
  exact h (fun _ => False) (· = .xsdDecimal) _ _ (fun _ h => h.elim) sec721_example1

/-- Section 7.1: an ill-typed literal makes a graph D-unsatisfiable: "abc"^^xsd:integer. -/
theorem illTyped_example :
    ¬ DSatisfiable ExT (· = .xsdInteger) (ofList [⟨exA, exP, litT "abc" .xsdInteger⟩]) :=
  illTyped_unsat ExT _ _ (.typed "abc" .xsdInteger) ⟨rfl, by decide, .xsdInteger, rfl, by decide⟩
    ⟨⟨exA, exP, litT "abc" .xsdInteger⟩, by simp [ofList], Or.inr (Or.inr (Or.inl rfl))⟩

/-! ## Section 8.1.1: RDF entailment examples -/

/-- "x is in the value space" of xsd:boolean in the example theory. -/
theorem boolean_vs (v : XVal) (h : ExT.ValueSpace .xsdBoolean v) :
    v = .bool true ∨ v = .bool false := by
  rcases h with ⟨h, _⟩ | ⟨_, d, hd, s, hs⟩
  · cases h
  · cases hd
    change parseBoolean s = some v at hs
    unfold parseBoolean at hs
    split at hs
    · cases hs; exact Or.inl rfl
    · split at hs
      · cases hs; exact Or.inr rfl
      · cases hs

/-- Section 8.1.1: "ex:a ex:p "true"^^xsd:boolean . ex:a ex:p "false"^^xsd:boolean .
    ex:v rdf:type xsd:boolean . together RDF entail ex:a ex:p ex:v . recognizing
    {xsd:boolean}" (D also contains rdf:langString, xsd:string, as Section 8 requires). -/
theorem sec811_boolean_example :
    RdfEntails ExT (fun a => D_rdf a ∨ a = .xsdBoolean)
      (ofList [⟨exA, exP, litT "true" .xsdBoolean⟩, ⟨exA, exP, litT "false" .xsdBoolean⟩,
        ⟨exI "ex:v", .iri .type, .iri .xsdBoolean⟩])
      (ofList [⟨exA, exP, exI "ex:v"⟩]) := by
  rintro I ⟨A, hA, hS⟩
  refine ⟨A, hA, fun t ht => ?_⟩
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
  have hD : (fun a => D_rdf a ∨ a = .xsdBoolean) Iri.xsdBoolean := Or.inr rfl
  obtain ⟨s3, p3, o3, hs3, hp3, ho3, _, e3⟩ := hS ⟨exI "ex:v", .iri .type, .iri .xsdBoolean⟩ (by simp [ofList])
  cases hs3; cases hp3; cases ho3
  obtain ⟨v, hv, hvs⟩ := (I.vs_cond _ hD _).1 e3
  have lt := I.IL_typed .xsdBoolean hD (by decide) .xsdBoolean rfl
  rcases boolean_vs v hvs with rfl | rfl
  · obtain ⟨s1, p1, o1, hs1, hp1, ho1, hip, e1⟩ := hS ⟨exA, exP, litT "true" .xsdBoolean⟩ (by simp [ofList])
    change I.IL (.typed "true" .xsdBoolean) = some o1 at ho1
    rw [lt] at ho1; cases ho1
    exact ⟨s1, p1, _, hs1, hp1, by rw [← hv]; rfl, hip, e1⟩
  · obtain ⟨s1, p1, o1, hs1, hp1, ho1, hip, e1⟩ := hS ⟨exA, exP, litT "false" .xsdBoolean⟩ (by simp [ofList])
    change I.IL (.typed "false" .xsdBoolean) = some o1 at ho1
    rw [lt] at ho1; cases ho1
    exact ⟨s1, p1, _, hs1, hp1, by rw [← hv]; rfl, hip, e1⟩

theorem integer_vs (v : XVal) (h : ExT.ValueSpace .xsdInteger v) : ∃ m, v = .num m 0 := by
  rcases h with ⟨h, _⟩ | ⟨_, d, hd, s, hs⟩
  · cases h
  · cases hd
    change parseInteger s = some v at hs
    unfold parseInteger at hs
    cases h : digitsVal? s.toList with
    | none => rw [h] at hs; cases hs
    | some m => rw [h] at hs; cases hs; exact ⟨m, rfl⟩

/-- Section 8.1.1: "when D contains xsd:integer and xsd:boolean, then the following is RDF
    unsatisfiable recognizing D: _:x rdf:type xsd:boolean . _:x rdf:type xsd:integer ." -/
theorem sec811_unsat :
    ¬ RdfSatisfiable ExT (fun a => D_rdf a ∨ a = .xsdBoolean ∨ a = .xsdInteger)
      (ofList [⟨.bnode 0, .iri .type, .iri .xsdBoolean⟩, ⟨.bnode 0, .iri .type, .iri .xsdInteger⟩]) := by
  rintro ⟨I, A, _, hS⟩
  obtain ⟨s1, p1, o1, hs1, hp1, ho1, _, e1⟩ := hS ⟨.bnode 0, .iri .type, .iri .xsdBoolean⟩ (by simp [ofList])
  obtain ⟨s2, p2, o2, hs2, hp2, ho2, _, e2⟩ := hS ⟨.bnode 0, .iri .type, .iri .xsdInteger⟩ (by simp [ofList])
  cases hs1; cases hp1; cases ho1; cases hs2; cases hp2; cases ho2
  obtain ⟨v1, hv1, h1⟩ := (I.vs_cond _ (Or.inr (Or.inl rfl)) _).1 e1
  obtain ⟨v2, hv2, h2⟩ := (I.vs_cond _ (Or.inr (Or.inr rfl)) _).1 e2
  have := I.val_inj _ _ (hv1.symm.trans hv2)
  subst this
  obtain ⟨m, rfl⟩ := integer_vs _ h2
  rcases boolean_vs _ h1 with h | h <;> cases h

/-- Section 8.1.1, rdfD1 example: "ex:a ex:p "123"^^xsd:integer . RDF entails recognizing
    {xsd:integer} ex:a ex:p _:x . _:x rdf:type xsd:integer ." -/
theorem sec811_rdfD1_example :
    RdfEntails ExT (fun a => D_rdf a ∨ a = .xsdInteger)
      (ofList [⟨exA, exP, litT "123" .xsdInteger⟩])
      (ofList [⟨exA, exP, .bnode 0⟩, ⟨.bnode 0, .iri .type, .iri .xsdInteger⟩]) :=
  rdfD1_sound ExT _ exA exP (.typed "123" .xsdInteger) 0
    (show Iri.xsdInteger ≠ .langString by decide) (Or.inr rfl)
    (by decide) (by decide)

/-! ## Section 9.2.1: an RDFS-unsatisfiable graph -/

/-- Section 9.2.1: "the following graph is RDFS unsatisfiable recognizing {xsd:integer,
    xsd:boolean}: ex:p rdfs:domain xsd:boolean . ex:a rdf:type xsd:integer . ex:a ex:p ex:c ." -/
theorem sec921_unsat :
    ¬ RdfsSatisfiable ExT (fun a => D_rdf a ∨ a = .xsdBoolean ∨ a = .xsdInteger)
      (ofList [⟨exP, .iri .domain, .iri .xsdBoolean⟩, ⟨exA, .iri .type, .iri .xsdInteger⟩,
        ⟨exA, exP, exI "ex:c"⟩]) := by
  rintro ⟨I, A, _, hS⟩
  obtain ⟨s1, p1, o1, hs1, hp1, ho1, _, e1⟩ := hS ⟨exP, .iri .domain, .iri .xsdBoolean⟩ (by simp [ofList])
  obtain ⟨s2, p2, o2, hs2, hp2, ho2, _, e2⟩ := hS ⟨exA, .iri .type, .iri .xsdInteger⟩ (by simp [ofList])
  obtain ⟨s3, p3, o3, hs3, hp3, ho3, _, e3⟩ := hS ⟨exA, exP, exI "ex:c"⟩ (by simp [ofList])
  cases hs1; cases hp1; cases ho1; cases hs2; cases hp2; cases ho2; cases hs3; cases hp3; cases ho3
  have eb := I.c_domain _ _ _ _ e1 e3
  obtain ⟨v1, hv1, h1⟩ := (I.vs_cond _ (Or.inr (Or.inl rfl)) _).1 eb
  obtain ⟨v2, hv2, h2⟩ := (I.vs_cond _ (Or.inr (Or.inr rfl)) _).1 e2
  have := I.val_inj _ _ (hv1.symm.trans hv2)
  subst this
  obtain ⟨m, rfl⟩ := integer_vs _ h2
  rcases boolean_vs _ h1 with h | h <;> cases h

/-! ## An explicit RDF interpretation and an explicit RDFS interpretation -/

/-- Universe of the models: IRIs denote themselves (datatypes are their IRIs in `ExT`),
    literal values, and fresh objects for literals with unrecognized datatypes. -/
inductive MU where
  | nm (i : Iri)
  | v (x : XVal)
  | unk (l : Literal)
  deriving DecidableEq

/-- IL of the models, for D = {rdf:langString, xsd:string}. -/
def ILm : Literal → Option MU
  | .lang s t => some (.v (.lang s (lowerAscii t)))
  | .typed s d => if d = .xsdString then (if xmlValid s then some (.v (.str s)) else none)
      else some (.unk (.typed s d))

/-- The value spaces of xsd:string and rdf:langString as predicates on the universe. -/
def vsString (x : MU) : Prop := ∃ s, xmlValid s = true ∧ x = .v (.str s)
def vsLang (x : MU) : Prop := ∃ s t, x = .v (.lang s (lowerAscii t))

theorem inVS_string {D : Iri → Prop} (I : DInterp ExT D) (_hval : ∀ w, I.val w = I.val w)
    (x : I.U) : I.InVS .xsdString x ↔ ∃ s, xmlValid s = true ∧ x = I.val (.str s) := by
  constructor
  · rintro ⟨w, rfl, h⟩
    rcases h with ⟨h, _⟩ | ⟨_, d, hd, s, hs⟩
    · cases h
    · cases hd
      change (if xmlValid s then some (XVal.str s) else none) = some w at hs
      by_cases hx : xmlValid s = true
      · rw [if_pos hx] at hs; cases hs; exact ⟨s, hx, rfl⟩
      · rw [if_neg hx] at hs; cases hs
  · rintro ⟨s, hs, rfl⟩
    exact ⟨_, rfl, Or.inr ⟨by decide, .xsdString, rfl, s, by
      change (if xmlValid s then some (XVal.str s) else none) = _; rw [if_pos hs]; rfl⟩⟩

theorem inVS_lang {D : Iri → Prop} (I : DInterp ExT D) (x : I.U) :
    I.InVS .langString x ↔ ∃ s t, x = I.val (.lang s (lowerAscii t)) := by
  constructor
  · rintro ⟨w, rfl, h⟩
    rcases h with ⟨_, s, t, rfl⟩ | ⟨h, _⟩
    · exact ⟨s, t, rfl⟩
    · exact absurd rfl h
  · rintro ⟨s, t, rfl⟩; exact ⟨_, rfl, Or.inl ⟨rfl, s, t, rfl⟩⟩

/-- The D-interpretation part shared by both models, for a given IEXT. -/
abbrev modelD (R : MU → MU → MU → Prop) : DInterp ExT D_rdf where
  U := MU
  IR := fun _ => True
  IP := fun _ => True
  IEXT := R
  IS := MU.nm
  IL := ILm
  IR_nonempty := ⟨.nm .type, trivial⟩
  IEXT_dom := fun _ _ _ _ => ⟨trivial, trivial, trivial⟩
  IS_range := fun _ => Or.inl trivial
  IL_range := fun _ _ _ => trivial
  val := MU.v
  val_inj := fun _ _ h => by cases h; rfl
  dtv := MU.nm
  dtv_inj := fun _ _ h => by cases h; rfl
  lang_cond := fun _ s t => rfl
  dt_cond := by
    intro a ha hne
    rcases ha with rfl | rfl
    · exact absurd rfl hne
    · refine ⟨.xsdString, rfl, rfl, fun s => ?_⟩
      show ILm (.typed s .xsdString) = (if xmlValid s then some (XVal.str s) else none).map MU.v
      by_cases h : xmlValid s = true <;> simp [ILm, h]

theorem modelD_vsString (R : MU → MU → MU → Prop) (x : MU) :
    vsString x ↔ (modelD R).InVS .xsdString x :=
  (inVS_string (modelD R) (fun _ => rfl) x).symm

theorem modelD_vsLang (R : MU → MU → MU → Prop) (x : MU) :
    vsLang x ↔ (modelD R).InVS .langString x :=
  (inVS_lang (modelD R) x).symm

/-- The type relation of the RDF model: value spaces for the two recognized datatypes,
    nothing is of type rdfs:Resource, everything is of every other type. -/
def rdfTypeRel (x y : MU) : Prop :=
  if y = .nm .xsdString then vsString x
  else if y = .nm .langString then vsLang x
  else if y = .nm .Resource then False
  else True

def iextR (p x y : MU) : Prop := if p = .nm .type then rdfTypeRel x y else True

theorem iextR_type (x y : MU) : iextR (.nm .type) x y = rdfTypeRel x y := by simp [iextR]

theorem ax_trueR (R : MU → MU → MU → Prop) (a b c : Iri) (h : R (.nm b) (.nm a) (.nm c)) :
    ∃ s p o, some (MU.nm a) = some s ∧ some (MU.nm b) = some p ∧ some (MU.nm c) = some o ∧
      True ∧ R p s o := ⟨_, _, _, rfl, rfl, rfl, trivial, h⟩

theorem rdfTypeRel_other (x : MU) (i : Iri) (h1 : i ≠ .xsdString) (h2 : i ≠ .langString)
    (h3 : i ≠ .Resource) : rdfTypeRel x (.nm i) := by
  unfold rdfTypeRel
  rw [if_neg (fun e => h1 (by cases e; rfl)), if_neg (fun e => h2 (by cases e; rfl)),
    if_neg (fun e => h3 (by cases e; rfl))]
  trivial

/-- An RDF interpretation (recognizing {rdf:langString, xsd:string}) in which
    `ex:a rdf:type rdfs:Resource` is false. -/
def rdfModel : RdfInterp ExT D_rdf :=
  { modelD iextR with
    rec_lang := Or.inl rfl
    rec_string := Or.inr rfl
    prop_cond := fun (x : MU) => by
      show True ↔ iextR (.nm .type) x (.nm .Property)
      rw [iextR_type]
      exact ⟨fun _ => rdfTypeRel_other x _ (by decide) (by decide) (by decide), fun _ => trivial⟩
    vs_cond := by
      intro a ha (x : MU)
      show iextR (.nm .type) x (.nm a) ↔ (modelD iextR).InVS a x
      rw [iextR_type]
      rcases ha with rfl | rfl
      · unfold rdfTypeRel; rw [if_neg (by decide), if_pos rfl]; exact modelD_vsLang _ x
      · unfold rdfTypeRel; rw [if_pos rfl]; exact modelD_vsString _ x
    axioms := by
      have h : ∀ x i, i ≠ .xsdString → i ≠ .langString → i ≠ .Resource → iextR (.nm .type) x (.nm i) :=
        fun x i h1 h2 h3 => by rw [iextR_type]; exact rdfTypeRel_other x i h1 h2 h3
      rintro t (ht | ⟨n, _, ht⟩)
      · simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ax_trueR iextR _ _ _ (h _ _ (by decide) (by decide) (by decide))
      · simp only [rdfAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        exact ax_trueR iextR _ _ _ (h _ _ (by decide) (by decide) (by decide)) }

/-- Earlier audit RS-5 (second half), reproduced: Section 9.2's "if S RDFS entails E then S
    also RDF entails E" is false: the empty graph RDFS-entails `ex:a rdf:type rdfs:Resource`
    but does not RDF-entail it. -/
theorem rs5_claim92_false : ¬ Claim92 ExT D_rdf := by
  intro h
  have := h _ _ (empty_rdfsEntails_type_resource ExT D_rdf (.other "ex:a")) rdfModel
    rdfModel.sat_empty
  obtain ⟨_, _, hS⟩ := this
  obtain ⟨s, p, o, hs, hp, ho, _, e⟩ := hS _ rfl
  cases hs; cases hp; cases ho
  change iextR (.nm .type) (.nm (.other "ex:a")) (.nm .Resource) at e
  rw [iextR_type] at e
  unfold rdfTypeRel at e
  rw [if_neg (by decide), if_neg (by decide), if_pos rfl] at e
  exact e

/-- The two classes the RDFS model leaves out of IC: rdf:XMLLiteral and rdf:HTML (neither is
    recognized). -/
def badM (y : MU) : Prop := y = .nm .XMLLiteral ∨ y = .nm .HTML

instance (y : MU) : Decidable (badM y) := by unfold badM; infer_instance

def clsM (y : MU) : Prop := y = .nm .Class ∨ y = .nm .Datatype

instance (y : MU) : Decidable (clsM y) := by unfold clsM; infer_instance

/-- Class extensions of the RDFS model. -/
def icext (y x : MU) : Prop :=
  if y = .nm .xsdString then vsString x
  else if y = .nm .langString then vsLang x
  else if badM y then False
  else if clsM y then ¬ badM x
  else True

/-- "Unconstrained" class: its extension is everything. -/
def allY (y : MU) : Prop :=
  y ≠ .nm .xsdString ∧ y ≠ .nm .langString ∧ ¬ badM y ∧ ¬ clsM y

theorem icext_all {y : MU} (h : allY y) (x : MU) : icext y x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold icext; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; trivial

theorem icext_cls {y : MU} (h : clsM y) (x : MU) : icext y x ↔ ¬ badM x := by
  have h1 : y ≠ .nm .xsdString := by rcases h with rfl | rfl <;> decide
  have h2 : y ≠ .nm .langString := by rcases h with rfl | rfl <;> decide
  have h3 : ¬ badM y := by rcases h with rfl | rfl <;> decide
  unfold icext; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h]

theorem icext_bad {y : MU} (h : badM y) (x : MU) : ¬ icext y x := by
  have h1 : y ≠ .nm .xsdString := by rcases h with rfl | rfl <;> decide
  have h2 : y ≠ .nm .langString := by rcases h with rfl | rfl <;> decide
  unfold icext; rw [if_neg h1, if_neg h2, if_pos h]; exact id

/-- The properties with special extensions; all others have the full extension. -/
def specialP (p : MU) : Prop :=
  p = .nm .type ∨ p = .nm .subClassOf ∨ p = .nm .subPropertyOf ∨ p = .nm .domain ∨ p = .nm .range

instance (p : MU) : Decidable (specialP p) := by unfold specialP; infer_instance

def scM (x y : MU) : Prop := ¬ badM x ∧ ¬ badM y ∧ ∀ u, icext x u → icext y u
def spM (x y : MU) : Prop := x = y ∨ ¬ specialP y
def domM (x y : MU) : Prop := allY y ∨ (clsM y ∧ x = .nm .subClassOf)
def rngM (x y : MU) : Prop :=
  allY y ∨ (clsM y ∧ (x = .nm .type ∨ x = .nm .domain ∨ x = .nm .range ∨ x = .nm .subClassOf))

def iextM (p x y : MU) : Prop :=
  if p = .nm .type then icext y x
  else if p = .nm .subClassOf then scM x y
  else if p = .nm .subPropertyOf then spM x y
  else if p = .nm .domain then domM x y
  else if p = .nm .range then rngM x y
  else True

theorem iextM_type (x y : MU) : iextM (.nm .type) x y = icext y x := by simp [iextM]
theorem iextM_sc (x y : MU) : iextM (.nm .subClassOf) x y = scM x y := by simp [iextM]
theorem iextM_sp (x y : MU) : iextM (.nm .subPropertyOf) x y = spM x y := by simp [iextM]
theorem iextM_dom (x y : MU) : iextM (.nm .domain) x y = domM x y := by simp [iextM]
theorem iextM_rng (x y : MU) : iextM (.nm .range) x y = rngM x y := by simp [iextM]
theorem iextM_full {p : MU} (h : ¬ specialP p) (x y : MU) : iextM p x y := by
  unfold specialP at h; unfold iextM
  rw [if_neg (fun e => h (Or.inl e)), if_neg (fun e => h (Or.inr (Or.inl e))),
    if_neg (fun e => h (Or.inr (Or.inr (Or.inl e)))),
    if_neg (fun e => h (Or.inr (Or.inr (Or.inr (Or.inl e))))),
    if_neg (fun e => h (Or.inr (Or.inr (Or.inr (Or.inr e)))))]
  trivial

theorem allY_nm (i : Iri) (h1 : i ≠ .xsdString) (h2 : i ≠ .langString) (h3 : i ≠ .XMLLiteral)
    (h4 : i ≠ .HTML) (h5 : i ≠ .Class) (h6 : i ≠ .Datatype) : allY (.nm i) := by
  refine ⟨fun e => h1 (by cases e; rfl), fun e => h2 (by cases e; rfl), ?_, ?_⟩
  · rintro (e | e) <;> cases e <;> simp_all
  · rintro (e | e) <;> cases e <;> simp_all

/-- In the RDFS model every element is of every unconstrained type. -/
theorem type_all (x : MU) (i : Iri) (h1 : i ≠ .xsdString) (h2 : i ≠ .langString)
    (h3 : i ≠ .XMLLiteral) (h4 : i ≠ .HTML) (h5 : i ≠ .Class) (h6 : i ≠ .Datatype) :
    iextM (.nm .type) x (.nm i) := by
  rw [iextM_type]; exact icext_all (allY_nm i h1 h2 h3 h4 h5 h6) x

/-- Check of one ground axiom `a b c` in the RDFS model. -/
theorem ax_true (a b c : Iri) (h : iextM (.nm b) (.nm a) (.nm c)) :
    ∃ s p o, some (MU.nm a) = some s ∧ some (MU.nm b) = some p ∧ some (MU.nm c) = some o ∧
      True ∧ iextM p s o := ⟨_, _, _, rfl, rfl, rfl, trivial, h⟩

/-- An RDFS interpretation recognizing {rdf:langString, xsd:string} in which rdf:XMLLiteral
    and rdf:HTML are not classes. -/
def rdfsModel : RdfsInterp ExT D_rdf :=
  { modelD iextM with
    rec_lang := Or.inl rfl
    rec_string := Or.inr rfl
    prop_cond := fun x => by
      show True ↔ iextM (.nm .type) x (.nm .Property)
      rw [iextM_type]; exact ⟨fun _ => icext_all (allY_nm _ (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)) x, fun _ => trivial⟩
    vs_cond := by
      intro a ha x
      show iextM (.nm .type) x (.nm a) ↔ _
      rw [iextM_type]
      rcases ha with rfl | rfl
      · unfold icext; rw [if_neg (by decide), if_pos rfl]; exact modelD_vsLang _ x
      · unfold icext; rw [if_pos rfl]; exact modelD_vsString _ x
    axioms := by
      rintro t (ht | ⟨n, _, ht⟩)
      · simp only [rdfAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ax_true _ _ _ (type_all _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      · simp only [rdfAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        exact ax_true _ _ _ (type_all _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    c_resource := fun x => by
      show iextM (.nm .type) x (.nm .Resource) ↔ True
      rw [iextM_type]; exact ⟨fun _ => trivial, fun _ => icext_all (allY_nm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) x⟩
    c_langString := fun x => by
      show iextM (.nm .type) x (.nm .langString) ↔ ∃ s t, ILm (.lang s t) = some x
      rw [iextM_type]; unfold icext; rw [if_neg (by decide), if_pos rfl]
      constructor
      · rintro ⟨s, t, rfl⟩; exact ⟨s, t, rfl⟩
      · rintro ⟨s, t, h⟩; cases h; exact ⟨s, t, rfl⟩
    c_valueSpace := by
      intro a ha hne x
      rcases ha with rfl | rfl
      · exact absurd rfl hne
      · show iextM (.nm .type) x (.nm .xsdString) ↔ _
        rw [iextM_type]; unfold icext; rw [if_pos rfl]; exact modelD_vsString _ x
    c_datatype := by
      intro a ha
      show iextM (.nm .type) (.nm a) (.nm .Datatype)
      rw [iextM_type, icext_cls (Or.inr rfl)]
      rcases ha with rfl | rfl <;> decide
    c_domain := by
      intro x y u v hxy huv
      change iextM (.nm .domain) x y at hxy
      change iextM (.nm .type) u y
      rw [iextM_dom] at hxy; rw [iextM_type]
      rcases hxy with h | ⟨hc, rfl⟩
      · exact icext_all h u
      · rw [icext_cls hc]; change iextM (.nm .subClassOf) u v at huv; rw [iextM_sc] at huv; exact huv.1
    c_range := by
      intro x y u v hxy huv
      change iextM (.nm .range) x y at hxy
      change iextM (.nm .type) v y
      rw [iextM_rng] at hxy; rw [iextM_type]
      rcases hxy with h | ⟨hc, hx⟩
      · exact icext_all h v
      · rw [icext_cls hc]
        rcases hx with rfl | rfl | rfl | rfl
        · change iextM (.nm .type) u v at huv
          rw [iextM_type] at huv; exact fun hb => icext_bad hb u huv
        · change iextM (.nm .domain) u v at huv
          rw [iextM_dom] at huv
          rintro hb
          rcases huv with ⟨_, _, h3, _⟩ | ⟨hc', _⟩
          · exact h3 hb
          · rcases hc' with rfl | rfl <;> rcases hb with h | h <;> cases h
        · change iextM (.nm .range) u v at huv
          rw [iextM_rng] at huv
          rintro hb
          rcases huv with ⟨_, _, h3, _⟩ | ⟨hc', _⟩
          · exact h3 hb
          · rcases hc' with rfl | rfl <;> rcases hb with h | h <;> cases h
        · change iextM (.nm .subClassOf) u v at huv
          rw [iextM_sc] at huv; exact huv.2.1
    c_sp_refl := fun x _ => by
      show iextM (.nm .subPropertyOf) x x; rw [iextM_sp]; exact Or.inl rfl
    c_sp_trans := by
      intro x y z _ _ _ h1 h2
      change iextM (.nm .subPropertyOf) x y at h1
      change iextM (.nm .subPropertyOf) y z at h2
      show iextM (.nm .subPropertyOf) x z
      rw [iextM_sp] at *
      rcases h2 with rfl | h2
      · exact h1
      · exact Or.inr h2
    c_sp := by
      intro x y h
      change iextM (.nm .subPropertyOf) x y at h
      rw [iextM_sp] at h
      refine ⟨trivial, trivial, fun u v huv => ?_⟩
      rcases h with rfl | h
      · exact huv
      · exact iextM_full h u v
    c_sc_resource := fun x hx => by
      change iextM (.nm .type) x (.nm .Class) at hx
      show iextM (.nm .subClassOf) x (.nm .Resource)
      rw [iextM_type, icext_cls (Or.inl rfl)] at hx
      rw [iextM_sc]
      exact ⟨hx, by decide, fun u _ => icext_all (allY_nm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) u⟩
    c_sc_refl := fun x hx => by
      change iextM (.nm .type) x (.nm .Class) at hx
      show iextM (.nm .subClassOf) x x
      rw [iextM_type, icext_cls (Or.inl rfl)] at hx
      rw [iextM_sc]; exact ⟨hx, hx, fun _ h => h⟩
    c_sc_trans := by
      intro x y z _ _ _ h1 h2
      change iextM (.nm .subClassOf) x y at h1
      change iextM (.nm .subClassOf) y z at h2
      show iextM (.nm .subClassOf) x z
      rw [iextM_sc] at *
      exact ⟨h1.1, h2.2.1, fun u h => h2.2.2 u (h1.2.2 u h)⟩
    c_sc := by
      intro x y h
      change iextM (.nm .subClassOf) x y at h
      rw [iextM_sc] at h
      refine ⟨?_, ?_, fun u hu => ?_⟩
      · show iextM (.nm .type) x (.nm .Class); rw [iextM_type, icext_cls (Or.inl rfl)]; exact h.1
      · show iextM (.nm .type) y (.nm .Class); rw [iextM_type, icext_cls (Or.inl rfl)]; exact h.2.1
      · change iextM (.nm .type) u x at hu
        show iextM (.nm .type) u y
        rw [iextM_type] at *; exact h.2.2 u hu
    c_cmp := fun x _ => by
      show iextM (.nm .subPropertyOf) x (.nm .member)
      rw [iextM_sp]; exact Or.inr (by decide)
    c_dt_literal := fun x hx => by
      change iextM (.nm .type) x (.nm .Datatype) at hx
      show iextM (.nm .subClassOf) x (.nm .Literal)
      rw [iextM_type, icext_cls (Or.inr rfl)] at hx
      rw [iextM_sc]
      exact ⟨hx, by decide, fun u _ => icext_all (allY_nm _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) u⟩
    axiomsS := by
      have A : ∀ i, i ≠ .xsdString → i ≠ .langString → i ≠ .XMLLiteral → i ≠ .HTML →
          i ≠ .Class → i ≠ .Datatype → allY (.nm i) := allY_nm
      rintro t (ht | ⟨n, _, ht⟩)
      · simp only [rdfsAxiomsBase, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals refine ax_true _ _ _ ?_
        all_goals first
          | (rw [iextM_dom]; first
              | exact Or.inl (A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              | exact Or.inr ⟨Or.inl rfl, rfl⟩)
          | (rw [iextM_rng]; first
              | exact Or.inl (A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
              | exact Or.inr ⟨Or.inl rfl, by decide⟩)
          | (rw [iextM_sp]; exact Or.inr (by decide))
          | (rw [iextM_sc]; refine ⟨by decide, by decide, fun u hu => ?_⟩
             first
              | exact icext_all (A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) u
              | (rw [icext_cls (Or.inr rfl)] at hu; rw [icext_cls (Or.inl rfl)]; exact hu))
      · simp only [rdfsAxiomsCmp, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl
        · exact ax_true _ _ _ (type_all _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        · have h : allY (.nm .Resource) :=
            A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact ax_true _ _ _ (by rw [iextM_dom]; exact Or.inl h)
        · have h : allY (.nm .Resource) :=
            A _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          exact ax_true _ _ _ (by rw [iextM_rng]; exact Or.inl h) }

/-- The empty graph is RDFS-satisfiable (recognizing {rdf:langString, xsd:string}). -/
theorem empty_rdfs_satisfiable : RdfsSatisfiable ExT D_rdf emptyGraph :=
  ⟨rdfsModel, rdfsModel.sat_empty⟩

/-- Section 9, table "Some rdfs-valid triples" ("Other triples which must be true in all
    RDFS interpretations include the following"): `rdf:XMLLiteral rdf:type rdfs:Class .` and
    `rdf:HTML rdf:type rdfs:Class .` are false in an RDFS interpretation that does not
    recognize rdf:XMLLiteral / rdf:HTML (which Section 8 permits: "RDF-D interpretations MAY
    fail to recognize these datatypes"). -/
theorem rdfsValid_xml_html_fail :
    ¬ rdfsModel.TrueUnder rdfsModel.den (tri .XMLLiteral .type .Class) ∧
      ¬ rdfsModel.TrueUnder rdfsModel.den (tri .HTML .type .Class) := by
  constructor
  · intro h
    have := ((rdfsModel.trueUnder_tri _ _ _).1 h).2
    change iextM (.nm .type) (.nm .XMLLiteral) (.nm .Class) at this
    rw [iextM_type, icext_cls (Or.inl rfl)] at this
    exact this (Or.inl rfl)
  · intro h
    have := ((rdfsModel.trueUnder_tri _ _ _).1 h).2
    change iextM (.nm .type) (.nm .HTML) (.nm .Class) at this
    rw [iextM_type, icext_cls (Or.inl rfl)] at this
    exact this (Or.inr rfl)

/-- Section 9.1: "A triple of the form ex:a rdf:type rdfs:Literal . is consistent even though
    its subject is an IRI rather than a literal." -/
theorem sec91_literal_consistent :
    RdfsSatisfiable ExT D_rdf (ofList [⟨exA, .iri .type, .iri .Literal⟩]) := by
  refine ⟨rdfsModel, fun _ => .nm .type, fun _ => trivial, ?_⟩
  intro t ht
  simp only [ofList, List.mem_cons, List.not_mem_nil, or_false] at ht; subst ht
  exact ⟨_, _, _, rfl, rfl, rfl, trivial,
    type_all (.nm (.other "ex:a")) .Literal (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)⟩

/-- Hence the empty graph does not RDFS-entail `rdf:XMLLiteral rdf:type rdfs:Class .`. -/
theorem xmlLiteral_class_not_entailed :
    ¬ RdfsEntails ExT D_rdf emptyGraph (tri .XMLLiteral .type .Class).toGraph := by
  intro h
  obtain ⟨A, _, hS⟩ := h rdfsModel rdfsModel.sat_empty
  apply rdfsValid_xml_html_fail.1
  exact (rdfsModel.trueUnder_ground A (tri_ground _ _ _)).1 (hS _ rfl)

end Owl2Verify.SemWeb.Full.RdfSemanticsFull
