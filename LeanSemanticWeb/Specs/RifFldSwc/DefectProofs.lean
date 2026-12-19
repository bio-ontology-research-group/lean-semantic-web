import LeanSemanticWeb.Specs.RifFldSwc.Swc
import LeanSemanticWeb.Specs.RifFldSwc.FldEbnf

/-!
# RIF-FLD and SWC: defect statements (batch d10)

NRULE-31, NRULE-32, NRULE-34 and NRULE-35. NRULE-40 (wrong cross-reference in a proof) is recorded
as not formalisable in the output file.
-/

namespace LeanSemanticWeb.Specs.RifFldSwc.DefectProofs
open LeanSemanticWeb.Specs.RifFldSwc LeanSemanticWeb.Specs.RifFldSwc.Fld LeanSemanticWeb.Specs.RifFldSwc.Fld.Ebnf

open Classical in
/-- NRULE-31, FLD 3.7 (Renaming apart): the definition of a renaming mapping only requires that
local constants are consistently renamed into local constants; it does not require the renaming
to be injective. For any two different local constants `c`, `d` there is a renaming mapping
(sending `d` to `c`) that maps two different documents, one mentioning `c` and one mentioning
`d`, to the same document. -/
theorem nrule_31_renaming_not_injective {A : Alphabet} (SS : SymbolSpaces A) (c d : A.Const)
    (hc : isLocalConst SS c) (hd : isLocalConst SS d) (hne : c ≠ d) :
    ∃ ρ : Document A → Document A, IsRenaming SS ρ ∧ ∃ Δ1 Δ2 : Document A, Δ1 ≠ Δ2 ∧ ρ Δ1 = ρ Δ2 := by
  let f : A.Const → A.Const := fun x => if x = d then c else x
  have hf : ∀ x, x ≠ d → f x = x := fun x hx => by simp [f, hx]
  refine ⟨fun Δ => Δ.mapConst f, ?_, ?_⟩
  · intro Δ
    refine ⟨f, ?_, ?_, rfl⟩
    · intro x hx
      apply hf
      rintro rfl
      exact hx hd
    · intro x hx
      by_cases h : x = d
      · simp [f, h, hc]
      · rw [hf x h]; exact hx
  · refine ⟨⟨none, [], some (.mk none [.inl (.const c)])⟩, ⟨none, [], some (.mk none [.inl (.const d)])⟩, ?_, ?_⟩
    · intro h
      cases h
      exact hne rfl
    · have hfc : f c = c := hf c hne
      have hfd : f d = c := by simp [f]
      simp [Document.mapConst, Group.mapConst, Group.mapItems, Term.bind, hfc, hfd]

/-- HELPER (NRULE-32): the reading of the entailment between two documents in which the
semantic multi-structures are intended for the second formula (the conclusion) instead of the
first. -/
def EntailsDocDocConclusion {L : SemLang} {T : TruthValues} {Val : Type} {U : DocUniverse L.A}
    (S : DialectSem L T Val U) (φ ψ : Document L.A) : Prop :=
  ∀ (D : Type) (Î : MultiStruct L T Val D U), S.Intended (.doc ψ) D Î → T.le (Î.tvDoc φ) (Î.tvDoc ψ)

/-- NRULE-32, FLD 3.9: the definition of entailment between document formulas says "for every
intended semantic multi-structure" without saying for which formula. If some multi-structure
`Î0` has `TValÎ0(φ) ≤t TValÎ0(ψ)` failing, then there is a dialect (a choice of intended
multi-structures: only `Î0`, and only for `ψ`) for which the premise reading
(`EntailsDocDoc`, the module's) holds and the conclusion reading (HELPER
`EntailsDocDocConclusion`) fails. The existence of such an `Î0` is a hypothesis; it is not
constructed here. -/
theorem nrule_32_intended_for_which {L : SemLang} {T : TruthValues} {Val : Type} {U : DocUniverse L.A}
    {D0 : Type} (Î0 : MultiStruct L T Val D0 U) (φ ψ : Document L.A) (hne : φ ≠ ψ)
    (hnle : ¬ T.le (Î0.tvDoc φ) (Î0.tvDoc ψ)) :
    ∃ S : DialectSem L T Val U, EntailsDocDoc S φ ψ ∧ ¬ EntailsDocDocConclusion S φ ψ := by
  refine ⟨⟨fun χ D Î => χ = .doc ψ ∧ HEq Î Î0⟩, ?_, ?_⟩
  · intro D Î h
    exact absurd (Formula.doc.inj h.1) hne
  · intro h
    exact hnle (h D0 Î0 ⟨rfl, HEq.rfl⟩)

/-- NRULE-34 (a), FLD 2.6: the text's example of an incoherent signature set assumes
"mysig1 < mysig1". The order on signature names is strict (irreflexive), so no
set of signature names has this: the example's hypothesis cannot hold. -/
theorem nrule_34_mysig1_lt_itself {N : Type} (SN : SigNames N) (mysig1 : N) : ¬ SN.lt mysig1 mysig1 :=
  SN.lt_irrefl mysig1

/-- NRULE-34 (b), FLD 2.3/Example 3: the example declares `Prefix(dc <http://http://purl.org/dc/terms/>)`
(transcribed in `ex3Toks`); under this directive `dc:title` expands to
`http://http://purl.org/dc/terms/title`, which is not the Dublin Core Terms IRI. -/
theorem nrule_34_ex3_dc_prefix :
    (Const.curie "dc" "title").expand
      ⟨[("dc", "http://http://purl.org/dc/terms/"), ("ex", "http://example.org/ontology#")],
        some "http://www.shakespeare-literature.com/Hamlet/", simpleResolve⟩ =
      ⟨"http://http://purl.org/dc/terms/title", rifNS ++ "iri"⟩ ∧
    "http://http://purl.org/dc/terms/title" ≠ "http://purl.org/dc/terms/title" := by
  decide

/-- NRULE-34 (c), FLD 3.7 (end): the text says that, with the fact
`"http://example.com/ppp"^^rif:iri("http://cde"^^rif:iri)` in Δ', the formula
`"http://example.com/qqq"^^rif:iri("http:cde"^^rif:iri)` is entailed. The two printed
constants have different lexical parts and so are different `rif:iri` constants. -/
theorem nrule_34_cde_constants :
    (⟨"http:cde", rifNS ++ "iri"⟩ : RConst) ≠ ⟨"http://cde", rifNS ++ "iri"⟩ := by
  decide

/-- HELPER (NRULE-35): the conditions that FLD 3.6 puts on the value `v` of `head :- body` when
the body has value `b` and the head value `h` ("TValI(head :- body) = t, if TValI(head) ≥t
TValI(body)"; "TValI(head :- body) <t t otherwise"). They are the fields `rule_t` and `rule_lt` of
`TValConds`. -/
def ImpSpec (T : TruthValues) (b h v : T.TV) : Prop :=
  (T.le b h → v = T.t) ∧ (¬ T.le b h → T.lt v T.t)

/-- `TValConds` imposes on every implication exactly `ImpSpec` (its fields `rule_t`, `rule_lt`). -/
theorem tvalConds_imp_spec {L : SemLang} {T : TruthValues} {Val D : Type} (I : Interp L T Val D)
    (evf : (L.A.Var → D) → Term L.A → D) (h : TValConds I evf) (IV : L.A.Var → D) (hd bd : Term L.A) :
    ImpSpec T (tvWith I evf IV bd) (tvWith I evf IV hd) (tvWith I evf IV (Term.Imp hd bd)) :=
  ⟨h.rule_t IV hd bd, h.rule_lt IV hd bd⟩

/-- NRULE-35, FLD 3.6 ("rule implications and equality formulas are always two-valued, even if
TV has more than two values"): in the three-valued truth values of the module
(`ThreeValued`, f < u < t), with body `t` and head `f`, the conditions on the value of the
implication are satisfied by `f` and also by `u`, so they do not force the value to be one of
two values. (Whether some semantic structure realises `u` is not constructed here.) -/
theorem nrule_35_implication_not_two_valued :
    ImpSpec ThreeValued TV3.t TV3.f TV3.f ∧ ImpSpec ThreeValued TV3.t TV3.f TV3.u ∧
    TV3.u ≠ ThreeValued.f ∧ TV3.u ≠ ThreeValued.t := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    first
    | (intro h; revert h; simp [ThreeValued, TruthValues.lt, TV3.rank]; done)
    | (simp [ThreeValued, TruthValues.lt, TV3.rank]; done)
    | (intro h; exact absurd h (by simp [ThreeValued, TV3.rank]))
    | (simp [ThreeValued])

end LeanSemanticWeb.Specs.RifFldSwc.DefectProofs
