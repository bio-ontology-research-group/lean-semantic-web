import LeanSemanticWeb.Specs.Dol.Text
import LeanSemanticWeb.Specs.Dol.TextFull
import LeanSemanticWeb.Specs.Dol.Lexical
import LeanSemanticWeb.Specs.Dol.SemOMS
import LeanSemanticWeb.Specs.Dol.PropEnv
import LeanSemanticWeb.Specs.Dol.Examples

/-!
  LeanSemanticWeb.Specs.Dol.DefectProofs

  Lean statements of audit defects of the DOL specification (OMG formal/18-09-02) that the
  translation of this module could not carry as a plain definition: DOL-O15, O18, O19, O21,
  O22, O23, O24. Each theorem is over the existing transcription (`OMS.print`, `parseOMS`,
  `semOMS`, `HetParams.sameName`, `HetLogicEnv`, the keyword table); where a theorem uses a
  helper defined in this file (a second reading, a variant of the propositional environment)
  the doc comment says so.
-/

namespace LeanSemanticWeb.Specs.Dol.DefectProofs
open LeanSemanticWeb.Specs.Dol

/-! ## DOL-O15: QualifiedOMS, 10.3.3.7 -/

/-- Variant of the propositional environment `plEnv` with two serializations (`false` the default,
`true` named `alt`), so that a qualification can change the current triple. Helper of this file. -/
def plEnv2 (U : List String) : HetLogicEnv :=
  { plEnv U with
    Ser := Bool, decSer := inferInstance,
    supportsSer := fun _ _ => true, defaultSer := fun _ => false,
    logicDefaultSer := fun _ => false, errorSer := false,
    resolveSer := fun s => if s == "alt" then some true else some false }

/-- Parameters of `plEnv2` (those of `plParams`; the unused parameters are `none`). Helper. -/
def plParams2 (U : List String) : HetParams (plEnv2 U) where
  semBasic := fun la l _ S b => ((plParams U).semBasic la l () S b).map fun r => ⟨r.sig, r.sub, r.ax⟩
  semNative := fun _ _ _ _ => none
  extToCurrent := fun _ => some ((), (), false)
  symName := fun _ (s : String) => s
  symOf := fun _ => plSymOf U
  symOf_spec := fun _ S n s h => plSymOf_spec U S n s h
  symByName := fun _ n => some n
  symByName_spec := fun _ n s h => by cases h; rfl
  subsigOf := fun _ _ _ => none
  subsigOf_spec := fun _ _ _ _ h => by cases h
  makeMorphism := fun _ _ _ => none
  makeMorphism_spec := fun _ _ _ _ _ h => by cases h
  makeMorphism2 := fun _ _ _ _ => none
  makeMorphism2_spec := fun _ _ _ _ _ h => by cases h
  depletingModule := fun _ _ _ _ => none
  depletingModule_spec := fun _ _ _ _ _ _ h => by cases h
  sameName := fun _ => plSameName U
  sameName_spec := fun _ A B p hp => plSameName_spec U A B p hp
  relativize := fun _ T => T
  theoryOfCorrespondences := fun _ _ _ _ _ => none
  colimit := fun _ => none
  fetch := fun _ => none

/-- The qualification `serialization alt`. Helper of this file. -/
def altSer : Qualification := .serialization (.curie none "alt")

/-- The basic OMS `props p` (propositional logic). -/
def innerO : OMS := .extending (.closable (.basic ⟨"props p", true⟩))

/-- The empty global environment of `plEnv2` with current serialization `false`. -/
def Γ0 : GEnv (plEnv2 uP) := (GEnv.empty (plEnv2 uP)).withCurrent ((), (), false)

/-- The current serialization of a result environment. -/
def curSer (r : Option (OmsRes (plEnv2 uP))) : Option Bool := r.map fun x => x.env.current.2.2


/-- The literal reading of QualifiedOMS in 10.3.3.7: the semantics of `O.oms` in `sem(Γ, O.qualification)`
and the formula returns the inner environment Γ'' unchanged. Helper of this file (second reading;
the transcription `semOMS` restores the current triple). -/
def semQualifiedLiteral {H : HetLogicEnv} (P : HetParams H) (Γ : GEnv H) (qs : List Qualification) (o : OMS) :
    Option (OmsRes H) := do
  let Γq ← semQuals Γ qs
  semOMS P Γq o

/-- DOL-O15, 10.3.3.7 QualifiedOMS: the transcription of the prose ("the change of context is local")
differs from the literal formula; in `plEnv2`, qualifying with `serialization alt` leaves the current
serialization `false` under the transcription (restored), but the formula's inner Γ'' has `true`. -/
theorem dol_o15_qualified_local_vs_formula :
    curSer (semOMS (plParams2 uP) Γ0 (.qualified [altSer] innerO)) = some false ∧
    curSer (semQualifiedLiteral (plParams2 uP) Γ0 [altSer] innerO) = some true := by
  decide +kernel

/-- DOL-O15 (general form): the transcription is the literal reading followed by restoring the
current triple of Γ, so the two readings agree exactly when the inner result already has Γ's
current triple. -/
theorem dol_o15_restore_step {H : HetLogicEnv} (P : HetParams H) (Γ : GEnv H) (qs : List Qualification)
    (o : OMS) :
    semOMS P Γ (.qualified qs o) =
      (semQualifiedLiteral P Γ qs o).map fun r => { r with env := r.env.withCurrent Γ.current } := by
  rw [semOMS]
  simp only [semQualifiedLiteral]
  cases hq : semQuals Γ qs with
  | none => rfl
  | some g =>
    show (semOMS P g o).bind _ = (semOMS P g o).map _
    cases semOMS P g o <;> rfl

/-! ## DOL-O18: keywords, 9.8.1.1 -/

/-- DOL-O18, 9.8.1.1: words the grammar (as transcribed: `Refinement.print` writes `interpreted`/`by`,
`ConsAnnot.keyword` writes `%satisfiable`/`%unsatisfiable`) uses are not in the keyword table; the
alignment semantics values the transcription prints are capitalised, against "Keywords are always
written lowercase" (`keywords_lowercase`), and not reserved either; and the annex M.7 identifier
`1:Bank` is neither an `Id` (`1`) nor a well-formed CURIE (prefix `1` is not an NCName). -/
theorem dol_o18_keyword_table :
    (isKeyword "interpreted" = false ∧ isKeyword "by" = false ∧
      isKeyword "%satisfiable" = false ∧ isKeyword "%unsatisfiable" = false) ∧
    ConsAnnot.satisfiable.keyword = "%satisfiable" ∧ ConsAnnot.unsatisfiable.keyword = "%unsatisfiable" ∧
    ([AlignmentSemantics.singleDomain, .globalDomain, .contextualizedDomain].all fun a =>
      a.print.toList.any Char.isUpper && !isKeyword a.print) = true ∧
    keywords.all (fun k => k.toList.all fun c => !c.isUpper) = true ∧
    isId "1" = false ∧ (IRI.curie (some "1") "Bank").wellFormed = false := by
  decide +kernel

/-! ## DOL-O19: sameName, 10.3 -/

/-- DOL-O19, 10.3: `sameName_I(Σ1, Σ2)` relates symbols of Σ1 (first component) to symbols of Σ2 (second)
by `sameName_spec`; so a symbol `b` of Σ2 that is not a symbol of Σ1 is in no pair as first component:
the relation is not reflexive on the symbols of Σ1 ∪ Σ2, hence cannot be "an equivalence relation"
(reading: an equivalence relation on the symbols of the two signatures) unless the symbols agree. -/
theorem dol_o19_sameName_not_reflexive {H : HetLogicEnv} (P : HetParams H) (l : H.Logic)
    (A B : (H.inst l).Sig) (b : (H.incl l).Sym)
    (_hB : (H.incl l).syms B b) (hA : ¬ (H.incl l).syms A b) :
    ∀ x, (b, x) ∉ P.sameName l A B := by
  intro x hx
  exact hA (P.sameName_spec l A B _ hx).1

/-- The signature `{p}` over the universe `{p, q}`. Helper of this file. -/
def sOnlyP : PSig uPQ := ⟨fun s => s = "p", fun s h => by
  simp only [decide_eq_true_eq] at h; subst h; simp [uPQ]⟩

/-- DOL-O19, concrete: in the propositional environment, `sameName` of `{p}` and `{p, q}` is `{(p, p)}`,
so `(q, q)` is missing although `q` is a symbol of the second signature. -/
theorem dol_o19_concrete :
    plSameName uPQ sOnlyP sPQ = [("p", "p")] ∧ sPQ.1 "q" = true ∧ sOnlyP.1 "q" = false := by
  decide +kernel

/-! ## DOL-O21, O22, O23: ambiguities of the OMS grammar, 9.5.2 -/

/-- DOL-O21, 9.5.2: an unbraced basic OMS `Person and Female` (OWL Manchester, annex M.4) and the
union OMS of the two references print to the same text, so the grammar (`BasicOMS ::= <language
specific>`) does not tell which is meant; the transcribed parser takes the union. -/
theorem dol_o21_basic_vs_union :
    (OMS.extending (.closable (.basic ⟨"Person and Female", false⟩))).print =
      (OMS.union (.extending (.closable (.ref (.curie none "Person") none))) none
        (.extending (.closable (.ref (.curie none "Female") none)))).print ∧
    OMS.extending (.closable (.basic ⟨"Person and Female", false⟩)) ≠
      OMS.union (.extending (.closable (.ref (.curie none "Person") none))) none
        (.extending (.closable (.ref (.curie none "Female") none))) ∧
    parseOMS "Person and Female" =
      some (OMS.union (.extending (.closable (.ref (.curie none "Person") none))) none
        (.extending (.closable (.ref (.curie none "Female") none)))) := by
  decide +kernel

/-- The text inside the braces of `{ t }`. Helper of this file. -/
def unbrace (s : String) : Option String :=
  match s.toList with
  | '{' :: ' ' :: r =>
    match r.reverse with
    | '}' :: ' ' :: r' => some (String.ofList r'.reverse)
    | _ => none
  | _ => none

/-- Reading of `{ t }` by `ClosableOMS ::= '{' BasicOMS '}'` (9.5.2). Helper of this file. -/
def readBracedBasic (s : String) : Option OMS :=
  (unbrace s).map fun t => .extending (.closable (.basic ⟨t, true⟩))

/-- Reading of `{ t }` by `GroupOMS ::= '{' OMS '}'` (9.5.2): the inner text parsed as an OMS. Helper. -/
def readGroup (s : String) : Option OMS := (unbrace s).bind parseOMS

/-- DOL-O22, 9.5.2: `{ A }` is matched by both productions, with different results (a braced basic OMS
with text `A`, or the reference `A`); `parseOMS` takes the group reading. -/
theorem dol_o22_braces_two_readings :
    readBracedBasic "{ A }" = some (.extending (.closable (.basic ⟨"A", true⟩))) ∧
    readGroup "{ A }" = some (.extending (.closable (.ref (.curie none "A") none))) ∧
    readBracedBasic "{ A }" ≠ readGroup "{ A }" ∧
    parseOMS "{ A }" = readGroup "{ A }" := by
  decide +kernel

/-- DOL-O23, 9.5.2: `A keep X` is both `'keep' InterfaceSignature` (X an IRI of the signature) and
`'keep' LogicRef` (X an IRI naming a logic): the two abstract values differ but print identically. -/
theorem dol_o23_keep_two_readings :
    OMS.approximation (.extending (.closable (.ref (.curie none "A") none))) .keep
        (some [.curie none "X"]) none ≠
      OMS.approximation (.extending (.closable (.ref (.curie none "A") none))) .keep
        none (some (.curie none "X")) ∧
    (OMS.approximation (.extending (.closable (.ref (.curie none "A") none))) .keep
        (some [.curie none "X"]) none).print =
      (OMS.approximation (.extending (.closable (.ref (.curie none "A") none))) .keep
        none (some (.curie none "X"))).print := by
  decide +kernel

/-! ## DOL-O24: default language for a logic, 10.3 -/

/-- A propositional environment with two languages, both having the (only) logic as default logic and
`d` as "the default language for the logic". Helper of this file, a variant of `plEnv`. -/
def envL (d : Bool) : HetLogicEnv :=
  { plEnv [] with
    Lang := Bool, decLang := inferInstance, langs := [false, true],
    supportsLogic := fun _ _ => true, supportsSer := fun _ _ => true,
    defaultLogic := fun _ => (), defaultSer := fun _ => (),
    logicDefaultLang := fun _ => d, errorLang := false,
    resolveLang := fun _ => some false }

/-- DOL-O24, 10.3: the data that the text requires of a language (supported logics and serializations,
default logic, default serialization) is the same in `envL true` and `envL false`, and both languages have
the same default logic; yet "the default language for the logic" (used by 10.3.3.10 and 10.3.3.12) is
`true` in one and `false` in the other: the required data does not determine it. -/
theorem dol_o24_default_language_undetermined :
    (∀ L l, (envL true).supportsLogic L l = (envL false).supportsLogic L l) ∧
    (∀ L s, (envL true).supportsSer L s = (envL false).supportsSer L s) ∧
    (∀ L, (envL true).defaultLogic L = (envL false).defaultLogic L) ∧
    (∀ L, (envL true).defaultSer L = (envL false).defaultSer L) ∧
    (envL true).defaultLogic false = (envL true).defaultLogic true ∧
    (envL true).logicDefaultLang () = true ∧ (envL false).logicDefaultLang () = false := by
  exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

end LeanSemanticWeb.Specs.Dol.DefectProofs
