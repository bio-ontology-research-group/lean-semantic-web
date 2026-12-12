import Owl2Verify.SemWeb.Full.Dol.SemMap
/-!
  Owl2Verify.SemWeb.Full.Dol.SemDoc

  DOL 1.0, clause 10.3.1 "Semantics of Documents": native documents, libraries (10.3.1.1), lists
  of library items (10.3.1.2), library items including library imports (10.3.1.3); the
  dispatcher for definitions. Library imports dereference the imported library's IRI
  (`HetParams.fetch`) and analyse it recursively; the recursion carries a fuel bound (the
  maximal nesting depth of imports), a modelling device only.
-/

namespace Owl2Verify.SemWeb.Full.Dol

variable {H : HetLogicEnv} (P : HetParams H)

/-- 10.3.1 semantics of a native document: `Γ'0 = Γ∅.{current = (lang, logic, ser)}` from the file
    extension, then `Γi = Γ(i-1)[postfixLogicIRI(IRI, li) ↦ semNative(lang,li,ser)(D)]` for the
    logics `l1, ..., ln` supported by `lang` ("if the OMS ... does not conform with the logic ...,
    sem(nativeDocument) will be undefined"). -/
def semNativeDoc (d : NativeDocument) : Option (GEnv H) := do
  let cur ← P.extToCurrent d.fileExtension
  let Γ0 := (GEnv.empty H).withCurrent cur
  (H.logics.filter (H.supportsLogic cur.1)).foldlM (fun Γ l => do
    let s ← P.semNative cur.1 l cur.2.2 d
    pure (Γ.set (postfixLogicIRI d.iri (H.logicName l)) (.oms s))) Γ0

/-- 9.3.2.1 / 10.3.1.3 semantics of definitions (OMS, network, mapping definitions). -/
def semDefinition (Γ : GEnv H) : Definition → Option (GEnv H × Prop)
  | .oms d => semOMSDef P Γ d
  | .network d => semNetDef Γ d
  | .mapping d => semMapDef P Γ d

/-- 10.3.1 semantics of documents, with 10.3.1.1 (libraries: `Γ1 = Γ∅.{prefix = PMap}`,
    `Γ2 = sem(Γ1, qualification)`, `Γ' = sem(Γ2, libraryItems)`; the library name is discarded),
    10.3.1.2 (items left to right) and 10.3.1.3 (`sem(Γ, libImport) = Γ ∪ Γ'` with
    `Γ' = sem(anIRI)`). -/
def semDocument : Nat → Document → Option (GEnv H × Prop)
  | 0, _ => none
  | _ + 1, .native d => (semNativeDoc P d).map fun Γ => (Γ, True)
  | n + 1, .library lib => do
    let Γ1 := (GEnv.empty H).withPrefix (lib.prefixMap.getD [])
    let Γ2 ← semQual Γ1 lib.qualification
    lib.items.foldlM (fun (acc : GEnv H × Prop) item =>
      match item with
      | .import_ nm => do
        let iri ← acc.1.resolve nm
        let doc ← P.fetch iri
        let (Γ', ok') ← semDocument n doc
        let Γ'' ← acc.1.union Γ'
        pure (Γ'', acc.2 ∧ ok')
      | .definition d => do
        let (Γ', ok') ← semDefinition P acc.1 d
        pure (Γ', acc.2 ∧ ok')
      | .qualification q => do
        let Γ' ← semQual acc.1 q
        pure (Γ', acc.2)) (Γ2, True)

/-- A document has a defined semantics (2.6 "full DOL reasoning, i.e., checking whether an DOL
    document has a defined semantics"), for some import depth. -/
def DocDefined (d : Document) : Prop := ∃ n Γ ok, semDocument P n d = some (Γ, ok) ∧ ok

/-- 10.3.1.3 `Γ ∪ Γ'` is undefined as soon as both global environments bind the same prefix: a
    library that imports another library declaring one of its own prefixes (as the libraries of
    annex M do: "repeat prefix declarations from above") has no semantics. -/
theorem union_shared_prefix (Γ1 Γ2 : GEnv H) (b1 b2 : PrefixBinding) (h1 : b1 ∈ Γ1.prefix_)
    (h2 : b2 ∈ Γ2.prefix_) (hp : b1.pfx = b2.pfx) : Γ1.union Γ2 = none := by
  unfold GEnv.union
  have : (Γ1.prefix_.any fun b => Γ2.prefix_.any fun b' => b'.pfx == b.pfx) = true := by
    rw [List.any_eq_true]
    refine ⟨b1, h1, ?_⟩
    rw [List.any_eq_true]
    exact ⟨b2, h2, by simp [hp]⟩
  simp [this]

end Owl2Verify.SemWeb.Full.Dol
