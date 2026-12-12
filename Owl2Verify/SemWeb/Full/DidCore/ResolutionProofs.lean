import Owl2Verify.SemWeb.Full.DidCore.Resolution
/-!
# DID Core v1.0, Section 7: the reference resolver and dereferencer meet the contracts

* `refResolve_contract` : over a well-formed registry, `refResolve` satisfies every clause
  of `ResolveContract` (7.1, 7.1.2, 7.1.3).
* `refResolveRepr_contract` : `refResolveRepr` satisfies `ResolveReprContract`.
* `refDeref_contract` : for every `resolve` function that satisfies `ResolveContract`,
  `refDeref` satisfies `DerefContract` (7.2, 7.2.2).
-/

namespace Owl2Verify.SemWeb.Full.DidCore

/-! ## List helpers -/

theorem mem_indexed {α : Type} : ∀ (l : List α) (n : Nat) (p : α × Nat), p ∈ indexed l n → p.1 ∈ l
  | [], _, _, h => by cases h
  | x :: r, n, p, h => by
    simp only [indexed, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_indexed r (n + 1) p h)

theorem lastOpt_mem {α : Type} : ∀ (l : List α) (x : α), lastOpt l = some x → x ∈ l
  | [], _, h => by cases h
  | [y], x, h => by simp [lastOpt] at h; subst h; exact List.mem_cons_self
  | _ :: y :: r, x, h => by
    simp only [lastOpt] at h
    exact List.mem_cons_of_mem _ (lastOpt_mem (y :: r) x h)

theorem nthOpt_mem {α : Type} : ∀ (l : List α) (n : Nat) (x : α), nthOpt l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | y :: _, 0, x, h => by simp [nthOpt] at h; subst h; exact List.mem_cons_self
  | _ :: r, n + 1, x, h => by
    simp only [nthOpt] at h
    exact List.mem_cons_of_mem _ (nthOpt_mem r n x h)

theorem head?_mem {α : Type} : ∀ (l : List α) (x : α), l.head? = some x → x ∈ l
  | [], _, h => by cases h
  | y :: _, x, h => by simp at h; subst h; exact List.mem_cons_self

theorem selectVersion_mem (vs : List Version) (opts : Metadata) (i : Nat) (v : Version)
    (h : selectVersion vs opts = some (i, v)) : v ∈ vs := by
  unfold selectVersion at h
  split at h
  · rcases Option.map_eq_some_iff.1 h with ⟨p, hp, he⟩
    injection he with _ he; subst he
    exact mem_indexed vs 0 p (List.mem_of_find?_eq_some hp)
  · split at h
    · cases h
    · rcases Option.map_eq_some_iff.1 h with ⟨p, hp, he⟩
      injection he with _ he; subst he
      exact mem_indexed vs 0 p (List.mem_filter.1 (lastOpt_mem _ p hp)).1
  · rcases Option.map_eq_some_iff.1 h with ⟨p, hp, he⟩
    injection he with _ he; subst he
    exact mem_indexed vs 0 p (lastOpt_mem _ p hp)

/-! ## `refResolve` -/

theorem refResolve_cases (vdr : Vdr) (did : String) (opts : Metadata) :
    (isDid did = false ∧ refResolve vdr did opts = resolveError "invalidDid") ∨
    refResolve vdr did opts = resolveError "notFound" ∨
    (∃ st i v, vdr.lookup did = some st ∧ selectVersion st.versions opts = some (i, v) ∧
      refResolve vdr did opts = ResolveResult.mk {} (some v.doc) (docMetaFor st i v)) := by
  by_cases hd : isDid did = true
  · cases hl : vdr.lookup did with
    | none => right; left; simp [refResolve, hd, hl]
    | some st =>
      cases hs : selectVersion st.versions opts with
      | none => right; left; simp [refResolve, hd, hl, hs]
      | some p =>
        obtain ⟨i, v⟩ := p
        right; right; exact ⟨st, i, v, rfl, hs, by simp [refResolve, hd, hl, hs]⟩
  · have hd' : isDid did = false := by simpa using hd
    exact Or.inl ⟨hd', by simp [refResolve, hd']⟩

theorem docMetaFor_ok (P : Params) (vdr : Vdr) (hw : VdrWf P vdr) (did : String) (st : DidState)
    (hl : vdr.lookup did = some st) (i : Nat) (v : Version) (hv : v ∈ st.versions) :
    docMetaOk did (docMetaFor st i v) = true := by
  obtain ⟨_, hall, heq, hcan⟩ := hw did st hl
  have hver : ∀ w ∈ st.versions, isNormalizedDateTime w.time = true ∧ isAscii w.versionId = true :=
    fun w hw' => ⟨(hall w hw').2.2.1, (hall w hw').2.2.2⟩
  unfold docMetaOk docMetaFor
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, heq⟩, hcan⟩, by decide⟩
  · cases h : st.versions.head? with
    | none => rfl
    | some w => simpa using (hver w (head?_mem _ w h)).1
  · by_cases hi : i = 0
    · simp [hi]
    · simpa [hi] using (hver v hv).1
  · cases h : nthOpt st.versions (i + 1) with
    | none => rfl
    | some w => simpa using (hver w (nthOpt_mem _ _ w h)).1
  · simpa using (hver v hv).2
  · cases h : nthOpt st.versions (i + 1) with
    | none => rfl
    | some w => simpa using (hver w (nthOpt_mem _ _ w h)).2

/-- 7.1: the reference resolver satisfies the `resolve` contract over any well-formed
registry. -/
theorem refResolve_contract (P : Params) (vdr : Vdr) (hw : VdrWf P vdr) :
    ResolveContract P (refResolve vdr) where
  invalidDid := by
    intro did opts hd
    simp [refResolve, hd, resolveError]
  errorKeyword := by
    intro did opts e he
    rcases refResolve_cases vdr did opts with ⟨_, h⟩ | h | ⟨st, i, v, _, _, h⟩ <;>
      rw [h] at he <;> simp [resolveError] at he <;> subst he <;> decide
  errorEmpty := by
    intro did opts e he
    rcases refResolve_cases vdr did opts with ⟨_, h⟩ | h | ⟨st, i, v, _, _, h⟩ <;>
      rw [h] at he ⊢ <;> simp [resolveError] at he ⊢ <;> rfl
  success := by
    intro did opts he
    rcases refResolve_cases vdr did opts with ⟨_, h⟩ | h | ⟨st, i, v, hl, hs, h⟩
    · rw [h] at he; simp [resolveError] at he
    · rw [h] at he; simp [resolveError] at he
    · rw [h]
      have hv := selectVersion_mem _ _ _ _ hs
      have hall := (hw did st hl).2.1 v hv
      exact ⟨v.doc, rfl, hall.1, hall.2.1, docMetaFor_ok P vdr hw did st hl i v hv⟩
  noContentType := by
    intro did opts
    rcases refResolve_cases vdr did opts with ⟨_, h⟩ | h | ⟨st, i, v, _, _, h⟩ <;> rw [h] <;> rfl
  metaOk := by
    intro did opts
    rcases refResolve_cases vdr did opts with ⟨_, h⟩ | h | ⟨st, i, v, _, _, h⟩ <;> rw [h] <;> rfl

/-! ## `refResolveRepr` -/

theorem reprStep_cases (P : Params) (doc : Value) (mt : String) (rse : Rse) (dm : DocMeta) :
    reprStep P doc mt rse dm = resolveReprError "representationNotSupported" ∨
    ∃ j, produceFor P mt doc rse = .ok (j, mt) ∧ supportedMediaTypes.contains mt = true ∧
      reprStep P doc mt rse dm = ResolveReprResult.mk { contentType := some mt } j.print dm := by
  by_cases hs : supportedMediaTypes.contains mt = true
  · cases hp : produceFor P mt doc rse with
    | error _ => left; simp [reprStep, hs, hp]
    | ok r =>
      obtain ⟨j, ct⟩ := r
      by_cases hc : ct = mt
      · subst hc
        have hm : ct ∈ supportedMediaTypes := by simpa using hs
        right; refine ⟨j, rfl, hs, ?_⟩
        simp [reprStep, hm, hp]
      · left; simp [reprStep, hs, hp, hc]
  · left
    have : (!supportedMediaTypes.contains mt) = true := by simpa using hs
    unfold reprStep; rw [if_pos this]

theorem refResolveRepr_cases (P : Params) (vdr : Vdr) (did : String) (opts : Metadata) :
    (∃ e, (refResolve vdr did opts).didResolutionMetadata.error = some e ∧
      refResolveRepr P vdr did opts = resolveReprError e) ∨
    refResolveRepr P vdr did opts = resolveReprError "notFound" ∨
    refResolveRepr P vdr did opts = resolveReprError "representationNotSupported" ∨
    ∃ doc j, (refResolve vdr did opts).didResolutionMetadata.error = none ∧
      (refResolve vdr did opts).didDocument = some doc ∧
      produceFor P (acceptOf opts) doc (rseOf vdr did opts) = .ok (j, acceptOf opts) ∧
      supportedMediaTypes.contains (acceptOf opts) = true ∧
      refResolveRepr P vdr did opts = ResolveReprResult.mk { contentType := some (acceptOf opts) }
        j.print (refResolve vdr did opts).didDocumentMetadata := by
  cases h1 : (refResolve vdr did opts).didResolutionMetadata.error with
  | some e => exact Or.inl ⟨e, rfl, by simp [refResolveRepr, h1]⟩
  | none =>
    cases h2 : (refResolve vdr did opts).didDocument with
    | none => right; left; simp [refResolveRepr, h1, h2]
    | some doc =>
      have e : refResolveRepr P vdr did opts = reprStep P doc (acceptOf opts) (rseOf vdr did opts)
          (refResolve vdr did opts).didDocumentMetadata := by simp [refResolveRepr, h1, h2]
      rcases reprStep_cases P doc (acceptOf opts) (rseOf vdr did opts)
        (refResolve vdr did opts).didDocumentMetadata with h | ⟨j, hp, hs, h⟩
      · exact Or.inr (Or.inr (Or.inl (e.trans h)))
      · exact Or.inr (Or.inr (Or.inr ⟨doc, j, rfl, rfl, hp, hs, e.trans h⟩))

/-- 7.1: the reference `resolveRepresentation` satisfies its contract. -/
theorem refResolveRepr_contract (P : Params) (vdr : Vdr) (hw : VdrWf P vdr) :
    ResolveReprContract P (refResolveRepr P vdr) where
  invalidDid := by
    intro did opts hd
    have h := (refResolve_contract P vdr hw).invalidDid did opts hd
    unfold refResolveRepr
    simp only [h, resolveReprError]
  errorKeyword := by
    intro did opts e he
    have hk := (refResolve_contract P vdr hw).errorKeyword did opts
    rcases refResolveRepr_cases P vdr did opts with ⟨e', h1, h⟩ | h | h | ⟨doc, j, _, _, _, _, h⟩ <;>
      rw [h] at he <;> simp [resolveReprError] at he
    · subst he; exact hk _ h1
    · subst he; decide
    · subst he; decide
  errorEmpty := by
    intro did opts e he
    rcases refResolveRepr_cases P vdr did opts with ⟨e', h1, h⟩ | h | h | ⟨doc, j, _, _, _, _, h⟩ <;>
      rw [h] at he ⊢ <;> simp [resolveReprError] at he ⊢ <;> rfl
  success := by
    intro did opts he
    rcases refResolveRepr_cases P vdr did opts with ⟨e', h1, h⟩ | h | h | ⟨doc, j, h1, h2, hp, hs, h⟩ <;>
      rw [h] at he ⊢ <;> simp [resolveReprError] at he
    obtain ⟨doc', hd', _, hid, hmeta⟩ := (refResolve_contract P vdr hw).success did opts h1
    rw [h2] at hd'; injection hd' with hd'; subst hd'
    refine ⟨acceptOf opts, doc, rseOf vdr did opts, j, rfl, ?_, hp, rfl, hid, hmeta⟩
    simp [supportedMediaTypes, mtJson, mtJsonLd] at hs
    rcases hs with hs | hs <;> rw [hs] <;> decide

/-! ## `refDeref` -/

theorem didUrlParts_none {s : String} (h : isDidUrl s = false) : didUrlParts? s = none := by
  unfold isDidUrl isDidUrlL at h
  unfold didUrlParts?
  cases hs : splitDidUrl s.toList with
  | none => rfl
  | some u => rw [hs] at h; simp [h]

theorem selectContent_document (P : Params) (pd : DidUrlParts → Value → Option Content)
    (u : DidUrlParts) (ps : List (String × String)) (doc : Value) (cm : Metadata)
    (d : Value) (cm' : Metadata) (h : selectContent P pd u ps doc cm = .ok (.document d, cm')) :
    (d = doc ∧ cm' = cm) ∨ cm' = [] := by
  unfold selectContent at h
  split at h
  · injection h with h; injection h with h1 h2; injection h1 with h1
    exact Or.inl ⟨h1.symm, h2.symm⟩
  · cases ho : selectOther P pd u ps doc with
    | ok c => rw [ho] at h; injection h with h; injection h with _ h2; exact Or.inr h2.symm
    | error e => rw [ho] at h; cases h

theorem derefResolved_document (P : Params) (pd : DidUrlParts → Value → Option Content)
    (u : DidUrlParts) (ps : List (String × String)) (r : ResolveResult) (d : Value) (cm : Metadata)
    (h : derefResolved P pd u ps r = .ok (.document d, cm)) :
    (r.didResolutionMetadata.error = none ∧ r.didDocument = some d ∧
      cm = r.didDocumentMetadata.toMetadata) ∨ cm = [] := by
  unfold derefResolved at h
  cases he : r.didResolutionMetadata.error with
  | some e => rw [he] at h; cases h
  | none =>
    cases hd : r.didDocument with
    | none => rw [he, hd] at h; cases h
    | some doc =>
      rw [he, hd] at h
      rcases selectContent_document P pd u ps doc _ d cm h with ⟨rfl, rfl⟩ | rfl
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr rfl

theorem derefCore_document (P : Params) (R : ResolveFn) (hR : ResolveContract P R)
    (pd : DidUrlParts → Value → Option Content) (url : String) (d : Value) (cm : Metadata)
    (h : derefCore P R pd url = .ok (.document d, cm)) :
    ∃ dm : DocMeta, cm = dm.toMetadata ∧ docMetaOk (docId d) dm = true := by
  unfold derefCore at h
  cases hp : didUrlParts? url with
  | none => rw [hp] at h; cases h
  | some u =>
    rw [hp] at h
    simp only at h
    split at h
    · rcases derefResolved_document P pd u _ _ d cm h with ⟨h1, h2, rfl⟩ | rfl
      · obtain ⟨doc', hd', _, hid, hmeta⟩ := hR.success _ _ h1
        rw [h2] at hd'; injection hd' with hd'; subst hd'
        exact ⟨_, rfl, hid ▸ hmeta⟩
      · exact ⟨{}, rfl, rfl⟩
    · cases h

/-- 7.2: the reference dereferencer satisfies the `dereference` contract whenever the
resolver it uses satisfies the `resolve` contract. -/
theorem refDeref_contract (P : Params) (R : ResolveFn) (hR : ResolveContract P R)
    (pd : DidUrlParts → Value → Option Content) : DerefContract (refDeref P R pd) where
  invalidDidUrl := by
    intro u opts h
    have hn := didUrlParts_none h
    have : derefCore P R pd u = .error "invalidDidUrl" := by
      unfold derefCore; rw [hn]
    unfold refDeref; rw [this]; rfl
  errorKeyword := by
    intro u opts e he
    unfold refDeref at he
    split at he
    · rename_i e0 _
      simp only [Option.some.injEq] at he
      subst he
      by_cases hk : isKeyword e0 = true
      · simp [hk]
      · simp [hk]; decide
    · simp at he
  errorEmpty := by
    intro u opts e he
    unfold refDeref at he ⊢
    split at he
    · exact ⟨rfl, rfl⟩
    · simp at he
  successContent := by
    intro u opts he
    unfold refDeref at he ⊢
    split at he
    · simp at he
    · rfl
  documentMeta := by
    intro u opts doc h
    unfold refDeref at h ⊢
    split at h
    · cases h
    · rename_i c cm hc
      injection h with h; subst h
      exact derefCore_document P R hR pd u doc cm hc
  contentTypeAscii := by
    intro u opts ct h
    unfold refDeref at h
    split at h
    · simp at h
    · split at h
      · injection h with h; subst h; decide
      · cases h

end Owl2Verify.SemWeb.Full.DidCore
