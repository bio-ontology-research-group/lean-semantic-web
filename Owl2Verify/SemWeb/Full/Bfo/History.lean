import Owl2Verify.SemWeb.Full.Bfo.Participation

/-!
# BFO 2020 CLIF module `history.cl`

Literal transcription of every axiom of `21838-2/common-logic/history.cl`
(`cl:ttl` name `https://basic-formal-ontology.org/2020/formulas/clif/history.cl`), in file order.
Each `ax_<label>` is the axiom as a `Prop` about an interpretation `M`; the structure
`History` collects the axioms of the module, and `History.labels` lists their labels in
file order. Axioms that also occur in an earlier module are not redefined: the field
refers to the earlier definition (the generator checked that the formulas are identical).
`cl:outdiscourse`: participates-in exists-at instance-of has-history history-of.
-/

namespace Owl2Verify.SemWeb.Full.Bfo

variable {D : Type}

/-- [abx-1] `history.cl`: "history-of and has-history are inverse relations [abx-1]" -/
def ax_abx_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.historyOf a b) ↔
     (M.hasHistory b a)))

/-- [zek-1] `history.cl`: "history-of is functional on second argument [zek-1]" -/
def ax_zek_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.historyOf p q) ∧ (M.historyOf p r)) →
     (q = r)))

/-- [woe-1] `history.cl`: "history-of is functional on first argument [woe-1]" -/
def ax_woe_1 (M : Interp D) : Prop :=
  (∀ p q r : D,
    (((M.historyOf p q) ∧ (M.historyOf r q)) →
     (p = r)))

/-- [vvy-1] `history.cl`: "every history is the history of something [vvy-1]" -/
def ax_vvy_1 (M : Interp D) : Prop :=
  (∀ h : D,
    ((∃ t : D,
       (M.instanceOf h (M.u .history) t)) →
     (∃ m : D,
       (M.historyOf h m))))

/-- [okt-1] `history.cl`: "every material-entity has a history [okt-1]" -/
def ax_okt_1 (M : Interp D) : Prop :=
  (∀ m : D,
    ((∃ t : D,
       (M.instanceOf m (M.u .materialEntity) t)) →
     (∃ h : D,
       (M.historyOf h m))))

/-- [lga-1] `history.cl`: "a material entity participates in its history [lga-1]" -/
def ax_lga_1 (M : Interp D) : Prop :=
  (∀ h m : D,
    ((M.historyOf h m) →
     (∀ t : D,
       ((M.existsAt m t) →
        (M.participatesIn m h t)))))

/-- [uzz-1] `history.cl`: "material entity and its history exist at exactly the same times [uzz-1]" -/
def ax_uzz_1 (M : Interp D) : Prop :=
  (∀ m h : D,
    ((M.historyOf h m) →
     (∀ t : D,
       ((M.instanceOf m (M.u .materialEntity) t) ↔
        (M.instanceOf h (M.u .history) t)))))

/-- [rph-1] `history.cl`: "history-of has domain history and range material-entity [rph-1]" -/
def ax_rph_1 (M : Interp D) : Prop :=
  (∀ a b : D,
    ((M.historyOf a b) →
     ((∃ t : D,
        (M.instanceOf a (M.u .history) t)) ∧ (∃ t : D,
        (M.instanceOf b (M.u .materialEntity) t)))))

/-- All 8 axioms of `history.cl`, one field per axiom, in file order. -/
structure History (M : Interp D) : Prop where
  /-- [abx-1] -/
  abx_1 : ax_abx_1 M
  /-- [zek-1] -/
  zek_1 : ax_zek_1 M
  /-- [woe-1] -/
  woe_1 : ax_woe_1 M
  /-- [vvy-1] -/
  vvy_1 : ax_vvy_1 M
  /-- [okt-1] -/
  okt_1 : ax_okt_1 M
  /-- [lga-1] -/
  lga_1 : ax_lga_1 M
  /-- [uzz-1] -/
  uzz_1 : ax_uzz_1 M
  /-- [rph-1] -/
  rph_1 : ax_rph_1 M

/-- The labels of `history.cl`, in file order (8 axioms). -/
def History.labels : List String :=
  ["abx-1",
   "zek-1",
   "woe-1",
   "vvy-1",
   "okt-1",
   "lga-1",
   "uzz-1",
   "rph-1"]

theorem History.labels_length : History.labels.length = 8 := by decide

end Owl2Verify.SemWeb.Full.Bfo
