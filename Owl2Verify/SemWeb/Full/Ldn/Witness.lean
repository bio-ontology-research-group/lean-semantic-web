import Owl2Verify.SemWeb.Full.Ldn.Receiver
/-!
  Owl2Verify.SemWeb.Full.Ldn.Witness

  The hypotheses of the receiver theorems are satisfiable: an environment `wEnv` that meets
  `Env.WF` (its RDF "syntax" is a length-prefixed encoding of graphs with a proved decoder)
  and a configuration that meets `RConfig.WF`.  So `ref_conforms` and `ref_should` are not
  vacuous: `witness_conforms`, `witness_should`.
-/

namespace Owl2Verify.SemWeb.Full.Ldn
namespace Witness

/-! ## A self-delimiting encoding of graphs as character lists -/

/-- A string as unary length, a dot, the characters. -/
def encS (s : List Char) : List Char := s.map (fun _ => 'x') ++ '.' :: s

/-- Count leading `x`. -/
def countX : List Char → Nat × List Char
  | 'x' :: r => ((countX r).1 + 1, (countX r).2)
  | r => (0, r)

/-- Decode one string. -/
def decS (l : List Char) : Option (List Char × List Char) :=
  match countX l with
  | (n, '.' :: r) => if n ≤ r.length then some (r.take n, r.drop n) else none
  | _ => none

theorem countX_enc (s t : List Char) :
    countX (s.map (fun _ => 'x') ++ '.' :: t) = (s.length, '.' :: t) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [countX, ih]

theorem decS_enc (s rest : List Char) : decS (encS s ++ rest) = some (s, rest) := by
  unfold decS encS
  rw [List.append_assoc, List.cons_append, countX_enc]
  simp

/-- Encode a term. -/
def encT : Term → List Char
  | .iri s => 'i' :: encS s.toList
  | .bnode s => 'b' :: encS s.toList
  | .lit l d none => 'l' :: encS l.toList ++ encS d.toList
  | .lit l d (some t) => 'm' :: encS l.toList ++ encS d.toList ++ encS t.toList

/-- Decode a term. -/
def decT : List Char → Option (Term × List Char)
  | 'i' :: r => (decS r).map (fun p => (.iri (String.ofList p.1), p.2))
  | 'b' :: r => (decS r).map (fun p => (.bnode (String.ofList p.1), p.2))
  | 'l' :: r =>
    match decS r with
    | some (l, r1) => (decS r1).map (fun p => (.lit (String.ofList l) (String.ofList p.1) none, p.2))
    | none => none
  | 'm' :: r =>
    match decS r with
    | some (l, r1) =>
      match decS r1 with
      | some (d, r2) =>
        (decS r2).map (fun p => (.lit (String.ofList l) (String.ofList d) (some (String.ofList p.1)), p.2))
      | none => none
    | none => none
  | _ => none

theorem decT_enc (t : Term) (rest : List Char) : decT (encT t ++ rest) = some (t, rest) := by
  cases t with
  | iri s => simp [encT, decT, decS_enc]
  | bnode s => simp [encT, decT, decS_enc]
  | lit l d o =>
    cases o with
    | none => simp [encT, decT, List.append_assoc, decS_enc]
    | some x => simp [encT, decT, List.append_assoc, decS_enc]

/-- Encode a triple. -/
def encTr (t : Triple) : List Char := encT t.s ++ encS t.p.toList ++ encT t.o

/-- Decode a triple. -/
def decTr (l : List Char) : Option (Triple × List Char) :=
  match decT l with
  | some (s, r1) =>
    match decS r1 with
    | some (p, r2) => (decT r2).map (fun q => (⟨s, String.ofList p, q.1⟩, q.2))
    | none => none
  | none => none

theorem decTr_enc (t : Triple) (rest : List Char) : decTr (encTr t ++ rest) = some (t, rest) := by
  unfold decTr encTr
  simp [List.append_assoc, decT_enc, decS_enc]

/-- Encode a graph: `t` before each triple, `e` at the end. -/
def encG : Graph → List Char
  | [] => ['e']
  | t :: g => 't' :: encTr t ++ encG g

/-- Decode a graph, with fuel. -/
def decG : Nat → List Char → Option Graph
  | _, ['e'] => some []
  | n + 1, 't' :: r =>
    match decTr r with
    | some (t, r') => (decG n r').map (t :: ·)
    | none => none
  | _, _ => none

theorem decG_enc (g : Graph) : ∀ n, g.length < n → decG n (encG g) = some g := by
  induction g with
  | nil => intro n _; cases n <;> rfl
  | cons t g ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [encG, decG, List.cons_append, decTr_enc]
      rw [ih n (by simp at hn; omega)]
      rfl

theorem encG_length (g : Graph) : g.length < (encG g).length := by
  induction g with
  | nil => simp [encG]
  | cons t g ih => simp [encG]; omega

/-! ## The witness environment -/

def wNegotiate (a : Option String) (av : List String) : Option String :=
  match a with
  | some x => if x ∈ av then some x else av.head?
  | none => av.head?

/-- The URL without fragment. -/
def stripF : List Char → List Char
  | [] => []
  | c :: cs => if c = '#' then [] else c :: stripF cs

def wEnv : Env where
  parseMediaType := refParseMediaType
  parseLinks := refParseLinks
  resolve _ r := r
  stripFragment u := String.ofList (stripF u.toList)
  hasFragment u := u.toList.contains '#'
  parseRdf _ _ s := decG s.toList.length s.toList
  serialize _ _ g := some (String.ofList (encG g))
  negotiate := wNegotiate
  isLoopback _ := false
  isHttps _ := true

theorem stripF_noHash (l : List Char) : (stripF l).contains '#' = false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = '#'
    · simp [stripF, h]
    · simp only [stripF, h, ↓reduceIte]
      simp at ih ⊢
      exact ⟨fun e => h e.symm, ih⟩

theorem stripF_id (l : List Char) (h : l.contains '#' = false) : stripF l = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp at h
    have ha : a ≠ '#' := fun e => h.1 e.symm
    have hl : l.contains '#' = false := by simp; exact h.2
    simp only [stripF, ha, ↓reduceIte, ih hl]

theorem wEnv_WF : wEnv.WF where
  strip_noFrag u := by simp only [wEnv, String.toList_ofList, stripF_noHash]
  strip_id u h := by
    simp only [wEnv] at h ⊢
    rw [stripF_id _ h]; simp
  roundTrip m b g s h := by
    simp only [wEnv, Option.some.injEq] at h ⊢
    subst h
    simp only [String.toList_ofList]
    exact decG_enc g _ (encG_length g)
  jsonLd_total b g := rfl
  negotiate_mem a av m h := by
    simp only [wEnv, wNegotiate] at h
    cases a with
    | none => exact List.mem_of_mem_head? h
    | some x =>
      simp only at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; assumption
      · exact List.mem_of_mem_head? h
  negotiate_jsonLd av h := by simp [wEnv, wNegotiate, h]
  negotiate_none av h := by
    cases av with
    | nil => exact absurd rfl h
    | cons a l => rfl

def wCfg : RConfig where
  mint i _ := i ++ "n"

theorem wCfg_WF : RConfig.WF wEnv wCfg where
  mint_ne i k h := by
    have := congrArg String.length h
    simp [wCfg, String.length_append] at this
  acceptPost := by decide +kernel
  jsonLdType := by decide +kernel

/-- The hypotheses of `ref_conforms` can be met. -/
theorem witness_conforms : ReceiverConforms wEnv (refReceiver wEnv wCfg) :=
  ref_conforms wEnv wCfg wEnv_WF wCfg_WF

/-- The hypotheses of `ref_should` can be met. -/
theorem witness_should : ReceiverShould wEnv (refReceiver wEnv wCfg) :=
  ref_should wEnv wCfg wEnv_WF wCfg_WF

end Witness
end Owl2Verify.SemWeb.Full.Ldn
