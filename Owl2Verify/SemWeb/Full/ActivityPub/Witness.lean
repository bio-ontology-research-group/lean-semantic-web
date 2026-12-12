import Owl2Verify.SemWeb.Full.ActivityPub.ProofsIn
/-!
  Owl2Verify.SemWeb.Full.ActivityPub.Witness

  The hypotheses of the main theorems can be met: an environment satisfying `Env.WF` and a
  configuration satisfying `Config.WF`, and the conformance theorems instantiated with them.
-/

namespace Owl2Verify.SemWeb.Full.ActivityPub

/-- A witness environment: origin `h`, minted identifiers `h`, `ha`, `haa`, ... -/
def wEnv : Env where
  self := "h"
  origin := fun i => match i.toList with
    | 'h' :: _ => "h"
    | _ => "x"
  isValidUri := fun _ => true
  scheme := fun _ => "https"
  isLocalhost := fun _ => false
  isLdAs := (· == asMediaType)
  isActJson := (· == activityJson)
  acceptAllows := fun v m => v == m
  authUser := fun _ => none
  fetch := fun _ _ => none
  mint := fun n => String.ofList ('h' :: List.replicate n 'a')
  credentials := fun _ => []

theorem wEnv_WF : wEnv.WF where
  ldAs := by simp [wEnv]
  actJson := by simp [wEnv]
  acceptLdAs := by simp [wEnv]
  acceptActJson := by simp [wEnv]
  mint_inj := by
    intro m n h
    have := congrArg String.toList h
    simpa [wEnv] using this
  mint_origin := by intro n; simp [wEnv]

/-- A witness configuration. -/
def wCfg : Config where
  c2s := true
  s2s := true
  actJsonC2S := true
  depth := 1
  forwardDepth := 1
  tombstones := true
  hideExistence := false
  isTransient := fun _ => false
  allowAdd := fun _ _ => true
  allowRemove := fun _ _ => true
  answerFollow := fun _ => some true
  sendReject := true
  keepTarget := fun _ => true
  sharedInboxes := false
  publicToAllShared := false
  knownShared := []
  allowLocalhost := false
  safeSchemes := ["http", "https"]

theorem wCfg_WF : wCfg.WF := by unfold Config.WF wCfg; decide

/-- Non-vacuity: the conformance theorems hold for a concrete well-formed environment. -/
theorem witness_conforms :
    ServerConforms wEnv wCfg (handle wEnv wCfg) ∧ ServerShould wEnv wCfg (handle wEnv wCfg) ∧
    FederatedConforms wEnv wCfg (handle wEnv wCfg) :=
  ⟨ref_serverConforms _ _ wEnv_WF, ref_serverShould _ _ wEnv_WF, ref_federatedConforms _ _⟩

end Owl2Verify.SemWeb.Full.ActivityPub
