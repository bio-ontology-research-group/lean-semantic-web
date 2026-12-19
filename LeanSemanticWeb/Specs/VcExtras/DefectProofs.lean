import LeanSemanticWeb.Specs.VcExtras.StatusListChecks

/-!
  LeanSemanticWeb.Specs.VcExtras.DefectProofs

  Statements of audited defects of the Bitstring Status List text. The module transcribes the
  validation algorithm as code (`validateCore`) with the missing variable already resolved; this
  file adds the variable structure of the algorithm as the text writes it.
-/

namespace LeanSemanticWeb.Specs.VcExtras.DefectProofs

/-- Bitstring Status List 3.2 Validate Algorithm, steps 1-10: for each step the variables it
introduces ("Let X be ...") and the identifiers it uses, read off the saved text
(`vc-bitstring-status-list.txt`, lines 504-525). Own transcription. -/
def steps : List (Nat × List String × List String) :=
  [(1, ["credentialToValidate"], []),
   (2, ["minimumNumberOfEntries"], []),
   (3, ["status purpose"], ["statusPurpose"]),
   (4, [], ["statusListCredential"]),
   (5, [], ["status purpose"]),
   (6, ["compressed bitstring"], ["encodedList"]),
   (7, ["credentialIndex"], ["statusListIndex"]),
   (8, ["revocation bitstring"], ["compressed bitstring"]),
   (9, [], ["revocation bitstring", "statusSize", "minimumNumberOfEntries"]),
   (10, ["status"], ["credentialIndex", "size"])]

/-- Property names of the `credentialStatus` entry and the status list credential, which the
algorithm may mention without introducing them (sections 2.1, 2.2). -/
def properties : List String :=
  ["statusPurpose", "statusListCredential", "encodedList", "statusListIndex", "statusSize"]

/-- Identifiers a step uses that are neither introduced by an earlier step nor a property name. -/
def unresolved (n : Nat) : List String :=
  match steps.find? (fun s => s.1 == n) with
  | none => []
  | some (_, _, uses) =>
    let bound := (steps.filter (fun s => s.1 < n)).flatMap (fun s => s.2.1)
    uses.filter (fun u => !(bound.contains u) && !(properties.contains u))

/-- VC-EXTRAS-X1, 3.2 step 10: "the position indicated by the credentialIndex multiplied by the
size" uses a variable `size` that no step introduces and that is not a property name (the
property is `statusSize`, used in step 9); every other step of 1-10 resolves all its
identifiers. The module's `Entry.size` (the entry's `statusSize`, default 1) is the reading
that repairs it. Depends on the variable table `steps` transcribed above. -/
theorem vc_extras_x1_undefined_size :
    unresolved 10 = ["size"] ∧
    ((List.range 9).all (fun i => unresolved (i + 1) == [])) = true := by
  decide +kernel

end LeanSemanticWeb.Specs.VcExtras.DefectProofs
