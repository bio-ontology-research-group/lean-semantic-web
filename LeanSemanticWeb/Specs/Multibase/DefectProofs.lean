import LeanSemanticWeb.Specs.Multibase

/-!
  Defect statements for the Multibase module (batch d9).

  * MULTIBASE-O1: the existing `testB4_not_in_draft`.
  * MULTIBASE-O6: draft identity row against the csv's NUL row.
  * MULTIBASE-O7: the base58 step text of draft-msporny-base58-03 section 3, run literally
    (a reading defined here), does not give the draft's own test vector.
  * MULTIBASE-O13: the "default" status exists only in the draft.
-/

namespace LeanSemanticWeb.Specs.Multibase.DefectProofs

open LeanSemanticWeb.Specs.Multibase

/-- MULTIBASE-O6 (draft Table 1 vs `multibase.csv`): the draft's registry gives the identifier
0x00 an implemented algorithm (`identity`, status "default"), the csv row for U+0000 is
"none", status "reserved", with no encoding; so the same identifier decodes in one registry and
not in the other.  Uses only the module's `draftRegistry` and `csvRegistry`. -/
theorem multibase_o6_identity_row :
    (draftRegistry.head?.map fun e => (e.code, e.name, e.status, e.alg.isSome)) =
      some (Char.ofNat 0, "identity", Status.default, true) ∧
    (csvRegistry.head?.map fun e => (e.code, e.name, e.status, e.alg.isSome)) =
      some (Char.ofNat 0, "none", Status.reserved, false) ∧
    lookup draftRegistry (Char.ofNat 0) = some Algorithm.identity ∧
    lookup csvRegistry (Char.ofNat 0) = none := by
  decide +kernel

/-- MULTIBASE-O13 (draft Table 1, column "Status"): every draft row has status `default`, no
csv row has it (the csv uses final, draft, experimental, reserved), so no row of the draft
keeps its status in the table the draft calls the most up to date. -/
theorem multibase_o13_status_default :
    (draftRegistry.all fun e => e.status == Status.default) = true ∧
    (csvRegistry.all fun e => e.status != Status.default) = true ∧
    (draftRegistry.all fun d => csvRegistry.all fun c =>
      d.code != c.code || d.status != c.status) = true := by
  decide +kernel

/-! ### MULTIBASE-O7: the base58 encoding steps -/

/-- Reading of draft-msporny-base58-03 section 3 defined here (not part of the module's
transcription, which uses whole-number conversion): one pass over the input bytes, each pass
doing steps 1 to 4 once (skip leading zero bytes counting them, add 256 times the byte to
`carry`, emit `carry mod 58`, set `carry` to `carry / 58`).  Result: zero count, final carry,
digits in emission order. -/
def litBytes : Bytes → Nat → Bool → Nat → List Nat → Nat × Nat × List Nat
  | [], zc, _, carry, ds => (zc, carry, ds)
  | b :: bs, zc, flag, carry, ds =>
    let zf : Nat × Bool := if flag then (zc, true) else if b == 0 then (zc + 1, false) else (zc, true)
    let carry' := if zf.2 then carry + 256 * b else carry
    litBytes bs zf.1 zf.2 (carry' / 58) (ds ++ [carry' % 58])

/-- "while 'carry' does not equal zero after the first iteration": keep emitting digits of the
remaining carry (bounded by 40 rounds, enough for the inputs used). -/
def litFlush : Nat → Nat → List Nat → List Nat
  | 0, _, ds => ds
  | n + 1, carry, ds => if carry == 0 then ds else litFlush n (carry / 58) (ds ++ [carry % 58])

/-- The literal encoder: `flush` selects whether the trailing "while carry is not zero" rounds
run; `rev` selects whether the digits are mapped in emission order or reversed.  The text does
not say, so both are covered by the theorem below. -/
def litEncode (flush rev : Bool) (bs : Bytes) : List Char :=
  let r := litBytes bs 0 false 0 []
  let ds := if flush then litFlush 40 r.2.1 r.2.2 else r.2.2
  let ds := if rev then ds.reverse else ds
  List.replicate r.1 '1' ++ ds.map fun d => base58btcAlphabet.getD d ' '

/-- MULTIBASE-O7 (draft-msporny-base58-03 section 3 as used by Table 1's `base58btc`): for the
section 5 test vector "Hello World!", the step text run literally (reading `litEncode`, defined
here, in all four variants of flushing and digit order) does not produce the draft's own value
"2NEpo7TZRRrLZSi2U", while the module's whole-number conversion does.  Depends on the
reading `litEncode`. -/
theorem multibase_o7_base58_steps_literal :
    (∀ flush rev : Bool,
      litEncode flush rev (asciiBytes "Hello World!") ≠ "2NEpo7TZRRrLZSi2U".toList) ∧
    encodeInt base58btcSpec (asciiBytes "Hello World!") = "2NEpo7TZRRrLZSi2U".toList := by
  refine ⟨?_, by decide +kernel⟩
  intro flush rev
  cases flush <;> cases rev <;> decide +kernel

end LeanSemanticWeb.Specs.Multibase.DefectProofs
