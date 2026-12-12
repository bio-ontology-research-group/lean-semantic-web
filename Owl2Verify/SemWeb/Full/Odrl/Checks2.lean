import Owl2Verify.SemWeb.Full.Odrl.Examples2

/-!
# ODRL Information Model 2.2: checks added in the second completion pass

Checks for items translated in the second completion pass (December 2026):

* IM 2.6.3 Note: relaxing the constraints of a duty after a consequence was triggered (the
  Note's own example, a delivery by a fixed date with a fine as consequence);
* IM 2.6.3 "The Party obligated to perform the duty MUST have the ability to exercise the Duty
  Action ... MUST satisfy the Duty" (`World.dutyPartyRequirements`);
* IM 2.1.2 / VOC 3.2.2 / VOC 4.1.1: Offers and Assertions grant nothing
  (`PolicyType.grantsRules`, `World.policyPermits`);
* IM 2.5.2 Note / VOC 3.17.4: the order of an `andSequence` list matters;
* IM 1.2 / VOC 2: conformance to the normative text only (`Policy.normativeValidB`).
-/

namespace Owl2Verify.SemWeb.Full.Odrl.Examples

open Owl2Verify.SemWeb.Full.Odrl

/-! ## IM 2.6.3 Note: a duty by a fixed date with a consequence -/

/-- IM 2.6.3 Note: "if an obligation to provide data by a fixed date is not fulfilled, then a
consequence of a $100 fine is payable as well".  The obligation: distribute the data before
2018-01-01; its consequence: compensate (the fine). -/
def noteDuty : Rule :=
  duty [act "odrl:distribute"] [tgt "http://example.com/data:1"] []
    [cst "odrl:dateTime" "odrl:lt" (typed "2018-01-01" "xsd:date")]
    [("odrl:consequence", duty [actR "odrl:compensate"
        [cst "odrl:payAmount" "odrl:eq" (typed "100.00" "xsd:decimal") (some "http://dbpedia.org/resource/Dollar")]])]

/-- A world at date `d`, with the given events, in which a duty's constraints are relaxed after a
consequence is triggered iff `rel`. -/
def wNote (d : String) (rel : Bool) (evs : List Event) : World :=
  { w0 with
    events := evs
    relaxed := fun _ => rel
    leftValue := fun s a => (lv .rule "odrl:dateTime" [.lit d (some "xsd:date")] s a).orElse
      (fun _ => lv .action "odrl:payAmount" [typed "100.00" "xsd:decimal"] s a) }

/-- Delivering the data. -/
def evDeliver : Event := { action := "odrl:distribute", target := some "http://example.com/data:1" }
/-- Paying the fine. -/
def evFine : Event := { action := "odrl:compensate" }

/-- IM 2.6.3 Note: before the deadline, delivery fulfils the duty.  After the deadline "the
original duty is technically not able to be fulfilled (as the date constraint cannot be
satisfied)": without relaxation even delivery plus fine does not fulfil it; with relaxation
("ODRL implementations SHOULD provide mechanisms to allow the original duty/obligation to be
satisfiable post triggering a consequence") delivery plus fine does, while the fine alone or the
late delivery alone does not. -/
theorem note_relaxed_duty :
    (wNote "2017-06-01" false [evDeliver]).dutyFulfilled [] noteDuty = true
    ∧ (wNote "2018-06-01" false [evDeliver, evFine]).dutyFulfilled [] noteDuty = false
    ∧ (wNote "2018-06-01" true [evDeliver, evFine]).dutyFulfilled [] noteDuty = true
    ∧ (wNote "2018-06-01" true [evFine]).dutyFulfilled [] noteDuty = false
    ∧ (wNote "2018-06-01" true [evDeliver]).dutyFulfilled [] noteDuty = false := by
  decide +kernel

/-! ## IM 2.6.3: requirements on the obligated party -/

/-- A duty to attribute, assigned to `http://example.com/person:88`. -/
def attrDuty : Rule := duty [act "odrl:attribute"] [] [ase "http://example.com/person:88"]

/-- Who can exercise which action (a parameter of the requirement). -/
def ableAll : IRI → IRI → Bool := fun _ _ => true
/-- Nobody can attribute. -/
def ableNone : IRI → IRI → Bool := fun _ _ => false

/-- IM 2.6.3: the obligated party meets both requirements when it can exercise the action and
has itself fulfilled the duty; not when somebody else acted, and not when it lacks the ability. -/
theorem duty_party_requirements :
    ({ w0 with events := [{ action := "odrl:attribute", actor := some "http://example.com/person:88" }] }).dutyPartyRequirements
        ableAll [] attrDuty "http://example.com/person:88" = true
    ∧ ({ w0 with events := [{ action := "odrl:attribute", actor := some "http://example.com/person:99" }] }).dutyPartyRequirements
        ableAll [] attrDuty "http://example.com/person:88" = false
    ∧ ({ w0 with events := [{ action := "odrl:attribute", actor := some "http://example.com/person:88" }] }).dutyPartyRequirements
        ableNone [] attrDuty "http://example.com/person:88" = false := by
  decide +kernel

/-! ## IM 2.1.2, VOC 3.2.2, VOC 4.1.1: Offers and Assertions grant nothing -/

/-- Playing the music of Example 12. -/
def evPlay1012 : Event := { action := "odrl:play", target := some "http://example.com/music:1012" }

/-- Example 12 is an Offer: its permission would allow playing, but the Offer grants nothing
(IM 2.1.2 "does not grant any Rules").  The same policy typed Agreement, Set or Assertion: the
Agreement and the Set grant it, the Assertion does not. -/
theorem offer_grants_nothing :
    w0.permits [] ((ex12.expand []).permission.headD (perm [] [])) evPlay1012 = true
    ∧ w0.policyPermits (ex12.expand []) evPlay1012 = false
    ∧ w0.policyPermits ({ ex12 with ptype := .agreement }.expand []) evPlay1012 = true
    ∧ w0.policyPermits ({ ex12 with ptype := .set }.expand []) evPlay1012 = true
    ∧ w0.policyPermits ({ ex12 with ptype := .assertion }.expand []) evPlay1012 = false := by
  decide +kernel

/-! ## IM 2.5.2 Note, VOC 3.17.4: andSequence keeps the order of its list -/

/-- Two satisfied constraints `C1`, `C2` (count equals 1). -/
def seqStore : List Constraint :=
  [.atom { uid := some "ex:C1", leftOperand := some "odrl:count", operator := some "odrl:eq",
           rightOperand := some (.one (lit "1")) },
   .atom { uid := some "ex:C2", leftOperand := some "odrl:count", operator := some "odrl:eq",
           rightOperand := some (.one (lit "1")) }]

/-- A world in which `C1` holds from moment 1 and `C2` from moment 2. -/
def wSeq : World :=
  { w0 with
    leftValue := lv .rule "odrl:count" [lit "1"]
    holdsFrom := fun u => if u == "ex:C1" then some 1 else if u == "ex:C2" then some 2 else none }

/-- VOC 3.17.4 "The relation is satisfied when each of the Constraints are satisfied in the order
specified"; "The order of the list MUST be preserved": `andSequence [C1, C2]` is satisfied,
`andSequence [C2, C1]` is not, while `and` does not depend on the order. -/
theorem andSequence_order_matters :
    wSeq.sat seqStore .rule 5 (.logical { operand := some "odrl:andSequence", values := ["ex:C1", "ex:C2"] }) = true
    ∧ wSeq.sat seqStore .rule 5 (.logical { operand := some "odrl:andSequence", values := ["ex:C2", "ex:C1"] }) = false
    ∧ wSeq.sat seqStore .rule 5 (.logical { operand := some "odrl:and", values := ["ex:C2", "ex:C1"] }) = true := by
  decide +kernel

/-! ## IM 1.2, VOC 2: normative and non-normative requirements -/

/-- IM 1.2 / VOC 2 "all authoring guidelines, diagrams, examples, and notes in this
specification are non-normative": Examples 20 and 21 (Agreements with only an obligation)
violate only the VOC 3.2.1 Note and so conform to the normative text, as IM 2.1 ("A Policy MUST
have at least one permission, prohibition, or obligation") allows (Observation 6, NAP-33);
Example 30 violates normative MUSTs (IM 2.6, 2.6.1) besides the VOC 3.2.3 Note. -/
theorem normative_validity_examples :
    ex20.normativeValidB exCfg [] = true ∧ ex20.validB exCfg [] = false
    ∧ ex21.normativeValidB exCfg [] = true ∧ ex21.validB exCfg [] = false
    ∧ ex30.normativeValidB exCfg [] = false
    ∧ Req.typeNeedsPermOrProh.normative = false ∧ Req.ruleAction.normative = true := by
  decide +kernel

end Owl2Verify.SemWeb.Full.Odrl.Examples
