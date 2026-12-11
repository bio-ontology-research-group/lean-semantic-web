import Owl2Verify.SemWeb.Full.SparqlFederated.Bounded
import Owl2Verify.SemWeb.Full.SparqlFederated.Examples

/-!
# Examples of the boundedness notions (paper, Section 2)

Query `P` of Section 2.1 (service addresses), Example 1 (a UNION), Figure 2 (the parse tree of
`Q`), Example 2 (nested SERVICE with two variables).
-/

namespace Owl2Verify.SemWeb.Full.SparqlFederated
namespace BoundedExamples
open Examples

def sAddr : Term := ex "service_address"
def sDesc : Term := ex "service_description"
def email : Term := ex "email"
def phone : Term := ex "phone"
def related : Term := ex "related_with"

/-- An environment with no endpoints and no candidate endpoints. -/
def env0 : Env := { svc := fun _ => none, known := [], regex := rx }

/-- `P1 = ((?X, service_address, ?Y) AND (SERVICE ?Y (?N, email, ?E)))` -/
def pAB : Pattern :=
  .join (.bgp [tp (vv "X") (cc sAddr) (vv "Y")])
        (.service (.var "Y") (.bgp [tp (vv "N") (cc email) (vv "E")]) false)

/-- `P = (SELECT {?X, ?N, ?E} P1)` -/
def pSel : Pattern := .project ["X", "N", "E"] pAB

theorem sb_pAB : SB pAB = ["X", "Y"] := by decide

/-- "variable ?Y is bound in the graph pattern P1" -/
theorem y_bound_in_P1 (env : Env) : BoundSem env pAB "Y" := sb_sound env pAB "Y" (by decide)

/-- "Moreover, we also have that variable ?Y is bound in (SELECT {?X, ?N, ?E} P1) as ?Y is bound
in graph pattern P1." (Definition 1, second bullet.) -/
theorem y_bound_in_P (env : Env) : Bound env pSel "Y" := y_bound_in_P1 env

/-- `?Y` is not strongly bound in the SELECT query itself (it is projected away): the paper
reaches boundedness through the second bullet of Definition 1. -/
theorem y_not_sb_in_P : "Y" ∉ SB pSel := by decide

/-- The query `P` is service-safe, hence (Proposition 2) service-bound. -/
theorem P_service_safe : ServiceSafe pSel := safeB_sound (by decide)
theorem P_service_bound (env : Env) : ServiceBound env pSel := proposition2 env _ P_service_safe

/-! ### Example 1: UNION -/

/-- `P1 = (?X, service_description, ?Z) UNION ((?X, service_address, ?Y) AND (SERVICE ?Y (?N, email, ?E)))` -/
def ex1 : Pattern :=
  .union (.bgp [tp (vv "X") (cc sDesc) (vv "Z")]) pAB

/-- "?Y is neither bound nor strongly bound in P1": not strongly bound ... -/
theorem ex1_sb : SB ex1 = ["X"] := by decide

/-- ... and not bound: a graph with a single `service_description` triple gives a solution
without `?Y`. -/
theorem ex1_not_bound : ¬ BoundSem env0 ex1 "Y" := by
  intro h
  have hl : eval env0 ⟨[(ex "a", sDesc, ex "b")], []⟩ [(ex "a", sDesc, ex "b")] ex1 =
      some [[("X", ex "a"), ("Z", ex "b")]] := by decide
  obtain ⟨t, ht, _⟩ := h ⟨[(ex "a", sDesc, ex "b")], []⟩ [(ex "a", sDesc, ex "b")]
    (by simp [Dataset.graphs]) _ hl [("X", ex "a"), ("Z", ex "b")] (by simp)
  simp [Mapping.get] at ht

/-- "?Y is bound (and strongly bound) in the sub-pattern ((?X, service_address, ?Y) AND
(SERVICE ?Y ...))" -/
theorem ex1_sub_bound (env : Env) : BoundSem env pAB "Y" := y_bound_in_P1 env

/-- P1 is nevertheless service-safe, hence service-bound: "there is a simple strategy that
ensures that P1 can be evaluated". -/
theorem ex1_service_safe : ServiceSafe ex1 := safeB_sound (by decide)
theorem ex1_service_bound (env : Env) : ServiceBound env ex1 := proposition2 env _ ex1_service_safe

/-! ### Figure 2 -/

/-- `Q = ((?Y, a, ?Z) UNION ((?X, b, c) AND (SERVICE ?X (?Y, a, ?Z))))` -/
def qFig : Pattern :=
  .union (.bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")])
    (.join (.bgp [tp (vv "X") (cc (ex "b")) (cc (ex "c"))])
      (.service (.var "X") (.bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")]) false))

/-- The parse tree `T(Q)` has the six nodes `u1 .. u6` of Figure 2 (root first, depth first). -/
theorem figure2_nodes : qFig.nodes =
    [ qFig,
      .bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")],
      .join (.bgp [tp (vv "X") (cc (ex "b")) (cc (ex "c"))])
        (.service (.var "X") (.bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")]) false),
      .bgp [tp (vv "X") (cc (ex "b")) (cc (ex "c"))],
      .service (.var "X") (.bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")]) false,
      .bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")] ] := rfl

/-- "the variable ?X is identified as the only strongly bound variable for the label of u3". -/
theorem figure2_u3_sb : SB (.join (.bgp [tp (vv "X") (cc (ex "b")) (cc (ex "c"))])
      (.service (.var "X") (.bgp [tp (vv "Y") (cc (ex "a")) (vv "Z")]) false)) = ["X"] := by decide

/-- "query Q in Figure 2 is service-bound" (and service-safe). -/
theorem figure2_service_safe : ServiceSafe qFig := safeB_sound (by decide)
theorem figure2_service_bound (env : Env) : ServiceBound env qFig := proposition2 env _ figure2_service_safe

/-! ### Example 2: nested SERVICE -/

/-- `P2 = (?U1, related_with, ?U2) AND (SERVICE ?U1 ((?N, email, ?E) OPT (SERVICE ?U2 (?N, phone, ?F))))`
(the nesting is fixed by the text: "(SERVICE ?U2 ...) is nested inside the first SERVICE operator"). -/
def inner2 : Pattern :=
  .leftJoin (.bgp [tp (vv "N") (cc email) (vv "E")])
    (.service (.var "U2") (.bgp [tp (vv "N") (cc phone) (vv "F")]) false) (.const (.bool true))

def p2 : Pattern :=
  .join (.bgp [tp (vv "U1") (cc related) (vv "U2")]) (.service (.var "U1") inner2 false)

/-- "variable ?U2 is bound (and also strongly bound) in P2" -/
theorem p2_u2_sb : "U2" ∈ SB p2 := by decide
theorem p2_u2_bound (env : Env) : Bound env p2 "U2" := proposition1 env p2 "U2" p2_u2_sb

/-- "this variable is not bound in the graph pattern ((?N, email, ?E) OPT (SERVICE ?U2 ...))" (in
an environment without endpoints). -/
theorem inner2_u2_not_bound : ¬ Bound env0 inner2 "U2" := by
  intro h
  have hl : eval env0 ⟨[(ex "a", email, ex "b")], []⟩ [(ex "a", email, ex "b")] inner2 =
      some [[("N", ex "a"), ("E", ex "b")]] := by decide
  obtain ⟨t, ht, _⟩ := h ⟨[(ex "a", email, ex "b")], []⟩ [(ex "a", email, ex "b")]
    (by simp [Dataset.graphs]) _ hl [("N", ex "a"), ("E", ex "b")] (by simp)
  simp [Mapping.get] at ht

/-- P2 is not service-safe (by the safeness test) ... -/
theorem p2_not_safeB : safeB p2 = false := by decide

/-- ... and not service-bound: "the difficulties in evaluating P2 are caused by the nesting of
SERVICE operators". -/
theorem p2_not_service_bound : ¬ ServiceBound env0 p2 := by
  intro h
  have h1 := h.2.1.2
  have h2 := h1.2.1.1
  obtain ⟨v, hv, hb⟩ := h2
  simp only [List.mem_singleton] at hv
  subst hv
  exact inner2_u2_not_bound hb

theorem p2_not_service_safe : ¬ ServiceSafe p2 := fun h => p2_not_service_bound (proposition2 env0 _ h)

end BoundedExamples
end Owl2Verify.SemWeb.Full.SparqlFederated
