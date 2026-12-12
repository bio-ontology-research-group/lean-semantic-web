/-
OWL 2 RL in RIF -- Lean translation, part 6: the rule-by-rule comparison of the RIF rule sets
with the OWL 2 RL/RDF rules of OWL 2 Profiles Tables 4-9 (syntactic part).

* Section 4.1 ("Triple pattern rules ... can be expressed in the RIF Core presentation syntax as
  Group(Forall ... (sr_i[pr_i->or_i] :- And(s1[p1->o1] ... sn[pn->on])) ...)") and Section 4.2
  (false becomes rif:error()) as a function `tr41` on first-order rules.
* Theorem `tr41_correct` / `tr41_correct_false`: for every range-restricted triple-pattern rule,
  a structure satisfies the OWL 2 RL/RDF rule iff it satisfies all of its RIF translations
  (in the RIF-RDF reading, frames as generalized triples); for rules with head false, iff
  rif:error() is false in it.
* An alpha-equivalence check (`canonEq`) and the decided facts: every one of the 60 rows of
  Tables 4-9 that are plain triple-pattern rules translates, by `tr41`, into clauses that occur in
  Appendix 7 (up to renaming of variables and data-value identity of the literals 0, 1); every
  clause of the "Simple triple rules" document is such a translation, except the eight prp-ap
  facts, which instantiate the prp-ap row (and omit owl:versionInfo).
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Profiles
import Owl2Verify.SemWeb.Full.OwlRlRif.Templates

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-! ## Section 4.1 / 4.2 translation -/

/-- A first-order position as a RIF term. -/
def PT.toArg : PT → Arg
  | .var x => .var x
  | .const t => .const t

/-- T(s, p, o) as the frame s[p->o]. -/
def Pat.toAtom (a : Pat) : Atom := .frame a.s.toArg [(a.p.toArg, a.o.toArg)]

/-- Variables of an atom. -/
def Pat.vars (a : Pat) : List VarN :=
  [a.s, a.p, a.o].filterMap (fun p => match p with | .var x => some x | .const _ => none)

/-- The triple patterns of a body (guards dropped; `tr41` is applied to guard-free rules). -/
def FRule.tris (r : FRule) : List Pat :=
  r.body.filterMap (fun it => match it with | .tri a => some a | .guard _ => none)

/-- Sections 4.1 and 4.2: one RIF clause per head triple, quantified over the variables that
occur in it ("?vi1 ... ?vio are the variables which occur in the ith rule"); a rule with head
false becomes one clause with head rif:error(). -/
def tr41 (r : FRule) : List Rule :=
  let body := r.tris.map Pat.toAtom
  match r.head with
  | none =>
    [{ vars := (r.tris.flatMap Pat.vars).eraseDups, head := .pred .error [], body := body }]
  | some hs => hs.map (fun h =>
    { vars := (h.vars ++ r.tris.flatMap Pat.vars).eraseDups, head := h.toAtom, body := body })

/-! ## Correctness of the translation -/

/-- From a RIF assignment to a first-order one. -/
def toTau (σ : RVar → Val) (x : VarN) : Term :=
  match σ x with
  | .t a => a
  | .idx _ => default

theorem PT.val_toArg_ground (τ : VarN → Term) (p : PT) :
    p.toArg.val (fun x => .t (τ x)) = .t (p.ground τ) := by
  cases p <;> rfl

theorem PT.ground_of_val {σ : RVar → Val} {p : PT} {s : Term} (h : p.toArg.val σ = .t s) :
    p.ground (toTau σ) = s := by
  cases p with
  | var x => simp only [PT.toArg, Arg.val] at h; simp [PT.ground, toTau, h]
  | const c => simp only [PT.toArg, Arg.val, Val.t.injEq] at h; simp [PT.ground, h]

theorem frame_holds (dm : DtMap) (rd : Reading) (M : RStruct) (σ : RVar → Val) (a : Pat) :
    (a.toAtom).Holds dm rd M σ ↔ ∃ s p o, a.s.toArg.val σ = .t s ∧ a.p.toArg.val σ = .t p ∧
      a.o.toArg.val σ = .t o ∧ M.T (s, p, o) := by
  simp only [Pat.toAtom, Atom.Holds, List.mem_singleton, forall_eq]
  generalize a.s.toArg.val σ = v1
  generalize a.p.toArg.val σ = v2
  generalize a.o.toArg.val σ = v3
  cases v1 <;> cases v2 <;> cases v3 <;> simp

/-- Membership in the variables of an atom. -/
theorem Pat.mem_vars {a : Pat} {x : VarN} (h : x ∈ a.vars) :
    a.s = .var x ∨ a.p = .var x ∨ a.o = .var x := by
  obtain ⟨s, p, o⟩ := a
  cases s <;> cases p <;> cases o <;> simp_all [Pat.vars] <;> (rcases h with rfl | rfl | rfl <;> simp)

/-- A variable occurring in a frame that holds denotes an RDF term. -/
theorem var_term_of_holds {dm : DtMap} {rd : Reading} {M : RStruct} {σ : RVar → Val} {a : Pat}
    (h : (a.toAtom).Holds dm rd M σ) {x : VarN} (hx : x ∈ a.vars) : ∃ t, σ x = .t t := by
  obtain ⟨s, p, o, h1, h2, h3, _⟩ := (frame_holds dm rd M σ a).1 h
  rcases Pat.mem_vars hx with e | e | e
  · rw [e] at h1; exact ⟨s, h1⟩
  · rw [e] at h2; exact ⟨p, h2⟩
  · rw [e] at h3; exact ⟨o, h3⟩

/-- Positions whose variables denote terms have the expected value. -/
theorem PT.val_of_terms {σ : RVar → Val} {p : PT}
    (h : ∀ x, p = .var x → ∃ t, σ x = .t t) : p.toArg.val σ = .t (p.ground (toTau σ)) := by
  cases p with
  | var x =>
    obtain ⟨t, ht⟩ := h x rfl
    simp [PT.toArg, Arg.val, PT.ground, toTau, ht]
  | const c => rfl

/-- The body of the translation holds under σ iff the first-order body holds under `toTau σ`
(→ direction, used below). -/
theorem body_of_rif {dm : DtMap} {rd : Reading} {M : RStruct} {σ : RVar → Val} {body : List Pat}
    (hb : ∀ a ∈ body.map Pat.toAtom, a.Holds dm rd M σ) :
    ∀ it ∈ body.map FItem.tri, it.holds dm M.T (toTau σ) := by
  intro it hit
  simp only [List.mem_map] at hit
  obtain ⟨a, ha, rfl⟩ := hit
  have := hb a.toAtom (List.mem_map_of_mem ha)
  obtain ⟨s, p, o, h1, h2, h3, hT⟩ := (frame_holds dm rd M σ a).1 this
  simp only [FItem.holds, Pat.ground, PT.ground_of_val h1, PT.ground_of_val h2,
    PT.ground_of_val h3]
  exact hT

/-- Section 4.1 is correct: for a range-restricted triple-pattern rule (every head variable
occurs in the body), the OWL 2 RL/RDF rule holds in T iff every RIF clause of its translation
holds in a RIF-RDF structure whose frames are T. -/
theorem tr41_correct (dm : DtMap) (rd : Reading) (M : RStruct) (nm : String)
    (body hs : List Pat) (vf : Pat → List RVar)
    (hrr : ∀ h ∈ hs, ∀ x ∈ h.vars, ∃ a ∈ body, x ∈ a.vars) :
    FRule.Sat dm M.T ⟨nm, body.map FItem.tri, some hs⟩ ↔
      ∀ h ∈ hs, Rule.Sat dm rd M
        { vars := vf h, head := h.toAtom, body := body.map Pat.toAtom } := by
  constructor
  · intro hP h hh σ hb
    have hhead := hP (toTau σ) (body_of_rif hb)
    simp only at hhead
    have hT := hhead h hh
    -- every head variable denotes a term
    have hterm : ∀ x ∈ h.vars, ∃ t, σ x = .t t := by
      intro x hx
      obtain ⟨a, ha, hxa⟩ := hrr h hh x hx
      exact var_term_of_holds (hb a.toAtom (List.mem_map_of_mem ha)) hxa
    have hpos : ∀ p : PT, (∀ x, p = .var x → x ∈ h.vars) → p.toArg.val σ = .t (p.ground (toTau σ)) :=
      fun p hp => PT.val_of_terms (fun x hx => hterm x (hp x hx))
    refine (frame_holds dm rd M σ h).2 ⟨h.s.ground (toTau σ), h.p.ground (toTau σ),
      h.o.ground (toTau σ), hpos h.s ?_, hpos h.p ?_, hpos h.o ?_, hT⟩ <;>
      (intro x hx; simp [Pat.vars, hx])
  · intro hR τ hbody
    simp only
    intro h hh
    have key : Rule.Sat dm rd M { vars := vf h, head := h.toAtom, body := body.map Pat.toAtom } →
        M.T (h.ground τ) := by
      intro hs1
      have hb : ∀ a ∈ body.map Pat.toAtom, a.Holds dm rd M (fun x => .t (τ x)) := by
        intro a ha
        simp only [List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        have := hbody (FItem.tri b) (List.mem_map_of_mem hb)
        refine (frame_holds dm rd M _ b).2 ⟨b.s.ground τ, b.p.ground τ, b.o.ground τ,
          PT.val_toArg_ground τ _, PT.val_toArg_ground τ _, PT.val_toArg_ground τ _, this⟩
      obtain ⟨s, p, o, h1, h2, h3, hT⟩ := (frame_holds dm rd M _ h).1 (hs1 _ hb)
      rw [PT.val_toArg_ground] at h1 h2 h3
      simp only [Val.t.injEq] at h1 h2 h3
      simp only [Pat.ground, h1, h2, h3]
      exact hT
    exact key (hR h hh)

/-- Section 4.2 is correct: a triple-pattern rule with head false holds in T iff the clause
rif:error() :- And(...) holds in every RIF-RDF structure over T in which rif:error() is false. -/
theorem tr41_correct_false (dm : DtMap) (rd : Reading) (M : RStruct) (nm : String)
    (body : List Pat) (vs : List RVar) (hErr : ¬ M.P .error []) :
    FRule.Sat dm M.T ⟨nm, body.map FItem.tri, none⟩ ↔
      Rule.Sat dm rd M { vars := vs, head := .pred .error [], body := body.map Pat.toAtom } := by
  constructor
  · intro hP σ hb
    exact absurd (hP (toTau σ) (body_of_rif hb)) id
  · intro hR τ hbody
    have hb : ∀ a ∈ body.map Pat.toAtom, a.Holds dm rd M (fun x => .t (τ x)) := by
      intro a ha
      simp only [List.mem_map] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have := hbody (FItem.tri b) (List.mem_map_of_mem hb)
      exact (frame_holds dm rd M _ b).2 ⟨b.s.ground τ, b.p.ground τ, b.o.ground τ,
        PT.val_toArg_ground τ _, PT.val_toArg_ground τ _, PT.val_toArg_ground τ _, this⟩
    obtain ⟨ts, hts, hP⟩ := hR _ hb
    simp only [argsTerms, List.foldr_nil, Option.some.injEq] at hts
    subst hts
    exact hErr hP

/-! ## Alpha-equivalence of clauses -/

/-- Rename variables. -/
def Arg.ren (m : List (RVar × RVar)) : Arg → Arg
  | .var x => .var (((m.find? (fun p => p.1 = x)).map Prod.snd).getD x)
  | .const t => .const t

/-- Rename variables in a term. -/
def RT.ren (m : List (RVar × RVar)) : RT → RT
  | .arg a => .arg (a.ren m)
  | .ext f as => .ext f (as.map (Arg.ren m))

/-- Rename variables in an atom. -/
def Atom.ren (m : List (RVar × RVar)) : Atom → Atom
  | .frame o sl => .frame (o.ren m) (sl.map (fun kv => (kv.1.ren m, kv.2.ren m)))
  | .pred p as => .pred p (as.map (Arg.ren m))
  | .eq l r => .eq (l.ren m) (r.ren m)
  | .ext p as => .ext p (as.map (Arg.ren m))

/-- Canonical form of a clause: variables renamed to #0, #1, ... in order of first occurrence
(head first); quantifier list, label and fact/implication form ignored. -/
def Rule.canon (r : Rule) : Atom × List Atom :=
  let vs := r.allVars
  let m := vs.zip ((List.range vs.length).map (fun i => ("#", i)))
  (r.head.ren m, r.body.map (Atom.ren m))

/-- Equality of simple terms, constants compared by data value. -/
def Arg.eqvB (dm : DtMap) : Arg → Arg → Bool
  | .const a, .const b => dm.teq a b
  | .var x, .var y => decide (x = y)
  | _, _ => false

/-- Equality of atoms up to data-value identity of constants in frames. -/
def Atom.eqvB (dm : DtMap) : Atom → Atom → Bool
  | .frame o sl, .frame o' sl' => o.eqvB dm o' && sl.length == sl'.length &&
      (sl.zip sl').all (fun p => p.1.1.eqvB dm p.2.1 && p.1.2.eqvB dm p.2.2)
  | a, b => decide (a = b)

/-- Alpha-equivalence of clauses (body order significant). -/
def canonEq (dm : DtMap) (r1 r2 : Rule) : Bool :=
  let c1 := r1.canon
  let c2 := r2.canon
  c1.1.eqvB dm c2.1 && c1.2.length == c2.2.length && (c1.2.zip c2.2).all (fun p => p.1.eqvB dm p.2)

/-! ## The rows of Tables 4-9 that are plain triple-pattern rules -/

/-- A row without LIST, "..." or guards. -/
def PRule.isSimple (r : PRule) : Bool :=
  r.body.all (fun it => match it with | .tri _ => true | _ => false) &&
  (r.head.getD []).all (fun it => match it with | .tri _ => true | _ => false)

/-- The 60 simple rows. -/
def simpleRows : List PRule := owl2rlRules.filter PRule.isSimple

/-- The 18 rows that are not simple (lists or datatype/annotation guards). -/
theorem nonSimpleRows :
    (owl2rlRules.filter (fun r => !r.isSimple)).map PRule.name =
      ["eq-diff2", "eq-diff3", "prp-ap", "prp-spo2", "prp-adp", "prp-key", "cls-int1",
       "cls-int2", "cls-uni", "cls-oo", "cax-adc", "dt-type1", "dt-type2", "dt-eq", "dt-diff",
       "dt-not-type", "scm-int", "scm-uni"] := by decide +kernel

example : simpleRows.length = 60 := by decide +kernel

/-- Range restriction of a first-order rule (every head variable occurs in a body atom). -/
def FRule.rangeRestricted (r : FRule) : Bool :=
  (r.head.getD []).all (fun h => h.vars.all (fun x => r.tris.any (fun a => a.vars.contains x)))

/-- All simple rows are range restricted, so `tr41_correct` applies to every one of them. -/
theorem simpleRows_rangeRestricted :
    simpleRows.all (fun r => (r.inst 1 0 0).rangeRestricted) = true := by decide +kernel

/-- The simple rows have only triple atoms in their instances (so their instance is of the form
`⟨nm, body.map FItem.tri, head⟩` required by `tr41_correct`). -/
theorem simpleRows_tri :
    simpleRows.all (fun r => (r.inst 1 0 0).body.all
      (fun it => match it with | .tri _ => true | .guard _ => false)) = true := by decide +kernel

/-- The Section 4.1/4.2 translation of a simple row. -/
def rowTranslation (r : PRule) : List Rule := tr41 (r.inst 1 0 0)

/-- Every clause of the translation of every simple row occurs in the Appendix 7 document
"Simple triple rules" (up to variable renaming and data-value identity of 0 / 1). -/
theorem simpleRows_in_appendix7 :
    simpleRows.all (fun r => (rowTranslation r).all
      (fun c => simpleTripleRules.any (canonEq toyDt c))) = true := by decide +kernel

/-- Conversely, every clause of "Simple triple rules" is the translation of a simple row, except
the eight prp-ap facts (which instantiate the guarded row prp-ap). -/
theorem appendix7_simple_from_rows :
    (simpleTripleRules.filter (fun c => !(simpleRows.any (fun r =>
      (rowTranslation r).any (canonEq toyDt c))))).map Rule.label =
      [some "prp-ap-label", some "prp-ap-comment", some "prp-ap-seeAlso",
       some "prp-ap-isDefinedBy", some "prp-ap-deprecated", some "prp-ap-priorVersion",
       some "prp-ap-backwardCompatibleWith", some "prp-ap-incompatibleWith"] := by decide +kernel

/-- The labels of the Appendix 7 clauses matching each simple row: the row name, except for
the six rows with several head triples, which are split into numbered clauses. -/
def matchLabels (r : PRule) : List (Option String) :=
  (rowTranslation r).flatMap (fun c =>
    ((simpleTripleRules.filter (canonEq toyDt c)).map Rule.label).eraseDups)

theorem simpleRows_labels :
    (simpleRows.filter (fun r => matchLabels r != [some r.name])).map
      (fun r => (r.name, matchLabels r)) =
      [("eq-ref", [some "eq-ref", some "eq-ref1", some "eq-ref2"]),
       ("scm-cls", [some "scm-cls", some "scm-cls1", some "scm-cls2", some "scm-cls3"]),
       ("scm-eqc1", [some "scm-eqc1", some "scm-eqc11"]),
       ("scm-op", [some "scm-op", some "scm-op1"]),
       ("scm-dp", [some "scm-dp", some "scm-dp1"]),
       ("scm-eqp1", [some "scm-eqp1", some "scm-eqp11"])] := by decide +kernel

/-- cax-dw is printed twice in "Simple triple rules" (Observation 9). -/
theorem cax_dw_twice :
    (simpleTripleRules.filter (canonEq toyDt r_cax_dw)).length = 2 := by decide +kernel

/-- prp-ap: the facts of Appendix 7 cover the built-in annotation properties of the
Structural Specification except owl:versionInfo (difference D1). -/
theorem prp_ap_missing_versionInfo :
    builtinAPs.filter (fun ap => !(simpleTripleRules.any (fun c =>
      c.head == fr (.const ap) kty (k .owl_AnnotationProperty)))) = [.v .owl_versionInfo] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif
