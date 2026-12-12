/-
OWL 2 RL in RIF -- Lean translation, part 7: comparison by evaluation for the 18 rows of
Tables 4-9 that are not plain triple-pattern rules (list rules, datatype rules, prp-ap), and for
the template algorithm of Appendix 8.

For each row a small graph is built and three engines are run:
* the OWL 2 RL/RDF row(s) (`pClosure`, part 2) -- the reference: the expected value of each check
  is what the row of OWL 2 Profiles states for that graph;
* the corresponding clauses of Appendix 7 (`rifClosure`, part 3), under the literal reading of
  RIF-DTB and, where it matters, the intended reading;
* the clauses emitted by the template algorithm of Appendix 8 for that graph (as printed, and
  with the four corrections of `templateTableFixed`).
All checks are decided by kernel evaluation (`decide +kernel`).
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Compare

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-! ## Helpers -/

/-- Membership of a triple up to data-value identity. -/
def hasT (G : Graph) (t : Triple) : Bool :=
  G.any (fun u => toyDt.teq u.1 t.1 && toyDt.teq u.2.1 t.2.1 && toyDt.teq u.2.2 t.2.2)

/-- Run OWL 2 RL/RDF rows. -/
def pRun (R : List PRule) (fuel : Nat) (G : Graph) : Closure := pClosure toyDt R fuel G

/-- Run RIF clauses. -/
def rRun (rd : Reading) (R : List Rule) (fuel : Nat) (G : Graph) : Facts :=
  rifClosure toyDt rd R fuel G

/-- Run the clauses the template algorithm emits for `G` (from `table`, index base `ib`),
together with `extra` fixed clauses. -/
def tRun (table : List TEntry) (ib : Nat) (extra : List Rule) (fuel : Nat) (G : Graph) : Facts :=
  rifClosure toyDt .intended (extra ++ templateRules toyDt ib table G) fuel G

/-- Vocabulary shorthands for test graphs. -/
abbrev tyT : Term := .v .rdf_type
abbrev saT : Term := .v .owl_sameAs
abbrev scoT : Term := .v .rdfs_subClassOf

/-- The eq-ref clauses of Appendix 7. -/
def eqRefClauses : List Rule := [r_eq_ref, r_eq_ref1, r_eq_ref2]

/-! ## cls-int1, cls-int2, cls-uni, cls-oo, scm-int, scm-uni -/

/-- c = ex:10 is the intersection (resp. union, enumeration) of the list (ex:11 ex:12). -/
def lst1112 : Term × Graph := mkList 100 [.ex 11, .ex 12]

def gInt : Graph :=
  [(.ex 10, .v .owl_intersectionOf, lst1112.1), (.ex 1, tyT, .ex 11), (.ex 1, tyT, .ex 12),
   (.ex 2, tyT, .ex 11), (.ex 3, tyT, .ex 10)] ++ lst1112.2

/-- cls-int1: ex:1 (in both) is in ex:10, ex:2 (in one) is not -- in all three engines. -/
theorem cmp_cls_int1 :
    (hasT (pRun [cls_int1] 2 gInt).graph (.ex 1, tyT, .ex 10),
     hasT (pRun [cls_int1] 2 gInt).graph (.ex 2, tyT, .ex 10),
     hasT (rRun .literal [r_cls_int1, r_allTypes_rec, r_allTypes_base] 3 gInt).tr (.ex 1, tyT, .ex 10),
     hasT (rRun .literal [r_cls_int1, r_allTypes_rec, r_allTypes_base] 3 gInt).tr (.ex 2, tyT, .ex 10),
     hasT (tRun templateTable 0 [] 2 gInt).tr (.ex 1, tyT, .ex 10),
     hasT (tRun templateTable 0 [] 2 gInt).tr (.ex 2, tyT, .ex 10)) =
    (true, false, true, false, true, false) := by decide +kernel

/-- cls-int2: ex:3 (in ex:10) is in ex:11 and ex:12, in all three engines. -/
theorem cmp_cls_int2 :
    (hasT (pRun [cls_int2] 1 gInt).graph (.ex 3, tyT, .ex 12),
     hasT (rRun .literal [r_cls_int2] 1 gInt).tr (.ex 3, tyT, .ex 12),
     hasT (tRun templateTable 0 [] 1 gInt).tr (.ex 3, tyT, .ex 12)) = (true, true, true) := by
  decide +kernel

/-- scm-int: ex:10 rdfs:subClassOf ex:11 and ex:12 in all three engines. -/
theorem cmp_scm_int :
    (hasT (pRun [scm_int] 1 gInt).graph (.ex 10, scoT, .ex 11),
     hasT (rRun .literal [r_scm_int] 1 gInt).tr (.ex 10, scoT, .ex 11),
     hasT (tRun templateTable 0 [] 1 gInt).tr (.ex 10, scoT, .ex 11)) = (true, true, true) := by
  decide +kernel

def gUni : Graph := [(.ex 10, .v .owl_unionOf, lst1112.1), (.ex 1, tyT, .ex 12)] ++ lst1112.2

/-- cls-uni and scm-uni in all three engines. -/
theorem cmp_cls_uni_scm_uni :
    (hasT (pRun [cls_uni] 1 gUni).graph (.ex 1, tyT, .ex 10),
     hasT (rRun .literal [r_cls_uni] 1 gUni).tr (.ex 1, tyT, .ex 10),
     hasT (tRun templateTable 0 [] 1 gUni).tr (.ex 1, tyT, .ex 10),
     hasT (pRun [scm_uni] 1 gUni).graph (.ex 12, scoT, .ex 10),
     hasT (rRun .literal [r_scm_uni] 1 gUni).tr (.ex 12, scoT, .ex 10),
     hasT (tRun templateTable 0 [] 1 gUni).tr (.ex 12, scoT, .ex 10)) =
    (true, true, true, true, true, true) := by decide +kernel

def gOo : Graph := [(.ex 10, .v .owl_oneOf, lst1112.1)] ++ lst1112.2

/-- cls-oo in all three engines. -/
theorem cmp_cls_oo :
    (hasT (pRun [cls_oo] 1 gOo).graph (.ex 11, tyT, .ex 10),
     hasT (rRun .literal [r_cls_oo] 1 gOo).tr (.ex 11, tyT, .ex 10),
     hasT (tRun templateTable 0 [] 1 gOo).tr (.ex 12, tyT, .ex 10)) = (true, true, true) := by
  decide +kernel

/-! ## prp-spo2 -/

/-- ex:20 owl:propertyChainAxiom (ex:21 ex:22); ex:1 ex:21 ex:2; ex:2 ex:22 ex:3. -/
def lstChain : Term × Graph := mkList 200 [.ex 21, .ex 22]
def gChain : Graph :=
  [(.ex 20, .v .owl_propertyChainAxiom, lstChain.1), (.ex 1, .ex 21, .ex 2), (.ex 2, .ex 22, .ex 3)]
  ++ lstChain.2

/-- prp-spo2: ex:1 ex:20 ex:3 in OWL 2 RL, in Appendix 7, and in the template output with $i$
counted from 0; with $i$ counted from 1 the emitted clause derives nothing and is not well
formed (Observation 13). -/
theorem cmp_prp_spo2 :
    (hasT (pRun [prp_spo2] 1 gChain).graph (.ex 1, .ex 20, .ex 3),
     hasT (rRun .literal [r_prp_spo2, r_checkChain_rec, r_checkChain_base] 3 gChain).tr
       (.ex 1, .ex 20, .ex 3),
     hasT (tRun templateTable 0 [] 1 gChain).tr (.ex 1, .ex 20, .ex 3),
     hasT (tRun templateTable 1 [] 1 gChain).tr (.ex 1, .ex 20, .ex 3),
     (templateRules toyDt 0 [t_prp_spo2] gChain).all Rule.wellFormed,
     (templateRules toyDt 1 [t_prp_spo2] gChain).all Rule.wellFormed) =
    (true, true, true, false, true, false) := by decide +kernel

/-- The clause emitted for the chain (ex:21 ex:22) with $i$ from 0:
Forall ?u0 ?u1 ?u2 (?u0[ex:20->?u2] :- And(?u0[ex:21->?u1] ?u1[ex:22->?u2])). -/
theorem prp_spo2_template_output :
    templateRules toyDt 0 [t_prp_spo2] gChain =
      [{ label := some "prp-spo2", vars := [("u", 0), ("u", 1), ("u", 2)],
         head := fr (.var ("u", 0)) (.const (.ex 20)) (.var ("u", 2)),
         body := [fr (.var ("u", 0)) (.const (.ex 21)) (.var ("u", 1)),
                  fr (.var ("u", 1)) (.const (.ex 22)) (.var ("u", 2))] }] := by decide +kernel

/-! ## prp-key -/

/-- ex:30 owl:hasKey (ex:31 ex:32); ex:1 and ex:2 are in ex:30 and agree on both keys, with
different values for the two keys. -/
def lstKey : Term × Graph := mkList 300 [.ex 31, .ex 32]
def gKey : Graph :=
  [(.ex 30, .v .owl_hasKey, lstKey.1), (.ex 1, tyT, .ex 30), (.ex 2, tyT, .ex 30),
   (.ex 1, .ex 31, .ex 5), (.ex 2, .ex 31, .ex 5), (.ex 1, .ex 32, .ex 6), (.ex 2, .ex 32, .ex 6)]
  ++ lstKey.2

/-- prp-key: ex:1 owl:sameAs ex:2 in OWL 2 RL and in Appendix 7; NOT in the template output as
printed, whose single ?v forces all key values to be equal (difference D5); yes with one value
variable per key. -/
theorem cmp_prp_key :
    (hasT (pRun [prp_key] 1 gKey).graph (.ex 1, saT, .ex 2),
     hasT (rRun .literal [r_prp_key, r_sameKey_rec, r_sameKey_base] 3 gKey).tr (.ex 1, saT, .ex 2),
     hasT (tRun templateTable 0 [] 1 gKey).tr (.ex 1, saT, .ex 2),
     hasT (tRun templateTableFixed 0 [] 1 gKey).tr (.ex 1, saT, .ex 2)) =
    (true, true, false, true) := by decide +kernel

/-- With an empty key list (owl:hasKey rdf:nil) OWL 2 RL derives nothing (LIST needs n ≥ 1), nor
does Appendix 7; the template emits a clause without key atoms that identifies all instances of
the class (Observation 15). -/
def gKeyNil : Graph :=
  [(.ex 30, .v .owl_hasKey, .v .rdf_nil), (.ex 1, tyT, .ex 30), (.ex 2, tyT, .ex 30)]

theorem cmp_prp_key_nil :
    (hasT (pRun [prp_key] 1 gKeyNil).graph (.ex 1, saT, .ex 2),
     hasT (rRun .literal [r_prp_key, r_sameKey_rec, r_sameKey_base] 3 gKeyNil).tr (.ex 1, saT, .ex 2),
     hasT (tRun templateTable 0 [] 1 gKeyNil).tr (.ex 1, saT, .ex 2)) = (false, false, true) := by
  decide +kernel

/-! ## eq-diff2, eq-diff3 -/

def lstAB : Term × Graph := mkList 400 [.ex 1, .ex 2]
def lstAA : Term × Graph := mkList 410 [.ex 1, .ex 1]

/-- AllDifferent with members (ex:1 ex:2) and ex:1 owl:sameAs ex:2. -/
def gDiff2 : Graph :=
  [(.b 1, tyT, .v .owl_AllDifferent), (.b 1, .v .owl_members, lstAB.1), (.ex 1, saT, .ex 2)]
  ++ lstAB.2

/-- eq-diff2: false in OWL 2 RL; in Appendix 7 only under the intended reading (under RIF-DTB
as written, pred:numeric-not-equal on the lists returned by func:index-of is never true:
difference D3); in the template output. -/
theorem cmp_eq_diff2 :
    ((pRun [eq_diff2] 1 gDiff2).falsum, (rRun .literal [r_eq_diff2] 1 gDiff2).err,
     (rRun .intended [r_eq_diff2] 1 gDiff2).err, (tRun templateTable 0 [] 1 gDiff2).err) =
    (true, false, true, true) := by decide +kernel

/-- AllDifferent with members (ex:1 ex:1): inconsistent in OWL 2 RL (eq-ref gives ex:1 owl:sameAs
ex:1, then eq-diff2 with i = 1, j = 2), not detected by Appendix 7 (equal positions lists) nor
by the template output ("skipping any element identical to ?other"): difference D4. -/
def gDiffDup : Graph :=
  [(.b 1, tyT, .v .owl_AllDifferent), (.b 1, .v .owl_members, lstAA.1)] ++ lstAA.2

theorem cmp_eq_diff2_duplicate :
    ((pRun [eq_ref, eq_diff2] 2 gDiffDup).falsum,
     (rRun .intended (eqRefClauses ++ [r_eq_diff2]) 2 gDiffDup).err,
     (tRun templateTable 0 eqRefClauses 2 gDiffDup).err) = (true, false, false) := by
  decide +kernel

/-- AllDifferent with owl:distinctMembers (ex:1 ex:2) and no owl:sameAs: consistent in OWL 2 RL
and in Appendix 7; the template as printed (`!= ?X`, an unbound variable, skips nothing) emits
rif:error() :- ex:1[owl:sameAs->ex:1], which fires with eq-ref (difference D6); the corrected
template does not. -/
def gDiff3 : Graph :=
  [(.b 1, tyT, .v .owl_AllDifferent), (.b 1, .v .owl_distinctMembers, lstAB.1)] ++ lstAB.2

theorem cmp_eq_diff3 :
    ((pRun [eq_ref, eq_diff3] 2 gDiff3).falsum,
     (rRun .intended (eqRefClauses ++ [r_eq_diff3]) 2 gDiff3).err,
     (tRun templateTable 0 eqRefClauses 2 gDiff3).err,
     (tRun templateTableFixed 0 eqRefClauses 2 gDiff3).err) = (false, false, true, false) := by
  decide +kernel

/-! ## prp-adp, cax-adc -/

def lstPQ : Term × Graph := mkList 500 [.ex 41, .ex 42]

/-- AllDisjointProperties with members (ex:41 ex:42) and ex:1 ex:41 ex:2, ex:1 ex:42 ex:2. -/
def gAdp : Graph :=
  [(.b 2, tyT, .v .owl_AllDisjointProperties), (.b 2, .v .owl_members, lstPQ.1),
   (.ex 1, .ex 41, .ex 2), (.ex 1, .ex 42, .ex 2)] ++ lstPQ.2

/-- prp-adp: false in OWL 2 RL; Appendix 7 only under the intended reading (D3); the template as
printed emits nothing, because its pattern binds ?l to the axiom node, not to the members list
(difference D7); the corrected template detects it. -/
theorem cmp_prp_adp :
    ((pRun [prp_adp] 1 gAdp).falsum, (rRun .literal [r_prp_adp] 1 gAdp).err,
     (rRun .intended [r_prp_adp] 1 gAdp).err, (templateRules toyDt 0 [t_prp_adp] gAdp).length,
     (tRun templateTable 0 [] 1 gAdp).err, (tRun templateTableFixed 0 [] 1 gAdp).err) =
    (true, false, true, 0, false, true) := by decide +kernel

/-- AllDisjointClasses with members (ex:41 ex:42) and ex:1 in both. -/
def gAdc : Graph :=
  [(.b 2, tyT, .v .owl_AllDisjointClasses), (.b 2, .v .owl_members, lstPQ.1),
   (.ex 1, tyT, .ex 41), (.ex 1, tyT, .ex 42)] ++ lstPQ.2

/-- cax-adc: as prp-adp. -/
theorem cmp_cax_adc :
    ((pRun [cax_adc] 1 gAdc).falsum, (rRun .literal [r_cax_adc] 1 gAdc).err,
     (rRun .intended [r_cax_adc] 1 gAdc).err, (templateRules toyDt 0 [t_cax_adc] gAdc).length,
     (tRun templateTable 0 [] 1 gAdc).err, (tRun templateTableFixed 0 [] 1 gAdc).err) =
    (true, false, true, 0, false, true) := by decide +kernel

/-! ## prp-ap, dt-type1 -/

/-- prp-ap: OWL 2 RL types nine built-in annotation properties, Appendix 7 eight
(owl:versionInfo missing, difference D1). -/
theorem cmp_prp_ap :
    (hasT (pRun [prp_ap] 1 []).graph (.v .owl_versionInfo, tyT, .v .owl_AnnotationProperty),
     hasT (rRun .literal simpleTripleRules 1 []).tr
       (.v .owl_versionInfo, tyT, .v .owl_AnnotationProperty),
     hasT (rRun .literal simpleTripleRules 1 []).tr
       (.v .owl_priorVersion, tyT, .v .owl_AnnotationProperty)) = (true, false, true) := by
  decide +kernel

/-- dt-type1: the same 32 triples in both. -/
theorem cmp_dt_type1 :
    (pRun [dt_type1] 1 []).graph.length = 32 ∧
    (rRun .literal (dtType1Order.map dtType1Fact) 1 []).tr.length = 32 ∧
    (pRun [dt_type1] 1 []).graph.all (hasT (rRun .literal (dtType1Order.map dtType1Fact) 1 []).tr) =
      true := by decide +kernel

/-! ## dt-type2, dt-not-type, dt-eq, dt-diff -/

def five : Term := .lit "5" .integer

/-- dt-type2: for a literal in object position the two rule sets derive the same rdf:type
triples (OWL 2 RL by dt-type2 including rdfs:Literal; Appendix 7 by the guard and the extra slot
rdf:type->rdfs:Literal). -/
def gLit : Graph := [(.ex 1, .ex 2, five)]

def typesOf (G : Graph) (x : Term) : List Term :=
  (G.filter (fun t => t.1 = x ∧ t.2.1 = tyT)).map (fun t => t.2.2)

theorem cmp_dt_type2 :
    let p := typesOf (pRun [dt_type2] 1 gLit).graph five
    let r := typesOf (rRun .literal dtType2Group 1 gLit).tr five
    p.length = r.length ∧ p.all r.contains = true ∧ r.contains (.dt .Literal) = true ∧
      r.contains (.dt .byte) = true ∧ r.contains (.dt .negativeInteger) = false := by
  decide +kernel

/-- dt-type2 is grounded on object positions only: a literal that occurs only as a subject of a
generalized triple is typed by OWL 2 RL but not by Appendix 7 (difference D8, outside the
graphs of Theorem 1). -/
theorem cmp_dt_type2_subject :
    (hasT (pRun [dt_type2] 1 [(five, .ex 2, .ex 3)]).graph (five, tyT, .dt .integer),
     hasT (rRun .literal dtType2Group 1 [(five, .ex 2, .ex 3)]).tr (five, tyT, .dt .integer)) =
    (true, false) := by decide +kernel

/-- dt-not-type: "300"^^xsd:integer rdf:type xsd:unsignedByte is false in both. -/
theorem cmp_dt_not_type :
    ((pRun [dt_not_type] 1 [(.lit "300" .integer, tyT, .dt .unsignedByte)]).falsum,
     (rRun .literal dtNotTypeGroup 1 [(.lit "300" .integer, tyT, .dt .unsignedByte)]).err) =
    (true, true) := by decide +kernel

/-- dt-not-type on an ill-typed literal ("abc"^^xsd:integer rdf:type xsd:integer): false in
OWL 2 RL (its data value is not in the value space), not detected by the negative guard of
RIF-DTB, which is true only for values of some datatype (difference D9). -/
theorem cmp_dt_not_type_illtyped :
    ((pRun [dt_not_type] 1 [(.lit "abc" .integer, tyT, .dt .integer)]).falsum,
     (rRun .literal dtNotTypeGroup 1 [(.lit "abc" .integer, tyT, .dt .integer)]).err) =
    (true, false) := by decide +kernel

/-- dt-eq folded into eq-diff1-literal2: "1" and "01" (xsd:integer) declared different. -/
def gEq : Graph :=
  [(.ex 1, .ex 2, .lit "1" .integer), (.ex 3, .ex 2, .lit "01" .integer),
   (.lit "1" .integer, .v .owl_differentFrom, .lit "01" .integer)]

/-- dt-diff folded into eq-diff1-literal1: "1" and "2" declared the same. -/
def gDiff : Graph :=
  [(.ex 1, .ex 2, .lit "1" .integer), (.ex 3, .ex 2, .lit "2" .integer),
   (.lit "1" .integer, saT, .lit "2" .integer)]

theorem cmp_dt_eq_diff :
    ((pRun [dt_eq, eq_diff1] 2 gEq).falsum, (rRun .literal [r_eq_diff1_literal2] 1 gEq).err,
     (pRun [dt_diff, eq_diff1] 2 gDiff).falsum, (rRun .literal [r_eq_diff1_literal1] 1 gDiff).err) =
    (true, true, true, true) := by decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif
