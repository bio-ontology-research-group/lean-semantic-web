/-
Defect statements for OWL 2 RL in RIF (and PROV-DC): batch d2.
Every theorem is about the transcribed rule sets of `Profiles`, `RuleSet`, `Templates`,
`Evaluate` and `ProvDc`, or about the printed text of PROV-DC transcribed token by token.
-/
import LeanSemanticWeb.Specs.OwlRlRif.Evaluate2
import LeanSemanticWeb.Specs.OwlRlRif.ProvDc

namespace LeanSemanticWeb.Specs.OwlRlRif.DefectProofs
open LeanSemanticWeb.Specs.OwlRlRif

/-! ## OWL-RL-RIF-O11: repeated list members (eq-diff2/3, prp-adp, cax-adc) -/

def lstPP : Term × Graph := mkList 520 [.ex 41, .ex 41]

def gAdpDup : Graph :=
  [(.b 2, tyT, .v .owl_AllDisjointProperties), (.b 2, .v .owl_members, lstPP.1),
   (.ex 1, .ex 41, .ex 2)] ++ lstPP.2

def gAdcDup : Graph :=
  [(.b 2, tyT, .v .owl_AllDisjointClasses), (.b 2, .v .owl_members, lstPP.1),
   (.ex 1, tyT, .ex 41)] ++ lstPP.2

def gDiff3Dup : Graph :=
  [(.b 1, tyT, .v .owl_AllDifferent), (.b 1, .v .owl_distinctMembers, lstAA.1)] ++ lstAA.2

/-- OWL-RL-RIF-O11, Profiles 4.3 eq-diff2 / Appendix 7: on AllDifferent with members (a a), the
OWL 2 RL row derives false (eq-ref gives a sameAs a, then i = 1, j = 2), while the Appendix 7
rules (intended reading of func:index-of) and the template output of Appendix 8 do not. -/
theorem owl_rl_rif_o11_eq_diff2 :
    (pRun [eq_ref, eq_diff2] 2 gDiffDup).falsum = true ∧
    (rRun .intended (eqRefClauses ++ [r_eq_diff2]) 2 gDiffDup).err = false ∧
    (tRun templateTable 0 eqRefClauses 2 gDiffDup).err = false := by decide +kernel

/-- OWL-RL-RIF-O11, eq-diff3 (owl:distinctMembers (a a)): same disagreement, also for the
corrected template table. -/
theorem owl_rl_rif_o11_eq_diff3 :
    (pRun [eq_ref, eq_diff3] 2 gDiff3Dup).falsum = true ∧
    (rRun .intended (eqRefClauses ++ [r_eq_diff3]) 2 gDiff3Dup).err = false ∧
    (tRun templateTableFixed 0 eqRefClauses 2 gDiff3Dup).err = false := by decide +kernel

/-- OWL-RL-RIF-O11, prp-adp: AllDisjointProperties with members (p p) and a p b: false in the
Profiles row (i = 1, j = 2), no rif:error() from Appendix 7 or the corrected templates. -/
theorem owl_rl_rif_o11_prp_adp :
    (pRun [prp_adp] 1 gAdpDup).falsum = true ∧
    (rRun .intended [r_prp_adp] 1 gAdpDup).err = false ∧
    (tRun templateTableFixed 0 [] 1 gAdpDup).err = false := by decide +kernel

/-- OWL-RL-RIF-O11, cax-adc: AllDisjointClasses with members (c c) and an instance of c: false
in the Profiles row, no rif:error() from Appendix 7 or the corrected templates. -/
theorem owl_rl_rif_o11_cax_adc :
    (pRun [cax_adc] 1 gAdcDup).falsum = true ∧
    (rRun .intended [r_cax_adc] 1 gAdcDup).err = false ∧
    (tRun templateTableFixed 0 [] 1 gAdcDup).err = false := by decide +kernel

/-! ## OWL-RL-RIF-O2, O3, O5, O9 -/

/-- OWL-RL-RIF-O2, Section 4.4.3: the group printed under the label dt-type2 is the dt-not-type
group (all heads rif:error()), and it differs from the dt-type2 group of Appendix 7. -/
theorem owl_rl_rif_o2_dt_type2_label :
    dtType2Group443 = dtNotTypeGroup443 ∧
    dtType2Group443.all (fun r => r.head == err) = true ∧
    dtType2Group.all (fun r => r.head != err) = true ∧
    dtType2Group443 ≠ dtType2Group := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The helper predicates defined by Appendix 7 (positional heads other than rif:error). -/
def definedHelpers : List PName :=
  (appendix7.filterMap (fun r => match r.head with
    | .pred p _ => if p == .error then none else some p
    | _ => none)).eraseDups

/-- Clauses whose body tests list membership with `External(pred:list-contains(...))`. -/
def membershipRules : List (Option String) :=
  (appendix7.filter (fun r => r.body.any (fun a => match a with
    | .ext .listContains _ => true | _ => false))).map Rule.label |>.eraseDups

/-- OWL-RL-RIF-O3, Section 4.3.5 ("the _member predicate was defined earlier"): Appendix 7
defines only the helper predicates _checkChain, _sameKey and _allTypes, no membership predicate;
every membership test (eq-diff2/3, prp-adp, cax-adc, cls-uni, cls-oo, cls-int2, scm-int,
scm-uni) is the built-in pred:list-contains. -/
theorem owl_rl_rif_o3_no_member_predicate :
    definedHelpers = [.checkChain, .sameKey, .allTypes] ∧
    membershipRules = [some "eq-diff2", some "eq-diff3", some "prp-adp", some "cax-adc",
      some "cls-uni", some "cls-oo", some "cls-int2", some "scm-int", some "scm-uni"] := by
  decide +kernel

/-- OWL-RL-RIF-O5, Appendix 7, first printing of prp-key: "Forall ?x ?y ?c ?u ?c" quantifies ?c
twice, so the clause is not well formed (RIF-BLD); the second printing is. -/
theorem owl_rl_rif_o5_prp_key_duplicate_quantifier :
    r_prp_key_dup.vars.eraseDups.length < r_prp_key_dup.vars.length ∧
    r_prp_key_dup.wellFormed = false ∧ r_prp_key.wellFormed = true ∧
    canonEq toyDt r_prp_key_dup r_prp_key = true := by decide +kernel

/-- OWL-RL-RIF-O9, Appendix 7 "Simple triple rules": the clause labelled cax-dw occurs twice,
and the two occurrences are the same rule up to the order of quantified variables. -/
theorem owl_rl_rif_o9_cax_dw_twice :
    (simpleTripleRules.filter (fun r => r.label == some "cax-dw")).length = 2 ∧
    canonEq toyDt r_cax_dw r_cax_dw' = true := by decide +kernel

/-! ## OWL-RL-RIF-O27: dct:isReplacedBy -/

/-- OWL-RL-RIF-O27, PROV-DC 3.3.3.1 / Table 2: dct:isReplacedBy is a property of Table 2 that is
neither directly mapped, nor complexly mapped, nor excluded in Table 9: the text only says it
"would produce a similar mapping". -/
theorem owl_rl_rif_o27_isReplacedBy_unmapped :
    ProvDc.table2.any (fun p => p.2.contains "isReplacedBy") = true ∧
    ProvDc.directlyMapped.contains "isReplacedBy" = false ∧
    ProvDc.complexlyMapped.contains "isReplacedBy" = false ∧
    ProvDc.table9.any (fun p => p.1 = "isReplacedBy") = false ∧
    ProvDc.complexMappings.all (fun q => q.name != "dct:isReplacedBy") = true := by
  decide +kernel

/-! ## OWL-RL-RIF-O22, O23: the printed CONSTRUCT templates are not valid SPARQL -/

/-- Token classes of a SPARQL TriplesTemplate. -/
def isPunct (t : String) : Bool := t == ";" || t == "." || t == "," || t == "[" || t == "]"

mutual
/-- SPARQL 1.1 [75] TriplesNode / VarOrTerm (blank node property lists included): the rest of
the tokens after one node, or none. -/
def pNode : Nat → List String → Option (List String)
  | 0, _ => none
  | f + 1, "[" :: ts =>
    match pProps f ts with
    | some ("]" :: r) => some r
    | _ => none
  | _ + 1, t :: ts => if isPunct t then none else some ts
  | _ + 1, [] => none

/-- ObjectList ::= Object ( ',' Object )* -/
def pObjs : Nat → List String → Option (List String)
  | 0, _ => none
  | f + 1, ts =>
    match pNode f ts with
    | some ("," :: r) => pObjs f r
    | r => r

/-- PropertyListNotEmpty ::= Verb ObjectList ( ';' ( Verb ObjectList )? )* -/
def pProps : Nat → List String → Option (List String)
  | 0, _ => none
  | _ + 1, [] => none
  | f + 1, v :: ts =>
    if isPunct v then none else
    match pObjs f ts with
    | none => none
    | some r => pTail f r

def pTail : Nat → List String → Option (List String)
  | 0, _ => none
  | f + 1, ";" :: v :: ts =>
    if isPunct v then pTail f (v :: ts)
    else match pObjs f ts with
      | none => none
      | some r => pTail f r
  | _ + 1, ";" :: [] => some []
  | _ + 1, ts => some ts
end

/-- TriplesTemplate ::= TriplesSameSubject ( '.' TriplesTemplate? )? -/
def pBlock : Nat → List String → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts =>
    match pNode f ts with
    | none => false
    | some r =>
      match pProps f r with
      | none => false
      | some [] => true
      | some ("." :: r') => pBlock f r'
      | some _ => false

/-- The printed templates write "." just before the closing "]" of a blank node property list
(`prov:activity _:activity. ].`), which SPARQL does not allow. That slip is common to all
templates, so the validity check below tolerates it (drops a "." directly before "]"), to
isolate the defects of Observations P1 and P2. `rawValidTemplate` does not tolerate it. -/
def dropInnerDot : List String → List String
  | "." :: "]" :: ts => "]" :: dropInnerDot ts
  | t :: ts => t :: dropInnerDot ts
  | [] => []

/-- A template is valid if it parses as a TriplesTemplate (inner "." before "]" tolerated). -/
def validTemplate (ts : List String) : Bool := pBlock 400 (dropInnerDot ts)

/-- A template is valid if it parses as a TriplesTemplate exactly as printed. -/
def rawValidTemplate (ts : List String) : Bool := pBlock 400 ts

/-- Section 3.3.1.1: the CONSTRUCT template of the creator mapping, token by token as printed (comments dropped). -/
def tpl_creator : List String :=
  ["?document", "a", "prov:Entity", ";", "prov:wasAttributedTo", "?agent", ".", "?agent", "a", "prov:Agent", ".", "_:activity", "a", "prov:Activity", ",", "prov:Create", ";", "prov:wasAssociatedWith", "?agent", ";", "prov:qualifiedAssociation", "[", "a", "prov:Association", ";", "prov:agent", "?agent", ";", "prov:hadRole", "[", "a", "prov:Creator", "]", ".", "]", ".", "_:resultingEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasAttributedTo", "?agent", "."]

/-- Section 3.3.1.2: the CONSTRUCT template of the contributor mapping, token by token as printed (comments dropped). -/
def tpl_contributor : List String :=
  ["?document", "a", "prov:Entity", ";", "prov:wasAttributedTo", "?agent", ".", "?agent", "a", "prov:Agent", ".", "_:activity", "a", "prov:Activity", ",", "prov:Contribute", ";", "prov:wasAssociatedWith", "?agent", ";", "prov:qualifiedAssociation", "[", "a", "prov:Association", ";", "prov:agent", "?agent", ";", "prov:hadRole", "[", "a", "prov:Contributor", "]", ".", "]", ".", "_:resultingEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasAttributedTo", "?agent", "."]

/-- Section 3.3.1.3: the CONSTRUCT template of the publisher mapping, token by token as printed (comments dropped). -/
def tpl_publisher : List String :=
  ["?document", "a", "prov:Entity", ";", "prov:wasAttributedTo", "?agent", ".", "?agent", "a", "prov:Agent", ".", "_:usedEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ".", "_:activity", "a", "prov:Activity", ",", "prov:Publish", ";", "prov:used", "_:usedEntity", ";", "prov:wasAssociatedWith", "?agent", ";", "prov:qualifiedAssociation", "[", "a", "prov:Association", ";", "prov:agent", "?agent", ";", "prov:hadRole", "[", "a", "prov:Publisher", "]", ".", "]", ".", "_:resultingEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasDerivedFrom", "_:usedEntity", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasAttributedTo", "?agent", "."]

/-- Section 3.3.1.4: the CONSTRUCT template of the rightsHolder mapping, token by token as printed (comments dropped). -/
def tpl_rightsHolder : List String :=
  ["?document", "a", "prov:Entity", ";", "prov:wasAttributedTo", "?agent", ".", "?agent", "a", "prov:Agent", ".", "_:oldRightsEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ".", "_:activity", "a", "prov:Activity", ",", "prov:RightsAssignment", ";", "prov:used", "_:oldRightsEntity", ";", "prov:wasAssociatedWith", "?agent", ";", "prov:qualifiedAssociation", "[", "a", "prov:Association", ";", "prov:agent", "?agent", ";", "prov:hadRole", "[", "a", "prov:RightsHolder", "]", ".", "]", ".", "_:newRightsEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasDerivedFrom", "_:oldRightsEntity", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasAttributedTo", "?agent", "."]

/-- Section 3.3.2.1: the CONSTRUCT template of the date mapping, token by token as printed (comments dropped). -/
def tpl_date : List String :=
  ["_:event", "a", "prov:InstantaneousEvent", ";", "prov:atTime", "?date", "."]

/-- Section 3.3.2.2: the CONSTRUCT template of the created mapping, token by token as printed (comments dropped). -/
def tpl_created : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Create", ";", "_:createdEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]

/-- Section 3.3.2.3: the CONSTRUCT template of the issued mapping, token by token as printed (comments dropped). -/
def tpl_issued : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Publish", ";", "prov:used", "_:usedEntity", ".", "_:usedEntity", "a", "prov:Entity", ".", "prov:specializationOf", "?document", ".", "_:issEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:wasDerivedFrom", "_:usedEntity", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]

/-- Section 3.3.2.4: the CONSTRUCT template of the modified mapping, token by token as printed (comments dropped). -/
def tpl_modified : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Modify", ";", "prov:used", "_:usedEntity", ".", "_:usedEntity", "a", "prov:Entity", ".", "prov:specializationOf", "?document", ".", "_:modifiedEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:wasDerivedFrom", "_:usedEntity", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]

/-- Section 3.3.2.5: the CONSTRUCT template of the dateAccepted mapping, token by token as printed (comments dropped). -/
def tpl_dateAccepted : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Accept", ";", "prov:used", "_:usedEntity", ".", "_:usedEntity", "a", "prov:Entity", ".", "prov:specializationOf", "?document", ".", "_:acceptedEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:wasDerivedFrom", "_:usedEntity", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]

/-- Section 3.3.2.6: the CONSTRUCT template of the dateCopyrighted mapping, token by token as printed (comments dropped). -/
def tpl_dateCopyrighted : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Copyright", ";", "_:copyrightedEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]

/-- Section 3.3.2.7: the CONSTRUCT template of the dateSubmitted mapping, token by token as printed (comments dropped). -/
def tpl_dateSubmitted : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Submit", ";", "prov:used", "_:usedEntity", ".", "_:usedEntity", "a", "prov:Entity", ".", "prov:specializationOf", "?document", ".", "_:submittedEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:wasDerivedFrom", "_:usedEntity", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]

/-- Section 3.3.3.1: the CONSTRUCT template of the replaces mapping, token by token as printed (comments dropped). -/
def tpl_replaces : List String :=
  ["?document", "a", "prov:Entity", ".", "?document2", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Replace", ";", "prov:used", "_:oldEntity", ".", "_:oldEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document2", ";", "_:newEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasDerivedFrom", "_:oldEntity", ";", "prov:alternateOf", "_:oldEntity", "."]

/-- Section 3.4: the CONSTRUCT template of the cleanup mapping, token by token as printed (comments dropped). -/
def tpl_cleanup : List String :=
  ["?document", "a", "prov:Entity", ".", "_:activity", "a", "prov:Activity", ",", "prov:Create", ".", "prov:wasAssociatedWith", "?agent", "prov:qualifiedAssociation", "[", "a", "prov:Association", ";", "prov:agent", "?agent", ";", "prov:hadRole", "[", "a", "prov:Creator", "]", ".", "]", ".", "_:createdEntity", "a", "prov:Entity", ";", "prov:specializationOf", "?document", ";", "prov:wasGeneratedBy", "_:activity", ";", "prov:wasGeneratedAtTime", "?date", ";", "prov:qualifiedGeneration", "[", "a", "prov:Generation", ";", "prov:atTime", "?date", ";", "prov:activity", "_:activity", ".", "]", "."]


/-- Control: the creator, contributor and date templates are valid as printed. -/
theorem prov_controls_valid :
    validTemplate tpl_creator = true ∧ validTemplate tpl_contributor = true ∧
    validTemplate tpl_date = true := by decide +kernel

/-- Not one of the ids of this batch: a "." directly before the closing "]" of a blank node
property list occurs in the printed creator template and in all others, and is invalid SPARQL. -/
theorem prov_inner_dot_invalid :
    rawValidTemplate tpl_creator = false ∧ validTemplate tpl_creator = true := by decide +kernel

/-- OWL-RL-RIF-O22, PROV-DC 3.3.1.3 and 3.3.1.4: "prov:wasDerivedFrom _:usedEntity" (resp.
_:oldRightsEntity) is followed by "prov:wasGeneratedBy" without ';', so the printed templates
of dct:publisher and dct:rightsHolder do not parse as SPARQL triples templates. -/
theorem owl_rl_rif_o22_missing_semicolon :
    validTemplate tpl_publisher = false ∧ validTemplate tpl_rightsHolder = false := by
  decide +kernel

/-- OWL-RL-RIF-O23, PROV-DC 3.3.2.2-3.3.2.7, 3.3.3.1 and 3.4: the printed templates of
dct:created, issued, modified, dateAccepted, dateSubmitted, replaces and the clean-up query end
a subject with '.' or ';' and continue with a predicate (or a new subject after ';'), so none
parses as a SPARQL triples template (dct:dateCopyrighted has the second defect too). -/
theorem owl_rl_rif_o23_subject_predicate_confusion :
    validTemplate tpl_created = false ∧ validTemplate tpl_issued = false ∧
    validTemplate tpl_modified = false ∧ validTemplate tpl_dateAccepted = false ∧
    validTemplate tpl_dateCopyrighted = false ∧ validTemplate tpl_dateSubmitted = false ∧
    validTemplate tpl_replaces = false ∧ validTemplate tpl_cleanup = false := by
  decide +kernel

end LeanSemanticWeb.Specs.OwlRlRif.DefectProofs
