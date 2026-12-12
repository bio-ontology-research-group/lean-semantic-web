/-
OWL 2 RL in RIF -- Lean translation, part 2: the reference rule set the Note translates,
OWL 2 Web Ontology Language Profiles (Second Edition), Section 4.3, Tables 3-9 ("OWL 2 RL/RDF
rules"), transcribed as data from the saved copy of https://www.w3.org/TR/owl2-profiles/.

Rule notation. Each row of Tables 4-9 is a `PRule`: a body ("If" column), a head ("then" column,
`none` for the propositional symbol false) and the right-most column (instantiate once, "for each
1 ≤ i ≤ n", or "for each 1 ≤ i < j ≤ n"). Body and head items are
* `tri a`: an atom T(s, p, o);
* `list h e`: the abbreviation LIST[h, e1, ..., en] of Table 3;
* `dots a`: a row written with "..." such as T(?y, rdf:type, ?c1) ... T(?y, rdf:type, ?cn), an
  atom in which the running index k = 1..n occurs;
* `guard g`: the side conditions of the rows of Tables 5 and 8 that are not triple patterns
  ("for each built-in annotation property", "for each datatype dt supported in OWL 2 RL", "for
  each literal lt", "the data value of lt is (not) contained in the value space of dt", "with the
  same / different data values").
Indexed variables ?z_i, ?p_k, ?u_{n+1} are `iv`; a rule is turned into ordinary first-order rules
by `PRule.inst n i j` (Table 3 expanded with fresh variables z2 ... zn, "..." expanded for
k = 1..n, i and j substituted). The first-order semantics (`PModel`, `PEntails`,
`PInconsistent`) quantifies over all n ≥ 1 and all admissible i, j; the executable closure
instantiates n up to a bound.
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.Basic

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-! ## Rule language -/

/-- Index expressions of the tables. -/
inductive Ix where
  /-- the row index i of "for each 1 ≤ i ≤ n" / "1 ≤ i < j ≤ n" -/
  | i
  /-- the column index j of "1 ≤ i < j ≤ n" -/
  | j
  /-- the running index k of a "..." row -/
  | k
  /-- k + 1 (?u[k+1] in prp-spo2) -/
  | kSucc
  /-- the constant 1 (?u[1] in prp-spo2) -/
  | one
  /-- n + 1 (?u[n+1] in prp-spo2) -/
  | nSucc
deriving DecidableEq, Repr

/-- A schematic position: a plain variable ?x, an indexed variable ?x[ix], or a constant. -/
inductive SP where
  | v (x : String)
  | iv (x : String) (ix : Ix)
  | c (t : Term)
deriving DecidableEq, Repr

/-- A schematic atom T(s, p, o). -/
structure SAtom where
  s : SP
  p : SP
  o : SP
deriving DecidableEq, Repr

/-- A first-order variable: a name and an index (0 for unindexed variables). -/
abbrev VarN := String × Nat

/-- Side conditions (Tables 5 and 8); arguments are variables. -/
inductive Guard where
  | builtinAP (x : VarN)
  | supportedDt (x : VarN)
  | literal (x : VarN)
  | valueIn (lt dt : VarN)
  | valueNotIn (lt dt : VarN)
  | sameValue (x y : VarN)
  | diffValue (x y : VarN)
deriving DecidableEq, Repr

/-- Body / head items (see the module header). -/
inductive SItem where
  | tri (a : SAtom)
  | list (h : SP) (e : String)
  | dots (a : SAtom)
  | guard (g : Guard)
deriving DecidableEq, Repr

/-- The right-most column of the tables. -/
inductive Inst where
  | once
  | eachI
  | eachIJ
deriving DecidableEq, Repr

/-- A row of Tables 4-9. `head = none` is the propositional symbol false. -/
structure PRule where
  name : String
  table : Nat
  body : List SItem
  head : Option (List SItem)
  cols : Inst := .once
deriving Repr

/-! ### Shorthands for the transcription -/

/-- ?x -/
abbrev vv (x : String) : SP := .v x
/-- ?x[i] etc. -/
abbrev ii (x : String) (ix : Ix) : SP := .iv x ix
/-- a vocabulary IRI -/
abbrev cv (x : V) : SP := .c (.v x)
/-- T(s, p, o) as a body/head item -/
abbrev T (s p o : SP) : SItem := .tri ⟨s, p, o⟩
/-- a "..." row -/
abbrev D (s p o : SP) : SItem := .dots ⟨s, p, o⟩
/-- rdf:type -/
abbrev ty : SP := cv .rdf_type
/-- owl:sameAs -/
abbrev sa : SP := cv .owl_sameAs
/-- rdfs:subClassOf -/
abbrev sco : SP := cv .rdfs_subClassOf
/-- rdfs:subPropertyOf -/
abbrev spo : SP := cv .rdfs_subPropertyOf
/-- "0"^^xsd:nonNegativeInteger -/
abbrev lit0 : SP := .c (.lit "0" .nonNegativeInteger)
/-- "1"^^xsd:nonNegativeInteger -/
abbrev lit1 : SP := .c (.lit "1" .nonNegativeInteger)

/-! ## Table 4. The Semantics of Equality -/

def eq_ref : PRule := {
  name := "eq-ref", table := 4, body := [T (vv "s") (vv "p") (vv "o")],
  head := some [T (vv "s") sa (vv "s"), T (vv "p") sa (vv "p"), T (vv "o") sa (vv "o")] }
def eq_sym : PRule := {
  name := "eq-sym", table := 4, body := [T (vv "x") sa (vv "y")],
  head := some [T (vv "y") sa (vv "x")] }
def eq_trans : PRule := {
  name := "eq-trans", table := 4,
  body := [T (vv "x") sa (vv "y"), T (vv "y") sa (vv "z")], head := some [T (vv "x") sa (vv "z")] }
def eq_rep_s : PRule := {
  name := "eq-rep-s", table := 4,
  body := [T (vv "s") sa (vv "s'"), T (vv "s") (vv "p") (vv "o")],
  head := some [T (vv "s'") (vv "p") (vv "o")] }
def eq_rep_p : PRule := {
  name := "eq-rep-p", table := 4,
  body := [T (vv "p") sa (vv "p'"), T (vv "s") (vv "p") (vv "o")],
  head := some [T (vv "s") (vv "p'") (vv "o")] }
def eq_rep_o : PRule := {
  name := "eq-rep-o", table := 4,
  body := [T (vv "o") sa (vv "o'"), T (vv "s") (vv "p") (vv "o")],
  head := some [T (vv "s") (vv "p") (vv "o'")] }
def eq_diff1 : PRule := {
  name := "eq-diff1", table := 4,
  body := [T (vv "x") sa (vv "y"), T (vv "x") (cv .owl_differentFrom) (vv "y")], head := none }
def eq_diff2 : PRule := {
  name := "eq-diff2", table := 4,
  body := [T (vv "x") ty (cv .owl_AllDifferent), T (vv "x") (cv .owl_members) (vv "y"),
    .list (vv "y") "z", T (ii "z" .i) sa (ii "z" .j)], head := none, cols := .eachIJ }
def eq_diff3 : PRule := {
  name := "eq-diff3", table := 4,
  body := [T (vv "x") ty (cv .owl_AllDifferent), T (vv "x") (cv .owl_distinctMembers) (vv "y"),
    .list (vv "y") "z", T (ii "z" .i) sa (ii "z" .j)], head := none, cols := .eachIJ }

/-- Table 4 in document order (9 rows). -/
def table4 : List PRule :=
  [eq_ref, eq_sym, eq_trans, eq_rep_s, eq_rep_p, eq_rep_o, eq_diff1, eq_diff2, eq_diff3]

/-! ## Table 5. The Semantics of Axioms about Properties -/

def prp_ap : PRule := {
  name := "prp-ap", table := 5, body := [.guard (.builtinAP ("ap", 0))],
  head := some [T (vv "ap") ty (cv .owl_AnnotationProperty)] }
def prp_dom : PRule := {
  name := "prp-dom", table := 5,
  body := [T (vv "p") (cv .rdfs_domain) (vv "c"), T (vv "x") (vv "p") (vv "y")],
  head := some [T (vv "x") ty (vv "c")] }
def prp_rng : PRule := {
  name := "prp-rng", table := 5,
  body := [T (vv "p") (cv .rdfs_range) (vv "c"), T (vv "x") (vv "p") (vv "y")],
  head := some [T (vv "y") ty (vv "c")] }
def prp_fp : PRule := {
  name := "prp-fp", table := 5,
  body := [T (vv "p") ty (cv .owl_FunctionalProperty), T (vv "x") (vv "p") (vv "y1"),
    T (vv "x") (vv "p") (vv "y2")], head := some [T (vv "y1") sa (vv "y2")] }
def prp_ifp : PRule := {
  name := "prp-ifp", table := 5,
  body := [T (vv "p") ty (cv .owl_InverseFunctionalProperty), T (vv "x1") (vv "p") (vv "y"),
    T (vv "x2") (vv "p") (vv "y")], head := some [T (vv "x1") sa (vv "x2")] }
def prp_irp : PRule := {
  name := "prp-irp", table := 5,
  body := [T (vv "p") ty (cv .owl_IrreflexiveProperty), T (vv "x") (vv "p") (vv "x")],
  head := none }
def prp_symp : PRule := {
  name := "prp-symp", table := 5,
  body := [T (vv "p") ty (cv .owl_SymmetricProperty), T (vv "x") (vv "p") (vv "y")],
  head := some [T (vv "y") (vv "p") (vv "x")] }
def prp_asyp : PRule := {
  name := "prp-asyp", table := 5,
  body := [T (vv "p") ty (cv .owl_AsymmetricProperty), T (vv "x") (vv "p") (vv "y"),
    T (vv "y") (vv "p") (vv "x")], head := none }
def prp_trp : PRule := {
  name := "prp-trp", table := 5,
  body := [T (vv "p") ty (cv .owl_TransitiveProperty), T (vv "x") (vv "p") (vv "y"),
    T (vv "y") (vv "p") (vv "z")], head := some [T (vv "x") (vv "p") (vv "z")] }
def prp_spo1 : PRule := {
  name := "prp-spo1", table := 5,
  body := [T (vv "p1") spo (vv "p2"), T (vv "x") (vv "p1") (vv "y")],
  head := some [T (vv "x") (vv "p2") (vv "y")] }
def prp_spo2 : PRule := {
  name := "prp-spo2", table := 5,
  body := [T (vv "p") (cv .owl_propertyChainAxiom) (vv "x"), .list (vv "x") "p",
    D (ii "u" .k) (ii "p" .k) (ii "u" .kSucc)],
  head := some [T (ii "u" .one) (vv "p") (ii "u" .nSucc)] }
def prp_eqp1 : PRule := {
  name := "prp-eqp1", table := 5,
  body := [T (vv "p1") (cv .owl_equivalentProperty) (vv "p2"), T (vv "x") (vv "p1") (vv "y")],
  head := some [T (vv "x") (vv "p2") (vv "y")] }
def prp_eqp2 : PRule := {
  name := "prp-eqp2", table := 5,
  body := [T (vv "p1") (cv .owl_equivalentProperty) (vv "p2"), T (vv "x") (vv "p2") (vv "y")],
  head := some [T (vv "x") (vv "p1") (vv "y")] }
def prp_pdw : PRule := {
  name := "prp-pdw", table := 5,
  body := [T (vv "p1") (cv .owl_propertyDisjointWith) (vv "p2"), T (vv "x") (vv "p1") (vv "y"),
    T (vv "x") (vv "p2") (vv "y")], head := none }
def prp_adp : PRule := {
  name := "prp-adp", table := 5,
  body := [T (vv "x") ty (cv .owl_AllDisjointProperties), T (vv "x") (cv .owl_members) (vv "y"),
    .list (vv "y") "p", T (vv "u") (ii "p" .i) (vv "v"), T (vv "u") (ii "p" .j) (vv "v")],
  head := none, cols := .eachIJ }
def prp_inv1 : PRule := {
  name := "prp-inv1", table := 5,
  body := [T (vv "p1") (cv .owl_inverseOf) (vv "p2"), T (vv "x") (vv "p1") (vv "y")],
  head := some [T (vv "y") (vv "p2") (vv "x")] }
def prp_inv2 : PRule := {
  name := "prp-inv2", table := 5,
  body := [T (vv "p1") (cv .owl_inverseOf) (vv "p2"), T (vv "x") (vv "p2") (vv "y")],
  head := some [T (vv "y") (vv "p1") (vv "x")] }
def prp_key : PRule := {
  name := "prp-key", table := 5,
  body := [T (vv "c") (cv .owl_hasKey) (vv "u"), .list (vv "u") "p", T (vv "x") ty (vv "c"),
    D (vv "x") (ii "p" .k) (ii "z" .k), T (vv "y") ty (vv "c"), D (vv "y") (ii "p" .k) (ii "z" .k)],
  head := some [T (vv "x") sa (vv "y")] }
def prp_npa1 : PRule := {
  name := "prp-npa1", table := 5,
  body := [T (vv "x") (cv .owl_sourceIndividual) (vv "i1"),
    T (vv "x") (cv .owl_assertionProperty) (vv "p"),
    T (vv "x") (cv .owl_targetIndividual) (vv "i2"), T (vv "i1") (vv "p") (vv "i2")],
  head := none }
def prp_npa2 : PRule := {
  name := "prp-npa2", table := 5,
  body := [T (vv "x") (cv .owl_sourceIndividual) (vv "i"),
    T (vv "x") (cv .owl_assertionProperty) (vv "p"),
    T (vv "x") (cv .owl_targetValue) (vv "lt"), T (vv "i") (vv "p") (vv "lt")], head := none }

/-- Table 5 in document order (20 rows). -/
def table5 : List PRule :=
  [prp_ap, prp_dom, prp_rng, prp_fp, prp_ifp, prp_irp, prp_symp, prp_asyp, prp_trp, prp_spo1,
   prp_spo2, prp_eqp1, prp_eqp2, prp_pdw, prp_adp, prp_inv1, prp_inv2, prp_key, prp_npa1,
   prp_npa2]

/-! ## Table 6. The Semantics of Classes -/

def cls_thing : PRule := {
  name := "cls-thing", table := 6, body := [],
  head := some [T (cv .owl_Thing) ty (cv .owl_Class)] }
def cls_nothing1 : PRule := {
  name := "cls-nothing1", table := 6, body := [],
  head := some [T (cv .owl_Nothing) ty (cv .owl_Class)] }
def cls_nothing2 : PRule := {
  name := "cls-nothing2", table := 6,
  body := [T (vv "x") ty (cv .owl_Nothing)], head := none }
def cls_int1 : PRule := {
  name := "cls-int1", table := 6,
  body := [T (vv "c") (cv .owl_intersectionOf) (vv "x"), .list (vv "x") "c",
    D (vv "y") ty (ii "c" .k)], head := some [T (vv "y") ty (vv "c")] }
def cls_int2 : PRule := {
  name := "cls-int2", table := 6,
  body := [T (vv "c") (cv .owl_intersectionOf) (vv "x"), .list (vv "x") "c",
    T (vv "y") ty (vv "c")], head := some [D (vv "y") ty (ii "c" .k)] }
def cls_uni : PRule := {
  name := "cls-uni", table := 6,
  body := [T (vv "c") (cv .owl_unionOf) (vv "x"), .list (vv "x") "c", T (vv "y") ty (ii "c" .i)],
  head := some [T (vv "y") ty (vv "c")], cols := .eachI }
def cls_com : PRule := {
  name := "cls-com", table := 6,
  body := [T (vv "c1") (cv .owl_complementOf) (vv "c2"), T (vv "x") ty (vv "c1"),
    T (vv "x") ty (vv "c2")], head := none }
def cls_svf1 : PRule := {
  name := "cls-svf1", table := 6,
  body := [T (vv "x") (cv .owl_someValuesFrom) (vv "y"), T (vv "x") (cv .owl_onProperty) (vv "p"),
    T (vv "u") (vv "p") (vv "v"), T (vv "v") ty (vv "y")], head := some [T (vv "u") ty (vv "x")] }
def cls_svf2 : PRule := {
  name := "cls-svf2", table := 6,
  body := [T (vv "x") (cv .owl_someValuesFrom) (cv .owl_Thing),
    T (vv "x") (cv .owl_onProperty) (vv "p"), T (vv "u") (vv "p") (vv "v")],
  head := some [T (vv "u") ty (vv "x")] }
def cls_avf : PRule := {
  name := "cls-avf", table := 6,
  body := [T (vv "x") (cv .owl_allValuesFrom) (vv "y"), T (vv "x") (cv .owl_onProperty) (vv "p"),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "v")], head := some [T (vv "v") ty (vv "y")] }
def cls_hv1 : PRule := {
  name := "cls-hv1", table := 6,
  body := [T (vv "x") (cv .owl_hasValue) (vv "y"), T (vv "x") (cv .owl_onProperty) (vv "p"),
    T (vv "u") ty (vv "x")], head := some [T (vv "u") (vv "p") (vv "y")] }
def cls_hv2 : PRule := {
  name := "cls-hv2", table := 6,
  body := [T (vv "x") (cv .owl_hasValue) (vv "y"), T (vv "x") (cv .owl_onProperty) (vv "p"),
    T (vv "u") (vv "p") (vv "y")], head := some [T (vv "u") ty (vv "x")] }
def cls_maxc1 : PRule := {
  name := "cls-maxc1", table := 6,
  body := [T (vv "x") (cv .owl_maxCardinality) lit0, T (vv "x") (cv .owl_onProperty) (vv "p"),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "y")], head := none }
def cls_maxc2 : PRule := {
  name := "cls-maxc2", table := 6,
  body := [T (vv "x") (cv .owl_maxCardinality) lit1, T (vv "x") (cv .owl_onProperty) (vv "p"),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "y1"), T (vv "u") (vv "p") (vv "y2")],
  head := some [T (vv "y1") sa (vv "y2")] }
def cls_maxqc1 : PRule := {
  name := "cls-maxqc1", table := 6,
  body := [T (vv "x") (cv .owl_maxQualifiedCardinality) lit0,
    T (vv "x") (cv .owl_onProperty) (vv "p"), T (vv "x") (cv .owl_onClass) (vv "c"),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "y"), T (vv "y") ty (vv "c")], head := none }
def cls_maxqc2 : PRule := {
  name := "cls-maxqc2", table := 6,
  body := [T (vv "x") (cv .owl_maxQualifiedCardinality) lit0,
    T (vv "x") (cv .owl_onProperty) (vv "p"), T (vv "x") (cv .owl_onClass) (cv .owl_Thing),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "y")], head := none }
def cls_maxqc3 : PRule := {
  name := "cls-maxqc3", table := 6,
  body := [T (vv "x") (cv .owl_maxQualifiedCardinality) lit1,
    T (vv "x") (cv .owl_onProperty) (vv "p"), T (vv "x") (cv .owl_onClass) (vv "c"),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "y1"), T (vv "y1") ty (vv "c"),
    T (vv "u") (vv "p") (vv "y2"), T (vv "y2") ty (vv "c")],
  head := some [T (vv "y1") sa (vv "y2")] }
def cls_maxqc4 : PRule := {
  name := "cls-maxqc4", table := 6,
  body := [T (vv "x") (cv .owl_maxQualifiedCardinality) lit1,
    T (vv "x") (cv .owl_onProperty) (vv "p"), T (vv "x") (cv .owl_onClass) (cv .owl_Thing),
    T (vv "u") ty (vv "x"), T (vv "u") (vv "p") (vv "y1"), T (vv "u") (vv "p") (vv "y2")],
  head := some [T (vv "y1") sa (vv "y2")] }
def cls_oo : PRule := {
  name := "cls-oo", table := 6,
  body := [T (vv "c") (cv .owl_oneOf) (vv "x"), .list (vv "x") "y"],
  head := some [D (ii "y" .k) ty (vv "c")] }

/-- Table 6 in document order (19 rows). -/
def table6 : List PRule :=
  [cls_thing, cls_nothing1, cls_nothing2, cls_int1, cls_int2, cls_uni, cls_com, cls_svf1,
   cls_svf2, cls_avf, cls_hv1, cls_hv2, cls_maxc1, cls_maxc2, cls_maxqc1, cls_maxqc2, cls_maxqc3,
   cls_maxqc4, cls_oo]

/-! ## Table 7. The Semantics of Class Axioms -/

def cax_sco : PRule := {
  name := "cax-sco", table := 7,
  body := [T (vv "c1") sco (vv "c2"), T (vv "x") ty (vv "c1")], head := some [T (vv "x") ty (vv "c2")] }
def cax_eqc1 : PRule := {
  name := "cax-eqc1", table := 7,
  body := [T (vv "c1") (cv .owl_equivalentClass) (vv "c2"), T (vv "x") ty (vv "c1")],
  head := some [T (vv "x") ty (vv "c2")] }
def cax_eqc2 : PRule := {
  name := "cax-eqc2", table := 7,
  body := [T (vv "c1") (cv .owl_equivalentClass) (vv "c2"), T (vv "x") ty (vv "c2")],
  head := some [T (vv "x") ty (vv "c1")] }
def cax_dw : PRule := {
  name := "cax-dw", table := 7,
  body := [T (vv "c1") (cv .owl_disjointWith) (vv "c2"), T (vv "x") ty (vv "c1"),
    T (vv "x") ty (vv "c2")], head := none }
def cax_adc : PRule := {
  name := "cax-adc", table := 7,
  body := [T (vv "x") ty (cv .owl_AllDisjointClasses), T (vv "x") (cv .owl_members) (vv "y"),
    .list (vv "y") "c", T (vv "z") ty (ii "c" .i), T (vv "z") ty (ii "c" .j)],
  head := none, cols := .eachIJ }

/-- Table 7 in document order (5 rows). -/
def table7 : List PRule := [cax_sco, cax_eqc1, cax_eqc2, cax_dw, cax_adc]

/-! ## Table 8. The Semantics of Datatypes -/

def dt_type1 : PRule := {
  name := "dt-type1", table := 8, body := [.guard (.supportedDt ("dt", 0))],
  head := some [T (vv "dt") ty (cv .rdfs_Datatype)] }
def dt_type2 : PRule := {
  name := "dt-type2", table := 8,
  body := [.guard (.literal ("lt", 0)), .guard (.supportedDt ("dt", 0)),
    .guard (.valueIn ("lt", 0) ("dt", 0))], head := some [T (vv "lt") ty (vv "dt")] }
def dt_eq : PRule := {
  name := "dt-eq", table := 8,
  body := [.guard (.literal ("lt1", 0)), .guard (.literal ("lt2", 0)),
    .guard (.sameValue ("lt1", 0) ("lt2", 0))], head := some [T (vv "lt1") sa (vv "lt2")] }
def dt_diff : PRule := {
  name := "dt-diff", table := 8,
  body := [.guard (.literal ("lt1", 0)), .guard (.literal ("lt2", 0)),
    .guard (.diffValue ("lt1", 0) ("lt2", 0))],
  head := some [T (vv "lt1") (cv .owl_differentFrom) (vv "lt2")] }
def dt_not_type : PRule := {
  name := "dt-not-type", table := 8,
  body := [T (vv "lt") ty (vv "dt"), .guard (.literal ("lt", 0)), .guard (.supportedDt ("dt", 0)),
    .guard (.valueNotIn ("lt", 0) ("dt", 0))], head := none }

/-- Table 8 in document order (5 rows). -/
def table8 : List PRule := [dt_type1, dt_type2, dt_eq, dt_diff, dt_not_type]

/-! ## Table 9. The Semantics of Schema Vocabulary -/

def scm_cls : PRule := {
  name := "scm-cls", table := 9, body := [T (vv "c") ty (cv .owl_Class)],
  head := some [T (vv "c") sco (vv "c"), T (vv "c") (cv .owl_equivalentClass) (vv "c"),
    T (vv "c") sco (cv .owl_Thing), T (cv .owl_Nothing) sco (vv "c")] }
def scm_sco : PRule := {
  name := "scm-sco", table := 9,
  body := [T (vv "c1") sco (vv "c2"), T (vv "c2") sco (vv "c3")], head := some [T (vv "c1") sco (vv "c3")] }
def scm_eqc1 : PRule := {
  name := "scm-eqc1", table := 9,
  body := [T (vv "c1") (cv .owl_equivalentClass) (vv "c2")],
  head := some [T (vv "c1") sco (vv "c2"), T (vv "c2") sco (vv "c1")] }
def scm_eqc2 : PRule := {
  name := "scm-eqc2", table := 9,
  body := [T (vv "c1") sco (vv "c2"), T (vv "c2") sco (vv "c1")],
  head := some [T (vv "c1") (cv .owl_equivalentClass) (vv "c2")] }
def scm_op : PRule := {
  name := "scm-op", table := 9, body := [T (vv "p") ty (cv .owl_ObjectProperty)],
  head := some [T (vv "p") spo (vv "p"), T (vv "p") (cv .owl_equivalentProperty) (vv "p")] }
def scm_dp : PRule := {
  name := "scm-dp", table := 9,
  body := [T (vv "p") ty (cv .owl_DatatypeProperty)],
  head := some [T (vv "p") spo (vv "p"), T (vv "p") (cv .owl_equivalentProperty) (vv "p")] }
def scm_spo : PRule := {
  name := "scm-spo", table := 9,
  body := [T (vv "p1") spo (vv "p2"), T (vv "p2") spo (vv "p3")], head := some [T (vv "p1") spo (vv "p3")] }
def scm_eqp1 : PRule := {
  name := "scm-eqp1", table := 9,
  body := [T (vv "p1") (cv .owl_equivalentProperty) (vv "p2")],
  head := some [T (vv "p1") spo (vv "p2"), T (vv "p2") spo (vv "p1")] }
def scm_eqp2 : PRule := {
  name := "scm-eqp2", table := 9,
  body := [T (vv "p1") spo (vv "p2"), T (vv "p2") spo (vv "p1")],
  head := some [T (vv "p1") (cv .owl_equivalentProperty) (vv "p2")] }
def scm_dom1 : PRule := {
  name := "scm-dom1", table := 9,
  body := [T (vv "p") (cv .rdfs_domain) (vv "c1"), T (vv "c1") sco (vv "c2")],
  head := some [T (vv "p") (cv .rdfs_domain) (vv "c2")] }
def scm_dom2 : PRule := {
  name := "scm-dom2", table := 9,
  body := [T (vv "p2") (cv .rdfs_domain) (vv "c"), T (vv "p1") spo (vv "p2")],
  head := some [T (vv "p1") (cv .rdfs_domain) (vv "c")] }
def scm_rng1 : PRule := {
  name := "scm-rng1", table := 9,
  body := [T (vv "p") (cv .rdfs_range) (vv "c1"), T (vv "c1") sco (vv "c2")],
  head := some [T (vv "p") (cv .rdfs_range) (vv "c2")] }
def scm_rng2 : PRule := {
  name := "scm-rng2", table := 9,
  body := [T (vv "p2") (cv .rdfs_range) (vv "c"), T (vv "p1") spo (vv "p2")],
  head := some [T (vv "p1") (cv .rdfs_range) (vv "c")] }
def scm_hv : PRule := {
  name := "scm-hv", table := 9,
  body := [T (vv "c1") (cv .owl_hasValue) (vv "i"), T (vv "c1") (cv .owl_onProperty) (vv "p1"),
    T (vv "c2") (cv .owl_hasValue) (vv "i"), T (vv "c2") (cv .owl_onProperty) (vv "p2"),
    T (vv "p1") spo (vv "p2")], head := some [T (vv "c1") sco (vv "c2")] }
def scm_svf1 : PRule := {
  name := "scm-svf1", table := 9,
  body := [T (vv "c1") (cv .owl_someValuesFrom) (vv "y1"), T (vv "c1") (cv .owl_onProperty) (vv "p"),
    T (vv "c2") (cv .owl_someValuesFrom) (vv "y2"), T (vv "c2") (cv .owl_onProperty) (vv "p"),
    T (vv "y1") sco (vv "y2")], head := some [T (vv "c1") sco (vv "c2")] }
def scm_svf2 : PRule := {
  name := "scm-svf2", table := 9,
  body := [T (vv "c1") (cv .owl_someValuesFrom) (vv "y"), T (vv "c1") (cv .owl_onProperty) (vv "p1"),
    T (vv "c2") (cv .owl_someValuesFrom) (vv "y"), T (vv "c2") (cv .owl_onProperty) (vv "p2"),
    T (vv "p1") spo (vv "p2")], head := some [T (vv "c1") sco (vv "c2")] }
def scm_avf1 : PRule := {
  name := "scm-avf1", table := 9,
  body := [T (vv "c1") (cv .owl_allValuesFrom) (vv "y1"), T (vv "c1") (cv .owl_onProperty) (vv "p"),
    T (vv "c2") (cv .owl_allValuesFrom) (vv "y2"), T (vv "c2") (cv .owl_onProperty) (vv "p"),
    T (vv "y1") sco (vv "y2")], head := some [T (vv "c1") sco (vv "c2")] }
def scm_avf2 : PRule := {
  name := "scm-avf2", table := 9,
  body := [T (vv "c1") (cv .owl_allValuesFrom) (vv "y"), T (vv "c1") (cv .owl_onProperty) (vv "p1"),
    T (vv "c2") (cv .owl_allValuesFrom) (vv "y"), T (vv "c2") (cv .owl_onProperty) (vv "p2"),
    T (vv "p1") spo (vv "p2")], head := some [T (vv "c2") sco (vv "c1")] }
def scm_int : PRule := {
  name := "scm-int", table := 9,
  body := [T (vv "c") (cv .owl_intersectionOf) (vv "x"), .list (vv "x") "c"],
  head := some [D (vv "c") sco (ii "c" .k)] }
def scm_uni : PRule := {
  name := "scm-uni", table := 9,
  body := [T (vv "c") (cv .owl_unionOf) (vv "x"), .list (vv "x") "c"],
  head := some [D (ii "c" .k) sco (vv "c")] }

/-- Table 9 in document order (20 rows). -/
def table9 : List PRule :=
  [scm_cls, scm_sco, scm_eqc1, scm_eqc2, scm_op, scm_dp, scm_spo, scm_eqp1, scm_eqp2, scm_dom1,
   scm_dom2, scm_rng1, scm_rng2, scm_hv, scm_svf1, scm_svf2, scm_avf1, scm_avf2, scm_int, scm_uni]

/-- The OWL 2 RL/RDF rules: Tables 4-9 (78 rows). -/
def owl2rlRules : List PRule := table4 ++ table5 ++ table6 ++ table7 ++ table8 ++ table9

example : owl2rlRules.length = 78 := by decide
example : (owl2rlRules.map PRule.name).length = 78 ∧
    ((owl2rlRules.map PRule.name).eraseDups).length = 78 := by decide

/-- Structural Specification 5.5 (cited by prp-ap, "each built-in annotation property"): the nine
built-in annotation properties. -/
def builtinAPs : List Term :=
  [.v .rdfs_label, .v .rdfs_comment, .v .rdfs_seeAlso, .v .rdfs_isDefinedBy, .v .owl_deprecated,
   .v .owl_versionInfo, .v .owl_priorVersion, .v .owl_backwardCompatibleWith,
   .v .owl_incompatibleWith]

/-! ## Instantiation: Table 3 and the right-most column -/

/-- A first-order position: variable or constant. -/
inductive PT where
  | var (x : VarN)
  | const (t : Term)
deriving DecidableEq, Repr

/-- A first-order atom T(s, p, o). -/
structure Pat where
  s : PT
  p : PT
  o : PT
deriving DecidableEq, Repr

/-- A first-order body item. -/
inductive FItem where
  | tri (a : Pat)
  | guard (g : Guard)
deriving DecidableEq, Repr

/-- A first-order rule (an instance of a table row). `head = none` is false. -/
structure FRule where
  name : String
  body : List FItem
  head : Option (List Pat)
deriving DecidableEq, Repr

/-- Value of an index expression for list length n, indices i, j and running index k. -/
def Ix.val (n i j k : Nat) : Ix → Nat
  | .i => i
  | .j => j
  | .k => k
  | .kSucc => k + 1
  | .one => 1
  | .nSucc => n + 1

/-- Instantiate a schematic position. -/
def SP.inst (n i j k : Nat) : SP → PT
  | .v x => .var (x, 0)
  | .iv x ix => .var (x, ix.val n i j k)
  | .c t => .const t

/-- Instantiate a schematic atom. -/
def SAtom.inst (n i j k : Nat) (a : SAtom) : Pat :=
  ⟨a.s.inst n i j k, a.p.inst n i j k, a.o.inst n i j k⟩

/-- The fresh variables z2 ... zn of Table 3 ("fresh variables that do not occur anywhere where
the abbreviation is used"): the name "#z" is not used by any row. -/
def freshZ (m : Nat) : PT := .var ("#z", m)

/-- Table 3, Expansion of LIST[h, e1, ..., en]: T(h, rdf:first, e1), T(h, rdf:rest, z2),
T(z2, rdf:first, e2), T(z2, rdf:rest, z3), ..., T(zn, rdf:first, en), T(zn, rdf:rest, rdf:nil).
`cell m` is the m-th cell (h for m = 1, zm otherwise). -/
def listExpansion (h : PT) (e : String) (n : Nat) : List Pat :=
  let cell := fun (m : Nat) => if m = 1 then h else freshZ m
  (List.range n).flatMap (fun m0 =>
    let m := m0 + 1
    [⟨cell m, .const (.v .rdf_first), .var (e, m)⟩,
     ⟨cell m, .const (.v .rdf_rest), if m = n then .const (.v .rdf_nil) else cell (m + 1)⟩])

/-- Expand one schematic item into first-order items. -/
def SItem.inst (n i j : Nat) : SItem → List FItem
  | .tri a => [.tri (a.inst n i j 0)]
  | .list h e => (listExpansion (h.inst n i j 0) e n).map FItem.tri
  | .dots a => (List.range n).map (fun k0 => .tri (a.inst n i j (k0 + 1)))
  | .guard g => [.guard g]

/-- Head items are atoms (`tri`) or "..." rows. -/
def SItem.instHead (n i j : Nat) : SItem → List Pat
  | .tri a => [a.inst n i j 0]
  | .dots a => (List.range n).map (fun k0 => a.inst n i j (k0 + 1))
  | _ => []

/-- The instance of a row for list length n and indices i, j. -/
def PRule.inst (r : PRule) (n i j : Nat) : FRule where
  name := r.name
  body := r.body.flatMap (SItem.inst n i j)
  head := r.head.map (fun hs => hs.flatMap (SItem.instHead n i j))

/-- Does the row mention a list (so that n matters)? -/
def PRule.usesList (r : PRule) : Bool :=
  r.body.any (fun it => match it with | .list _ _ => true | _ => false)

/-- Admissible (i, j) for the right-most column and list length n. -/
def Inst.indices (n : Nat) : Inst → List (Nat × Nat)
  | .once => [(0, 0)]
  | .eachI => (List.range n).map (fun a => (a + 1, 0))
  | .eachIJ => (List.range n).flatMap (fun a =>
      ((List.range n).filter (fun b => a < b)).map (fun b => (a + 1, b + 1)))

/-- "The rows of several tables specify rules that need to be instantiated for each combination
of indices given in the right-most column": the instances for list lengths 1..nMax (one instance
for rows without lists). -/
def PRule.instances (nMax : Nat) (r : PRule) : List FRule :=
  if r.usesList then
    (List.range nMax).flatMap (fun n0 =>
      (r.cols.indices (n0 + 1)).map (fun ij => r.inst (n0 + 1) ij.1 ij.2))
  else [r.inst 1 0 0]

example : (cls_int1.inst 2 0 0).body.length = 1 + 4 + 2 := by decide
example : (eq_diff2.instances 3).length = 0 + 1 + 3 := by decide

/-! ## First-order semantics -/

/-- Instantiate a position under an assignment. -/
def PT.ground (σ : VarN → Term) : PT → Term
  | .var x => σ x
  | .const t => t

/-- Instantiate an atom. -/
def Pat.ground (σ : VarN → Term) (a : Pat) : Triple := (a.s.ground σ, a.p.ground σ, a.o.ground σ)

/-- Truth of a guard (Tables 5 and 8) under the datatype map. -/
def Guard.holds (dm : DtMap) (σ : VarN → Term) : Guard → Prop
  | .builtinAP x => σ x ∈ builtinAPs
  | .supportedDt x => ∃ d ∈ owl2rlDatatypes, σ x = .dt d
  | .literal x => (σ x).isLit = true
  | .valueIn lt dt => match σ lt, σ dt with
    | .lit l d, .dt t => dm.wellTyped l d = true ∧ dm.inVS l d t = true
    | _, _ => False
  | .valueNotIn lt dt => match σ lt, σ dt with
    | .lit l d, .dt t => dm.inVS l d t = false
    | _, _ => False
  | .sameValue x y => match σ x, σ y with
    | .lit l d, .lit l' d' => dm.wellTyped l d = true ∧ dm.wellTyped l' d' = true ∧
        dm.sameVal l d l' d' = true
    | _, _ => False
  | .diffValue x y => match σ x, σ y with
    | .lit l d, .lit l' d' => dm.wellTyped l d = true ∧ dm.wellTyped l' d' = true ∧
        dm.sameVal l d l' d' = false
    | _, _ => False

/-- Truth of a first-order body item in a structure for T. -/
def FItem.holds (dm : DtMap) (T : Triple → Prop) (σ : VarN → Term) : FItem → Prop
  | .tri a => T (a.ground σ)
  | .guard g => g.holds dm σ

/-- A structure satisfies a universally quantified implication. -/
def FRule.Sat (dm : DtMap) (T : Triple → Prop) (r : FRule) : Prop :=
  ∀ σ : VarN → Term, (∀ it ∈ r.body, it.holds dm T σ) →
    match r.head with
    | none => False
    | some hs => ∀ h ∈ hs, T (h.ground σ)

/-- A structure satisfies a table row: every instance for every n ≥ 1 and admissible i, j. -/
def PRule.Sat (dm : DtMap) (T : Triple → Prop) (r : PRule) : Prop :=
  ∀ n, 1 ≤ n → ∀ ij ∈ r.cols.indices n, (r.inst n ij.1 ij.2).Sat dm T

/-- A model of a rule set (a structure in which false is not derived). -/
def PModel (dm : DtMap) (R : List PRule) (T : Triple → Prop) : Prop := ∀ r ∈ R, r.Sat dm T

/-- First-order entailment of a triple from a graph and a rule set. -/
def PEntails (dm : DtMap) (R : List PRule) (G : Graph) (t : Triple) : Prop :=
  ∀ T : Triple → Prop, (∀ x ∈ G, T x) → PModel dm R T → T t

/-- "if [false] is derived, then the initial RDF graph was inconsistent": no model. -/
def PInconsistent (dm : DtMap) (R : List PRule) (G : Graph) : Prop :=
  ∀ T : Triple → Prop, (∀ x ∈ G, T x) → ¬ PModel dm R T

/-- Monotonicity of entailment in the rule set (the tables are "not minimal"; adding rows only
adds consequences). -/
theorem PEntails.mono_rules {dm : DtMap} {R R' : List PRule} {G : Graph} {t : Triple}
    (h : ∀ r ∈ R, r ∈ R') (e : PEntails dm R G t) : PEntails dm R' G t :=
  fun T hG hM => e T hG (fun r hr => hM r (h r hr))

/-- Monotonicity of entailment in the graph. -/
theorem PEntails.mono_graph {dm : DtMap} {R : List PRule} {G G' : Graph} {t : Triple}
    (h : ∀ x ∈ G, x ∈ G') (e : PEntails dm R G t) : PEntails dm R G' t :=
  fun T hG hM => e T (fun x hx => hG x (h x hx)) hM

/-! ## Executable closure -/

/-- A substitution. -/
abbrev Subst := List (VarN × Term)

/-- Look up a variable. -/
def Subst.get (σ : Subst) (x : VarN) : Option Term := (σ.find? (fun p => p.1 = x)).map Prod.snd

/-- Match a position against a term, extending the substitution. -/
def PT.match (σ : Subst) : PT → Term → Option Subst
  | .const t, u => if t = u then some σ else none
  | .var x, u => match σ.get x with
    | some t => if t = u then some σ else none
    | none => some ((x, u) :: σ)

/-- Match an atom against a triple. -/
def Pat.match (σ : Subst) (a : Pat) (t : Triple) : Option Subst := do
  let σ ← a.s.match σ t.1
  let σ ← a.p.match σ t.2.1
  a.o.match σ t.2.2

/-- Instantiate a position under a finite substitution (unbound: a blank node placeholder). -/
def PT.sub (σ : Subst) : PT → Term
  | .const t => t
  | .var x => (σ.get x).getD (.b 999999)

/-- Generators and tests for the guards on a finite graph. Modelling note: "for each literal lt"
ranges over the literals of the current graph (the first-order semantics ranges over all). -/
def Guard.eval (dm : DtMap) (lits : List Term) (σ : Subst) : Guard → List Subst
  | .builtinAP x => builtinAPs.filterMap (fun t => (PT.var x).match σ t)
  | .supportedDt x => (owl2rlDatatypes.map Term.dt).filterMap (fun t => (PT.var x).match σ t)
  | .literal x => lits.filterMap (fun t => (PT.var x).match σ t)
  | .valueIn lt dt => match σ.get lt, σ.get dt with
    | some (.lit l d), some (.dt t) => if dm.wellTyped l d && dm.inVS l d t then [σ] else []
    | _, _ => []
  | .valueNotIn lt dt => match σ.get lt, σ.get dt with
    | some (.lit l d), some (.dt t) => if dm.inVS l d t then [] else [σ]
    | _, _ => []
  | .sameValue x y => match σ.get x, σ.get y with
    | some (.lit l d), some (.lit l' d') =>
      if dm.wellTyped l d && dm.wellTyped l' d' && dm.sameVal l d l' d' then [σ] else []
    | _, _ => []
  | .diffValue x y => match σ.get x, σ.get y with
    | some (.lit l d), some (.lit l' d') =>
      if dm.wellTyped l d && dm.wellTyped l' d' && !dm.sameVal l d l' d' then [σ] else []
    | _, _ => []

/-- All substitutions satisfying a body, left to right. -/
def evalBody (dm : DtMap) (G : Graph) : List FItem → Subst → List Subst
  | [], σ => [σ]
  | .tri a :: rest, σ => (G.filterMap (a.match σ)).flatMap (evalBody dm G rest)
  | .guard g :: rest, σ => (g.eval dm G.literals σ).flatMap (evalBody dm G rest)

/-- Fire a first-order rule once: new head triples and whether false was derived. -/
def FRule.fire (dm : DtMap) (G : Graph) (r : FRule) : List Triple × Bool :=
  let ss := evalBody dm G r.body []
  match r.head with
  | none => ([], !ss.isEmpty)
  | some hs => (ss.flatMap (fun σ => hs.map (fun h => (h.s.sub σ, h.p.sub σ, h.o.sub σ))), false)

/-- The longest list in a graph (bound for n). -/
def maxListLen (G : Graph) : Nat :=
  (G.map Prod.fst).foldl (fun m h => (lists G h).foldl (fun m l => max m l.length) m) 0

/-- Result of a closure: the triples and whether false was derived. -/
structure Closure where
  graph : Graph
  falsum : Bool

/-- One round of all instances. -/
def pStep (dm : DtMap) (rs : List FRule) (c : Closure) : Closure :=
  rs.foldl (fun c r =>
    let (ts, f) := r.fire dm c.graph
    ⟨c.graph.addAll ts, c.falsum || f⟩) c

/-- The closure of a graph under a set of rows (fuel = number of rounds; list length bound
from the input graph, which suffices because no row derives rdf:first / rdf:rest triples from
graphs without owl:sameAs between list cells). -/
def pClosure (dm : DtMap) (R : List PRule) (fuel : Nat) (G : Graph) : Closure :=
  let rs := R.flatMap (PRule.instances (maxListLen G))
  (List.range fuel).foldl (fun c _ => pStep dm rs c) ⟨G, false⟩

end Owl2Verify.SemWeb.Full.OwlRlRif
