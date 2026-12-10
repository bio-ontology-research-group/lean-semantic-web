import Owl2Verify.SemWeb.Full.RifFldSwc.FldSemantics

/-!
# RIF RDF and OWL Compatibility (Second Edition)

Lean translation of W3C Recommendation "RIF RDF and OWL Compatibility (Second
Edition)", 5 February 2013, <https://www.w3.org/TR/rif-rdf-owl/>.

Modelling conventions:

* RIF formulas are the RIF-FLD terms of `Fld.StdAlph` (constants `"lit"^^space`).
* The RIF side of a combination is given by the components the specification says it
  uses ("The specification of RIF-RDF compatibility is only concerned with DTS, D, IC,
  IV, Ilist, Itail, Iframe, Isub, Iisa, and Itruth", §3.2.1.1), plus the two
  judgements "Î is a model of R" and "TValÎ(φ)=t" (`RifSide`). Which such views arise
  from RIF-BLD semantic multi-structures is the parameter `rifOK` (RIF-BLD is a
  separate specification); `RifSide.ofFld` builds the view of an FLD multi-structure.
* The RDF interpretations, the RDF/RDFS/D semantic conditions, the OWL 2 RDF-Based and
  Direct semantics are parameters (`Regimes`, `DirectInterp.modelOf`), as the brief
  requires for other specifications. Simple interpretations and graph satisfaction are
  transcribed from the review in §3.2.1.1 and RDF Semantics §1.4–1.5.
* The RDF interpretation shares its carrier type with the RIF domain (condition 1
  makes IR ∪ IP = Dind).
* The informative appendix (§9) is translated as functions (`tr`, `trR`, `trQ`,
  `RSimple`, `merge`, the rule sets), and its theorems are recorded as `Prop`s
  (`Claim*`) that are not proved.
-/

namespace Owl2Verify.SemWeb.Full.RifFldSwc.Swc

open Fld

abbrev RTerm := Fld.Term StdAlph
abbrev RDoc := Fld.Document StdAlph

def rifIRI : String := "http://www.w3.org/2007/rif#iri"
def rifLocal : String := "http://www.w3.org/2007/rif#local"
def rdfNS : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNS : String := "http://www.w3.org/2000/01/rdf-schema#"
def xsNS : String := "http://www.w3.org/2001/XMLSchema#"
def rdfType : String := rdfNS ++ "type"
def rdfFirst : String := rdfNS ++ "first"
def rdfRest : String := rdfNS ++ "rest"
def rdfNil : String := rdfNS ++ "nil"
def rdfsSubClassOf : String := rdfsNS ++ "subClassOf"
def rdfPlainLiteral : String := rdfNS ++ "PlainLiteral"
def xsString : String := xsNS ++ "string"

/-- `<i>`: the rif:iri constant for IRI `i` (Table 1). -/
def iriC (i : String) : RConst := ⟨i, rifIRI⟩
def iriT (i : String) : RTerm := .const (iriC i)

/-! ## §3.1.1 RDF vocabularies and graphs -/

/-- Plain literal: "character strings with an optional language tag". -/
structure PlainLit where
  lex : String
  lang : Option String
  deriving DecidableEq

/-- Typed literal: "pairs of character strings and datatype IRIs". -/
structure TypedLit where
  lex : String
  dt : String
  deriving DecidableEq

/-- Names of an RDF vocabulary. -/
inductive RName where
  | iri (i : String)
  | plain (p : PlainLit)
  | typed (l : TypedLit)
  deriving DecidableEq

/-- §3.1.1 "An RDF Vocabulary V consists of the following sets of names: IRIs VU ...,
plain literals VPL ..., and typed literals VTL". -/
structure Vocab where
  VU : String → Prop
  VPL : PlainLit → Prop
  VTL : TypedLit → Prop

/-- "In addition, there is an infinite set of blank nodes, which is disjoint from the
sets of names": nodes are names or blank nodes of a type `B`. -/
inductive RNode (B : Type) where
  | name (n : RName)
  | blank (b : B)

/-- §3.1.1 Definition. "a generalized RDF triple of V is a statement of the form s p o,
where s, p and o are names in V or blank nodes." -/
structure GTriple (B : Type) where
  s : RNode B
  p : RNode B
  o : RNode B

def RNode.inV {B : Type} (V : Vocab) : RNode B → Prop
  | .name (.iri i) => V.VU i
  | .name (.plain p) => V.VPL p
  | .name (.typed l) => V.VTL l
  | .blank _ => True

def GTriple.inV {B : Type} (V : Vocab) (t : GTriple B) : Prop := t.s.inV V ∧ t.p.inV V ∧ t.o.inV V

/-- §3.1.1 Definition. "a generalized RDF graph is a set of generalized RDF triples of V." -/
abbrev Graph (B : Type) := GTriple B → Prop

def Graph.ofV {B : Type} (V : Vocab) (S : Graph B) : Prop := ∀ t, S t → t.inV V

/-- §3.1.2 Definition. "A RIF-RDF combination is a pair < R,S>, where R is a RIF
document and S is a set of generalized RDF graphs of a Vocabulary V." -/
structure Combination (B : Type) where
  R : RDoc
  S : Graph B → Prop

/-! ## §3.1.3 Datatypes and typed literals -/

/-- "A datatype map is a partial mapping from IRIs to datatypes." -/
abbrev DatatypeMap (Val : Type) := String → Option (Fld.Datatype Val)

/-- §3.1.3 Definition. "A datatype map D is conforming with DTS if ... Every IRI
identifying a datatype in DTS is in the domain of D ... D maps each IRI in its domain
to the datatype identified by that IRI in DTS." -/
def Conforming {Val : Type} (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) : Prop :=
  (∀ dt ∈ DTS, (Dm dt.id).isSome) ∧ (∀ i dt, Dm i = some dt → ∀ dt' ∈ DTS, dt'.id = i → dt = dt')

/-- RIF-required symbol spaces and their lexical spaces ([RIF-DTB]): parameters. -/
structure RifSpaces where
  required : String → Prop
  lexSpace : String → String → Prop

/-- §3.1.3 Definition. "a typed literal (s, d) is a well-typed literal if d is in the
domain of D and s is in the lexical space of D(d) or d is the IRI of a symbol space
required by RIF BLD and s is in the lexical space of the symbol space." -/
def WellTyped {Val : Type} (Dm : DatatypeMap Val) (RS : RifSpaces) (l : TypedLit) : Prop :=
  (∃ dt, Dm l.dt = some dt ∧ dt.LS l.lex) ∨ (RS.required l.dt ∧ RS.lexSpace l.dt l.lex)

/-! ## §3.2.1.1 RDF and RIF interpretations -/

/-- §3.2.1.1 "a Simple interpretation of a Vocabulary V is a tuple I=< IR, IP, IEXT, IS,
IL, LV >". Carrier `X`; `PL` gives the denotation of plain literals ("LV ... includes
all plain literals in V"). -/
structure SimpleInterp (X : Type) where
  IR : X → Prop
  IP : X → Prop
  /-- `IEXT p a b`: (a, b) ∈ IEXT(p) -/
  IEXT : X → X → X → Prop
  IS : String → X
  IL : TypedLit → X
  LV : X → Prop
  PL : PlainLit → X
  /-- "IR is a non-empty set of resources" -/
  IR_nonempty : ∃ x, IR x
  /-- "IEXT ... is a mapping from IP into the power set of IR × IR" -/
  IEXT_dom : ∀ p a b, IEXT p a b → IP p ∧ IR a ∧ IR b
  /-- "IS is a mapping from IRIs in V into (IR union IP)" -/
  IS_range : ∀ i, IR (IS i) ∨ IP (IS i)
  /-- "IL is a mapping from typed literals in V into IR" -/
  IL_range : ∀ l, IR (IL l)
  /-- "LV is the set of literal values, which is a subset of IR" -/
  LV_sub : ∀ x, LV x → IR x
  PL_LV : ∀ p, LV (PL p)

/-- Denotation of a node under blank-node assignment `A` (RDF Semantics §1.5 [I+A]). -/
def SimpleInterp.den {X B : Type} (I : SimpleInterp X) (A : B → X) : RNode B → X
  | .name (.iri i) => I.IS i
  | .name (.plain p) => I.PL p
  | .name (.typed l) => I.IL l
  | .blank b => A b

/-- RDF Semantics §1.4: a triple is true iff I(p) ∈ IP and <I(s),I(o)> ∈ IEXT(I(p)). -/
def SimpleInterp.satTriple {X B : Type} (I : SimpleInterp X) (A : B → X) (t : GTriple B) : Prop :=
  I.IP (I.den A t.p) ∧ I.IEXT (I.den A t.p) (I.den A t.s) (I.den A t.o)

/-- RDF Semantics §1.5: I satisfies a graph iff [I+A] satisfies it for some A. -/
def SimpleInterp.Satisfies {X B : Type} (I : SimpleInterp X) (S : Graph B) : Prop :=
  ∃ A : B → X, (∀ b, I.IR (A b)) ∧ ∀ t, S t → I.satTriple A t

/-- §3.2.1.1 "RDF-, RDFS-, and D-interpretations are Simple interpretations that satisfy
certain conditions" (axiomatic triples and semantic conditions of [RDF-Semantics]);
OWL 2 RDF-Based interpretations (§4.2.1) likewise. Parameters. -/
structure Regimes (Val : Type) where
  IsRDF : ∀ {X : Type}, Vocab → SimpleInterp X → Prop
  IsRDFS : ∀ {X : Type}, Vocab → SimpleInterp X → Prop
  IsD : ∀ {X : Type}, DatatypeMap Val → Vocab → SimpleInterp X → Prop
  IsOWLRDFBased : ∀ {X : Type}, DatatypeMap Val → Vocab → SimpleInterp X → Prop
  /-- "An RDF-interpretation I of a Vocabulary V is an RDFS-interpretation if ..." -/
  rdfs_rdf : ∀ {X : Type} V (I : SimpleInterp X), IsRDFS V I → IsRDF V I
  /-- "Given a datatype map D, an RDFS-interpretation I ... is a D-interpretation if" -/
  d_rdfs : ∀ {X : Type} Dm V (I : SimpleInterp X), IsD Dm V I → IsRDFS V I
  /-- §4.2.1 "a D-interpretation I is an OWL 2 RDF-Based Interpretation ... if" -/
  owl_d : ∀ {X : Type} Dm V (I : SimpleInterp X), IsOWLRDFBased Dm V I → IsD Dm V I

/-- §3.2.1.1 the parts of a RIF semantic (multi-)structure used by the combination:
`<TV, DTS, D, Dind, Dfunc, IC, IV, ..., Ilist, Itail, Iframe, Isub, Iisa, Itruth>`
restricted to "DTS, D, IC, IV, Ilist, Itail, Iframe, Isub, Iisa, and Itruth", with
`T d` meaning `Itruth(d) = t`; `vs i d`: `d` is in the value space of datatype `i`;
`models R`: "Î is a model of R"; `holds φ`: "TValÎ(φ)=t". -/
structure RifSide (D : Type) where
  Dind : D → Prop
  IC : RConst → D
  IV : String → D
  Ilist : List D → D
  Itail : List D → D → D
  Iframe : D → List (D × D) → D
  Isub : D → D → D
  Iisa : D → D → D
  T : D → Prop
  vs : String → D → Prop
  models : RDoc → Prop
  holds : RTerm → Prop

/-- The view of an FLD multi-structure over the standard alphabet and two-valued truth
values, at a designated structure `m0` (the structure "I ... used to interpret
document formulas" of RIF-BLD multi-structures) with `Dind` given. -/
noncomputable def RifSide.ofFld {Val D : Type} {Lg : Fld.SemLang} (hA : Lg.A = StdAlph)
    {U : Fld.DocUniverse Lg.A} (Î : Fld.MultiStruct Lg TwoValued Val D U) (m0 : Î.C.M)
    (Dind : D → Prop) (DTS : List (Fld.Datatype Val)) : RifSide D where
  Dind := Dind
  IC := fun c => (Î.C.str m0).IC (hA ▸ c)
  IV := fun v => (Î.C.str m0).IV (hA ▸ v)
  Ilist := (Î.C.str m0).Ilist
  Itail := (Î.C.str m0).Itail
  Iframe := (Î.C.str m0).Iframe
  Isub := (Î.C.str m0).Isub
  Iisa := (Î.C.str m0).Iisa
  T := fun d => (Î.C.str m0).Itruth d = true
  vs := fun i d => ∃ dt ∈ DTS, dt.id = i ∧ ∃ v, dt.VS v ∧ (Î.C.str m0).ofVal v = d
  models := fun R => Î.tvDoc (hA ▸ R) = true
  holds := fun φ => Î.tvIn m0 (hA ▸ φ) = true

/-! ## §3.2.1.2 RDF lists -/

/-- §3.2.1.2 "an element l1 ∈ IR refers to an RDF list (y1,...,yn) if l1=IS(rdf:nil),
in case n=0; otherwise, ∃ l2, ..., ln such that <l1,y1> ∈ IEXT(IS(rdf:first)),
<l1,l2> ∈ IEXT(IS(rdf:rest)), ..., <ln,yn> ∈ IEXT(IS(rdf:first)), and
<ln,IS(rdf:nil)> ∈ IEXT(IS(rdf:rest))." -/
def RefersTo {X : Type} (I : SimpleInterp X) : X → List X → Prop
  | l, [] => l = I.IS rdfNil
  | l, y :: ys => I.IEXT (I.IS rdfFirst) l y ∧ ∃ l2, I.IEXT (I.IS rdfRest) l l2 ∧ RefersTo I l2 ys

/-! ## §3.2.1.3 Common RIF-RDF interpretations -/

/-- §3.2.1.3 Definition (common-RIF-RDF-interpretation): the ten conditions on the pair
(Î, I). `considered` lists the identifiers of the considered datatypes (§3.1.3),
`Dm`/`RS` determine well-typed literals. -/
structure CommonRifRdf {D Val : Type} (V : Vocab) (Dm : DatatypeMap Val) (RS : RifSpaces)
    (considered : List String) (R : RifSide D) (I : SimpleInterp D) : Prop where
  /-- 1. "(IR union IP) = Dind" -/
  c1 : ∀ x, (I.IR x ∨ I.IP x) ↔ R.Dind x
  /-- 2. "IP is a superset of the set of all k in Dind such that there exist some a, b
  in Dind and Itruth(Iframe(a)(k,b))=t" -/
  c2 : ∀ k a b, R.Dind k → R.Dind a → R.Dind b → R.T (R.Iframe a [(k, b)]) → I.IP k
  /-- 3. "LV is a superset of (union of the value spaces of all considered datatypes)" -/
  c3 : ∀ x, (∃ i ∈ considered, R.vs i x) → I.LV x
  /-- 4. "IEXT(k) = the set of all pairs (a, b), with a, b, and k in Dind, such that
  Itruth(Iframe(a)(k,b))=t" -/
  c4 : ∀ k a b, I.IEXT k a b ↔ (R.Dind a ∧ R.Dind b ∧ R.Dind k ∧ R.T (R.Iframe a [(k, b)]))
  /-- 5. "IS(i) = IC(<i>) for every IRI i in VU" -/
  c5 : ∀ i, V.VU i → I.IS i = R.IC (iriC i)
  /-- 6. "IL((s, d)) = IC("s"^^d) for every well-typed literal (s, d) in VTL" -/
  c6 : ∀ l, V.VTL l → WellTyped Dm RS l → I.IL l = R.IC ⟨l.lex, l.dt⟩
  /-- 7. "IEXT(IS(rdf:type)) is equal to the set of all pairs (a, b) in Dind × Dind such
  that Itruth(Iisa(a,b))=t" -/
  c7 : ∀ a b, I.IEXT (I.IS rdfType) a b ↔ (R.Dind a ∧ R.Dind b ∧ R.T (R.Iisa a b))
  /-- 8. "IEXT(IS(rdfs:subClassOf)) is a superset of the set of all pairs (a, b) in
  Dind × Dind such that Itruth(Isub(a,b))=t" -/
  c8 : ∀ a b, R.Dind a → R.Dind b → R.T (R.Isub a b) → I.IEXT (I.IS rdfsSubClassOf) a b
  /-- 9. "For any nonnegative integer n and any y1,...,yn ∈ IR, if some l1 ∈ IR refers
  to the RDF list (y1,...,yn), then Ilist(y1,...,yn)=l1" -/
  c9 : ∀ ys l, (∀ y ∈ ys, I.IR y) → I.IR l → RefersTo I l ys → R.Ilist ys = l
  /-- 10. "For any nonnegative integer n and any sequence of elements y1,...,yn ∈ IR,
  an element l1 ∈ IR refers to the RDF list (y1,...,yn) iff Ilist(y1,...,yn)=l1." -/
  c10 : ∀ ys l, (∀ y ∈ ys, I.IR y) → I.IR l → (RefersTo I l ys ↔ R.Ilist ys = l)

/-! ## §3.2.2 Satisfaction and models, §3.2.3 entailment -/

/-- Parameters of the combination semantics. -/
structure Params (Val : Type) where
  V : Vocab
  RS : RifSpaces
  regimes : Regimes Val
  /-- which RIF views come from RIF-BLD semantic multi-structures (parameter) -/
  rifOK : ∀ {D : Type}, RifSide D → Prop
  /-- the RIF-required datatypes, always among the considered ones (§3.1.3) -/
  requiredDTs : List String
  /-- datatype identifiers referenced in a document / formula (and imports) -/
  dtsOfDoc : RDoc → List String
  dtsOfTerm : RTerm → List String

/-- §3.2.2 Definition. "A common-RIF-RDF-interpretation (Î, I) satisfies a RIF-RDF
combination C=< R, S > if Î is a model of R and I satisfies every RDF graph S in S; in
this case (Î, I) is called a RIF-Simple-model". -/
def IsSimpleModel {D B : Type} (R : RifSide D) (I : SimpleInterp D) (C : Combination B) : Prop :=
  R.models C.R ∧ ∀ S, C.S S → I.Satisfies S

/-- "(Î, I) satisfies a condition formula φ if TValÎ(φ)=t." -/
def SatCond {D : Type} (R : RifSide D) (φ : RTerm) : Prop := R.holds φ

/-- The four model notions of §3.2.2 and the two OWL RDF-Based ones of §4.2.1, as one
enumeration (used again by the profiles of §5). -/
inductive Regime where
  | simple | rdf | rdfs | d | owlRDFBased
  deriving DecidableEq

/-- §3.2.2 "RDF-, RDFS-, and RIF-D-satisfiability are defined through additional
restrictions on I", and §4.2.1 (RIF-OWL RDF-Based-model: "I is an OWL 2 RDF-Based
Interpretation with respect to D"). -/
def RegimeOK {Val D : Type} (P : Params Val) (Dm : DatatypeMap Val) : Regime → SimpleInterp D → Prop
  | .simple, _ => True
  | .rdf, I => P.regimes.IsRDF P.V I
  | .rdfs, I => P.regimes.IsRDFS P.V I
  | .d, I => P.regimes.IsD Dm P.V I
  | .owlRDFBased, I => P.regimes.IsOWLRDFBased Dm P.V I

/-- A common interpretation that is a model of C under a regime, w.r.t. datatype map
`Dm` (for D and OWL: "D be a datatype map conforming with the set DTS of datatypes in
I"; the considered datatypes are given by `considered`). -/
def IsRegimeModel {Val D B : Type} (P : Params Val) (rg : Regime) (Dm : DatatypeMap Val)
    (considered : List String) (R : RifSide D) (I : SimpleInterp D) (C : Combination B) : Prop :=
  P.rifOK R ∧ CommonRifRdf P.V Dm P.RS considered R I ∧ IsSimpleModel R I C ∧ RegimeOK P Dm rg I

/-- §3.1.3 "the set of considered datatypes is the union of the set of RIF-required
datatypes and the sets of datatypes referenced in R, the documents imported into R,
and φ (when considering entailment of φ)". -/
def consideredFor {Val : Type} (P : Params Val) (R : RDoc) (φ : Option RTerm) : List String :=
  P.requiredDTs ++ P.dtsOfDoc R ++ (match φ with | some t => P.dtsOfTerm t | none => [])

/-- §3.2.2 satisfiability: "C is satisfiable", "RIF-RDF-satisfiable", ... -/
def Satisfiable {Val B : Type} (P : Params Val) (rg : Regime) (Dm : DatatypeMap Val) (C : Combination B) : Prop :=
  ∃ (D : Type) (R : RifSide D) (I : SimpleInterp D),
    IsRegimeModel P rg Dm (consideredFor P C.R none) R I C

/-- §3.2.3 Definition. "C RIF-D-entails S if every RIF-D-model of C satisfies S"; and
"C RIF-Simple-entails S", "RIF-RDF-entails", "RIF-RDFS-entails"; §4.2.1 "C RIF-OWL
RDF-Based-entails S with respect to D". -/
def EntailsGraph {Val B : Type} (P : Params Val) (rg : Regime) (Dm : DatatypeMap Val)
    (C : Combination B) (S : Graph B) : Prop :=
  ∀ (D : Type) (R : RifSide D) (I : SimpleInterp D),
    IsRegimeModel P rg Dm (consideredFor P C.R none) R I C → I.Satisfies S

/-- §3.2.3 "Likewise, C RIF-D-entails φ if every RIF-D-model of C satisfies φ" (and the
other regimes). -/
def EntailsCond {Val B : Type} (P : Params Val) (rg : Regime) (Dm : DatatypeMap Val)
    (C : Combination B) (φ : RTerm) : Prop :=
  ∀ (D : Type) (R : RifSide D) (I : SimpleInterp D),
    IsRegimeModel P rg Dm (consideredFor P C.R (some φ)) R I C → SatCond R φ

/-! ## §4.1 Syntax of RIF-OWL combinations -/

/-- §4.1 "A DL-frame formula is a frame formula a[b1 -> c1 ... bn -> cn] such that n≥1
and for every bi, with 1≤i≤n, it holds that bi is a constant symbol and if bi =
rdf:type, then ci is a constant symbol." -/
def isDLFrame : RTerm → Bool
  | .frame _ slots => !slots.isEmpty && slots.all (fun p => match p.1 with
      | .const b => if b = iriC rdfType then (match p.2 with | .const _ => true | _ => false) else true
      | _ => false)
  | _ => false

/-- §4.1 "A DL-class membership formula is a class membership formula a#b such that b
is a constant symbol." -/
def isDLMem : RTerm → Bool
  | .mem _ (.const _) => true
  | _ => false

/-- §4.1 "A DL-subclass formula is a subclass formula b##c such that b and c are
constant symbols." -/
def isDLSub : RTerm → Bool
  | .sub (.const _) (.const _) => true
  | _ => false

/-- Every frame/membership/subclass subterm passes the respective test. -/
def dlLocalCheck (allowSub : Bool) : RTerm → Bool
  | t@(.frame _ _) => isDLFrame t
  | t@(.mem _ _) => isDLMem t
  | t@(.sub _ _) => allowSub && isDLSub t
  | _ => true

/-- §4.1 Definition. "A condition formula φ is a DL-condition if every frame formula in
φ is a DL-frame formula, every class membership formula in φ is a DL-class membership
formula, and φ does not contain subclass formulas." -/
def isDLCondition (φ : RTerm) : Bool := φ.everySub (dlLocalCheck false)

/-- A rule `Forall vs (h :- b)` or `h :- b` whose formulas contain a subclass formula. -/
def ruleHasSub : RTerm → Bool
  | .fml (.quant (.forall_ _)) [r] => ruleHasSub r
  | .fml (.conn .imp) [h, b] =>
      !(h.everySub (fun u => match u with | .sub _ _ => false | _ => true)) ||
      !(b.everySub (fun u => match u with | .sub _ _ => false | _ => true))
  | _ => false

mutual
def groupTerms : Fld.Group StdAlph → List RTerm
  | .mk _ items => itemsTerms items
def itemsTerms : List (Sum RTerm (Fld.Group StdAlph)) → List RTerm
  | [] => []
  | .inl t :: rest => t :: itemsTerms rest
  | .inr g :: rest => groupTerms g ++ itemsTerms rest
end

/-- The formula terms of a document's group (nested groups flattened). -/
def docTerms (R : RDoc) : List RTerm := match R.group with | some g => groupTerms g | none => []

/-- §4.1 Definition. "A RIF-BLD document formula R is a RIF-BLD DL-document formula if
every frame formula in R is a DL-frame formula, every class membership formula in R is
a DL-class membership formula, every subclass formula in R is a DL-subclass formula,
and R does not contain any rules with subclass formulas." (Checked on the group; the
RIF-BLD syntax of R is assumed.) -/
def isDLDocument (R : RDoc) : Bool :=
  (docTerms R).all (fun t => t.everySub (dlLocalCheck true) && !ruleHasSub t)

/-- OWL 2 DL ontologies of a vocabulary over a datatype map: abstract (the Structural
Specification is another specification). -/
structure OWLOntology where
  id : Nat

/-- §4.1 Definition. "A RIF-OWL DL-combination is a pair < R,O>, where R is a RIF-BLD
DL-document formula and O is a set of OWL 2 DL ontologies". -/
structure DLCombination where
  R : RDoc
  O : OWLOntology → Prop
  isDL : isDLDocument R = true

/-! ### §4.1.1 Safeness restrictions -/

mutual
/-- Atomic subformulas of a condition (descending through connectives and quantifiers). -/
def atomsOf : RTerm → List RTerm
  | .fml _ args => atomsOfL args
  | .annot _ _ t => atomsOf t
  | t => [t]
def atomsOfL : List RTerm → List RTerm
  | [] => []
  | t :: ts => atomsOf t ++ atomsOfL ts
end

/-- §4.1.1 "a variable ?x in a RIF rule Q H :- B is DL-safe if it occurs in an atomic
formula in B that is not of the form s[P -> o] or s[rdf:type -> A], where s, P, o, and
A are terms (possibly including ?x) and P or A occurs in one of the ontologies in O."
`inO c`: the constant `c` occurs in one of the ontologies. -/
def varDLSafe (inO : RConst → Bool) (B : RTerm) (x : String) : Bool :=
  (atomsOf B).any (fun a => a.allVars.contains x &&
    match a with
    | .frame _ [(.const P, o)] =>
        if P = iriC rdfType then (match o with | .const A => !inO A | _ => true) else !inO P
    | _ => true)

/-- Split `Forall vs (H :- B)` into head and body. -/
def ruleParts : RTerm → Option (RTerm × RTerm)
  | .fml (.quant (.forall_ _)) [r] => ruleParts r
  | .fml (.conn .imp) [h, b] => some (h, b)
  | _ => none

/-- "A disjunction-free RIF rule Q (H :- B) is DL-safe, given O, if every variable that
occurs in H :- B is DL-safe." -/
def ruleDLSafe (inO : RConst → Bool) (r : RTerm) : Bool :=
  match ruleParts r with
  | some (h, b) => (h.allVars ++ b.allVars).all (varDLSafe inO b)
  | none => true

/-- "... is weakly DL-safe, given O, if every variable that occurs in H is DL-safe." -/
def ruleWeaklyDLSafe (inO : RConst → Bool) (r : RTerm) : Bool :=
  match ruleParts r with
  | some (h, b) => h.allVars.all (varDLSafe inO b)
  | none => true

/-- §4.1.1 Definition. "A RIF-OWL DL-combination <R,O> is DL-safe if every rule in R is
DL-safe, given O" (and weakly DL-safe likewise). -/
def combDLSafe (inO : RConst → Bool) (R : RDoc) : Bool := (docTerms R).all (ruleDLSafe inO)
def combWeaklyDLSafe (inO : RConst → Bool) (R : RDoc) : Bool := (docTerms R).all (ruleWeaklyDLSafe inO)

/-! ### §4.1.2 Datatypes in OWL 2 -/

/-- §4.1.2 "a datatype d contains, in addition to the lexical space, value space, and
lexical-to-value mapping, a facet space, which is a set of pairs of the form (F, v),
where F is an IRI and v is a data value, and a facet-to-value mapping". -/
structure OWLDatatype (Val : Type) extends Fld.Datatype Val where
  facets : String → Val → Prop
  facetVal : String → Val → Val → Prop

/-- §4.1.2 "An OWL 2 datatype map D is a datatype map that maps the IRIs of the
datatypes specified in Section 4 of [OWL2-Syntax] to the corresponding datatypes such
that the domain of D does not include rdfs:Literal." `owl2DTs` lists those IRIs
(parameter). -/
def IsOWL2DatatypeMap {Val : Type} (owl2DTs : String → Prop) (Dm : DatatypeMap Val) : Prop :=
  (∀ i, owl2DTs i → (Dm i).isSome) ∧ Dm (rdfsNS ++ "Literal") = none

/-! ## §4.2.1 OWL RDF-Based semantics -/

/-- §4.2.1 Definition: RIF-OWL RDF-Based-model, satisfiability and entailment are the
regime `owlRDFBased` of `IsRegimeModel`, `Satisfiable`, `EntailsGraph`, `EntailsCond`
(with `Dm` an OWL 2 datatype map). -/
def EntailsOWLRDFBasedGraph {Val B : Type} (P : Params Val) (owl2DTs : String → Prop) (Dm : DatatypeMap Val)
    (C : Combination B) (S : Graph B) : Prop :=
  IsOWL2DatatypeMap owl2DTs Dm ∧ EntailsGraph P .owlRDFBased Dm C S

/-! ## §4.2.2 OWL Direct semantics -/

/-- §4.2.2.1 Definition (dl-semantic structure): "IC' is a mapping from Const to D;
Iframe is a mapping from Dind to total functions of the form SetOfFiniteBags(D × D) →
D ...; Isub is a mapping D × D → D; Iisa is a mapping Dind × D → D; all other elements
of the structure are defined as in RIF semantic structures." View with the judgements
of §4.2.2.1 ("A dl-semantic multi-structure Î is a model of a RIF-BLD DL-document
formula R if TValÎ(R)=t") and `holds` for condition formulas. -/
structure DlSide (D : Type) where
  Dind : D → Prop
  IC : RConst → D
  IC' : RConst → D
  IV : String → D
  Iframe : D → List (D × D) → D
  Isub : D → D → D
  Iisa : D → D → D
  T : D → Prop
  models : RDoc → Prop
  holds : RTerm → Prop

/-- §4.2.2.1 "The mapping I from terms to D is defined as follows: I(o[a1->v1 ...
ak->vk]) = Iframe(I(o))({<IC'(a1),Ia1(v1)>, ..., <IC'(an),Ian(vn)>}), where Iai=IC' if
ai=rdf:type; otherwise Iai=I. I(c1##c2) = Isub(IC'(c1), IC'(c2)). I(o#c) = Iisa(I(o),
IC'(c))". Only constants and variables are interpreted for the other positions (the
remaining term forms are "as in RIF semantic structures", a parameter `evOther`). -/
def dlEval {D : Type} (S : DlSide D) (evOther : RTerm → D) : RTerm → D
  | .const c => S.IC c
  | .var v => S.IV v
  | .frame o slots => S.Iframe (dlEvalBase S evOther o)
      (slots.map (fun p => match p.1 with
        | .const a => (S.IC' a, if a = iriC rdfType then dlConst S evOther p.2 else dlEvalBase S evOther p.2)
        | other => (evOther other, dlEvalBase S evOther p.2)))
  | .sub (.const c1) (.const c2) => S.Isub (S.IC' c1) (S.IC' c2)
  | .mem o (.const c) => S.Iisa (dlEvalBase S evOther o) (S.IC' c)
  | t => evOther t
where
  dlEvalBase (S : DlSide D) (evOther : RTerm → D) : RTerm → D
    | .const c => S.IC c
    | .var v => S.IV v
    | t => evOther t
  dlConst (S : DlSide D) (evOther : RTerm → D) : RTerm → D
    | .const c => S.IC' c
    | t => evOther t

/-- §4.2.2.2 "an interpretation for a Vocabulary V over a datatype map D is a tuple
I=< IR, LV, C, OP, DP, I, DT, LT, FA >" ([OWL2-Semantics]), carrier `X`; whether it is
a model of an ontology is the parameter `modelOf` (OWL 2 Direct Semantics). -/
structure DirectInterp (X : Type) where
  IR : X → Prop
  LV : X → Prop
  C : String → X → Prop
  OP : String → X → X → Prop
  DP : String → X → X → Prop
  Ind : String → X
  DT : String → X → Prop
  LT : TypedLit → X
  FA : String → X → X → Prop
  modelOf : OWLOntology → Prop

/-- Entity declarations of the vocabulary V (which IRIs are classes, datatypes, object
properties, data properties, individuals). -/
structure OWLVocab where
  isClass : String → Prop
  isDatatype : String → Prop
  isObjProp : String → Prop
  isDataProp : String → Prop
  isIndividual : String → Prop

/-- §4.2.2.2 Definition (common-RIF-OWL Direct-interpretation), conditions 1–10. -/
structure CommonRifOwlDirect {D Val : Type} (V : OWLVocab) (Dm : DatatypeMap Val)
    (DTS : List (Fld.Datatype Val)) (S : DlSide D) (I : DirectInterp D) : Prop where
  /-- 1. "D is conforming with the datatypes in I" -/
  c1 : Conforming Dm DTS
  /-- 2. "(IR union LV) is Dind" -/
  c2 : ∀ x, (I.IR x ∨ I.LV x) ↔ S.Dind x
  /-- 3. "C(c) is the set of all objects k such that Itruth(Iframe(k)({(IC'(rdf:type),
  IC'(<c>))})) = t, for every IRI c identifying a class in V" -/
  c3 : ∀ c, V.isClass c → ∀ k, I.C c k ↔ S.T (S.Iframe k [(S.IC' (iriC rdfType), S.IC' (iriC c))])
  /-- 4. same for datatypes and DT -/
  c4 : ∀ c, V.isDatatype c → ∀ k, I.DT c k ↔ S.T (S.Iframe k [(S.IC' (iriC rdfType), S.IC' (iriC c))])
  /-- 5. "OP(p) is the set of all pairs (k, l) such that Itruth(Iframe(k)({(IC'(<p>),
  l)})) = t (true), for every IRI p identifying an object property in V" -/
  c5 : ∀ p, V.isObjProp p → ∀ k l, I.OP p k l ↔ S.T (S.Iframe k [(S.IC' (iriC p), l)])
  /-- 6. same for data properties and DP -/
  c6 : ∀ p, V.isDataProp p → ∀ k l, I.DP p k l ↔ S.T (S.Iframe k [(S.IC' (iriC p), l)])
  /-- 7. "I(i) = IC(<i>) for every IRI i identifying an individual in V" -/
  c7 : ∀ i, V.isIndividual i → I.Ind i = S.IC (iriC i)
  /-- 8. "C(c) is the set of all objects k such that Itruth(Iisa(k,IC'(<c>))) = t" -/
  c8 : ∀ c, V.isClass c → ∀ k, I.C c k ↔ S.T (S.Iisa k (S.IC' (iriC c)))
  /-- 9. "DT(c) is the set of all objects k such that Itruth(Iisa(k,IC'(<c>))) = t" -/
  c9 : ∀ c, V.isDatatype c → ∀ k, I.DT c k ↔ S.T (S.Iisa k (S.IC' (iriC c)))
  /-- 10. "C(c) is a subset of C(d) whenever Itruth(Isub(IC'(<c>),IC'(<d>))) = t" -/
  c10 : ∀ c d, V.isClass c → V.isClass d → S.T (S.Isub (S.IC' (iriC c)) (S.IC' (iriC d))) →
    ∀ k, I.C c k → I.C d k

/-- §4.2.2.2 Definition. "(Î, I) ... is an RIF-OWL Direct-model of a RIF-OWL
DL-combination C=< R, O > if Î is a model of R and I is a model of every ontology O in
O". -/
def IsDirectModel {D : Type} (S : DlSide D) (I : DirectInterp D) (C : DLCombination) : Prop :=
  S.models C.R ∧ ∀ O, C.O O → I.modelOf O

/-- §4.2.2.2 "C RIF-OWL Direct-entails φ with respect to D if every common-RIF-OWL
Direct-interpretation for V over D that is an RIF-OWL Direct-model of C is an RIF-OWL
Direct-model of φ" (φ a DL-condition; `dlOK` = the views arising from dl-semantic
multi-structures, a parameter). -/
def DirectEntailsCond {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (C : DLCombination) (φ : RTerm) : Prop :=
  isDLCondition φ = true ∧
  ∀ (D : Type) (S : DlSide D) (I : DirectInterp D), dlOK S → CommonRifOwlDirect V Dm DTS S I →
    IsDirectModel S I C → S.holds φ

/-- §4.2.2.2 "C RIF-OWL Direct-entails O with respect to D if every ... RIF-OWL
Direct-model of C is an RIF-OWL Direct-model of O". -/
def DirectEntailsOnt {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (C : DLCombination) (O : OWLOntology) : Prop :=
  ∀ (D : Type) (S : DlSide D) (I : DirectInterp D), dlOK S → CommonRifOwlDirect V Dm DTS S I →
    IsDirectModel S I C → I.modelOf O

/-- §4.2.2.2 "in this case C is RIF-OWL Direct-satisfiable for V over D". -/
def DirectSatisfiable {Val : Type} (dlOK : ∀ {D : Type}, DlSide D → Prop) (V : OWLVocab)
    (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val)) (C : DLCombination) : Prop :=
  ∃ (D : Type) (S : DlSide D) (I : DirectInterp D), dlOK S ∧ CommonRifOwlDirect V Dm DTS S I ∧
    IsDirectModel S I C

/-! ## §5 Importing RDF and OWL in RIF -/

/-- §5.1 profiles: the six specific profiles, the generic profile, and other
(non-RIF) profiles identified by an IRI. -/
inductive Profile where
  | simple | rdf | rdfs | d | owlDirect | owlRDFBased | generic
  | other (iri : String)
  deriving DecidableEq

/-- §5.1.1 table "IRI of the Profile" and §5.1.2. -/
def Profile.iri : Profile → String
  | .simple => "http://www.w3.org/ns/entailment/Simple"
  | .rdf => "http://www.w3.org/ns/entailment/RDF"
  | .rdfs => "http://www.w3.org/ns/entailment/RDFS"
  | .d => "http://www.w3.org/ns/entailment/D"
  | .owlDirect => "http://www.w3.org/ns/entailment/OWL-Direct"
  | .owlRDFBased => "http://www.w3.org/ns/entailment/OWL-RDF-Based"
  | .generic => "http://www.w3.org/2007/rif-import-profile#Generic"
  | .other i => i

def Profile.ofIRI (s : String) : Profile :=
  match [Profile.simple, .rdf, .rdfs, .d, .owlDirect, .owlRDFBased, .generic].find? (fun p => p.iri == s) with
  | some p => p
  | none => .other s

/-- Specific profiles (§5.1.1); `other` profiles are specific profiles defined elsewhere
("Any specific profile that is used with RIF must specify an IRI"). -/
def Profile.isSpecific : Profile → Bool
  | .generic => false
  | _ => true

/-- §5.1.1 "Profiles that are defined for combinations of DL-document formulas and OWL
ontologies in abstract syntax form are called DL profiles. Of the mentioned profiles,
the profile OWL Direct is a DL profile." -/
def Profile.isDL : Profile → Bool
  | .owlDirect => true
  | _ => false

/-- §5.1.1 the regime that "must be used with the profile" (Model / Satisfiability /
Entailment columns); `none` for OWL Direct (separate notions) and generic/other. -/
def Profile.regime : Profile → Option Regime
  | .simple => some .simple
  | .rdf => some .rdf
  | .rdfs => some .rdfs
  | .d => some .d
  | .owlRDFBased => some .owlRDFBased
  | _ => none

/-- Position in the chain "Simple < RDF < RDFS < D < OWL RDF-Based". -/
def Profile.chainRank : Profile → Option Nat
  | .simple => some 0
  | .rdf => some 1
  | .rdfs => some 2
  | .d => some 3
  | .owlRDFBased => some 4
  | _ => none

/-- §5.1.1 "The profiles are ordered as follows, where '<' reads "is lower than":
Simple < RDF < RDFS < D < OWL RDF-Based; OWL Direct < OWL RDF-Based" (transitively
closed). -/
def Profile.lower (p q : Profile) : Bool :=
  match p.chainRank, q.chainRank with
  | some a, some b => a < b
  | _, _ => p == .owlDirect && q == .owlRDFBased

/-- "the highest of these profiles": a member above or equal to every member. -/
def highest (ps : List Profile) : Option Profile :=
  ps.find? (fun p => ps.all (fun q => q == p || Profile.lower q p))

/-- §5.2 outcome of interpreting a document's imports. -/
inductive ImportOutcome where
  /-- "the document must be rejected" -/
  | mustReject
  /-- "the document should be rejected" -/
  | shouldReject
  /-- interpret with the OWL ontologies (DL profile) by the given profile -/
  | interpretDL (p : Profile)
  /-- interpret with the RDF graphs by the given profile -/
  | interpret (p : Profile)
  /-- generic profile present: "may be interpreted according to the highest among the
  specific profiles" -/
  | mayInterpret (p : Option Profile)
  deriving DecidableEq

/-- One binary import `Import(<ui> <pi>)` with the facts §5.2 tests about its graph. -/
structure ImportFacts where
  profile : Profile
  /-- "ui refers to an RDF graph that is ... the RDF representation of an OWL (2) DL ontology" -/
  isOWLDL : Bool
  /-- "ui ... refers to an RDF graph that uses a typed literal of the form "s"^^rif:iri or
  "s"^^rdf:PlainLiteral" -/
  forbiddenLiteral : Bool

/-- §5.2 Interpretation of Profiles, as an algorithm over all binary imports of R and
the documents imported into R. `isDLDoc`: R is a DL-document formula. -/
def interpretImports (imps : List ImportFacts) (isDLDoc : Bool) : ImportOutcome :=
  let prof := imps.map (·.profile)
  if imps.any (fun i => i.forbiddenLiteral) then .mustReject
  else if imps.any (fun i => i.profile.isDL && !i.isOWLDL) then .shouldReject
  else if prof.all Profile.isSpecific then
    match highest prof with
    | none => .mustReject
    | some h =>
      if prof.all Profile.isDL then
        (if isDLDoc then .interpretDL h else .mustReject)
      else .interpret h
  else .mayInterpret (highest (prof.filter Profile.isSpecific))

/-! ## §6 Conformance clauses -/

/-- §6 "an RDF graph S is a standard RDF graph if for every triple s p o in S, s is an
IRI or blank node, p is an IRI, and o is an IRI, literal, or blank node." -/
def StandardGraph {B : Type} (S : Graph B) : Prop :=
  ∀ t, S t → (match t.s with | .name (.iri _) | .blank _ => True | _ => False) ∧
    (match t.p with | .name (.iri _) => True | _ => False)

/-- §6 "A combination < R, S > is standard if every graph in S is standard." -/
def StandardComb {B : Type} (C : Combination B) : Prop := ∀ S, C.S S → StandardGraph S

def RNode.isIRI {B : Type} (n : RNode B) (i : String) : Prop := match n with
  | .name (.iri j) => j = i
  | _ => False

/-- §6 "An RDF graph S is list-safe if it contains no occurrences of rdf:first or
rdf:rest outside of the property positions, it contains no occurrences of rdf:nil
outside of triples of the form ... rdf:rest rdf:nil, and there are no two triples s
rdf:first o1 . s rdf:first o2 . or s rdf:rest o1 . s rdf:rest o2 . in S ... o1≠o2." -/
def ListSafeGraph {B : Type} (S : Graph B) : Prop :=
  (∀ t, S t → ¬ t.s.isIRI rdfFirst ∧ ¬ t.o.isIRI rdfFirst ∧ ¬ t.s.isIRI rdfRest ∧ ¬ t.o.isIRI rdfRest) ∧
  (∀ t, S t → ¬ t.s.isIRI rdfNil ∧ ¬ t.p.isIRI rdfNil ∧ (t.o.isIRI rdfNil → t.p.isIRI rdfRest)) ∧
  (∀ t t', S t → S t' → t.s = t'.s → t.p = t'.p → (t.p.isIRI rdfFirst ∨ t.p.isIRI rdfRest) → t.o = t'.o)

/-- §6 "a RIF document R is list-safe if R is safe and it contains no occurrences of
rdf:first, rdf:rest, or rdf:nil in rule consequents" (safeness of RIF-Core is a
parameter). -/
def ListSafeDoc (safe : RDoc → Prop) (R : RDoc) : Prop :=
  safe R ∧ ∀ r ∈ docTerms R, ∀ h b, ruleParts r = some (h, b) →
    h.everySub (fun u => match u with
      | .const c => !(c = iriC rdfFirst || c = iriC rdfRest || c = iriC rdfNil)
      | _ => true) = true

/-- §6 "Formally, this means that for any pair (φ, ψ), where φ is a BLDΤ,Ε-P combination
and ψ is an RDF graph, OWL 2 ontology, or BLDΤ,Ε formula such that φ |=P ψ is defined,
φ |=P ψ iff μ(φ) |=L μ(ψ)." Generic over the input sets. -/
def ConformantPConsumer {Cmb Q Lng : Type} (inScope : Cmb → Prop) (defined : Cmb → Q → Prop)
    (entP : Cmb → Q → Prop) (entL : Lng → Lng → Prop) (μC : Cmb → Lng) (μQ : Q → Lng) : Prop :=
  ∀ φ ψ, inScope φ → defined φ ψ → (entP φ ψ ↔ entL (μC φ) (μQ ψ))

/-! ## §9 Appendix: Embeddings (informative) -/

/-- §9 Definition (merge): "merge(R) ... is defined as Document(directive11 ...
directivenm Group(R*1 ... R*n)), where R*i ... = Γ" for documents and Ri for
non-documents; only import directives are kept. -/
def merge (Rs : List (Sum RDoc RTerm)) : RDoc :=
  { ann := none
    directives := Rs.flatMap (fun r => match r with
      | .inl d => d.directives.filter (fun x => match x with | .import _ _ _ => true | _ => false)
      | .inr _ => [])
    group := some (.mk none (Rs.map (fun r => match r with
      | .inl d => .inr d.groupOrEmpty
      | .inr t => .inl t))) }

/-- §9.1.1 "Mapping RDF symbols to RIF" (table). `tr'` maps non-well-typed literals to
new rif:local constants; `wt` decides well-typedness; blank nodes become variables. -/
def trSym {B : Type} (wt : TypedLit → Bool) (tr' : TypedLit → RConst) (bname : B → String) : RNode B → RTerm
  | .name (.iri i) => iriT i
  | .name (.plain ⟨s, none⟩) => .const ⟨s, xsString⟩
  | .name (.plain ⟨s, some lang⟩) => .const ⟨s ++ "@" ++ lang, rdfPlainLiteral⟩
  | .name (.typed l) => if wt l then .const ⟨l.lex, l.dt⟩ else .const (tr' l)
  | .blank b => .var (bname b)

/-- §9.1.2 "tr(s p o .) = tr(s)[tr(p) -> tr(o)]" -/
def trTriple {B : Type} (wt : TypedLit → Bool) (tr' : TypedLit → RConst) (bname : B → String)
    (t : GTriple B) : RTerm :=
  .frame (trSym wt tr' bname t.s) [(trSym wt tr' bname t.p, trSym wt tr' bname t.o)]

/-- §9.1.2 skolemization `sk`: "replacing every variable symbol ?x with <new-iri>"
(`newIRI` supplies the globally new IRIs). -/
def sk (newIRI : String → String) (φ : RTerm) : RTerm := Term.bind .const (fun x => iriT (newIRI x)) φ

/-- §9.1.2 "trR(S) = sk(Document (Group (tr(t1) ... tr(tm))))" for a finite graph listed
by its triples. -/
def trR {B : Type} (wt : TypedLit → Bool) (tr' : TypedLit → RConst) (bname : B → String)
    (newIRI : String → String) (S : List (GTriple B)) : RDoc :=
  { ann := none, directives := [],
    group := some (.mk none (S.map (fun t => .inl (sk newIRI (trTriple wt tr' bname t))))) }

/-- §9.1.2 "trQ(S) = Exists tr(x1) ... tr(xn) (And(tr(t1) ... tr(tm)))" where x1..xn are
the blank nodes (given) occurring in S. -/
def trQ {B : Type} (wt : TypedLit → Bool) (tr' : TypedLit → RConst) (bname : B → String)
    (blanks : List B) (S : List (GTriple B)) : RTerm :=
  Term.Exists (blanks.map bname) (Term.And (S.map (trTriple wt tr' bname)))

/-- variable term helper -/
def rv (s : String) : RTerm := .var s

/-- `?x[p -> ?y]` helper. -/
def fr (s p o : RTerm) : RTerm := .frame s [(p, o)]

/-- §9.1.3 "RSimple= Document( Group( Forall ?x ?y (?x[rdf:type -> ?y] :- ?x # ?y)
Forall ?x ?y (?x # ?y :- ?x[rdf:type -> ?y]) Forall ?x ?y (?x[rdfs:subClassOf -> ?y]
:- ?x ## ?y]) ))". -/
def RSimple : RDoc :=
  { ann := none, directives := [],
    group := some (.mk none [
      .inl (Term.Forall ["x", "y"] (Term.Imp (fr (.var "x") (iriT rdfType) (.var "y")) (.mem (.var "x") (.var "y")))),
      .inl (Term.Forall ["x", "y"] (Term.Imp (.mem (.var "x") (.var "y")) (fr (.var "x") (iriT rdfType) (.var "y")))),
      .inl (Term.Forall ["x", "y"] (Term.Imp (fr (.var "x") (iriT rdfsSubClassOf) (.var "y")) (.sub (.var "x") (.var "y"))))]) }

/-- `rif:error` (0-ary predicate), "assumed not to be used in the RIF documents". -/
def rifError : RTerm := .pos (iriT "http://www.w3.org/2007/rif#error") []

/-- §9.1.4 the rules of RRDF (the facts for finite-axiomatic triples and for XML
literals are added by `RRDF`). `guards` are the positive guard predicates
pred:is-literal-anyURI ... pred:is-literal-XMLLiteral. -/
def RRDFrules (guards : List String) : List RTerm :=
  let x := rv "x"
  let xmlLit := iriT (rdfNS ++ "XMLLiteral")
  let illxml := iriT "http://example.org/example#illxml"
  let wellxml := iriT "http://example.org/example#wellxml"
  [ Term.Forall ["x"] (Term.Imp (fr x (iriT rdfType) (iriT (rdfNS ++ "Property")))
      (Term.Exists ["y", "z"] (fr (.var "y") x (.var "z")))),
    Term.Forall ["x"] (Term.Imp (fr x (iriT rdfType) xmlLit) (.pos wellxml [x])),
    Term.Forall ["x"] (Term.Imp rifError (Term.And [fr x (iriT rdfType) xmlLit, .pos illxml [x]])),
    Term.Forall ["x"] (Term.Imp rifError (Term.And [.pos illxml [x],
      Term.Or (guards.map (fun g => .ext (.pos (iriT g) [x]) none))])) ]

/-- §9.1.4 "RRDF=merge ((RSimple) union ((tr(s p o .)) for every RDF finite-axiomatic
triple s p o .) union ((ex:illxml(tr("s"^^rdf:XMLLiteral))) for every non-well-typed
literal ...) union ((ex:wellxml(...)) for every well-typed literal ...) union (rules))".
The finite-axiomatic triples and the XML literals of VTL are given as lists. -/
def RRDF (axTriples : List RTerm) (illXML wellXML : List RTerm) (guards : List String) : RDoc :=
  merge ([.inl RSimple] ++ axTriples.map .inr ++
    illXML.map (fun t => .inr (.pos (iriT "http://example.org/example#illxml") [t])) ++
    wellXML.map (fun t => .inr (.pos (iriT "http://example.org/example#wellxml") [t])) ++
    (RRDFrules guards).map .inr)

/-- §9.1.5 the 15 rules of RRDFS (the RDFS axiomatic triples, `ex:welllit` facts and
`rdfs:Resource` typing facts are added by `RRDFS`). -/
def RRDFSrules : List RTerm :=
  let v := fun (s : String) => rv s
  let ty := iriT rdfType
  let res := iriT (rdfsNS ++ "Resource")
  let sp := iriT (rdfsNS ++ "subPropertyOf")
  let sc := iriT rdfsSubClassOf
  [ Term.Forall ["x"] (Term.Imp (fr (v "x") ty res) (Term.Exists ["y", "z"] (fr (v "x") (v "y") (v "z")))),
    Term.Forall ["x"] (Term.Imp (fr (v "x") ty res) (Term.Exists ["y", "z"] (fr (v "z") (v "y") (v "x")))),
    Term.Forall ["u", "v", "x", "y"] (Term.Imp (fr (v "u") ty (v "y"))
      (Term.And [fr (v "x") (iriT (rdfsNS ++ "domain")) (v "y"), fr (v "u") (v "x") (v "v")])),
    Term.Forall ["u", "v", "x", "y"] (Term.Imp (fr (v "v") ty (v "y"))
      (Term.And [fr (v "x") (iriT (rdfsNS ++ "range")) (v "y"), fr (v "u") (v "x") (v "v")])),
    Term.Forall ["x"] (Term.Imp (fr (v "x") sp (v "x")) (fr (v "x") ty (iriT (rdfNS ++ "Property")))),
    Term.Forall ["x", "y", "z"] (Term.Imp (fr (v "x") sp (v "z")) (Term.And [fr (v "x") sp (v "y"), fr (v "y") sp (v "z")])),
    Term.Forall ["x", "y", "z1", "z2"] (Term.Imp (fr (v "z1") (v "y") (v "z2")) (Term.And [fr (v "x") sp (v "y"), fr (v "z1") (v "x") (v "z2")])),
    Term.Forall ["x"] (Term.Imp (fr (v "x") sc res) (fr (v "x") ty (iriT (rdfsNS ++ "Class")))),
    Term.Forall ["x", "y", "z"] (Term.Imp (fr (v "z") ty (v "y")) (Term.And [fr (v "x") sc (v "y"), fr (v "z") ty (v "x")])),
    Term.Forall ["x"] (Term.Imp (fr (v "x") sc (v "x")) (fr (v "x") ty (iriT (rdfsNS ++ "Class")))),
    Term.Forall ["x", "y", "z"] (Term.Imp (fr (v "x") sc (v "z")) (Term.And [fr (v "x") sc (v "y"), fr (v "y") sc (v "z")])),
    Term.Forall ["x"] (Term.Imp (fr (v "x") sp (iriT (rdfsNS ++ "member"))) (fr (v "x") ty (iriT (rdfsNS ++ "ContainerMembershipProperty")))),
    Term.Forall ["x"] (Term.Imp (fr (v "x") sc (iriT (rdfsNS ++ "Literal"))) (fr (v "x") ty (iriT (rdfsNS ++ "Datatype")))),
    Term.Forall ["x"] (Term.Imp rifError (Term.And [fr (v "x") ty (iriT (rdfsNS ++ "Literal")), .pos (iriT "http://example.org/example#illxml") [v "x"]])),
    Term.Forall ["x"] (Term.Imp (fr (v "x") ty (iriT (rdfsNS ++ "Literal"))) (.pos (iriT "http://example.org/example#welllit") [v "x"])) ]

/-- §9.1.5 "RRDFS=merge((RRDF) union ((tr(s p o .) for every RDFS finite-axiomatic
triple) union ((ex:welllit("s"^^u)) for every well-typed literal) union
((sk(tr(s))[rdf:type -> rdfs:Resource) for every name or blank node s) union (rules))". -/
def RRDFS (rrdf : RDoc) (axTriples wellLits resourceFacts : List RTerm) : RDoc :=
  merge ([.inl rrdf] ++ axTriples.map .inr ++
    wellLits.map (fun t => .inr (.pos (iriT "http://example.org/example#welllit") [t])) ++
    resourceFacts.map (fun t => .inr (fr t (iriT rdfType) (iriT (rdfsNS ++ "Resource")))) ++
    RRDFSrules.map .inr)

/-- §9.2.1 "Mapping RIF DL-document formulas to RIF documents": frames become
predicates `tr'(b)(a c)` / `tr'(c)(a)`, memberships `tr'(c)(a)`, subclass formulas
`Forall ?x (tr'(c)(?x) :- tr'(b)(?x))`; identity elsewhere (descending through
formula terms). `tr'` maps constants to new constants. -/
def trDL (tr' : RConst → RConst) : RTerm → RTerm
  | .frame a [(.const b, c)] =>
      if b = iriC rdfType then (match c with
        | .const c' => .pos (.const (tr' c')) [a]
        | _ => .frame a [(.const b, c)])
      else .pos (.const (tr' b)) [a, c]
  | .frame a slots => if slots.length ≥ 2 then
      Term.And (slots.map (fun p => match p.1 with
        | .const b => if b = iriC rdfType then (match p.2 with
            | .const c' => .pos (.const (tr' c')) [a]
            | c => .frame a [(.const b, c)])
          else .pos (.const (tr' b)) [a, p.2]
        | _ => .frame a [p]))
    else .frame a slots
  | .mem a (.const c) => .pos (.const (tr' c)) [a]
  | .sub (.const b) (.const c) => Term.Forall ["x"] (Term.Imp (.pos (.const (tr' c)) [.var "x"]) (.pos (.const (tr' b)) [.var "x"]))
  | .fml S args => .fml S (args.attach.map (fun ⟨t, _⟩ => trDL tr' t))
  | t => t

/-- §9.2.2.2 "ROWL-Direct(V,R)" rules (i)–(xi); the IRIs of V, its classes, properties
and datatypes, and the literal facts (viii)/(ix) are given as lists. -/
def ROWLDirect (classes props objProps dataProps iris dtIRIs : List String)
    (litFacts litErrors : List (RTerm × String)) : List RTerm :=
  let x := rv "x"
  let y := rv "y"
  let ty := iriT rdfType
  let thing := iriT "http://www.w3.org/2002/07/owl#Thing"
  let lit := iriT (rdfsNS ++ "Literal")
  [Term.Forall ["x"] (Term.Imp rifError (fr x ty (iriT "http://www.w3.org/2002/07/owl#Nothing"))),
   Term.Forall ["x"] (Term.Imp rifError (Term.And [fr x ty lit, fr x ty thing]))] ++
  classes.map (fun C => Term.Forall ["x"] (Term.Imp (fr x ty thing) (fr x ty (iriT C)))) ++
  props.map (fun P => Term.Forall ["x", "y"] (Term.Imp (fr x ty thing) (fr x (iriT P) y))) ++
  objProps.map (fun P => Term.Forall ["x", "y"] (Term.Imp (fr y ty thing) (fr x (iriT P) y))) ++
  dataProps.map (fun P => Term.Forall ["x", "y"] (Term.Imp (fr y ty lit) (fr x (iriT P) y))) ++
  iris.map (fun i => fr (iriT i) ty thing) ++
  litFacts.map (fun p => fr p.1 ty (iriT p.2)) ++
  litErrors.map (fun p => Term.Imp rifError (fr p.1 ty (iriT p.2))) ++
  dtIRIs.map (fun d => Term.Forall ["x"] (Term.Imp (fr x ty lit) (fr x ty (iriT d)))) ++
  [Term.Imp (Term.eq (A := StdAlph) (.const (⟨"a", xsString⟩ : RConst)) (.const (⟨"b", xsString⟩ : RConst))) rifError]

/-! ### Stated claims of the appendix (not proved) -/

/-- §9.1.3 Theorem (first half, as printed): "A list-free RIF-RDF combination C ...
RIF-Simple-entails a generalized RDF graph T if and only if merge({R, trR(S1), ...,
trR(Sn)}) entails trQ(T)". `rifEntails` is RIF-BLD entailment (parameter). -/
def ClaimSimpleGraph {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val)
    (rifEntails : RDoc → RTerm → Prop) (C : Combination B) (Ss : List (List (GTriple B)))
    (trRS : List (GTriple B) → RDoc) (T : List (GTriple B)) (trQT : RTerm) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) →
  (EntailsGraph P .simple Dm C (fun t => t ∈ T) ↔ rifEntails (merge (.inl C.R :: Ss.map (fun S => .inl (trRS S)))) trQT)

/-- §9.1.3 Theorem (second half): "C RIF-Simple-entails a condition formula φ if and only
if merge({R, RSimple, trR(S1), ..., trR(Sn}) entails φ." -/
def ClaimSimpleCond {Val B : Type} (P : Params Val) (Dm : DatatypeMap Val)
    (rifEntails : RDoc → RTerm → Prop) (C : Combination B) (Ss : List (List (GTriple B)))
    (trRS : List (GTriple B) → RDoc) (φ : RTerm) : Prop :=
  (∀ S, C.S S ↔ ∃ l ∈ Ss, S = fun t => t ∈ l) →
  (EntailsCond P .simple Dm C φ ↔ rifEntails (merge (.inl C.R :: .inl RSimple :: Ss.map (fun S => .inl (trRS S)))) φ)

/-! ## Validation -/

section Validation

/-- §3 example: graph `ex:john ex:brotherOf ex:jack . ex:jack ex:parentOf ex:mary .` and
the uncle rule. In any common-RIF-RDF-interpretation whose RIF part satisfies the rule
(stated through frames) and whose RDF part satisfies the graph, the triple
`ex:john ex:uncleOf ex:mary` holds (conditions 4 and 5 carry triples to frames and
back). -/
theorem uncle_example {Val D : Type} (V : Vocab) (Dm : DatatypeMap Val) (RS : RifSpaces) (cons : List String)
    (R : RifSide D) (I : SimpleInterp D) (h : CommonRifRdf V Dm RS cons R I)
    (john jack mary bro par unc : String)
    (hV : ∀ i ∈ [john, jack, mary, bro, par, unc], V.VU i)
    (rule : ∀ x y z, R.T (R.Iframe x [(R.IC (iriC bro), y)]) → R.T (R.Iframe y [(R.IC (iriC par), z)]) →
      R.Dind x → R.Dind z → R.T (R.Iframe x [(R.IC (iriC unc), z)]))
    (hunc : R.Dind (R.IC (iriC unc)))
    (g1 : I.IEXT (I.IS bro) (I.IS john) (I.IS jack)) (g2 : I.IEXT (I.IS par) (I.IS jack) (I.IS mary)) :
    I.IEXT (I.IS unc) (I.IS john) (I.IS mary) := by
  rw [h.c5 john (hV _ (by simp)), h.c5 jack (hV _ (by simp)), h.c5 bro (hV _ (by simp))] at g1
  rw [h.c5 mary (hV _ (by simp)), h.c5 jack (hV _ (by simp)), h.c5 par (hV _ (by simp))] at g2
  rw [h.c5 john (hV _ (by simp)), h.c5 mary (hV _ (by simp)), h.c5 unc (hV _ (by simp))]
  rw [h.c4] at g1 g2 ⊢
  obtain ⟨ha, hb, _, h1⟩ := g1
  obtain ⟨_, hc, _, h2⟩ := g2
  exact ⟨ha, hc, hunc, rule _ _ _ h1 h2 ha hc⟩

/-- Consequence of conditions 10 and the injectivity of Ilist: in every
common-RIF-RDF-interpretation a list node with `rdf:rest rdf:nil` has at most one
`rdf:first` value. So the graph `_:l rdf:first 1 . _:l rdf:first 2 . _:l rdf:rest
rdf:nil .` (two distinct data values) has no common interpretation, although it is
simply satisfiable in RDF (see Observations). -/
theorem first_functional {Val D : Type} (V : Vocab) (Dm : DatatypeMap Val) (RS : RifSpaces) (cons : List String)
    (R : RifSide D) (I : SimpleInterp D) (h : CommonRifRdf V Dm RS cons R I)
    (ilist_inj : ∀ l l', R.Ilist l = R.Ilist l' → l = l')
    (l a b : D) (ha : I.IEXT (I.IS rdfFirst) l a) (hb : I.IEXT (I.IS rdfFirst) l b)
    (hr : I.IEXT (I.IS rdfRest) l (I.IS rdfNil)) : a = b := by
  have hl : I.IR l := (I.IEXT_dom _ _ _ ha).2.1
  have hia : I.IR a := (I.IEXT_dom _ _ _ ha).2.2
  have hib : I.IR b := (I.IEXT_dom _ _ _ hb).2.2
  have ra : RefersTo I l [a] := by
    unfold RefersTo; exact ⟨ha, _, hr, by unfold RefersTo; rfl⟩
  have rb : RefersTo I l [b] := by
    unfold RefersTo; exact ⟨hb, _, hr, by unfold RefersTo; rfl⟩
  have e1 := (h.c10 [a] l (by simpa using hia) hl).1 ra
  have e2 := (h.c10 [b] l (by simpa using hib) hl).1 rb
  have := ilist_inj _ _ (e1.trans e2.symm)
  simpa using this

/-- §4.2.2.2 Example, first combination: ontology `ex:myiri rdf:type ex:A`, fact
`ex:myiri[rdf:type -> xs:string]`. Under the OWL 2 Direct Semantics facts (individuals
and class members in IR, datatype members in LV, IR ∩ LV = ∅) the two together are
impossible, i.e. the combination is not RIF-OWL Direct-satisfiable. -/
theorem direct_example1 {Val D : Type} (V : OWLVocab) (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val))
    (S : DlSide D) (I : DirectInterp D) (h : CommonRifOwlDirect V Dm DTS S I)
    (hdt : V.isDatatype xsString) (hind : V.isIndividual "ex:myiri")
    (owl_disj : ∀ x, I.IR x → I.LV x → False) (owl_dt_LV : ∀ c x, I.DT c x → I.LV x)
    (owl_ind_IR : ∀ i, I.IR (I.Ind i))
    (fact : S.T (S.Iframe (S.IC (iriC "ex:myiri")) [(S.IC' (iriC rdfType), S.IC' (iriC xsString))])) : False := by
  have hdtm : I.DT xsString (S.IC (iriC "ex:myiri")) := (h.c4 _ hdt _).2 fact
  have hlv := owl_dt_LV _ _ hdtm
  rw [← h.c7 _ hind] at hlv
  exact owl_disj _ (owl_ind_IR _) hlv

/-- §4.2.2.2 Example, second combination: `ex:hasChild` an object property, fact
`ex:myiri[ex:hasChild -> "John"]`: object-property values lie in IR, data values in LV,
so the fact cannot hold. -/
theorem direct_example2 {Val D : Type} (V : OWLVocab) (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val))
    (S : DlSide D) (I : DirectInterp D) (h : CommonRifOwlDirect V Dm DTS S I)
    (hop : V.isObjProp "ex:hasChild")
    (owl_disj : ∀ x, I.IR x → I.LV x → False) (owl_op_IR : ∀ p k l, I.OP p k l → I.IR l)
    (john : D) (hjohn : I.LV john)
    (fact : S.T (S.Iframe (S.IC (iriC "ex:myiri")) [(S.IC' (iriC "ex:hasChild"), john)])) : False := by
  have := (h.c5 _ hop _ _).2 fact
  exact owl_disj _ (owl_op_IR _ _ _ this) hjohn

/-- §4.2.2.2 Example, third combination: `SubClassOf(ex:A ex:B)` and the rule `Forall ?x
(?x[rdf:type -> ex:A])`: the rule puts every element of Dind, including a data value,
into C(ex:A) ⊆ IR, contradicting IR ∩ LV = ∅ (given that LV is non-empty). -/
theorem direct_example3 {Val D : Type} (V : OWLVocab) (Dm : DatatypeMap Val) (DTS : List (Fld.Datatype Val))
    (S : DlSide D) (I : DirectInterp D) (h : CommonRifOwlDirect V Dm DTS S I)
    (hA : V.isClass "ex:A")
    (owl_disj : ∀ x, I.IR x → I.LV x → False) (owl_C_IR : ∀ c x, I.C c x → I.IR x)
    (lvne : ∃ x, I.LV x)
    (rule : ∀ x, S.Dind x → S.T (S.Iframe x [(S.IC' (iriC rdfType), S.IC' (iriC "ex:A"))])) : False := by
  obtain ⟨d, hd⟩ := lvne
  have hind : S.Dind d := (h.c2 d).1 (Or.inr hd)
  have := (h.c3 _ hA _).2 (rule _ hind)
  exact owl_disj _ (owl_C_IR _ _ this) hd

/-- §4.1 the fact of the first example is a DL-frame and a DL-condition. -/
theorem dl_frame_example :
    isDLFrame (fr (iriT "ex:myiri") (iriT rdfType) (iriT xsString)) = true ∧
    isDLCondition (fr (iriT "ex:myiri") (iriT rdfType) (iriT xsString)) = true := by decide

/-- §4.1 a frame with a variable property, or with a variable class after rdf:type, is
not a DL-frame; a subclass formula is never a DL-condition. -/
theorem dl_frame_negative :
    isDLFrame (fr (iriT "ex:a") (.var "p") (iriT "ex:b")) = false ∧
    isDLFrame (fr (iriT "ex:a") (iriT rdfType) (.var "c")) = false ∧
    isDLCondition (.sub (iriT "ex:A") (iriT "ex:B")) = false := by decide

/-- §4.1.1 `Forall ?x (?x[rdf:type -> ex:D] :- ?x[rdf:type -> ex:C])` with ex:C, ex:D in
the ontology is not DL-safe (?x occurs only in ontology atoms); adding a body atom
`ex:q(?x)` makes it DL-safe. -/
theorem dl_safe_example :
    let inO : RConst → Bool := fun c => c = iriC "ex:C" || c = iriC "ex:D"
    let r1 := Term.Forall ["x"] (Term.Imp (fr (.var "x") (iriT rdfType) (iriT "ex:D"))
                (fr (.var "x") (iriT rdfType) (iriT "ex:C")))
    let r2 := Term.Forall ["x"] (Term.Imp (fr (.var "x") (iriT rdfType) (iriT "ex:D"))
                (Term.And [fr (.var "x") (iriT rdfType) (iriT "ex:C"), .pos (iriT "ex:q") [.var "x"]]))
    ruleDLSafe inO r1 = false ∧ ruleDLSafe inO r2 = true := by decide

/-- §5.1.1 the profile order: OWL RDF-Based is the highest of {RDF, OWL RDF-Based}
(the example of §5), Simple and OWL Direct have no single highest profile. -/
theorem profile_order :
    highest [.rdf, .owlRDFBased] = some .owlRDFBased ∧
    highest [.simple, .owlDirect] = none ∧
    highest [.simple, .rdfs, .d] = some .d := by decide

/-- §5.2 on {RDF, OWL RDF-Based} the combination is interpreted by OWL RDF-Based;
on {Simple, OWL Direct} the document must be rejected. -/
theorem interpret_examples :
    interpretImports [⟨.rdf, false, false⟩, ⟨.owlRDFBased, false, false⟩] false = .interpret .owlRDFBased ∧
    interpretImports [⟨.simple, true, false⟩, ⟨.owlDirect, true, false⟩] true = .mustReject ∧
    interpretImports [⟨.rdf, false, true⟩] false = .mustReject ∧
    interpretImports [⟨.owlDirect, true, false⟩] true = .interpretDL .owlDirect := by decide

/-- Observation: §5 says "if a RIF document R imports an RDF graph S with the profile OWL
Direct, ... the notions of RIF-OWL Direct-model ... must be used", while §5.2 selects
"the highest among the profiles": importing one graph with OWL Direct and another with
OWL RDF-Based yields OWL RDF-Based (an RDF-graph combination), not the Direct notions. -/
theorem direct_vs_highest :
    interpretImports [⟨.owlDirect, true, false⟩, ⟨.owlRDFBased, true, false⟩] true = .interpret .owlRDFBased := by
  decide

/-- §9.1.2 the embedding of the triple `_:x ex:hasName "John"`. -/
theorem trTriple_example :
    trTriple (B := String) (fun _ => true) (fun _ => ⟨"", rifLocal⟩) id
      ⟨.blank "x", .name (.iri "ex:hasName"), .name (.plain ⟨"John", none⟩)⟩ =
    .frame (.var "x") [(iriT "ex:hasName", .const ⟨"John", xsString⟩)] := rfl

/-- §9.2.1 the DL embedding maps `a[rdf:type -> c]` and `a#c` to the same atom `tr'(c)(a)`
("the mapping tr() does not distinguish between frame formulas of the form a[rdf:type
-> b] and membership formulas a#b"). -/
theorem trDL_type_mem (tr' : RConst → RConst) (a : RTerm) (c : RConst) :
    trDL tr' (fr a (iriT rdfType) (.const c)) = trDL tr' (.mem a (.const c)) := by
  simp [trDL, fr, iriT]

end Validation

end Owl2Verify.SemWeb.Full.RifFldSwc.Swc
