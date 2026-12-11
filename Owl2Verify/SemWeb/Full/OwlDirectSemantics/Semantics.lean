import Owl2Verify.SemWeb.Full.OwlDirectSemantics.Syntax

/-!
  Owl2Verify.SemWeb.Full.OwlDirectSemantics.Semantics

  Sections 2.1 to 2.5 of "OWL 2 Web Ontology Language: Direct Semantics (Second Edition)",
  W3C Recommendation 11 December 2012, https://www.w3.org/TR/owl2-direct-semantics/ :
  datatype maps, vocabularies, interpretations (the 10-tuple), Tables 1, 3 and 4
  (interpretation of expressions), Tables 5 to 10 (satisfaction of axioms), satisfaction of
  ontologies, models, and the inference problems of Section 2.5.

  Modelling choices (see the coverage file for the full list):
  * Data values are elements of a type `Val` fixed by the datatype map ("arbitrary data
    value"). An interpretation has an object domain type `Δ` (Δ_I is all of `Δ`) and a data
    domain Δ_D given as a subset of `Val ⊕ X` for an arbitrary type `X` of extra data
    values. Δ_I and Δ_D are disjoint because they live in different types.
  * Interpretation functions are total functions on IRIs; only their values on the
    vocabulary matter. ⋅LS is total; its values outside the lexical space are irrelevant.
  * `#S ≥ n` / `#S ≤ n` are expressed with duplicate-free lists, so infinite sets have
    `#S ≥ n` for every n and `#S ≤ n` for no n.
-/

namespace Owl2Verify.SemWeb.Full.OwlDirectSemantics

/-! ## Section 2.1 Vocabulary: datatype maps -/

/-- Section 2.1: "A datatype map ... is a 6-tuple D = ( N_DT , N_LS , N_FS , ⋅DT , ⋅LS ,
    ⋅FS )". Literal transcription:
    * `NDT dt`: dt ∈ N_DT ("a set of datatypes ... that does not contain the datatype
      rdfs:Literal", field `NDT_noLiteral`);
    * `NLS dt lv`: lv ∈ N_LS(DT) ("a set N_LS(DT) of strings called lexical forms");
    * `NFS dt F v`: ( F , v ) ∈ N_FS(DT) ("a set N_FS(DT) of pairs ( F , v ), where F is a
      constraining facet and v is an arbitrary data value");
    * `DT dt v`: v ∈ (DT)^DT, the value space;
    * `LS lv dt` = ( LV , DT )^LS ∈ (DT)^DT (field `LS_mem`);
    * `FS F v x`: x ∈ ( F , v )^FS ⊆ (DT)^DT (field `FS_sub`). As in the text, ⋅FS is NOT
      indexed by the datatype (see Observations and `literal_FS_conflict`). -/
structure DatatypeMap (Val : Type) where
  NDT : IRI → Prop
  NLS : IRI → String → Prop
  NFS : IRI → IRI → Val → Prop
  DT : IRI → Val → Prop
  LS : String → IRI → Val
  FS : IRI → Val → Val → Prop
  NDT_noLiteral : ¬ NDT rdfsLiteral
  LS_mem : ∀ dt lv, NDT dt → NLS dt lv → DT dt (LS lv dt)
  FS_sub : ∀ dt F v, NDT dt → NFS dt F v → ∀ x, FS F v x → DT dt x

/-- PARAMETER: the OWL 2 datatype map of the Structural Specification (Section 4 there),
    which this document does not define. Its facet function is indexed by the datatype, as
    in the Structural Specification. -/
structure OWL2DatatypeMapRef (Val : Type) where
  names : IRI → Prop
  NLS : IRI → String → Prop
  NFS : IRI → IRI → Val → Prop
  DT : IRI → Val → Prop
  LS : String → IRI → Val
  FS : IRI → IRI → Val → Val → Prop

/-- Section 2.1: "If, however, D contains a datatype DT from the OWL 2 datatype map, then
    N_LS(DT), N_FS(DT), (DT)^DT, ( LV , DT )^LS for each LV ∈ N_LS(DT), and ( F , v )^FS
    for each ( F , v ) ∈ N_FS(DT) are required to coincide with the definitions for DT in
    the OWL 2 datatype map." -/
def DatatypeMap.CoincidesWith {Val : Type} (D : DatatypeMap Val) (R : OWL2DatatypeMapRef Val) :
    Prop :=
  ∀ dt, D.NDT dt → R.names dt →
    (∀ lv, D.NLS dt lv ↔ R.NLS dt lv) ∧
    (∀ F v, D.NFS dt F v ↔ R.NFS dt F v) ∧
    (∀ v, D.DT dt v ↔ R.DT dt v) ∧
    (∀ lv, D.NLS dt lv → D.LS lv dt = R.LS lv dt) ∧
    (∀ F v, D.NFS dt F v → ∀ x, D.FS F v x ↔ R.FS dt F v x)

/-! ## Section 2.1 Vocabulary -/

/-- Section 2.1: "A vocabulary V = ( V_C , V_OP , V_DP , V_I , V_DT , V_LT , V_FA ) over a
    datatype map D is a 7-tuple". The five free components are fields; V_LT and V_FA are
    determined by D (`VLT`, `VFA`); the conditions are `Vocabulary.IsOver`. -/
structure Vocabulary where
  VC : IRI → Prop
  VOP : IRI → Prop
  VDP : IRI → Prop
  VI : Individual → Prop
  VDT : IRI → Prop

/-- Section 2.1: "V_LT is a set of literals LV^^DT for each datatype DT ∈ N_DT and each
    lexical form LV ∈ N_LS(DT)." (Read as: exactly these literals.) -/
def VLT {Val : Type} (D : DatatypeMap Val) (lt : Literal) : Prop :=
  D.NDT lt.datatype ∧ D.NLS lt.datatype lt.lexicalForm

/-- Section 2.1: "V_FA is the set of pairs ( F , lt ) for each constraining facet F,
    datatype DT ∈ N_DT, and literal lt ∈ V_LT such that ( F , ( LV , DT1 )^LS ) ∈ N_FS(DT),
    where LV is the lexical form of lt and DT1 is the datatype of lt." -/
def VFA {Val : Type} (D : DatatypeMap Val) (F : IRI) (lt : Literal) : Prop :=
  VLT D lt ∧ ∃ dt, D.NDT dt ∧ D.NFS dt F (D.LS lt.lexicalForm lt.datatype)

/-- Section 2.1, conditions on a vocabulary over D: V_C contains owl:Thing and owl:Nothing;
    V_OP contains owl:topObjectProperty and owl:bottomObjectProperty; V_DP contains
    owl:topDataProperty and owl:bottomDataProperty; "N_DT ∪ { rdfs:Literal } ⊆ V_DT". -/
structure Vocabulary.IsOver {Val : Type} (V : Vocabulary) (D : DatatypeMap Val) : Prop where
  thing : V.VC owlThing
  nothing : V.VC owlNothing
  topOP : V.VOP owlTopObjectProperty
  bottomOP : V.VOP owlBottomObjectProperty
  topDP : V.VDP owlTopDataProperty
  bottomDP : V.VDP owlBottomDataProperty
  NDT_sub : ∀ dt, D.NDT dt → V.VDT dt
  literal : V.VDT rdfsLiteral

/-! ## Section 2.2 Interpretations -/

/-- Section 2.2: "an interpretation I = ( Δ_I , Δ_D , ⋅C , ⋅OP , ⋅DP , ⋅I , ⋅DT , ⋅LT ,
    ⋅FA , NAMED ) for D and V is a 10-tuple". Δ_I is the type `Δ`; Δ_D ⊆ `Val ⊕ X`.
    ⋅LT and ⋅FA are determined by D ("is defined as"), see `Interpretation.LT`,
    `Interpretation.FA`. Each field below quotes its condition. -/
structure Interpretation {Val : Type} (D : DatatypeMap Val) (V : Vocabulary) (Δ X : Type) where
  /-- "Δ_I is a nonempty set called the object domain." -/
  ΔI_nonempty : Nonempty Δ
  /-- "Δ_D is a nonempty set disjoint with Δ_I called the data domain" (disjointness holds
      because Δ_I and Δ_D are in different types). -/
  ΔD : Val ⊕ X → Prop
  ΔD_nonempty : ∃ d, ΔD d
  /-- "⋅C is the class interpretation function that assigns to each class C ∈ V_C a subset
      (C)^C ⊆ Δ_I" -/
  C : IRI → Δ → Prop
  /-- "(owl:Thing)^C = Δ_I" -/
  C_thing : ∀ x, C owlThing x
  /-- "(owl:Nothing)^C = ∅" -/
  C_nothing : ∀ x, ¬ C owlNothing x
  /-- "⋅OP ... assigns to each object property OP ∈ V_OP a subset (OP)^OP ⊆ Δ_I × Δ_I" -/
  OP : IRI → Δ → Δ → Prop
  /-- "(owl:topObjectProperty)^OP = Δ_I × Δ_I" -/
  OP_top : ∀ x y, OP owlTopObjectProperty x y
  /-- "(owl:bottomObjectProperty)^OP = ∅" -/
  OP_bottom : ∀ x y, ¬ OP owlBottomObjectProperty x y
  /-- "⋅DP ... assigns to each data property DP ∈ V_DP a subset (DP)^DP ⊆ Δ_I × Δ_D" -/
  DP : IRI → Δ → Val ⊕ X → Prop
  DP_sub : ∀ dp, V.VDP dp → ∀ x y, DP dp x y → ΔD y
  /-- "(owl:topDataProperty)^DP = Δ_I × Δ_D" -/
  DP_top : ∀ x y, DP owlTopDataProperty x y ↔ ΔD y
  /-- "(owl:bottomDataProperty)^DP = ∅" -/
  DP_bottom : ∀ x y, ¬ DP owlBottomDataProperty x y
  /-- "⋅I is the individual interpretation function that assigns to each individual a ∈ V_I
      an element (a)^I ∈ Δ_I." -/
  ind : Individual → Δ
  /-- "⋅DT is the datatype interpretation function that assigns to each datatype DT ∈ V_DT
      a subset (DT)^DT ⊆ Δ_D" -/
  DT : IRI → Val ⊕ X → Prop
  /-- Δ_D "such that (DT)^DT ⊆ Δ_D for each datatype DT ∈ V_DT" -/
  DT_sub : ∀ dt, V.VDT dt → ∀ y, DT dt y → ΔD y
  /-- "⋅DT is the same as in D for each datatype DT ∈ N_DT" -/
  DT_map : ∀ dt, D.NDT dt → ∀ y, DT dt y ↔ ∃ v, y = .inl v ∧ D.DT dt v
  /-- "(rdfs:Literal)^DT = Δ_D" -/
  DT_literal : ∀ y, DT rdfsLiteral y ↔ ΔD y
  /-- "NAMED is a subset of Δ_I such that (a)^I ∈ NAMED for each named individual a ∈ V_I." -/
  NAMED : Δ → Prop
  NAMED_mem : ∀ iri, V.VI (.named iri) → NAMED (ind (.named iri))

mutual
/-- Arity of a data range ("where n is the arity of DR", Table 3). The Direct Semantics takes
    it from the Structural Specification, Section 7, transcribed here: "Each data range is
    associated with a positive arity ... All datatypes have arity one" (7); intersection and
    union: "All data ranges DR[i] MUST be of the same arity, and the resulting data range is
    of that arity as well" (7.1, 7.2); "DataComplementOf( DR ) ... has the arity equal to the
    arity of DR" (7.3); "DataOneOf ... The resulting data range has arity one" (7.4);
    "DatatypeRestriction ... The resulting data range is unary" (7.5). For intersections and
    unions the arity of the first argument is returned; the agreement of all arguments is the
    well-formedness check `DataRange.wf` (file `WellFormed.lean`). -/
def DataRange.arity : DataRange → Nat
  | .Datatype _ => 1
  | .DataIntersectionOf drs => DataRange.arityList drs
  | .DataUnionOf drs => DataRange.arityList drs
  | .DataComplementOf dr => dr.arity
  | .DataOneOf _ => 1
  | .DatatypeRestriction _ _ => 1
/-- Arity of the first data range of a list (1 for the empty list). -/
def DataRange.arityList : List DataRange → Nat
  | [] => 1
  | dr :: _ => dr.arity
end

namespace Interpretation

variable {Val : Type} {D : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}

/-- Section 2.2: "⋅LT is the literal interpretation function that is defined as
    (lt)^LT = ( LV , DT )^LS for each lt ∈ V_LT". -/
def LT (_I : Interpretation D V Δ X) (lt : Literal) : Val ⊕ X :=
  .inl (D.LS lt.lexicalForm lt.datatype)

/-- Section 2.2: "⋅FA is the facet interpretation function that is defined as
    ( F , lt )^FA = ( F , (lt)^LT )^FS for each ( F , lt ) ∈ V_FA." -/
def FA (_I : Interpretation D V Δ X) (F : IRI) (lt : Literal) (y : Val ⊕ X) : Prop :=
  ∃ v, y = .inl v ∧ D.FS F (D.LS lt.lexicalForm lt.datatype) v

/-! ### Section 2.2.1, Table 1: object property expressions -/

/-- Table 1: (OP)^OP for an object property; "ObjectInverseOf( OP ) |
    { ( x , y ) | ( y , x ) ∈ (OP)^OP }". -/
def OPE (I : Interpretation D V Δ X) : ObjectPropertyExpression → Δ → Δ → Prop
  | .ObjectProperty op, x, y => I.OP op x y
  | .ObjectInverseOf op, x, y => I.OP op y x

/-! ### Section 2.2.2, Table 3: data ranges -/


mutual
/-- Table 3, "Interpreting Data Ranges", with n-ary data ranges (Section 2.2.2: "An n-ary
    data range DR is interpreted as an n-ary relation (DR)^DT over Δ_D"); tuples are lists.
    * datatype DT: the unary relation (DT)^DT;
    * "DataIntersectionOf( DR1 ... DRn ) | (DR1)^DT ∩ ... ∩ (DRn)^DT";
    * "DataUnionOf( DR1 ... DRn ) | (DR1)^DT ∪ ... ∪ (DRn)^DT";
    * "DataComplementOf( DR ) | (Δ_D)^n \ (DR)^DT where n is the arity of DR";
    * "DataOneOf( lt1 ... ltn ) | { (lt1)^LT , ... , (ltn)^LT }";
    * "DatatypeRestriction( DT F1 lt1 ... Fn ltn ) | (DT)^DT ∩ ( F1 , lt1 )^FA ∩ ... ∩
      ( Fn , ltn )^FA". -/
def DR (I : Interpretation D V Δ X) : DataRange → List (Val ⊕ X) → Prop
  | .Datatype dt, ys => ∃ y, ys = [y] ∧ I.DT dt y
  | .DataIntersectionOf drs, ys => I.DRAll drs ys
  | .DataUnionOf drs, ys => I.DRAny drs ys
  | .DataComplementOf dr, ys => ys.length = dr.arity ∧ (∀ y ∈ ys, I.ΔD y) ∧ ¬ I.DR dr ys
  | .DataOneOf lts, ys => ∃ lt ∈ lts, ys = [I.LT lt]
  | .DatatypeRestriction dt rs, ys => ∃ y, ys = [y] ∧ I.DT dt y ∧ ∀ r ∈ rs, I.FA r.1 r.2 y
/-- Intersection over a list of data ranges. -/
def DRAll (I : Interpretation D V Δ X) : List DataRange → List (Val ⊕ X) → Prop
  | [], _ => True
  | dr :: drs, ys => I.DR dr ys ∧ I.DRAll drs ys
/-- Union over a list of data ranges. -/
def DRAny (I : Interpretation D V Δ X) : List DataRange → List (Val ⊕ X) → Prop
  | [], _ => False
  | dr :: drs, ys => I.DR dr ys ∨ I.DRAny drs ys
end

/-! ### Section 2.2.3, Table 4: class expressions -/

end Interpretation

/-- "#S ≥ n" for S = { y | P y }: S has at least n elements. -/
def CardGe {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∃ ys : List α, ys.Nodup ∧ n ≤ ys.length ∧ ∀ y ∈ ys, P y

/-- "#S ≤ n" for S = { y | P y }: S has at most n elements (false for infinite S). -/
def CardLe {α : Type} (P : α → Prop) (n : Nat) : Prop :=
  ∀ ys : List α, ys.Nodup → (∀ y ∈ ys, P y) → ys.length ≤ n

/-- "#S = n". -/
def CardEq {α : Type} (P : α → Prop) (n : Nat) : Prop := CardGe P n ∧ CardLe P n

/-- Pointwise relation between two lists of the same length ("for each 1 ≤ k ≤ n"). -/
def Forall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

/-- "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n" (indices into the argument list). -/
def AllIdx {α : Type} (l : List α) (R : α → α → Prop) : Prop :=
  ∀ (j k : Nat) (hj : j < l.length) (hk : k < l.length), R l[j] l[k]

/-- "for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n such that j ≠ k". -/
def AllIdxNe {α : Type} (l : List α) (R : α → α → Prop) : Prop :=
  ∀ (j k : Nat) (hj : j < l.length) (hk : k < l.length), j ≠ k → R l[j] l[k]

namespace Interpretation

variable {Val : Type} {D : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}

mutual
/-- Table 4, "Interpreting Class Expressions" (one match arm per row):
    * class C: (C)^C;
    * "ObjectIntersectionOf( CE1 ... CEn ) | (CE1)^C ∩ ... ∩ (CEn)^C";
    * "ObjectUnionOf( CE1 ... CEn ) | (CE1)^C ∪ ... ∪ (CEn)^C";
    * "ObjectComplementOf( CE ) | Δ_I \ (CE)^C";
    * "ObjectOneOf( a1 ... an ) | { (a1)^I , ... , (an)^I }";
    * "ObjectSomeValuesFrom( OPE CE ) | { x | ∃ y : ( x, y ) ∈ (OPE)^OP and y ∈ (CE)^C }";
    * "ObjectAllValuesFrom( OPE CE ) | { x | ∀ y : ( x, y ) ∈ (OPE)^OP implies y ∈ (CE)^C }";
    * "ObjectHasValue( OPE a ) | { x | ( x , (a)^I ) ∈ (OPE)^OP }";
    * "ObjectHasSelf( OPE ) | { x | ( x , x ) ∈ (OPE)^OP }";
    * "ObjectMinCardinality( n OPE ) | { x | #{ y | ( x , y ) ∈ (OPE)^OP } ≥ n }", and the
      Max (≤ n), Exact (= n) and qualified ("and y ∈ (CE)^C") rows;
    * "DataSomeValuesFrom( DPE1 ... DPEn DR ) | { x | ∃ y1, ... , yn : ( x , yk ) ∈
      (DPEk)^DP for each 1 ≤ k ≤ n and ( y1 , ... , yn ) ∈ (DR)^DT }";
    * "DataAllValuesFrom( DPE1 ... DPEn DR ) | { x | ∀ y1, ... , yn : ( x , yk ) ∈
      (DPEk)^DP for each 1 ≤ k ≤ n imply ( y1 , ... , yn ) ∈ (DR)^DT }";
    * "DataHasValue( DPE lt ) | { x | ( x , (lt)^LT ) ∈ (DPE)^DP }";
    * "DataMinCardinality( n DPE ) | { x | #{ y | ( x , y ) ∈ (DPE)^DP} ≥ n }", and the Max,
      Exact and qualified ("and y ∈ (DR)^DT") rows. -/
def CE (I : Interpretation D V Δ X) : ClassExpression → Δ → Prop
  | .Class c, x => I.C c x
  | .ObjectIntersectionOf ces, x => I.CEAll ces x
  | .ObjectUnionOf ces, x => I.CEAny ces x
  | .ObjectComplementOf ce, x => ¬ I.CE ce x
  | .ObjectOneOf as, x => ∃ a ∈ as, x = I.ind a
  | .ObjectSomeValuesFrom ope ce, x => ∃ y, I.OPE ope x y ∧ I.CE ce y
  | .ObjectAllValuesFrom ope ce, x => ∀ y, I.OPE ope x y → I.CE ce y
  | .ObjectHasValue ope a, x => I.OPE ope x (I.ind a)
  | .ObjectHasSelf ope, x => I.OPE ope x x
  | .ObjectMinCardinality n ope, x => CardGe (fun y => I.OPE ope x y) n
  | .ObjectMaxCardinality n ope, x => CardLe (fun y => I.OPE ope x y) n
  | .ObjectExactCardinality n ope, x => CardEq (fun y => I.OPE ope x y) n
  | .ObjectMinCardinalityQ n ope ce, x => CardGe (fun y => I.OPE ope x y ∧ I.CE ce y) n
  | .ObjectMaxCardinalityQ n ope ce, x => CardLe (fun y => I.OPE ope x y ∧ I.CE ce y) n
  | .ObjectExactCardinalityQ n ope ce, x => CardEq (fun y => I.OPE ope x y ∧ I.CE ce y) n
  | .DataSomeValuesFrom dpes dr, x =>
      ∃ ys : List (Val ⊕ X), Forall2 (fun dpe y => I.DP dpe x y) dpes ys ∧ I.DR dr ys
  | .DataAllValuesFrom dpes dr, x =>
      ∀ ys : List (Val ⊕ X), Forall2 (fun dpe y => I.DP dpe x y) dpes ys → I.DR dr ys
  | .DataHasValue dpe lt, x => I.DP dpe x (I.LT lt)
  | .DataMinCardinality n dpe, x => CardGe (fun y => I.DP dpe x y) n
  | .DataMaxCardinality n dpe, x => CardLe (fun y => I.DP dpe x y) n
  | .DataExactCardinality n dpe, x => CardEq (fun y => I.DP dpe x y) n
  | .DataMinCardinalityQ n dpe dr, x => CardGe (fun y => I.DP dpe x y ∧ I.DR dr [y]) n
  | .DataMaxCardinalityQ n dpe dr, x => CardLe (fun y => I.DP dpe x y ∧ I.DR dr [y]) n
  | .DataExactCardinalityQ n dpe dr, x => CardEq (fun y => I.DP dpe x y ∧ I.DR dr [y]) n
/-- Intersection over a list of class expressions. -/
def CEAll (I : Interpretation D V Δ X) : List ClassExpression → Δ → Prop
  | [], _ => True
  | ce :: ces, x => I.CE ce x ∧ I.CEAll ces x
/-- Union over a list of class expressions. -/
def CEAny (I : Interpretation D V Δ X) : List ClassExpression → Δ → Prop
  | [], _ => False
  | ce :: ces, x => I.CE ce x ∨ I.CEAny ces x
end

/-! ## Section 2.3 Satisfaction in an interpretation -/

/-- Composition along a property chain: ∃ y0 = x, y1, ..., yn = y with
    ( y_{i-1} , y_i ) ∈ (OPE_i)^OP. For the empty chain this is x = y. -/
def Chain (I : Interpretation D V Δ X) : List ObjectPropertyExpression → Δ → Δ → Prop
  | [], x, y => x = y
  | ope :: rest, x, y => ∃ z, I.OPE ope x z ∧ I.Chain rest z y

/-- Tables 5 to 10: satisfaction of an axiom in I. Each arm quotes its row.
    Declarations and annotation axioms carry no meaning (Section 1) and are satisfied. -/
def Sat (I : Interpretation D V Δ X) : Axiom → Prop
  -- Table 5
  /- "SubClassOf( CE1 CE2 ) | (CE1)^C ⊆ (CE2)^C" -/
  | .SubClassOf a b => ∀ x, I.CE a x → I.CE b x
  /- "EquivalentClasses( CE1 ... CEn ) | (CEj)^C = (CEk)^C for each 1 ≤ j ≤ n and each
     1 ≤ k ≤ n" -/
  | .EquivalentClasses ces => AllIdx ces (fun a b => ∀ x, I.CE a x ↔ I.CE b x)
  /- "DisjointClasses( CE1 ... CEn ) | (CEj)^C ∩ (CEk)^C = ∅ for each ... j ≠ k" -/
  | .DisjointClasses ces => AllIdxNe ces (fun a b => ∀ x, ¬ (I.CE a x ∧ I.CE b x))
  /- "DisjointUnion( C CE1 ... CEn ) | (C)^C = (CE1)^C ∪ ... ∪ (CEn)^C and (CEj)^C ∩
     (CEk)^C = ∅ for each ... j ≠ k" -/
  | .DisjointUnion c ces =>
      (∀ x, I.C c x ↔ I.CEAny ces x) ∧ AllIdxNe ces (fun a b => ∀ x, ¬ (I.CE a x ∧ I.CE b x))
  -- Table 6
  /- "SubObjectPropertyOf( OPE1 OPE2 ) | (OPE1)^OP ⊆ (OPE2)^OP" -/
  | .SubObjectPropertyOf a b => ∀ x y, I.OPE a x y → I.OPE b x y
  /- "SubObjectPropertyOf( ObjectPropertyChain( OPE1 ... OPEn ) OPE ) | ∀ y0 , ... , yn :
     ( y0 , y1 ) ∈ (OPE1)^OP and ... and ( yn-1 , yn ) ∈ (OPEn)^OP imply ( y0 , yn ) ∈
     (OPE)^OP" -/
  | .SubObjectPropertyOfChain ch b => ∀ x y, I.Chain ch x y → I.OPE b x y
  /- "EquivalentObjectProperties( OPE1 ... OPEn ) | (OPEj)^OP = (OPEk)^OP for each ..." -/
  | .EquivalentObjectProperties l => AllIdx l (fun a b => ∀ x y, I.OPE a x y ↔ I.OPE b x y)
  /- "DisjointObjectProperties( OPE1 ... OPEn ) | (OPEj)^OP ∩ (OPEk)^OP = ∅ ... j ≠ k" -/
  | .DisjointObjectProperties l =>
      AllIdxNe l (fun a b => ∀ x y, ¬ (I.OPE a x y ∧ I.OPE b x y))
  /- "ObjectPropertyDomain( OPE CE ) | ∀ x , y : ( x , y ) ∈ (OPE)^OP implies x ∈ (CE)^C" -/
  | .ObjectPropertyDomain ope ce => ∀ x y, I.OPE ope x y → I.CE ce x
  /- "ObjectPropertyRange( OPE CE ) | ∀ x , y : ( x , y ) ∈ (OPE)^OP implies y ∈ (CE)^C" -/
  | .ObjectPropertyRange ope ce => ∀ x y, I.OPE ope x y → I.CE ce y
  /- "InverseObjectProperties( OPE1 OPE2 ) | (OPE1)^OP = { ( x , y ) | ( y , x ) ∈
     (OPE2)^OP }" -/
  | .InverseObjectProperties a b => ∀ x y, I.OPE a x y ↔ I.OPE b y x
  /- "FunctionalObjectProperty( OPE ) | ∀ x , y1 , y2 : ( x , y1 ) ∈ (OPE)^OP and
     ( x , y2 ) ∈ (OPE)^OP imply y1 = y2" -/
  | .FunctionalObjectProperty p => ∀ x y1 y2, I.OPE p x y1 → I.OPE p x y2 → y1 = y2
  /- "InverseFunctionalObjectProperty( OPE ) | ∀ x1 , x2 , y : ( x1 , y ) ∈ (OPE)^OP and
     ( x2 , y ) ∈ (OPE)^OP imply x1 = x2" -/
  | .InverseFunctionalObjectProperty p => ∀ x1 x2 y, I.OPE p x1 y → I.OPE p x2 y → x1 = x2
  /- "ReflexiveObjectProperty( OPE ) | ∀ x : x ∈ Δ_I implies ( x , x ) ∈ (OPE)^OP" -/
  | .ReflexiveObjectProperty p => ∀ x, I.OPE p x x
  /- "IrreflexiveObjectProperty( OPE ) | ∀ x : x ∈ Δ_I implies ( x , x ) ∉ (OPE)^OP" -/
  | .IrreflexiveObjectProperty p => ∀ x, ¬ I.OPE p x x
  /- "SymmetricObjectProperty( OPE ) | ∀ x , y : ( x , y ) ∈ (OPE)^OP implies ( y , x ) ∈
     (OPE)^OP" -/
  | .SymmetricObjectProperty p => ∀ x y, I.OPE p x y → I.OPE p y x
  /- "AsymmetricObjectProperty( OPE ) | ∀ x , y : ( x , y ) ∈ (OPE)^OP implies ( y , x ) ∉
     (OPE)^OP" -/
  | .AsymmetricObjectProperty p => ∀ x y, I.OPE p x y → ¬ I.OPE p y x
  /- "TransitiveObjectProperty( OPE ) | ∀ x , y , z : ( x , y ) ∈ (OPE)^OP and ( y , z ) ∈
     (OPE)^OP imply ( x , z ) ∈ (OPE)^OP" -/
  | .TransitiveObjectProperty p => ∀ x y z, I.OPE p x y → I.OPE p y z → I.OPE p x z
  -- Table 7
  /- "SubDataPropertyOf( DPE1 DPE2 ) | (DPE1)^DP ⊆ (DPE2)^DP" -/
  | .SubDataPropertyOf a b => ∀ x y, I.DP a x y → I.DP b x y
  /- "EquivalentDataProperties( DPE1 ... DPEn ) | (DPEj)^DP = (DPEk)^DP for each ..." -/
  | .EquivalentDataProperties l => AllIdx l (fun a b => ∀ x y, I.DP a x y ↔ I.DP b x y)
  /- "DisjointDataProperties( DPE1 ... DPEn ) | (DPEj)^DP ∩ (DPEk)^DP = ∅ ... j ≠ k" -/
  | .DisjointDataProperties l => AllIdxNe l (fun a b => ∀ x y, ¬ (I.DP a x y ∧ I.DP b x y))
  /- "DataPropertyDomain( DPE CE ) | ∀ x , y : ( x , y ) ∈ (DPE)^DP implies x ∈ (CE)^C" -/
  | .DataPropertyDomain dpe ce => ∀ x y, I.DP dpe x y → I.CE ce x
  /- "DataPropertyRange( DPE DR ) | ∀ x , y : ( x , y ) ∈ (DPE)^DP implies y ∈ (DR)^DT" -/
  | .DataPropertyRange dpe dr => ∀ x y, I.DP dpe x y → I.DR dr [y]
  /- "FunctionalDataProperty( DPE ) | ∀ x , y1 , y2 : ( x , y1 ) ∈ (DPE)^DP and ( x , y2 ) ∈
     (DPE)^DP imply y1 = y2" -/
  | .FunctionalDataProperty p => ∀ x y1 y2, I.DP p x y1 → I.DP p x y2 → y1 = y2
  -- Table 8
  /- "DatatypeDefinition( DT DR ) | (DT)^DT = (DR)^DT" -/
  | .DatatypeDefinition dt dr => ∀ ys, I.DR (.Datatype dt) ys ↔ I.DR dr ys
  -- Table 9
  /- "HasKey( CE ( OPE1 ... OPEm ) ( DPE1 ... DPEn ) ) | ∀ x , y , z1 , ... , zm , w1 , ... ,
     wn : if x ∈ (CE)^C and x ∈ NAMED and y ∈ (CE)^C and y ∈ NAMED and ( x , zi ) ∈
     (OPEi)^OP and ( y , zi ) ∈ (OPEi)^OP and zi ∈ NAMED for each 1 ≤ i ≤ m and ( x , wj ) ∈
     (DPEj)^DP and ( y , wj ) ∈ (DPEj)^DP for each 1 ≤ j ≤ n then x = y" -/
  | .HasKey ce opes dpes =>
      ∀ (x y : Δ) (zs : List Δ) (ws : List (Val ⊕ X)),
        I.CE ce x → I.NAMED x → I.CE ce y → I.NAMED y →
        Forall2 (fun ope z => I.OPE ope x z ∧ I.OPE ope y z ∧ I.NAMED z) opes zs →
        Forall2 (fun dpe w => I.DP dpe x w ∧ I.DP dpe y w) dpes ws →
        x = y
  -- Table 10
  /- "SameIndividual( a1 ... an ) | (aj)^I = (ak)^I for each 1 ≤ j ≤ n and each 1 ≤ k ≤ n" -/
  | .SameIndividual as => AllIdx as (fun a b => I.ind a = I.ind b)
  /- "DifferentIndividuals( a1 ... an ) | (aj)^I ≠ (ak)^I for each ... j ≠ k" -/
  | .DifferentIndividuals as => AllIdxNe as (fun a b => I.ind a ≠ I.ind b)
  /- "ClassAssertion( CE a ) | (a)^I ∈ (CE)^C" -/
  | .ClassAssertion ce a => I.CE ce (I.ind a)
  /- "ObjectPropertyAssertion( OPE a1 a2 ) | ( (a1)^I , (a2)^I ) ∈ (OPE)^OP" -/
  | .ObjectPropertyAssertion ope a b => I.OPE ope (I.ind a) (I.ind b)
  /- "NegativeObjectPropertyAssertion( OPE a1 a2 ) | ( (a1)^I , (a2)^I ) ∉ (OPE)^OP" -/
  | .NegativeObjectPropertyAssertion ope a b => ¬ I.OPE ope (I.ind a) (I.ind b)
  /- "DataPropertyAssertion( DPE a lt ) | ( (a)^I , (lt)^LT ) ∈ (DPE)^DP" -/
  | .DataPropertyAssertion dpe a lt => I.DP dpe (I.ind a) (I.LT lt)
  /- "NegativeDataPropertyAssertion( DPE a lt ) | ( (a)^I , (lt)^LT ) ∉ (DPE)^DP" -/
  | .NegativeDataPropertyAssertion dpe a lt => ¬ I.DP dpe (I.ind a) (I.LT lt)
  -- Section 1: no semantic meaning
  | .Declaration _ _ => True
  | .AnnotationAxiom => True

/-- Section 2.3.7: "An OWL 2 ontology O is satisfied in an interpretation I if all axioms in
    the axiom closure of O (with anonymous individuals standardized apart ...) are satisfied
    in I." -/
def SatOntology (resolve : Resolver) (I : Interpretation D V Δ X) (O : Ontology) : Prop :=
  ∀ ax, InAxiomClosure resolve O ax → I.Sat ax

/-- Section 1: annotations "have no semantic meaning in OWL 2 and are ignored": an annotated
    ontology is satisfied iff its stripped form is. -/
def SatAnnotatedOntology (resolve : Resolver) (I : Interpretation D V Δ X)
    (O : AnnotatedOntology) : Prop :=
  I.SatOntology resolve O.strip

/-- The interpretation J of Section 2.4: I with the individual interpretation function
    replaced by ⋅J, where ⋅J "coincides with ⋅I on all named individuals". -/
def withInd (I : Interpretation D V Δ X) (f : Individual → Δ)
    (h : ∀ iri, f (.named iri) = I.ind (.named iri)) : Interpretation D V Δ X :=
  { I with
    ind := f
    NAMED_mem := fun iri hv => by rw [h iri]; exact I.NAMED_mem iri hv }

/-- Section 2.4: "I ... is a model of an OWL 2 ontology O w.r.t. D if an interpretation
    J = ( Δ_I , Δ_D , ⋅C , ⋅OP , ⋅DP , ⋅J , ⋅DT , ⋅LT , ⋅FA , NAMED ) for D exists such
    that ⋅J coincides with ⋅I on all named individuals and J satisfies O." -/
def IsModel (resolve : Resolver) (I : Interpretation D V Δ X) (O : Ontology) : Prop :=
  ∃ (f : Individual → Δ) (h : ∀ iri, f (.named iri) = I.ind (.named iri)),
    (I.withInd f h).SatOntology resolve O

end Interpretation

/-! ## Section 2.5 Inference problems -/

/-- Signature of a piece of syntax: the vocabulary elements it refers to. -/
structure Sig where
  classes : List IRI := []
  objectProperties : List IRI := []
  dataProperties : List IRI := []
  individuals : List Individual := []
  datatypes : List IRI := []
  literals : List Literal := []
  facets : List (IRI × Literal) := []

/-- Concatenation of signatures. -/
def Sig.append (s t : Sig) : Sig :=
  ⟨s.classes ++ t.classes, s.objectProperties ++ t.objectProperties,
   s.dataProperties ++ t.dataProperties, s.individuals ++ t.individuals,
   s.datatypes ++ t.datatypes, s.literals ++ t.literals, s.facets ++ t.facets⟩

instance : Append Sig := ⟨Sig.append⟩

/-- Signature of an object property expression. -/
def ObjectPropertyExpression.sig : ObjectPropertyExpression → Sig
  | .ObjectProperty op => { objectProperties := [op] }
  | .ObjectInverseOf op => { objectProperties := [op] }

mutual
/-- Signature of a data range. -/
def DataRange.sig : DataRange → Sig
  | .Datatype dt => { datatypes := [dt] }
  | .DataIntersectionOf drs => DataRange.sigList drs
  | .DataUnionOf drs => DataRange.sigList drs
  | .DataComplementOf dr => dr.sig
  | .DataOneOf lts => { literals := lts }
  | .DatatypeRestriction dt rs => { datatypes := [dt], literals := rs.map (·.2), facets := rs }
/-- Signature of a list of data ranges. -/
def DataRange.sigList : List DataRange → Sig
  | [] => {}
  | dr :: drs => dr.sig ++ DataRange.sigList drs
end

mutual
/-- Signature of a class expression. -/
def ClassExpression.sig : ClassExpression → Sig
  | .Class c => { classes := [c] }
  | .ObjectIntersectionOf ces => ClassExpression.sigList ces
  | .ObjectUnionOf ces => ClassExpression.sigList ces
  | .ObjectComplementOf ce => ce.sig
  | .ObjectOneOf as => { individuals := as }
  | .ObjectSomeValuesFrom ope ce => ope.sig ++ ce.sig
  | .ObjectAllValuesFrom ope ce => ope.sig ++ ce.sig
  | .ObjectHasValue ope a => ope.sig ++ { individuals := [a] }
  | .ObjectHasSelf ope => ope.sig
  | .ObjectMinCardinality _ ope => ope.sig
  | .ObjectMaxCardinality _ ope => ope.sig
  | .ObjectExactCardinality _ ope => ope.sig
  | .ObjectMinCardinalityQ _ ope ce => ope.sig ++ ce.sig
  | .ObjectMaxCardinalityQ _ ope ce => ope.sig ++ ce.sig
  | .ObjectExactCardinalityQ _ ope ce => ope.sig ++ ce.sig
  | .DataSomeValuesFrom dpes dr => { dataProperties := dpes } ++ dr.sig
  | .DataAllValuesFrom dpes dr => { dataProperties := dpes } ++ dr.sig
  | .DataHasValue dpe lt => { dataProperties := [dpe], literals := [lt] }
  | .DataMinCardinality _ dpe => { dataProperties := [dpe] }
  | .DataMaxCardinality _ dpe => { dataProperties := [dpe] }
  | .DataExactCardinality _ dpe => { dataProperties := [dpe] }
  | .DataMinCardinalityQ _ dpe dr => { dataProperties := [dpe] } ++ dr.sig
  | .DataMaxCardinalityQ _ dpe dr => { dataProperties := [dpe] } ++ dr.sig
  | .DataExactCardinalityQ _ dpe dr => { dataProperties := [dpe] } ++ dr.sig
/-- Signature of a list of class expressions. -/
def ClassExpression.sigList : List ClassExpression → Sig
  | [] => {}
  | ce :: ces => ce.sig ++ ClassExpression.sigList ces
end

/-- Signature of a list of object property expressions. -/
def opesSig (l : List ObjectPropertyExpression) : Sig := { objectProperties := l.map fun
  | .ObjectProperty op => op
  | .ObjectInverseOf op => op }

/-- Signature of an axiom. -/
def Axiom.sig : Axiom → Sig
  | .SubClassOf a b => a.sig ++ b.sig
  | .EquivalentClasses ces => ClassExpression.sigList ces
  | .DisjointClasses ces => ClassExpression.sigList ces
  | .DisjointUnion c ces => { classes := [c] } ++ ClassExpression.sigList ces
  | .SubObjectPropertyOf a b => a.sig ++ b.sig
  | .SubObjectPropertyOfChain ch b => opesSig ch ++ b.sig
  | .EquivalentObjectProperties l => opesSig l
  | .DisjointObjectProperties l => opesSig l
  | .ObjectPropertyDomain ope ce => ope.sig ++ ce.sig
  | .ObjectPropertyRange ope ce => ope.sig ++ ce.sig
  | .InverseObjectProperties a b => a.sig ++ b.sig
  | .FunctionalObjectProperty p => p.sig
  | .InverseFunctionalObjectProperty p => p.sig
  | .ReflexiveObjectProperty p => p.sig
  | .IrreflexiveObjectProperty p => p.sig
  | .SymmetricObjectProperty p => p.sig
  | .AsymmetricObjectProperty p => p.sig
  | .TransitiveObjectProperty p => p.sig
  | .SubDataPropertyOf a b => { dataProperties := [a, b] }
  | .EquivalentDataProperties l => { dataProperties := l }
  | .DisjointDataProperties l => { dataProperties := l }
  | .DataPropertyDomain dpe ce => { dataProperties := [dpe] } ++ ce.sig
  | .DataPropertyRange dpe dr => { dataProperties := [dpe] } ++ dr.sig
  | .FunctionalDataProperty dpe => { dataProperties := [dpe] }
  | .DatatypeDefinition dt dr => { datatypes := [dt] } ++ dr.sig
  | .HasKey ce opes dpes => ce.sig ++ opesSig opes ++ { dataProperties := dpes }
  | .SameIndividual as => { individuals := as }
  | .DifferentIndividuals as => { individuals := as }
  | .ClassAssertion ce a => ce.sig ++ { individuals := [a] }
  | .ObjectPropertyAssertion ope a b => ope.sig ++ { individuals := [a, b] }
  | .NegativeObjectPropertyAssertion ope a b => ope.sig ++ { individuals := [a, b] }
  | .DataPropertyAssertion dpe a lt =>
      { dataProperties := [dpe], individuals := [a], literals := [lt] }
  | .NegativeDataPropertyAssertion dpe a lt =>
      { dataProperties := [dpe], individuals := [a], literals := [lt] }
  | .Declaration _ _ => {}
  | .AnnotationAxiom => {}

/-- Section 2.5: "refer only to the vocabulary elements in V" (facets: `V_FA`). -/
def Sig.InVocabulary {Val : Type} (D : DatatypeMap Val) (V : Vocabulary) (s : Sig) : Prop :=
  (∀ c ∈ s.classes, V.VC c) ∧ (∀ p ∈ s.objectProperties, V.VOP p) ∧
  (∀ p ∈ s.dataProperties, V.VDP p) ∧ (∀ a ∈ s.individuals, V.VI a) ∧
  (∀ dt ∈ s.datatypes, V.VDT dt) ∧ (∀ lt ∈ s.literals, VLT D lt) ∧
  (∀ p ∈ s.facets, VFA D p.1 p.2)

/-- An ontology refers only to V: every axiom of its axiom closure does. -/
def Ontology.InVocabulary {Val : Type} (resolve : Resolver) (D : DatatypeMap Val)
    (V : Vocabulary) (O : Ontology) : Prop :=
  ∀ ax, InAxiomClosure resolve O ax → ax.sig.InVocabulary D V

section InferenceProblems

variable {Val : Type} (resolve : Resolver) (D : DatatypeMap Val) (V : Vocabulary)

/-- "Ontology Consistency: O is consistent (or satisfiable) w.r.t. D if a model of O w.r.t.
    D and V exists." -/
def Consistent (O : Ontology) : Prop :=
  ∃ (Δ X : Type) (I : Interpretation D V Δ X), I.IsModel resolve O

/-- "Ontology Entailment: O entails O1 w.r.t. D if every model of O w.r.t. D and V is also
    a model of O1 w.r.t. D and V." -/
def Entails (O O1 : Ontology) : Prop :=
  ∀ (Δ X : Type) (I : Interpretation D V Δ X), I.IsModel resolve O → I.IsModel resolve O1

/-- "Ontology Equivalence: O and O1 are equivalent w.r.t. D if O entails O1 w.r.t. D and O1
    entails O w.r.t. D." -/
def Equivalent (O O1 : Ontology) : Prop :=
  Entails resolve D V O O1 ∧ Entails resolve D V O1 O

/-- "Ontology Equisatisfiability: O and O1 are equisatisfiable w.r.t. D if O is satisfiable
    w.r.t. D if and only if O1 is satisfiable w.r.t D." -/
def Equisatisfiable (O O1 : Ontology) : Prop :=
  Consistent resolve D V O ↔ Consistent resolve D V O1

/-- "Class Expression Satisfiability: CE is satisfiable w.r.t. O and D if a model I ... of O
    w.r.t. D and V exists such that (CE)^C ≠ ∅." -/
def CESatisfiable (ce : ClassExpression) (O : Ontology) : Prop :=
  ∃ (Δ X : Type) (I : Interpretation D V Δ X), I.IsModel resolve O ∧ ∃ x, I.CE ce x

/-- "Class Expression Subsumption: CE1 is subsumed by a class expression CE2 w.r.t. O and D
    if (CE1)^C ⊆ (CE2)^C for each model I ... of O w.r.t. D and V." -/
def Subsumed (ce1 ce2 : ClassExpression) (O : Ontology) : Prop :=
  ∀ (Δ X : Type) (I : Interpretation D V Δ X), I.IsModel resolve O →
    ∀ x, I.CE ce1 x → I.CE ce2 x

/-- "Instance Checking: a is an instance of CE w.r.t. O and D if (a)^I ∈ (CE)^C for each
    model I ... of O w.r.t. D and V." (`a` is "a named individual".) -/
def InstanceOf (a : IRI) (ce : ClassExpression) (O : Ontology) : Prop :=
  ∀ (Δ X : Type) (I : Interpretation D V Δ X), I.IsModel resolve O →
    I.CE ce (I.ind (.named a))

end InferenceProblems

/-! ### Boolean conjunctive queries (Section 2.5) -/

/-- An individual position: "s and t individuals or some variable xj". Variables are
    indices, so they are not contained in V ("variables are symbols that are not contained
    in V"). -/
inductive ITerm where
  | ind (a : Individual)
  | var (j : Nat)
  deriving DecidableEq, Repr

/-- A data position: "u a literal or some variable yj". -/
inductive DTerm where
  | lit (lt : Literal)
  | var (j : Nat)
  deriving DecidableEq, Repr

/-- "each Ai is an atom of the form C(s), OP(s,t), or DP(s,u) with C a class, OP an object
    property, DP a data property". -/
inductive Atom where
  | C (c : IRI) (s : ITerm)
  | OP (op : IRI) (s t : ITerm)
  | DP (dp : IRI) (s : ITerm) (u : DTerm)
  deriving DecidableEq, Repr

/-- "a Boolean conjunctive query Q is a closed formula of the form ∃ x1 , ... , xn ,
    y1 , ... , ym : [ A1 ∧ ... ∧ Ak ]". `nx` = n, `ny` = m. -/
structure BCQ where
  nx : Nat
  ny : Nat
  atoms : List Atom
  deriving Repr

/-- The query is closed: every variable index is bound (x-variables `< nx`, y-variables
    `< ny`). -/
def BCQ.Closed (q : BCQ) : Prop :=
  ∀ at_ ∈ q.atoms, match at_ with
    | .C _ s => (∀ j, s = .var j → j < q.nx)
    | .OP _ s t => (∀ j, s = .var j → j < q.nx) ∧ (∀ j, t = .var j → j < q.nx)
    | .DP _ s u => (∀ j, s = .var j → j < q.nx) ∧ (∀ j, u = .var j → j < q.ny)

namespace Interpretation

variable {Val : Type} {D : DatatypeMap Val} {V : Vocabulary} {Δ X : Type}

/-- Value of an individual term under a variable assignment. -/
def ITerm.val (I : Interpretation D V Δ X) (σ : Nat → Δ) : ITerm → Δ
  | .ind a => I.ind a
  | .var j => σ j

/-- Value of a data term under a variable assignment. -/
def DTerm.val (I : Interpretation D V Δ X) (τ : Nat → Val ⊕ X) : DTerm → Val ⊕ X
  | .lit lt => I.LT lt
  | .var j => τ j

/-- Truth of an atom. -/
def AtomTrue (I : Interpretation D V Δ X) (σ : Nat → Δ) (τ : Nat → Val ⊕ X) : Atom → Prop
  | .C c s => I.C c (ITerm.val I σ s)
  | .OP op s t => I.OP op (ITerm.val I σ s) (ITerm.val I σ t)
  | .DP dp s u => I.DP dp (ITerm.val I σ s) (DTerm.val I τ u)

/-- "Q is true in [I] according to the standard definitions of first-order logic": the
    x-variables range over Δ_I and the y-variables over Δ_D (two-sorted reading; the review
    of observation 10 notes that a one-sorted reading gives the same answers, since each
    variable kind occurs only in positions of one sort). Individuals, named or anonymous,
    are evaluated with ⋅I of the model, as the text says (observation 9). -/
def QueryTrue (I : Interpretation D V Δ X) (q : BCQ) : Prop :=
  ∃ (σ : Nat → Δ) (τ : Nat → Val ⊕ X), (∀ j, j < q.ny → I.ΔD (τ j)) ∧
    ∀ at_ ∈ q.atoms, I.AtomTrue σ τ at_

end Interpretation

/-- "Boolean Conjunctive Query Answering: Q is an answer w.r.t. O and D if Q is true in each
    model of O w.r.t. D and V according to the standard definitions of first-order logic." -/
def BCQAnswer {Val : Type} (resolve : Resolver) (D : DatatypeMap Val) (V : Vocabulary)
    (q : BCQ) (O : Ontology) : Prop :=
  ∀ (Δ X : Type) (I : Interpretation D V Δ X), I.IsModel resolve O → I.QueryTrue q

/-! ### Decidability restriction (Section 2.5) -/

mutual
/-- Object property expressions occurring in class expressions "of type
    MinObjectCardinality, MaxObjectCardinality, ExactObjectCardinality, and ObjectHasSelf"
    (qualified and unqualified), at any depth. -/
def ClassExpression.restrictedOPEs : ClassExpression → List ObjectPropertyExpression
  | .Class _ => []
  | .ObjectIntersectionOf ces => ClassExpression.restrictedOPEsList ces
  | .ObjectUnionOf ces => ClassExpression.restrictedOPEsList ces
  | .ObjectComplementOf ce => ce.restrictedOPEs
  | .ObjectOneOf _ => []
  | .ObjectSomeValuesFrom _ ce => ce.restrictedOPEs
  | .ObjectAllValuesFrom _ ce => ce.restrictedOPEs
  | .ObjectHasValue _ _ => []
  | .ObjectHasSelf ope => [ope]
  | .ObjectMinCardinality _ ope => [ope]
  | .ObjectMaxCardinality _ ope => [ope]
  | .ObjectExactCardinality _ ope => [ope]
  | .ObjectMinCardinalityQ _ ope ce => ope :: ce.restrictedOPEs
  | .ObjectMaxCardinalityQ _ ope ce => ope :: ce.restrictedOPEs
  | .ObjectExactCardinalityQ _ ope ce => ope :: ce.restrictedOPEs
  | .DataSomeValuesFrom _ _ => []
  | .DataAllValuesFrom _ _ => []
  | .DataHasValue _ _ => []
  | .DataMinCardinality _ _ => []
  | .DataMaxCardinality _ _ => []
  | .DataExactCardinality _ _ => []
  | .DataMinCardinalityQ _ _ _ => []
  | .DataMaxCardinalityQ _ _ _ => []
  | .DataExactCardinalityQ _ _ _ => []
/-- `restrictedOPEs` over a list. -/
def ClassExpression.restrictedOPEsList : List ClassExpression → List ObjectPropertyExpression
  | [] => []
  | ce :: ces => ce.restrictedOPEs ++ ClassExpression.restrictedOPEsList ces
end

/-- Class expressions that are direct arguments of an axiom. -/
def Axiom.classExpressions : Axiom → List ClassExpression
  | .SubClassOf a b => [a, b]
  | .EquivalentClasses ces => ces
  | .DisjointClasses ces => ces
  | .DisjointUnion _ ces => ces
  | .ObjectPropertyDomain _ ce => [ce]
  | .ObjectPropertyRange _ ce => [ce]
  | .DataPropertyDomain _ ce => [ce]
  | .HasKey ce _ _ => [ce]
  | .ClassAssertion ce _ => [ce]
  | _ => []

/-- PARAMETER: "simple in the axiom closure Ax" (Structural Specification, Section 11). -/
abbrev SimplePredicate := (Axiom → Prop) → ObjectPropertyExpression → Prop

/-- Section 2.5: "Each class expression of type MinObjectCardinality, MaxObjectCardinality,
    ExactObjectCardinality, and ObjectHasSelf that occurs in O1, CE, CE1, and CE2 can
    contain only object property expressions that are simple in the axiom closure Ax of O."
    `ces` are the class expressions CE, CE1, CE2 of the problem; `O1` is optional. Class
    expressions "in O1" are read as those in the axiom closure of O1. -/
def DecidabilityRestriction (resolve : Resolver) (simple : SimplePredicate) (O : Ontology)
    (O1 : Option Ontology) (ces : List ClassExpression) : Prop :=
  (∀ ce ∈ ces, ∀ ope ∈ ce.restrictedOPEs, simple (InAxiomClosure resolve O) ope) ∧
  (∀ O1' , O1 = some O1' → ∀ ax, InAxiomClosure resolve O1' ax →
     ∀ ce ∈ ax.classExpressions, ∀ ope ∈ ce.restrictedOPEs,
       simple (InAxiomClosure resolve O) ope)

/-- "For ontology equivalence to be decidable, O1 needs to satisfy this restriction w.r.t. O
    and vice versa." -/
def EquivalenceDecidabilityRestriction (resolve : Resolver) (simple : SimplePredicate)
    (O O1 : Ontology) : Prop :=
  DecidabilityRestriction resolve simple O (some O1) [] ∧
  DecidabilityRestriction resolve simple O1 (some O) []

end Owl2Verify.SemWeb.Full.OwlDirectSemantics
