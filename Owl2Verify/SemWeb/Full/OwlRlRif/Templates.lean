/-
OWL 2 RL in RIF -- Lean translation, part 5: Appendix 8, "OWL 2 RL to RIF translation".

"Algorithm: R(RDF(O)) = FixedRules ∪ templateRules(RDF(O))".
* 8.1 FixedRules: a list of clauses of Appendix 7 (reused from part 4; the text is identical);
* 8.2 the template notation ({$ rule text $}, for(?elt in ?list) { template },
  for(?elt in ?list, != ?other) { template }, $length(?list)$, $i$, $i+1$) as a small template
  language, the pattern/template table as data, and the algorithm as a total function.

Modelling choices (all recorded in the coverage file).
* Templates whose rule text is assembled from fragments (prp-spo2, prp-key, cls-int2) are
  modelled as a clause whose quantifier list and body consist of pieces, some produced by a loop.
* A template variable that is in the binding map is replaced by its value; any other ?x stays a
  RIF variable ("replacing the corresponding variables by their mapped values").
* $i$: the loop index; whether it counts from 0 or 1 is not stated: parameter `ib` (Observation 13).
* for(?elt in ?list, != ?other): ?other is looked up literally (names are stored without '?');
  the printed `!= x` (eq-diff2) and `!= ?x` are read as ?x, `!= ?X` (eq-diff3) as the variable
  ?X, which is not bound (Observation 12). If ?other is unbound, no element is skipped.
* A for loop over a variable bound to a node that is not an RDF list iterates over nothing.
* Pattern matching is against RDF(O) only (not against derived triples), literals compared by
  data value.
-/
import Owl2Verify.SemWeb.Full.OwlRlRif.RuleSet

namespace Owl2Verify.SemWeb.Full.OwlRlRif

/-! ## 8.1 FixedRules -/

/-- "The FixedRule ruleset comprises the following rules", in document order. -/
def fixedRules : List Rule :=
  [r_eq_ref, r_eq_ref1, r_eq_ref2, r_eq_sym, r_eq_trans, r_eq_rep_s, r_eq_rep_p, r_eq_rep_o,
   r_eq_diff1, r_prp_ap_label, r_prp_ap_comment, r_prp_ap_seeAlso, r_prp_ap_isDefinedBy,
   r_prp_ap_deprecated, r_prp_ap_priorVersion, r_prp_ap_backwardCompatibleWith,
   r_prp_ap_incompatibleWith, r_prp_dom, r_prp_rng, r_cls_thing, r_cls_nothing1, r_cls_nothing2,
   r_cax_sco, r_cax_eqc1, r_cax_eqc2, r_cax_dw, r_scm_cls, r_scm_cls1, r_scm_cls2, r_scm_cls3,
   r_scm_sco, r_scm_eqc1, r_scm_eqc11, r_scm_eqc2, r_scm_op, r_scm_op1, r_scm_dp, r_scm_dp1,
   r_scm_spo, r_scm_eqp1, r_scm_eqp11, r_scm_eqp2, r_scm_dom1, r_scm_dom2, r_scm_rng1, r_scm_rng2]
  ++ dtType2Group ++ dtNotTypeGroup ++ [r_eq_diff1_literal1, r_eq_diff1_literal2]
  ++ dtType1Order.map dtType1Fact

example : fixedRules.length = 46 + 31 + 31 + 2 + 32 := by decide +kernel

/-! ## 8.2 The template language -/

/-- Index expressions $i$, $i+1$, $0$, $length(?list)$. -/
inductive IxE where
  | i
  | iSucc
  | lit (n : Nat)
  | length (l : String)
deriving DecidableEq, Repr

/-- A template term. -/
inductive TT where
  /-- ?x: replaced by its binding if bound, otherwise the RIF variable ?x -/
  | v (x : String)
  | c (t : Term)
  /-- ?u$e$ -/
  | ix (base : String) (e : IxE)
deriving DecidableEq, Repr

/-- A template atom: a frame or rif:error(). -/
inductive TAtom where
  | frame (o : TT) (slots : List (TT × TT))
  | err
deriving DecidableEq, Repr

/-- A piece of a quantifier list: one variable, or one per list element. -/
inductive VPiece where
  | one (x : TT)
  | loop (elt list : String) (x : TT)
deriving DecidableEq, Repr

/-- A piece of a rule body: atoms, or atoms per list element. -/
inductive BPiece where
  | one (a : TAtom)
  | loop (elt list : String) (as : List TAtom)
deriving DecidableEq, Repr

/-- Templates. -/
inductive Tmpl where
  /-- {$ rule text $}: Forall vars (head :- And(body)); `impl = false` is a fact -/
  | clause (vars : List VPiece) (head : TAtom) (body : List BPiece) (impl : Bool)
  /-- for(?elt in ?list) { t } and for(?elt in ?list, != ?other) { t } -/
  | forIn (elt list : String) (other : Option String) (t : Tmpl)
  /-- two templates in sequence -/
  | seq (a b : Tmpl)
deriving DecidableEq, Repr

/-- A row of the translation table: label, triple patterns, template. -/
structure TEntry where
  label : String
  pattern : List (TT × TT × TT)
  tmpl : Tmpl
deriving Repr

/-! ### Instantiation -/

/-- The binding map. -/
abbrev BMap := List (String × Term)

/-- Look up a variable name (written without its '?') in the binding map. -/
def BMap.get (β : BMap) (x : String) : Option Term :=
  (β.find? (fun p => p.1 = x)).map Prod.snd

/-- Context: graph (to read lists), binding map, current loop index, index base. -/
structure TCtx where
  G : Graph
  β : BMap
  idx : Nat := 0
  ib : Nat := 0

/-- The RDF list bound to a variable ([] if unbound or not a list). -/
def TCtx.listOf (c : TCtx) (l : String) : List Term :=
  match c.β.get l with
  | some h => (lists c.G h).headD []
  | none => []

/-- Value of an index expression. -/
def IxE.val (c : TCtx) : IxE → Nat
  | .i => c.idx + c.ib
  | .iSucc => c.idx + c.ib + 1
  | .lit n => n
  | .length l => (c.listOf l).length

/-- Instantiate a template term. -/
def TT.inst (c : TCtx) : TT → Arg
  | .v x => match c.β.get x with
    | some t => .const t
    | none => .var (x, 0)
  | .c t => .const t
  | .ix b e => .var (b, e.val c)

/-- Instantiate a template atom. -/
def TAtom.inst (c : TCtx) : TAtom → Atom
  | .frame o sl => .frame (o.inst c) (sl.map (fun kv => (kv.1.inst c, kv.2.inst c)))
  | .err => .pred .error []

/-- Iterate over a list variable, binding `elt` and the index. -/
def TCtx.each (c : TCtx) (elt l : String) : List TCtx :=
  ((c.listOf l).zip (List.range (c.listOf l).length)).map
    (fun p => { c with β := (elt, p.1) :: c.β, idx := p.2 })

/-- Instantiate quantifier pieces (constants, i.e. bound template variables, are dropped). -/
def VPiece.inst (c : TCtx) : VPiece → List RVar
  | .one x => match x.inst c with | .var v => [v] | .const _ => []
  | .loop e l x => (c.each e l).filterMap (fun c' => match x.inst c' with
      | .var v => some v
      | .const _ => none)

/-- Instantiate body pieces. -/
def BPiece.inst (c : TCtx) : BPiece → List Atom
  | .one a => [a.inst c]
  | .loop e l as => (c.each e l).flatMap (fun c' => as.map (TAtom.inst c'))

/-- Process a template with a binding map: the emitted clauses. -/
def Tmpl.run (label : String) : Tmpl → TCtx → List Rule
  | .clause vs h b impl, c =>
    [{ label := some label, vars := vs.flatMap (VPiece.inst c), head := h.inst c,
       body := b.flatMap (BPiece.inst c), impl := impl }]
  | .forIn e l other t, c =>
    let skip := fun (c' : TCtx) => match other with
      | none => false
      | some o => match c.β.get o, c'.β.get e with
        | some a, some b => decide (a = b)
        | _, _ => false
    ((c.each e l).filter (fun c' => !skip c')).flatMap (t.run label)
  | .seq a b, c => a.run label c ++ b.run label c

/-- Match a template term of a pattern against a term (literals by data value). -/
def TT.matchB (dm : DtMap) (β : BMap) : TT → Term → Option BMap
  | .c t, u => if dm.teq t u then some β else none
  | .v x, u => match β.get x with
    | some t => if t = u then some β else none
    | none => some ((x, u) :: β)
  | .ix _ _, _ => none

/-- "For each match of the triple patterns in RDF(O) we generate a binding map". -/
def matchPatterns (dm : DtMap) (G : Graph) : List (TT × TT × TT) → BMap → List BMap
  | [], β => [β]
  | p :: ps, β => (G.filterMap (fun t =>
      (p.1.matchB dm β t.1).bind (fun β => (p.2.1.matchB dm β t.2.1).bind (fun β =>
        p.2.2.matchB dm β t.2.2)))).flatMap (matchPatterns dm G ps)

/-- templateRules(RDF(O)) for a table. -/
def templateRules (dm : DtMap) (ib : Nat) (table : List TEntry) (G : Graph) : List Rule :=
  table.flatMap (fun e => (matchPatterns dm G e.pattern []).flatMap (fun β =>
    e.tmpl.run e.label { G := G, β := β, ib := ib }))

/-- R(RDF(O)) = FixedRules ∪ templateRules(RDF(O)). -/
def translate (dm : DtMap) (ib : Nat) (table : List TEntry) (G : Graph) : List Rule :=
  fixedRules ++ templateRules dm ib table G

/-! ## The pattern/template table of 8.2 (as printed) -/

section table
open TT

/-- shorthands -/
private abbrev tv := TT.v
private abbrev tk (x : V) : TT := .c (.v x)
private abbrev tf (s p o : TT) : TAtom := .frame s [(p, o)]
private abbrev tty : TT := tk .rdf_type
private abbrev tsa : TT := tk .owl_sameAs
private abbrev tsco : TT := tk .rdfs_subClassOf
private abbrev tspo : TT := tk .rdfs_subPropertyOf
private abbrev ones (xs : List String) : List VPiece := xs.map (fun x => .one (.v x))
private abbrev bo (as : List TAtom) : List BPiece := as.map BPiece.one
private abbrev cl (vs : List String) (h : TAtom) (b : List TAtom) : Tmpl :=
  .clause (ones vs) h (bo b) true

def t_prp_fp : TEntry := ⟨"prp-fp", [(tv "p", tty, tk .owl_FunctionalProperty)],
  cl ["y2", "x", "y1"] (tf (tv "y1") tsa (tv "y2")) [tf (tv "x") (tv "p") (tv "y1"), tf (tv "x") (tv "p") (tv "y2")]⟩
def t_prp_ifp : TEntry := ⟨"prp-ifp", [(tv "p", tty, tk .owl_InverseFunctionalProperty)],
  cl ["x1", "x2", "y"] (tf (tv "x1") tsa (tv "x2")) [tf (tv "x1") (tv "p") (tv "y"), tf (tv "x2") (tv "p") (tv "y")]⟩
def t_prp_irp : TEntry := ⟨"prp-irp", [(tv "p", tty, tk .owl_IrreflexiveProperty)],
  cl ["x"] .err [tf (tv "x") (tv "p") (tv "x")]⟩
def t_prp_symp : TEntry := ⟨"prp-symp", [(tv "p", tty, tk .owl_SymmetricProperty)],
  cl ["x", "y"] (tf (tv "y") (tv "p") (tv "x")) [tf (tv "x") (tv "p") (tv "y")]⟩
def t_prp_asyp : TEntry := ⟨"prp-asyp", [(tv "p", tty, tk .owl_AsymmetricProperty)],
  cl ["x", "y"] .err [tf (tv "x") (tv "p") (tv "y"), tf (tv "y") (tv "p") (tv "x")]⟩
def t_prp_trp : TEntry := ⟨"prp-trp", [(tv "p", tty, tk .owl_TransitiveProperty)],
  cl ["x", "z", "y"] (tf (tv "x") (tv "p") (tv "z")) [tf (tv "x") (tv "p") (tv "y"), tf (tv "y") (tv "p") (tv "z")]⟩
def t_prp_spo1 : TEntry := ⟨"prp-spo1", [(tv "p1", tspo, tv "p2")],
  cl ["x", "y"] (tf (tv "x") (tv "p2") (tv "y")) [tf (tv "x") (tv "p1") (tv "y")]⟩
/-- One pattern, two templates (prp-eqp1, prp-eqp2). -/
def t_prp_eqp : TEntry := ⟨"prp-eqp1/prp-eqp2", [(tv "p1", tk .owl_equivalentProperty, tv "p2")],
  .seq (cl ["x", "y"] (tf (tv "x") (tv "p2") (tv "y")) [tf (tv "x") (tv "p1") (tv "y")])
       (cl ["x", "y"] (tf (tv "x") (tv "p1") (tv "y")) [tf (tv "x") (tv "p2") (tv "y")])⟩
def t_prp_pdw : TEntry := ⟨"prp-pdw", [(tv "p1", tk .owl_propertyDisjointWith, tv "p2")],
  cl ["x", "y"] .err [tf (tv "x") (tv "p1") (tv "y"), tf (tv "x") (tv "p2") (tv "y")]⟩
/-- One pattern, two templates (prp-inv1, prp-inv2). -/
def t_prp_inv : TEntry := ⟨"prp-inv1/prp-inv2", [(tv "p1", tk .owl_inverseOf, tv "p2")],
  .seq (cl ["x", "y"] (tf (tv "y") (tv "p2") (tv "x")) [tf (tv "x") (tv "p1") (tv "y")])
       (cl ["x", "y"] (tf (tv "y") (tv "p1") (tv "x")) [tf (tv "x") (tv "p2") (tv "y")])⟩
def t_cls_svf1 : TEntry := ⟨"cls-svf1",
  [(tv "x", tk .owl_someValuesFrom, tv "y"), (tv "x", tk .owl_onProperty, tv "p")],
  cl ["v", "u"] (tf (tv "u") tty (tv "x")) [tf (tv "u") (tv "p") (tv "v"), tf (tv "v") tty (tv "y")]⟩
def t_cls_svf2 : TEntry := ⟨"cls-svf2",
  [(tv "x", tk .owl_someValuesFrom, tk .owl_Thing), (tv "x", tk .owl_onProperty, tv "p")],
  cl ["v", "u"] (tf (tv "u") tty (tv "x")) [tf (tv "u") (tv "p") (tv "v")]⟩
def t_cls_avf : TEntry := ⟨"cls-avf",
  [(tv "x", tk .owl_allValuesFrom, tv "y"), (tv "x", tk .owl_onProperty, tv "p")],
  cl ["v", "u"] (tf (tv "v") tty (tv "y")) [tf (tv "u") tty (tv "x"), tf (tv "u") (tv "p") (tv "v")]⟩
/-- One pattern, two templates (cls-hv1, cls-hv2). -/
def t_cls_hv : TEntry := ⟨"cls-hv1/cls-hv2",
  [(tv "x", tk .owl_hasValue, tv "y"), (tv "x", tk .owl_onProperty, tv "p")],
  .seq (cl ["u"] (tf (tv "u") (tv "p") (tv "y")) [tf (tv "u") tty (tv "x")])
       (cl ["u"] (tf (tv "u") tty (tv "x")) [tf (tv "u") (tv "p") (tv "y")])⟩
/-- The pattern constants 0 and 1 are the integers "0"^^xs:integer, "1"^^xs:integer. -/
def t_cls_maxc1 : TEntry := ⟨"cls-maxc1",
  [(tv "x", tk .owl_maxCardinality, .c (.lit "0" .integer)), (tv "x", tk .owl_onProperty, tv "p")],
  cl ["u", "y"] .err [tf (tv "u") (tv "p") (tv "y"), tf (tv "u") tty (tv "x")]⟩
def t_cls_maxc2 : TEntry := ⟨"cls-maxc2",
  [(tv "x", tk .owl_maxCardinality, .c (.lit "1" .integer)), (tv "x", tk .owl_onProperty, tv "p")],
  cl ["y2", "u", "y1"] (tf (tv "y1") tsa (tv "y2"))
    [tf (tv "u") (tv "p") (tv "y1"), tf (tv "u") (tv "p") (tv "y2"), tf (tv "u") tty (tv "x")]⟩
def t_cls_maxqc1 : TEntry := ⟨"cls-maxqc1",
  [(tv "x", tk .owl_maxQualifiedCardinality, .c (.lit "0" .integer)),
   (tv "x", tk .owl_onProperty, tv "p"), (tv "x", tk .owl_onClass, tv "c")],
  cl ["u", "y"] .err [tf (tv "u") tty (tv "x"), tf (tv "u") (tv "p") (tv "y"), tf (tv "y") tty (tv "c")]⟩
def t_cls_maxqc2 : TEntry := ⟨"cls-maxqc2",
  [(tv "x", tk .owl_maxQualifiedCardinality, .c (.lit "0" .integer)),
   (tv "x", tk .owl_onProperty, tv "p"), (tv "x", tk .owl_onClass, tk .owl_Thing)],
  cl ["y", "u"] .err [tf (tv "u") tty (tv "x"), tf (tv "u") (tv "p") (tv "y")]⟩
def t_cls_maxqc3 : TEntry := ⟨"cls-maxqc3",
  [(tv "x", tk .owl_maxQualifiedCardinality, .c (.lit "1" .integer)),
   (tv "x", tk .owl_onProperty, tv "p"), (tv "x", tk .owl_onClass, tv "c")],
  cl ["y2", "u", "y1"] (tf (tv "y1") tsa (tv "y2"))
    [tf (tv "u") tty (tv "x"), tf (tv "u") (tv "p") (tv "y1"), tf (tv "y1") tty (tv "c"),
     tf (tv "u") (tv "p") (tv "y2"), tf (tv "y2") tty (tv "c")]⟩
def t_cls_maxqc4 : TEntry := ⟨"cls-maxqc4",
  [(tv "x", tk .owl_maxQualifiedCardinality, .c (.lit "1" .integer)),
   (tv "x", tk .owl_onProperty, tv "p"), (tv "x", tk .owl_onClass, tk .owl_Thing)],
  cl ["y2", "u", "y1"] (tf (tv "y1") tsa (tv "y2"))
    [tf (tv "u") tty (tv "x"), tf (tv "u") (tv "p") (tv "y1"), tf (tv "u") (tv "p") (tv "y2")]⟩
def t_scm_hv : TEntry := ⟨"scm-hv",
  [(tv "c1", tk .owl_hasValue, tv "i"), (tv "c1", tk .owl_onProperty, tv "p1"),
   (tv "c2", tk .owl_hasValue, tv "i"), (tv "c2", tk .owl_onProperty, tv "p2")],
  cl [] (tf (tv "c1") tsco (tv "c2")) [tf (tv "p1") tspo (tv "p2")]⟩
def t_scm_svf1 : TEntry := ⟨"scm-svf1",
  [(tv "c1", tk .owl_someValuesFrom, tv "y1"), (tv "c1", tk .owl_onProperty, tv "p"),
   (tv "c2", tk .owl_someValuesFrom, tv "y2"), (tv "c2", tk .owl_onProperty, tv "p")],
  cl [] (tf (tv "c1") tsco (tv "c2")) [tf (tv "y1") tsco (tv "y2")]⟩
def t_scm_svf2 : TEntry := ⟨"scm-svf2",
  [(tv "c1", tk .owl_someValuesFrom, tv "y"), (tv "c1", tk .owl_onProperty, tv "p1"),
   (tv "c2", tk .owl_someValuesFrom, tv "y"), (tv "c2", tk .owl_onProperty, tv "p2")],
  cl [] (tf (tv "c1") tsco (tv "c2")) [tf (tv "p1") tspo (tv "p2")]⟩
def t_scm_avf1 : TEntry := ⟨"scm-avf1",
  [(tv "c1", tk .owl_allValuesFrom, tv "y1"), (tv "c1", tk .owl_onProperty, tv "p"),
   (tv "c2", tk .owl_allValuesFrom, tv "y2"), (tv "c2", tk .owl_onProperty, tv "p")],
  cl [] (tf (tv "c1") tsco (tv "c2")) [tf (tv "y1") tsco (tv "y2")]⟩
def t_scm_avf2 : TEntry := ⟨"scm-avf2",
  [(tv "c1", tk .owl_allValuesFrom, tv "y"), (tv "c1", tk .owl_onProperty, tv "p1"),
   (tv "c2", tk .owl_allValuesFrom, tv "y"), (tv "c2", tk .owl_onProperty, tv "p2")],
  cl [] (tf (tv "c2") tsco (tv "c1")) [tf (tv "p1") tspo (tv "p2")]⟩
/-- eq-diff2: for(?x in ?l) { for(?y in ?l, != x) { rif:error() :- And(?x[owl:sameAs->?y]) } } -/
def t_eq_diff2 : TEntry := ⟨"eq-diff2",
  [(tv "a", tty, tk .owl_AllDifferent), (tv "a", tk .owl_members, tv "l")],
  .forIn "x" "l" none (.forIn "y" "l" (some "x") (cl [] .err [tf (tv "x") tsa (tv "y")]))⟩
/-- eq-diff3: as printed, `!= ?X`. -/
def t_eq_diff3 : TEntry := ⟨"eq-diff3",
  [(tv "a", tty, tk .owl_AllDifferent), (tv "a", tk .owl_distinctMembers, tv "l")],
  .forIn "x" "l" none (.forIn "y" "l" (some "X") (cl [] .err [tf (tv "x") tsa (tv "y")]))⟩
/-- prp-adp: as printed, the pattern is (?l rdf:type owl:AllDisjointProperties). -/
def t_prp_adp : TEntry := ⟨"prp-adp", [(tv "l", tty, tk .owl_AllDisjointProperties)],
  .forIn "x" "l" none (.forIn "y" "l" (some "x")
    (cl ["o", "v"] .err [.frame (tv "o") [(tv "x", tv "v"), (tv "y", tv "v")]]))⟩
/-- cax-adc: as printed, the pattern is (?l rdf:type owl:AllDisjointClasses). -/
def t_cax_adc : TEntry := ⟨"cax-adc", [(tv "l", tty, tk .owl_AllDisjointClasses)],
  .forIn "x" "l" none (.forIn "y" "l" (some "x")
    (cl ["something"] .err [.frame (tv "something") [(tty, tv "x"), (tty, tv "y")]]))⟩
/-- prp-spo2: Forall ?u$i$ (per element) ?u$length(?pc)$ (?u$0$[?p->?u$length(?pc)$] :-
And(?u$i$[?next->?u$i+1$] per element)). -/
def t_prp_spo2 : TEntry := ⟨"prp-spo2", [(tv "p", tk .owl_propertyChainAxiom, tv "pc")],
  .clause [.loop "next" "pc" (.ix "u" .i), .one (.ix "u" (.length "pc"))]
    (.frame (.ix "u" (.lit 0)) [(tv "p", .ix "u" (.length "pc"))])
    [.loop "next" "pc" [.frame (.ix "u" .i) [(tv "next", .ix "u" .iSucc)]]] true⟩
/-- prp-key: Forall ?x ?y ?v (?x[owl:sameAs->?y] :- And(?x[rdf:type->?c] ?y[rdf:type->?c]
?x[?key->?v] ?y[?key->?v] per key)). -/
def t_prp_key : TEntry := ⟨"prp-key", [(tv "c", tk .owl_hasKey, tv "u")],
  .clause (ones ["x", "y", "v"]) (tf (tv "x") tsa (tv "y"))
    [.one (tf (tv "x") tty (tv "c")), .one (tf (tv "y") tty (tv "c")),
     .loop "key" "u" [tf (tv "x") (tv "key") (tv "v"), tf (tv "y") (tv "key") (tv "v")]] true⟩
/-- Labelled (* <#cls-int2> *) in the table; the template is the rule cls-int1 (Observation 14). -/
def t_cls_int2 : TEntry := ⟨"cls-int2", [(tv "c", tk .owl_intersectionOf, tv "l")],
  .clause (ones ["y"]) (tf (tv "y") tty (tv "c")) [.loop "ty" "l" [tf (tv "y") tty (tv "ty")]] true⟩
def t_cls_uni : TEntry := ⟨"cls-uni", [(tv "c", tk .owl_unionOf, tv "l")],
  .forIn "ci" "l" none (cl ["y"] (tf (tv "y") tty (tv "c")) [tf (tv "y") tty (tv "ci")])⟩
def t_cls_oo : TEntry := ⟨"cls-oo", [(tv "c", tk .owl_oneOf, tv "l")],
  .forIn "yi" "l" none (.clause [] (tf (tv "yi") tty (tv "c")) [] false)⟩
/-- scm-int: emits the cls-int2 clause and the scm-int fact per element. -/
def t_scm_int : TEntry := ⟨"scm-int", [(tv "c", tk .owl_intersectionOf, tv "l")],
  .forIn "ci" "l" none (.seq (cl ["y"] (tf (tv "y") tty (tv "ci")) [tf (tv "y") tty (tv "c")])
    (.clause [] (tf (tv "c") tsco (tv "ci")) [] false))⟩
def t_scm_uni : TEntry := ⟨"scm-uni", [(tv "c", tk .owl_unionOf, tv "l")],
  .forIn "ci" "l" none (.clause [] (tf (tv "ci") tsco (tv "c")) [] false)⟩
def t_prp_npa1 : TEntry := ⟨"prp-npa1",
  [(tv "x", tk .owl_sourceIndividual, tv "i1"), (tv "x", tk .owl_assertionProperty, tv "p"),
   (tv "x", tk .owl_targetIndividual, tv "i2")], cl [] .err [tf (tv "i1") (tv "p") (tv "i2")]⟩
def t_prp_npa2 : TEntry := ⟨"prp-npa2",
  [(tv "x", tk .owl_sourceIndividual, tv "i1"), (tv "x", tk .owl_assertionProperty, tv "p"),
   (tv "x", tk .owl_targetValue, tv "i2")], cl [] .err [tf (tv "i1") (tv "p") (tv "i2")]⟩
def t_cax_dw : TEntry := ⟨"cax-dw", [(tv "c1", tk .owl_disjointWith, tv "c2")],
  cl ["x"] .err [tf (tv "x") tty (tv "c1"), tf (tv "x") tty (tv "c2")]⟩
def t_cls_com : TEntry := ⟨"cls-com", [(tv "c1", tk .owl_complementOf, tv "c2")],
  cl ["x"] .err [tf (tv "x") tty (tv "c1"), tf (tv "x") tty (tv "c2")]⟩

/-- The table of 8.2 as printed, in document order (40 rows, 43 rule labels). -/
def templateTable : List TEntry :=
  [t_prp_fp, t_prp_ifp, t_prp_irp, t_prp_symp, t_prp_asyp, t_prp_trp, t_prp_spo1, t_prp_eqp,
   t_prp_pdw, t_prp_inv, t_cls_svf1, t_cls_svf2, t_cls_avf, t_cls_hv, t_cls_maxc1, t_cls_maxc2,
   t_cls_maxqc1, t_cls_maxqc2, t_cls_maxqc3, t_cls_maxqc4, t_scm_hv, t_scm_svf1, t_scm_svf2,
   t_scm_avf1, t_scm_avf2, t_eq_diff2, t_eq_diff3, t_prp_adp, t_cax_adc, t_prp_spo2, t_prp_key,
   t_cls_int2, t_cls_uni, t_cls_oo, t_scm_int, t_scm_uni, t_prp_npa1, t_prp_npa2, t_cax_dw,
   t_cls_com]

/-! ### A corrected table (not in the document; used to separate the defects) -/

/-- eq-diff3 with `!= ?x`. -/
def t_eq_diff3_fix : TEntry := { t_eq_diff3 with
  tmpl := .forIn "x" "l" none (.forIn "y" "l" (some "x") (cl [] .err [tf (tv "x") tsa (tv "y")])) }
/-- prp-adp with the members list: (?r rdf:type owl:AllDisjointProperties) (?r owl:members ?l). -/
def t_prp_adp_fix : TEntry := { t_prp_adp with
  pattern := [(tv "r", tty, tk .owl_AllDisjointProperties), (tv "r", tk .owl_members, tv "l")] }
/-- cax-adc with the members list. -/
def t_cax_adc_fix : TEntry := { t_cax_adc with
  pattern := [(tv "r", tty, tk .owl_AllDisjointClasses), (tv "r", tk .owl_members, tv "l")] }
/-- prp-key with one value variable per key: ?v$i$. -/
def t_prp_key_fix : TEntry := { t_prp_key with
  tmpl := .clause [.one (.v "x"), .one (.v "y"), .loop "key" "u" (.ix "v" .i)]
    (tf (tv "x") tsa (tv "y"))
    [.one (tf (tv "x") tty (tv "c")), .one (tf (tv "y") tty (tv "c")),
     .loop "key" "u" [tf (tv "x") (tv "key") (.ix "v" .i), tf (tv "y") (tv "key") (.ix "v" .i)]] true }

/-- The table with the four corrections. -/
def templateTableFixed : List TEntry :=
  templateTable.map (fun e =>
    if e.label = "eq-diff3" then t_eq_diff3_fix
    else if e.label = "prp-adp" then t_prp_adp_fix
    else if e.label = "cax-adc" then t_cax_adc_fix
    else if e.label = "prp-key" then t_prp_key_fix
    else e)

end table

/-! ## The worked example of 8.2 -/

/-- "eg:p rdf:type owl:SymmetricProperty . eg:q rdf:type owl:SymmetricProperty ." -/
def symExample : Graph :=
  [(.ex 1, .v .rdf_type, .v .owl_SymmetricProperty), (.ex 2, .v .rdf_type, .v .owl_SymmetricProperty)]

/-- "Would emit the follow RIF rules: Forall ?x ?y (?y[eg:p->?x] :- And(?x[eg:p->?y])) Forall ?x ?y
(?y[eg:q->?x] :- And(?x[eg:q->?y]))". -/
theorem symExample_output :
    templateRules toyDt 0 [t_prp_symp] symExample =
      [{ label := some "prp-symp", vars := [("x", 0), ("y", 0)],
         head := fr (q "y") (.const (.ex 1)) (q "x"), body := [fr (q "x") (.const (.ex 1)) (q "y")] },
       { label := some "prp-symp", vars := [("x", 0), ("y", 0)],
         head := fr (q "y") (.const (.ex 2)) (q "x"), body := [fr (q "x") (.const (.ex 2)) (q "y")] }] := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlRlRif
