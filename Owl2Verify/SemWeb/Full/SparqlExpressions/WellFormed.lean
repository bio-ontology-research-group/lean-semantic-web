import Owl2Verify.SemWeb.Full.SparqlExpressions.Forms
/-
  SPARQL 1.1 Query Language, section 19: the grammar notes of 19.5, 19.6 and 19.8 and the
  restrictions of 16.1 and 15.1 as a well-formedness predicate on the abstract syntax, together with
  the variable scoping rules of 18.2.1 that the notes refer to ("in-scope"), and the expansion of
  the triple syntax of templates (collections, blank node property lists, `a`) to flat triples.
  All recursions over the syntax use fuel (`synFuel`): an input nested deeper than the fuel is
  rejected.  Modelling note: BGPs are taken to be the TriplesBlock occurrences.
-/
namespace Owl2Verify.SemWeb.Full.SparqlExpressions

def synFuel : Nat := 10000

def rdfFirst : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#first"
def rdfRest : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest"
def rdfNil : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"

/-! ## Expansion of template triples -/

/-- Fresh blank node label generated for `[]`, `[ ... ]` and collections; cannot clash with a
BLANK_NODE_LABEL since `~` is not a PN_CHARS character. -/
def genLabel (n : Nat) : String := "~b" ++ toString n

def votNode (res : Iri → String) (n : Nat) : VarOrTerm → TNode × Nat
  | .var v => (.var v.name, n)
  | .graphTerm g =>
      match g with
      | .iri i => (.term (.iri (res i)), n)
      | .rdfLiteral l => (.term (l.term res), n)
      | .numericLiteral x => (.term x.term, n)
      | .booleanLiteral b => (.term b.term, n)
      | .blankNode (.label t) => (.bnode (dropChars 2 t.text), n)
      | .blankNode (.anon _) => (.bnode (genLabel n), n + 1)
      | .nil _ => (.term (.iri rdfNil), n)

/-- [78] Verb: `a` is rdf:type. -/
def verbNode (res : Iri → String) : Verb → TNode
  | .a => .term (.iri rdfType)
  | .varOrIri (.var v) => .var v.name
  | .varOrIri (.iri i) => .term (.iri (res i))

mutual
/-- [75] -/
def tssX (res : Iri → String) : Nat → Nat → TriplesSameSubject → List TTriple × Nat
  | 0, n, _ => ([], n)
  | f + 1, n, .varOrTerm s p =>
      let r := votNode res n s
      plneX res f r.2 r.1 p
  | f + 1, n, .triplesNode t pl =>
      let a := tnodeX res f n t
      let b := plX res f a.2.2 a.1 pl
      (a.2.1 ++ b.1, b.2)
/-- [76] -/
def plX (res : Iri → String) : Nat → Nat → TNode → PropertyList → List TTriple × Nat
  | 0, n, _, _ => ([], n)
  | _ + 1, n, _, .mk none => ([], n)
  | f + 1, n, sn, .mk (some p) => plneX res f n sn p
/-- [77] -/
def plneX (res : Iri → String) : Nat → Nat → TNode → PropertyListNotEmpty → List TTriple × Nat
  | 0, n, _, _ => ([], n)
  | f + 1, n, sn, .mk v o more =>
      let a := olX res f n sn (verbNode res v) o
      let b := moreX res f a.2 sn more
      (a.1 ++ b.1, b.2)
def moreX (res : Iri → String) :
    Nat → Nat → TNode → List (Option (Verb × ObjectList)) → List TTriple × Nat
  | 0, n, _, _ => ([], n)
  | _ + 1, n, _, [] => ([], n)
  | f + 1, n, sn, none :: r => moreX res f n sn r
  | f + 1, n, sn, some (v, o) :: r =>
      let a := olX res f n sn (verbNode res v) o
      let b := moreX res f a.2 sn r
      (a.1 ++ b.1, b.2)
/-- [79] -/
def olX (res : Iri → String) : Nat → Nat → TNode → TNode → ObjectList → List TTriple × Nat
  | 0, n, _, _, _ => ([], n)
  | f + 1, n, sn, vn, .mk first rest =>
      let a := objX res f n sn vn first
      let b := objsX res f a.2 sn vn rest
      (a.1 ++ b.1, b.2)
def objsX (res : Iri → String) : Nat → Nat → TNode → TNode → List Object → List TTriple × Nat
  | 0, n, _, _, _ => ([], n)
  | _ + 1, n, _, _, [] => ([], n)
  | f + 1, n, sn, vn, o :: r =>
      let a := objX res f n sn vn o
      let b := objsX res f a.2 sn vn r
      (a.1 ++ b.1, b.2)
/-- [80] -/
def objX (res : Iri → String) : Nat → Nat → TNode → TNode → Object → List TTriple × Nat
  | 0, n, _, _, _ => ([], n)
  | f + 1, n, sn, vn, .mk g =>
      let a := gnodeX res f n g
      ((sn, vn, a.1) :: a.2.1, a.2.2)
/-- [104] -/
def gnodeX (res : Iri → String) : Nat → Nat → GraphNode → TNode × List TTriple × Nat
  | 0, n, _ => (.term (.iri rdfNil), [], n)
  | _ + 1, n, .varOrTerm v => let r := votNode res n v; (r.1, [], r.2)
  | f + 1, n, .triplesNode t => tnodeX res f n t
/-- [98] -/
def tnodeX (res : Iri → String) : Nat → Nat → TriplesNode → TNode × List TTriple × Nat
  | 0, n, _ => (.term (.iri rdfNil), [], n)
  | f + 1, n, .collection (.mk ⟨h, tl⟩) => collX res f n (h :: tl)
  | f + 1, n, .blankNodePropertyList (.mk p) =>
      let b := genLabel n
      let r := plneX res f (n + 1) (.bnode b) p
      (.bnode b, r.1, r.2)
/-- [102] Collection: `(e1 e2)` is `_:b1 rdf:first e1; rdf:rest _:b2. _:b2 rdf:first e2; rdf:rest rdf:nil`. -/
def collX (res : Iri → String) : Nat → Nat → List GraphNode → TNode × List TTriple × Nat
  | 0, n, _ => (.term (.iri rdfNil), [], n)
  | _ + 1, n, [] => (.term (.iri rdfNil), [], n)
  | f + 1, n, g :: gs =>
      let b := genLabel n
      let e := gnodeX res f (n + 1) g
      let r := collX res f e.2.2 gs
      (.bnode b,
        e.2.1 ++ [(.bnode b, .term (.iri rdfFirst), e.1), (.bnode b, .term (.iri rdfRest), r.1)] ++ r.2.1,
        r.2.2)
end

/-- [74] ConstructTriples, expanded. -/
def ctX (res : Iri → String) : Nat → Nat → ConstructTriples → List TTriple
  | 0, _, _ => []
  | f + 1, n, .mk t rest =>
      let a := tssX res synFuel n t
      match rest with
      | some (some c) => a.1 ++ ctX res f a.2 c
      | _ => a.1

/-- [52] TriplesTemplate, expanded. -/
def ttX (res : Iri → String) : Nat → Nat → TriplesTemplate → List TTriple × Nat
  | 0, n, _ => ([], n)
  | f + 1, n, .mk t rest =>
      let a := tssX res synFuel n t
      match rest with
      | some (some c) => let b := ttX res f a.2 c; (a.1 ++ b.1, b.2)
      | _ => a

/-- [73] ConstructTemplate as a list of template triples (the template of 16.2). -/
def ConstructTemplate.triples' (res : Iri → String) (c : ConstructTemplate) : List TTriple :=
  match c.triples with
  | none => []
  | some t => ctX res synFuel 0 t

/-- The template of the short form `CONSTRUCT WHERE { TriplesTemplate? }` (16.2.4). -/
def shortTemplate (res : Iri → String) : Option TriplesTemplate → List TTriple
  | none => []
  | some t => (ttX res synFuel 0 t).1

/-! ## Variables and blank nodes of triples with property paths -/

def lVot : VarOrTerm → List TNode
  | .var v => [.var v.name]
  | .graphTerm (.blankNode (.label t)) => [.bnode (dropChars 2 t.text)]
  | .graphTerm (.blankNode (.anon _)) => [.bnode "~anon"]
  | .graphTerm _ => []

def lVerb : VerbPathOrSimple → List TNode
  | .verbPath _ => []
  | .verbSimple v => [.var v.name]

mutual
def lTSSP : Nat → TriplesSameSubjectPath → List TNode
  | 0, _ => []
  | f + 1, .varOrTerm s p => lVot s ++ lPLPNE f p
  | f + 1, .triplesNodePath n p => lTNP f n ++ lPLP f p
def lPLP : Nat → PropertyListPath → List TNode
  | 0, _ => []
  | _ + 1, .mk none => []
  | f + 1, .mk (some p) => lPLPNE f p
def lPLPNE : Nat → PropertyListPathNotEmpty → List TNode
  | 0, _ => []
  | f + 1, .mk v o more => lVerb v ++ lOLP f o ++ lMore f more
def lMore : Nat → List (Option (VerbPathOrSimple × ObjectListPath)) → List TNode
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, none :: r => lMore f r
  | f + 1, some (v, o) :: r => lVerb v ++ lOLP f o ++ lMore f r
def lOLP : Nat → ObjectListPath → List TNode
  | 0, _ => []
  | f + 1, .mk first rest => lGNP f (match first with | .mk g => g) ++ lOPs f rest
def lOPs : Nat → List ObjectPath → List TNode
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, (.mk g) :: r => lGNP f g ++ lOPs f r
def lGNP : Nat → GraphNodePath → List TNode
  | 0, _ => []
  | _ + 1, .varOrTerm v => lVot v
  | f + 1, .triplesNodePath t => lTNP f t
def lTNP : Nat → TriplesNodePath → List TNode
  | 0, _ => []
  | f + 1, .collectionPath (.mk ⟨h, tl⟩) => .bnode "~coll" :: lGNPs f (h :: tl)
  | f + 1, .blankNodePropertyListPath (.mk p) => .bnode "~[]" :: lPLPNE f p
def lGNPs : Nat → List GraphNodePath → List TNode
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, g :: r => lGNP f g ++ lGNPs f r
end

/-- Nodes (variables and blank nodes) of a TriplesBlock [55]. -/
def lTB : Nat → TriplesBlock → List TNode
  | 0, _ => []
  | f + 1, .mk t rest =>
      lTSSP synFuel t ++ (match rest with | some (some c) => lTB f c | _ => [])

def nodeVars (ns : List TNode) : List String :=
  ns.filterMap (fun n => match n with | .var v => some v | _ => none)
def nodeLabels (ns : List TNode) : List String :=
  ns.filterMap (fun n => match n with | .bnode l => some l | _ => none)

/-- Nodes of the triples of a template (flattened expansion). -/
def tplNodes (ts : List TTriple) : List TNode := ts.flatMap (fun t => [t.1, t.2.1, t.2.2])

/-! ## Facts about expressions -/

structure ExprFacts (G : Type) where
  hasAgg : Bool
  nestedAgg : Bool
  vars : List String
  patterns : List G

def ExprFacts.empty {G : Type} : ExprFacts G := ⟨false, false, [], []⟩
def ExprFacts.join {G : Type} (a b : ExprFacts G) : ExprFacts G :=
  ⟨a.hasAgg || b.hasAgg, a.nestedAgg || b.nestedAgg, a.vars ++ b.vars, a.patterns ++ b.patterns⟩

mutual
/-- Aggregates, nested aggregates, variables and EXISTS patterns of an expression. -/
def Expr.facts {G : Type} : Expr G → ExprFacts G
  | .var v => ⟨false, false, [v], []⟩
  | .term _ => .empty
  | .unary _ a => a.facts
  | .binary _ a b => a.facts.join b.facts
  | .inList _ l es => l.facts.join (Expr.factsList es)
  | .bound v => ⟨false, false, [v], []⟩
  | .ifE c t e => c.facts.join (t.facts.join e.facts)
  | .coalesce es => Expr.factsList es
  | .exists _ g => ⟨false, false, [], [g]⟩
  | .sameTerm a b => a.facts.join b.facts
  | .call _ _ args => Expr.factsList args
  | .ext _ args => Expr.factsList args
  | .agg _ _ args _ =>
      let f := Expr.factsList args
      ⟨true, f.hasAgg || f.nestedAgg, f.vars, f.patterns⟩
def Expr.factsList {G : Type} : List (Expr G) → ExprFacts G
  | [] => .empty
  | e :: r => e.facts.join (Expr.factsList r)
end

/-- The facts of a syntactic expression (IRI expansion is irrelevant for them). -/
def Expression.facts (e : Expression) : ExprFacts GroupGraphPattern :=
  (exprE (fun _ => "")) e |>.facts
def Constraint.facts (c : Constraint) : ExprFacts GroupGraphPattern :=
  (constraintE (fun _ => "")) c |>.facts

/-! ## Inline data (19.8: "The number of variables in the variable list of VALUES block must be
the same as the number of each list of associated values in the DataBlock") -/

def DataBlock.vars : DataBlock → List String
  | .oneVar d => [d.var.name]
  | .full d => match d.vars with | .nil _ => [] | .vars vs => vs.map Var.name

def DataBlock.arityOk : DataBlock → Bool
  | .oneVar _ => true
  | .full d =>
      let n := match d.vars with | .nil _ => 0 | .vars vs => vs.length
      d.rows.all (fun r => match r with | .nil _ => n == 0 | .row vs => vs.length == n)

/-! ## Group graph patterns: scope (18.2.1) and the notes of 19.8 -/

structure PatInfo where
  /-- in-scope variables (18.2.1) -/
  scope : List String
  /-- the notes of 19.8 hold inside the pattern -/
  ok : Bool
  /-- blank node labels used by each BGP inside the pattern -/
  bgps : List (List String)

def PatInfo.empty : PatInfo := ⟨[], true, []⟩

def PatInfo.bad : PatInfo := ⟨[], false, []⟩

/-- State while scanning the elements of a group. -/
structure GroupState where
  scope : List String
  lastTB : List String
  ok : Bool
  /-- blank node labels of the closed basic graph patterns -/
  bgps : List (List String)
  /-- blank node labels of the basic graph pattern still open: 18.2.2.2 removes the FILTERs from the
  group, so triple blocks separated only by FILTERs are adjacent and form one BGP (18.2.2.5) -/
  cur : Option (List String)

/-- The closed basic graph patterns together with the open one. -/
def GroupState.closed (st : GroupState) : List (List String) := st.bgps ++ st.cur.toList

/-- Patterns of the EXISTS of an expression must themselves be well-formed. -/
def existsInfos (ps : List GroupGraphPattern) (ginfo : GroupGraphPattern → PatInfo) : PatInfo :=
  ps.foldl (fun a p => let i := ginfo p; ⟨a.scope, a.ok && i.ok, a.bgps ++ i.bgps⟩) PatInfo.empty

def occurs (v : String) (l : List String) : Bool := l.contains v

def BuiltInCall.facts (b : BuiltInCall) : ExprFacts GroupGraphPattern := (biE (fun _ => "") b).facts
def FunctionCall.facts (c : FunctionCall) : ExprFacts GroupGraphPattern := (fcE (fun _ => "") c).facts
def BrackettedExpression.facts (e : BrackettedExpression) : ExprFacts GroupGraphPattern :=
  (brE (fun _ => "") e).facts

/-- State while scanning the items of a SELECT clause. -/
structure SelState where
  used : List String
  assigned : List String
  ok : Bool
  vars : List String
  pats : List GroupGraphPattern

/-- [9] SelectClause: "Variables introduced by AS in a SELECT clause must not already be in-scope"
(18.2.1: "nor used in another select expression earlier in the clause"; 16.1.2: "may not be
assigned again in the same SELECT clause"), and `SELECT *` is "only permitted when the query does
not have a GROUP BY clause" (16.1.1).  Aggregates are allowed in the expressions but not nested. -/
def selectClauseInfo (inScope : List String) (groupPresent : Bool) (sel : SelectClause) :
    SelState :=
  match sel with
  | .mk _ .star => ⟨[], [], !groupPresent, inScope, []⟩
  | .mk _ (.items ⟨h, tl⟩) =>
      (h :: tl).foldl (fun st it =>
        match it with
        | .var v => { st with vars := st.vars ++ [v.name] }
        | .expr e v =>
            let fa := e.facts
            let okv := !(occurs v.name inScope) && !(occurs v.name st.used) && !(occurs v.name st.assigned)
            ⟨st.used ++ fa.vars, st.assigned ++ [v.name], st.ok && okv && !fa.nestedAgg,
              st.vars ++ [v.name], st.pats ++ fa.patterns⟩) ⟨[], [], true, [], []⟩

/-- [18] SolutionModifier: "Aggregate functions may only be used in SELECT, HAVING and ORDER BY
clauses" (so not in GROUP BY), not nested in aggregates (errata-query-5). -/
def modsFacts (inScope : List String) (m : SolutionModifier) : Bool × List GroupGraphPattern :=
  match m with
  | .mk g h o _ =>
    let gf : List (ExprFacts GroupGraphPattern × Bool) :=
      match g with
      | none => []
      | some (.mk ⟨c0, cs⟩) =>
          (c0 :: cs).map (fun c =>
            match c with
            | .builtInCall b => (b.facts, true)
            | .functionCall f => (f.facts, true)
            | .expr e none => (e.facts, true)
            | .expr e (some v) => (e.facts, !(occurs v.name inScope))
            | .var _ => (ExprFacts.empty, true))
    let hf : List (ExprFacts GroupGraphPattern) :=
      match h with
      | none => []
      | some (.mk ⟨c0, cs⟩) => (c0 :: cs).map (fun c => match c with | .mk k => k.facts)
    let of_ : List (ExprFacts GroupGraphPattern) :=
      match o with
      | none => []
      | some (.mk ⟨c0, cs⟩) =>
          (c0 :: cs).map (fun c =>
            match c with
            | .asc e => e.facts
            | .desc e => e.facts
            | .constraint k => k.facts
            | .var _ => ExprFacts.empty)
    let ok := gf.all (fun p => !p.1.hasAgg && p.2) && hf.all (fun x => !x.nestedAgg) &&
      of_.all (fun x => !x.nestedAgg)
    (ok, gf.flatMap (·.1.patterns) ++ hf.flatMap (·.patterns) ++ of_.flatMap (·.patterns))

/-- Select clause and modifiers together. -/
def selectModsInfo (ginfo : GroupGraphPattern → PatInfo) (inScope : List String)
    (sel : SelectClause) (m : SolutionModifier) : PatInfo :=
  let groupPresent := match m with | .mk g _ _ _ => g.isSome
  let st := selectClauseInfo inScope groupPresent sel
  let mf := modsFacts inScope m
  let ex := existsInfos (st.pats ++ mf.2) ginfo
  ⟨st.vars, st.ok && mf.1 && ex.ok, ex.bgps⟩

mutual
/-- [53] GroupGraphPattern: scope and notes of 19.8 (fuel-bounded recursion). -/
def ggpInfo : Nat → GroupGraphPattern → PatInfo
  | 0, _ => PatInfo.bad
  | f + 1, .subSelect s => ssInfo f s
  | f + 1, .patterns (.mk first rest) =>
      let tb0 := match first with | none => [] | some tb => lTB synFuel tb
      let s0 : GroupState := ⟨nodeVars tb0, nodeVars tb0, true, [], if first.isSome then some (nodeLabels tb0) else none⟩
      let s := rest.foldl (fun st it => itemStep f st it) s0
      ⟨s.scope, s.ok, s.closed⟩
/-- One element of [54]. -/
def itemStep : Nat → GroupState → GGPItem → GroupState
  | 0, st, _ => { st with ok := false }
  | f + 1, st, .mk g _ tb =>
      let st1 : GroupState :=
        match g with
        | .groupOrUnion (.mk first rest) =>
            let is := (first :: rest).map (ggpInfo f)
            ⟨st.scope ++ is.flatMap (·.scope), [], st.ok && is.all (·.ok), st.closed ++ is.flatMap (·.bgps), none⟩
        | .optional (.mk p) =>
            let i := ggpInfo f p
            ⟨st.scope ++ i.scope, [], st.ok && i.ok, st.closed ++ i.bgps, none⟩
        | .minus (.mk p) =>
            let i := ggpInfo f p
            ⟨st.scope, [], st.ok && i.ok, st.closed ++ i.bgps, none⟩
        | .graph (.mk n p) =>
            let i := ggpInfo f p
            let nv := match n with | .var v => [v.name] | .iri _ => []
            ⟨st.scope ++ nv ++ i.scope, [], st.ok && i.ok, st.closed ++ i.bgps, none⟩
        | .service (.mk _ n p) =>
            let i := ggpInfo f p
            let nv := match n with | .var v => [v.name] | .iri _ => []
            ⟨st.scope ++ nv ++ i.scope, [], st.ok && i.ok, st.closed ++ i.bgps, none⟩
        | .filter (.mk c) =>
            let fa := c.facts
            let ex := existsInfos fa.patterns (ggpInfo f)
            ⟨st.scope, [], st.ok && !fa.hasAgg && ex.ok, st.bgps ++ ex.bgps, st.cur⟩
        | .bind (.mk e v) =>
            let fa := e.facts
            let ex := existsInfos fa.patterns (ggpInfo f)
            -- "must not be already in-use within the immediately preceding TriplesBlock" and
            -- 18.2.1 "not in-scope from the preceeding elements"
            let fresh := !(occurs v.name st.lastTB) && !(occurs v.name st.scope)
            ⟨st.scope ++ [v.name], [], st.ok && fresh && !fa.hasAgg && ex.ok, st.closed ++ ex.bgps, none⟩
        | .inlineData (.mk d) =>
            ⟨st.scope ++ d.vars, [], st.ok && d.arityOk, st.closed, none⟩
      match tb with
      | none => st1
      | some t =>
          let ns := lTB synFuel t
          ⟨st1.scope ++ nodeVars ns, nodeVars ns, st1.ok, st1.bgps, some (st1.cur.getD [] ++ nodeLabels ns)⟩
/-- [8] SubSelect: the projection hides variables; SELECT-AS conditions. -/
def ssInfo : Nat → SubSelect → PatInfo
  | 0, _ => PatInfo.bad
  | f + 1, .mk sel (.mk _ g) m vals =>
      let i := ggpInfo f g
      let r := selectModsInfo (ggpInfo f) i.scope sel m
      ⟨r.scope, i.ok && r.ok && vals.data.all DataBlock.arityOk, i.bgps ++ r.bgps⟩
end

/-! ## Whole queries and update requests -/

/-- Pairwise disjoint label sets: "The same blank node label can not be used in two basic graph
patterns in a SPARQL Query". -/
def labelsDisjoint : List (List String) → Bool
  | [] => true
  | a :: r => r.all (fun b => a.all (fun x => !(b.contains x))) && labelsDisjoint r

/-- 19.5: "A prefix declared with the PREFIX keyword may not be re-declared in the same query" and
"Base IRIs declared with the BASE keyword must be absolute IRIs" (`isAbs`, a parameter, is applied
to the text between the angle brackets). -/
def Prologue.wf (isAbs : String → Bool) (p : Prologue) : Bool :=
  let prefixes := p.decls.filterMap (fun d => match d with | .prefix x => some x.ns.text | .base _ => none)
  let bases := p.decls.filterMap (fun d => match d with
    | .base b => some (String.ofList ((b.iri.text.toList.drop 1).take (b.iri.text.length - 2)))
    | .prefix _ => none)
  (prefixes.all (fun x => (prefixes.filter (· == x)).length == 1)) && bases.all isAbs &&
  p.decls.all (fun d => match d with | .base b => b.iri.wf | .prefix x => x.iri.wf && x.ns.wf)

/-- Notes of 19.8 for the clauses of a non-SELECT query form. -/
def modsInfo (ginfo : GroupGraphPattern → PatInfo) (inScope : List String) (m : SolutionModifier) : PatInfo :=
  let mf := modsFacts inScope m
  let ex := existsInfos mf.2 ginfo
  ⟨[], mf.1 && ex.ok, ex.bgps⟩

def WhereClause.info (w : WhereClause) : PatInfo := match w with | .mk _ g => ggpInfo synFuel g

/-- The notes of 19.5, 19.6 and 19.8 and the restrictions of 15.1 and 16.1 for a query. -/
def Query.wf (isAbs : String → Bool) (q : Query) : Bool :=
  let ginfo := ggpInfo synFuel
  let body : PatInfo :=
    match q.body with
    | .select (.mk sel _ w m) =>
        let i := w.info
        let r := selectModsInfo ginfo i.scope sel m
        ⟨r.scope, i.ok && r.ok, i.bgps ++ r.bgps⟩
    | .construct (.template _ _ w m) =>
        let i := w.info
        let r := modsInfo ginfo i.scope m
        ⟨[], i.ok && r.ok, i.bgps ++ r.bgps⟩
    | .construct (.short _ _ m) =>
        let r := modsInfo ginfo [] m
        ⟨[], r.ok, r.bgps⟩
    | .describe (.mk _ _ w m) =>
        let i := match w with | none => PatInfo.empty | some w => w.info
        let r := modsInfo ginfo i.scope m
        ⟨[], i.ok && r.ok, i.bgps ++ r.bgps⟩
    | .ask (.mk _ w m) =>
        let i := w.info
        let r := modsInfo ginfo i.scope m
        -- 15.1 "An ASK query does not include ORDER BY, LIMIT or OFFSET."
        let noMods := match m with | .mk _ _ o lo => o.isNone && lo.isNone
        ⟨[], i.ok && r.ok && noMods, i.bgps ++ r.bgps⟩
  q.prologue.wf isAbs && body.ok && labelsDisjoint body.bgps &&
    (match q.values.data with | none => true | some d => d.arityOk)

/-- The operations of an update request with the prologue in front of each. -/
def updateOps : Nat → Update → List Prologue × List Update1
  | 0, _ => ([], [])
  | _ + 1, .mk p none => ([p], [])
  | f + 1, .mk p (some (.mk u next)) =>
      match next with
      | none => ([p], [u])
      | some n => let r := updateOps f n; (p :: r.1, u :: r.2)

def quadsNodes (q : Quads) : List TNode :=
  let res : Iri → String := fun _ => ""
  let tt (n : Nat) (o : Option TriplesTemplate) : List TTriple × Nat :=
    match o with | none => ([], n) | some t => ttX res synFuel n t
  let a := tt 0 q.first
  let r := q.rest.foldl (fun (acc : List TNode × Nat) (t : QuadsTail) =>
    let gn : List TNode := match t.quads.graph with | .var v => [.var v.name] | .iri _ => []
    let b := tt acc.2 t.quads.triples
    let c := tt b.2 t.triples
    (acc.1 ++ gn ++ tplNodes b.1 ++ tplNodes c.1, c.2)) (tplNodes a.1, a.2)
  r.1

/-- "Blank node syntax is not allowed in DELETE WHERE, the DeleteClause for DELETE, nor in DELETE DATA"
and "QuadData ... must not allow variables" (19.8, 19.6). -/
def noBlank (q : Quads) : Bool := (nodeLabels (quadsNodes q)).isEmpty
def noVars (q : Quads) : Bool := (nodeVars (quadsNodes q)).isEmpty

/-- Labels of the blank nodes of a WHERE clause (all its BGPs). -/
def Update1.whereInfo : Update1 → Option PatInfo
  | .modify m => some (ggpInfo synFuel m.where_)
  | _ => none

def Update1.wf : Update1 → Bool
  | .insertData d => noVars d.data.quads
  | .deleteData d => noVars d.data.quads && noBlank d.data.quads
  | .deleteWhere d => noBlank d.pattern.quads
  | .modify m =>
      (match m.clauses with
       | .deleteFirst d _ => noBlank d.pattern.quads
       | .insertOnly _ => true) && (ggpInfo synFuel m.where_).ok
  | _ => true

/-- Blank node labels of an INSERT DATA operation. -/
def Update1.insertLabels : Update1 → Option (List String)
  | .insertData d => some (nodeLabels (quadsNodes d.data.quads))
  | _ => none

/-- 19.6: "The same blank node label can not be used in: two basic graph patterns in a SPARQL Query;
two WHERE clauses within a single SPARQL Update request; two INSERT DATA operations within a single
SPARQL Update request." -/
def UpdateUnit.wf (isAbs : String → Bool) (u : UpdateUnit) : Bool :=
  let r := updateOps synFuel u.update
  let whereLabels : List (List String) :=
    r.2.filterMap (fun o => (o.whereInfo).map (fun i => i.bgps.flatten))
  r.1.all (Prologue.wf isAbs) && r.2.all Update1.wf &&
  (r.2.filterMap Update1.whereInfo).all (·.ok) &&
  (r.2.filterMap Update1.whereInfo).all (fun i => labelsDisjoint i.bgps) &&
  labelsDisjoint whereLabels && labelsDisjoint (r.2.filterMap Update1.insertLabels)

end Owl2Verify.SemWeb.Full.SparqlExpressions
