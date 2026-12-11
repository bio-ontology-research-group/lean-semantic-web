import Owl2Verify.SemWeb.Full.WebAnnotation.Check1
/-!
# Validity of an annotation: the interpreter

`walk` runs the clauses of `Check1` over a `View` of the resources. `jsonView` exposes the JSON
shape (attributes are computed through the context, exactly as `toGraph` does); `graphView g`
exposes the RDF graph. `checkJson` and `checkGraph` are the two decidable validity checks.
-/
namespace Owl2Verify.SemWeb.Full.WebAnnotation

/-- A value of a resource: another resource (reference or description) or a literal. -/
inductive Val (N : Type) where
  | kid (n : N)
  | lit (lex dt : String) (lang : Option String)

/-- What the checker needs to know about a resource of type `N`. -/
structure View (N : Type) where
  /-- The IRIs identifying the resource (JSON: values of `id`; RDF: the IRI of an IRI node). -/
  ids : N → List String
  /-- Asserted types (expanded IRIs). -/
  types : N → List String
  /-- Attributes other than `id`, `type`, `@context`: predicate IRI and value; list-valued
  `as:items` are expanded to their members. -/
  attrs : N → List (String × Val N)
  /-- Nothing is known about the resource except its IRI. -/
  bare : N → Bool

def kidsOf {N : Type} (a : List (String × Val N)) (p : String) : List N :=
  a.filterMap (fun x => if x.1 == p then (match x.2 with | .kid n => some n | _ => none) else none)

def litsOf {N : Type} (a : List (String × Val N)) (p : String) : List (String × String × Option String) :=
  a.filterMap (fun x => if x.1 == p then (match x.2 with | .lit l d g => some (l, d, g) | _ => none) else none)

def countOf {N : Type} (a : List (String × Val N)) (p : String) : Nat :=
  (a.filter (fun x => x.1 == p)).length

/-! ### JSON view -/

/-- Attributes of a JSON object through the context (the same conversion as `toGraph`). -/
def jsonAttrs : Json → List (String × Val Json)
  | .obj kvs => kvs.flatMap (fun kv =>
      if kv.1 == "@context" || kv.1 == "id" || kv.1 == "type" then [] else
      match keyPred kv.1 with
      | none => []
      | some pr =>
        let e := ctxLookup kv.1
        (flat kv.2).filterMap (fun x => match x with
          | .obj _ => some (pr, Val.kid x)
          | .arr _ => none
          | x => match valueTerm e x with
              | some (.iri s) => some (pr, Val.kid (Json.str s))
              | some (.lit l d g) => some (pr, Val.lit l d g)
              | _ => none))
  | _ => []

/-- The view of the JSON shape. -/
def jsonView : View Json where
  ids := fun j => match j with
    | .str s => [expandIri s]
    | .obj _ => (j.vals "id").map (fun v => match v with | .str s => expandIri s | _ => "")
    | _ => []
  types := fun j => (j.strs "type").map typeIri
  attrs := jsonAttrs
  bare := fun j => match j with
    | .str _ => true
    | .obj kvs => kvs.all (fun kv => kv.1 == "id" || kv.1 == "@context")
    | _ => false

/-! ### RDF view -/

/-- The attributes of an RDF node (everything but `rdf:type`; `as:items` lists expanded). -/
def graphAttrs (g : Graph) (n : Term) : List (String × Val Term) :=
  (g.filter (fun t => t.s == n && t.p != rdfType)).flatMap (fun t =>
    match t.o with
    | .lit l d g' => [(t.p, Val.lit l d g')]
    | o => if t.p == pItems then (g.listMembers 64 o).map (fun m => (t.p, Val.kid m))
           else [(t.p, Val.kid o)])

/-- The view of an RDF graph. -/
def graphView (g : Graph) : View Term where
  ids := fun n => match n with | .iri s => [s] | _ => []
  types := fun n => (g.types n).eraseDups
  attrs := graphAttrs g
  bare := fun n => !(g.any (fun t => t.s == n))

/-! ### The interpreter -/

/-- Roles of a resource reached in context `c`, with the given asserted types and attributes. -/
def rolesOf {N : Type} (c : Ctx) (ts : List String) (a : List (String × Val N)) : List Role :=
  let cls : List Role := ts.filterMap classRole
  let desc : List Role := if cls.any (fun r => r ∈ [.textual, .choice, .specific, .composite, .list, .independents])
      then []
      else if countOf a rdfValue > 0 then [.textual]
      else if countOf a pHasSource > 0 then [.specific]
      else [.ext]
  match c with
  | .annotation => .annotation :: cls
  | .body | .choiceItem => .body :: (cls ++ desc)
  | .target => .target :: (cls ++ desc)
  | .source => (cls ++ desc)
  | .agent => .agent :: cls
  | .audience => .audience :: cls
  | .selOrState => cls
  | .style => .style :: cls
  | .page => .page :: cls
  | .collection => .collection :: cls
  | .plain => cls

/-- Page facts: the total number of annotations of the collection, when known. -/
abbrev PageTotal := Option Nat

/-- The natural number of a literal, if it is one. -/
def natOfLit (lex : String) : Option Nat :=
  if isNonNegInteger lex then some (takeDigits (lex.toList.filter Char.isDigit)).1 else none

def issue (sev : Sev) (sec : String) (r : Role) (what : String) : Issue := ⟨sev, sec, r.name, what⟩

/-- Local name for codes. -/
def localName (p : String) : String :=
  String.ofList ((p.toList.reverse.takeWhile (fun c => c != '#' && c != '/')).reverse)

/-- Cardinality clauses that apply to a resource. -/
def rowIssues {N : Type} (V : View N) (n : N) (rs : List Role) (a : List (String × Val N)) : List Issue :=
  rows.flatMap (fun row =>
    match rs.find? (fun r => r ∈ row.roles) with
    | none => []
    | some r =>
      if row.desc && V.bare n then [] else
      let cnt := if row.pred == pId then (V.ids n).length else countOf a row.pred
      (if cnt < row.min then [issue row.minSev row.sec r (localName row.pred ++ ":min")] else []) ++
      (match row.max with
       | some m => if cnt > m then [issue row.maxSev row.sec r (localName row.pred ++ ":max")] else []
       | none => []))

/-- Typing clauses and the other clauses that are not plain cardinalities. -/
def extraIssues {N : Type} (V : View N) (P : Params) (c : Ctx) (n : N) (rs : List Role)
    (a : List (String × Val N)) (pt : PageTotal) : List Issue :=
  let ts := V.types n
  let bare := V.bare n
  -- exactly one type, and it is the class itself
  let exact := exactTypeRoles.flatMap (fun e =>
    if rs.contains e.1 then (if ts.length == 1 then [] else [issue .must e.2.2 e.1 "type:exactly-one"]) else [])
  -- the class that must be asserted, by how the resource was reached
  let needType :=
    (if c == .annotation && !ts.contains cAnnotation then [issue .must "3.1" .annotation "type:Annotation"] else []) ++
    (if c == .collection && !ts.contains cCollection then [issue .must "5.1" .collection "type:AnnotationCollection"] else []) ++
    (if c == .page && !ts.contains cPage then [issue .must "5.2" .page "type:AnnotationPage"] else []) ++
    (if rs.contains .textual && !ts.contains cTextualBody then [issue .should "3.2.4" .textual "type:TextualBody"] else []) ++
    (if rs.contains .specific && !ts.contains cSpecific then [issue .should "4" .specific "type:SpecificResource"] else [])
  -- agents and audiences: types
  let agentTy :=
    if rs.contains .agent && !bare && !(ts.any (fun t => agentClasses.contains t))
    then [issue .should "3.3.2" .agent "type:Person|Organization|Software"] else []
  let audTy :=
    if rs.contains .audience && !bare then
      (if ts.isEmpty then [issue .should "3.3.3" .audience "type:min"] else
       if ts.all (fun t => hasPrefix (schemaorg "") t) then [] else [issue .should "3.3.3" .audience "type:schema.org"])
    else []
  -- stylesheets: "MAY have a type and if included the value MUST be CssStylesheet"
  let styleTy :=
    if rs.contains .style && !(ts.all (fun t => t == cCssStyle)) then [issue .must "4.4" .style "type:CssStylesheet"] else []
  -- literal clauses
  let lits := litRules.flatMap (fun lr =>
    (litsOf a lr.1).flatMap (fun l =>
      if litOk P lr.2.1 l.1 l.2.1 l.2.2 then [] else [⟨lr.2.2.1, lr.2.2.2, "literal", localName lr.1 ++ ":lexical-or-datatype"⟩]))
  -- values of relationships must not be literals, values of properties not resources
  let relLit := relationshipPreds.flatMap (fun p =>
    if (litsOf a p).isEmpty then [] else [⟨.must, "1.4", "Relationship", localName p ++ ":literal-value"⟩])
  let propKid := propertyPreds.flatMap (fun p =>
    if (kidsOf a p).isEmpty || bare then [] else [⟨.must, "1.4", "Property", localName p ++ ":object-value"⟩])
  -- IRI-valued relationships
  let iriVal := iriValuedPreds.flatMap (fun q =>
    (kidsOf a q.1).flatMap (fun k => (V.ids k).flatMap (fun i =>
      if P.isIri i then [] else [⟨.must, q.2, "Relationship", localName q.1 ++ ":not-IRI"⟩])))
  -- bodyValue excludes body
  let bv :=
    if rs.contains .annotation && countOf a pBodyValue > 0 && countOf a pHasBody > 0
    then [issue .must "3.2.5" .annotation "bodyValue-excludes-body"] else []
  -- text direction values
  let td := (kidsOf a pTextDirection).flatMap (fun k => (V.ids k).flatMap (fun i =>
    if directions.contains i then [] else [⟨.must, "3.2.1", "Relationship", "textDirection:value"⟩]))
  -- SVG value
  let svg := if rs.contains .svgSel then
      (litsOf a rdfValue).flatMap (fun l => if P.wellFormedSvg l.1 then [] else [issue .must "4.2.7" .svgSel "value:not-well-formed-SVG"])
    else []
  -- identifiers are IRIs
  let idIri := (V.ids n).flatMap (fun i => if P.isIri i then [] else [⟨.must, "1.4", "Resource", "id:not-IRI"⟩])
  -- Time State: sourceDate excludes Start/End; Start and End come together
  let ts_ :=
    if rs.contains .timeState then
      (if countOf a pSourceDate > 0 && (countOf a pSourceDateStart > 0 || countOf a pSourceDateEnd > 0)
       then [issue .must "4.3.1" .timeState "sourceDate-excludes-interval"] else []) ++
      (if (countOf a pSourceDateStart > 0) != (countOf a pSourceDateEnd > 0)
       then [issue .must "4.3.1" .timeState "sourceDateStart-iff-sourceDateEnd"] else [])
    else []
  -- Range Selector: both selectors SHOULD be of the same class
  let rng :=
    if rs.contains .rangeSel then
      (match kidsOf a pHasStart, kidsOf a pHasEnd with
       | s :: _, e :: _ =>
         let st := (V.types s).eraseDups
         let et := (V.types e).eraseDups
         if st.all (fun x => et.contains x) && et.all (fun x => st.contains x) then []
         else [issue .should "4.2.8" .rangeSel "start-end-same-class"]
       | _, _ => [])
    else []
  -- Collection: first / last depend on total
  let coll :=
    if rs.contains .collection then
      match (litsOf a pTotalItems).filterMap (fun l => natOfLit l.1) with
      | t :: _ =>
        if t > 0 then
          (if countOf a pFirst != 1 then [issue .must "5.1" .collection "first:exactly-one-when-total>0"] else []) ++
          (if countOf a pLast == 0 then [issue .should "5.1" .collection "last:missing-when-total>0"] else [])
        else []
      | [] => []
    else []
  -- Page: next / prev depend on the position of the page
  let pg :=
    if rs.contains .page then
      let si := ((litsOf a pStartIndex).filterMap (fun l => natOfLit l.1)).head?
      let items := countOf a pItems
      let total : Option Nat := match pt with
        | some t => some t
        | none => ((kidsOf a pPartOf).filterMap (fun k =>
            ((litsOf (V.attrs k) pTotalItems).filterMap (fun l => natOfLit l.1)).head?)).head?
      let isFirst := si == some 0
      let isLast := match si, total with
        | some s, some t => decide (t ≤ s + items)
        | _, _ => countOf a pNext == 0
      (if !isLast && countOf a pNext == 0 then [issue .must "5.2" .page "next:missing-when-not-last"] else []) ++
      (if !isFirst && countOf a pPrev == 0 && si.isSome then [issue .should "5.2" .page "prev:missing-when-not-first"] else [])
    else []
  exact ++ needType ++ agentTy ++ audTy ++ styleTy ++ lits ++ relLit ++ propKid ++ iriVal ++ bv ++ td ++ svg ++ idIri ++ ts_ ++ rng ++ coll ++ pg

/-- Context of the children reached through predicate `p` from a resource with roles `rs`. -/
def childCtx (rs : List Role) (p : String) : Option Ctx :=
  let isDesc := rs.any (fun r => r ∈ [.body, .target, .ext, .textual, .choice, .specific, .composite, .list, .independents])
  if rs.contains .annotation && p == pHasBody then some .body
  else if rs.contains .annotation && p == pHasTarget then some .target
  else if rs.contains .annotation && (p == pCreator || p == pGenerator) then some .agent
  else if rs.contains .annotation && p == pAudience then some .audience
  else if rs.contains .annotation && p == pStyledBy then some .style
  else if isDesc && p == pCreator then some .agent
  else if isDesc && p == pHasSource then some .source
  else if isDesc && (p == pHasSelector || p == pHasState) then some .selOrState
  else if isDesc && p == pItems then some .choiceItem
  else if rs.any (fun r => r ∈ [.fragSel, .cssSel, .xpathSel, .tqSel, .tpSel, .dpSel, .svgSel, .rangeSel, .timeState, .httpState])
       && (p == pHasStart || p == pHasEnd || p == pRefinedBy) then some .selOrState
  else if rs.contains .collection && p == pFirst then some .page
  else if rs.contains .page && p == pItems then some .annotation
  else none

/-- Walk a resource: its own issues, then those of the resources below it. -/
def walk {N : Type} (V : View N) (P : Params) : Nat → Ctx → PageTotal → N → List Issue
  | 0, _, _, _ => []
  | f + 1, c, pt, n =>
    let ts := V.types n
    let a := V.attrs n
    let rs := rolesOf c ts a
    let own := if V.bare n && (c == .page || c == .collection || c == .plain || c == .selOrState)
      then (V.ids n).flatMap (fun i => if P.isIri i then [] else [⟨.must, "1.4", "Resource", "id:not-IRI"⟩])
      else rowIssues V n rs a ++ extraIssues V P c n rs a pt
    let total := ((litsOf a pTotalItems).filterMap (fun l => natOfLit l.1)).head?
    let below := a.flatMap (fun x =>
      match x.2 with
      | .kid k =>
        match childCtx rs x.1 with
        | some cc => walk V P f cc (if rs.contains .collection then total else pt) k
        | none => []
      | _ => [])
    own ++ below

/-- Depth bound of the walk (modelling note). -/
def walkFuel : Nat := 24

end Owl2Verify.SemWeb.Full.WebAnnotation
