import Owl2Verify.SemWeb.Full.Rml.Syntax

/-!
  Owl2Verify.SemWeb.Full.Rml.Eval

  Part 3: the mapping process.
  * RML-Core §7 expression evaluation (constant, reference, template values), §8.4 term types
    and their defaults, §12.2 term generation rules, §8.5 / §8.6 Cartesian products with
    language and datatype maps, §11 natural and datatype-override literals, §4.3 data errors;
  * RML-Core §9 joins and §12.1 the generated triples of a triples map (one logical iteration at
    a time, including the referencing-object-map part for that child iteration), §10 graph maps;
  * RML-FNML §3–§4: function-valued expression maps, function executions, inputs, return maps
    and conditions (§4.2.1), multi-value processing (§6.3);
  * RML-CC §5–§6: gather maps (append / Cartesian product strategies, empty collections), as
    collection records that `Output.lean` merges and renders;
  * RML-star §4–§5: star maps (quoted triples of the quoted triples map for the same logical
    iteration, or for joined iterations).

  All functions are total.  Nesting of term maps (language / datatype / condition / function /
  gather / star maps inside term maps) is bounded by a FUEL argument; with fuel 0 nothing is
  generated.  The examples use fuel 12, far above the nesting depth of any example.

  Fresh blank nodes (Core §8.4.2 "generate a random value", CC §6.2 "a new blank node") are
  modelled deterministically: their identifiers are built from the triples map name, the index
  of the logical iteration and the position of the term map, which makes them unique per term
  map and iteration (modelling choice; Core §12 allows renaming blank nodes anyway).
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-- RML-Core §4.3 data errors, plus errors in evaluating expressions that the processor reports
    in the same channel. -/
inductive DataError where
  /-- §4.3 (1) "A term map with term type rml:IRI results in the generation of an invalid IRI"
      (§12.2 step 2.4); likewise for URIs (§12.2 step 3.4). -/
  | invalidIRI (s : String)
  | invalidURI (s : String)
  /-- §4.3 (2) "produces an ill-typed literal" (§11.2). -/
  | illTyped (lex dt : String)
  /-- §12.2 step 5 "If the result is a valid language tag ... Otherwise, raise a data error." -/
  | invalidLanguageTag (s : String)
  /-- A reference expression that is not valid for the reference formulation (§7.1.2 MUST). -/
  | invalidReference (r : String)
  /-- A template that is not a valid string template (§7.1.3 MUST). -/
  | invalidTemplate (t : String)
  /-- A datatype map generated a term that is not an IRI (§8.6 "MUST generate a list of IRI
      values"). -/
  | datatypeNotIRI
  /-- A referenced triples map (parent / quoted) does not exist. -/
  | unknownTriplesMap (n : String)
  /-- A graph map generated a literal. -/
  | invalidGraphName
  deriving DecidableEq, Repr

/-- Where a term map occurs (RML-Core §8). -/
inductive Position where
  | subject | predicate | object | graph | datatype | language | value
  deriving DecidableEq, Repr

/-- RML-Core §4.1.1 "If no specific base IRI is provided ... the default base IRI to be used by
    the RML Processor MUST be http://example.org/." -/
def defaultBaseIRI : String := "http://example.org/"

/-- RML-Core §4.1.1 base IRI of a triples map: its own `rml:baseIRI`, else the execution
    environment's, else the default. -/
def baseOf {I V : Type} (env : Env I V) (tm : TriplesMap) : String :=
  match tm.baseIRI with
  | some b => b
  | none => env.baseIRI.getD defaultBaseIRI

/-- §4.1.1 "The base IRI MUST be a valid IRI." -/
def baseIRIMust (S : SyntaxEnv) (b : String) : Bool := S.isIRI b
/-- §4.1.1 "It SHOULD NOT contain question mark ("?") or hash ("#") characters and SHOULD end in
    a slash ("/") character." -/
def baseIRIShould (b : String) : Bool :=
  !b.toList.contains '?' && !b.toList.contains '#' && strEndsWith b "/"

/-- §4.1.1 note: the four conditions under which concatenation and RFC 3986 relative
    resolution agree (the equivalence itself is not proved, see the coverage file). -/
def concatEqualsResolution (b rel : String) : Bool :=
  baseIRIShould b && !strStartsWith rel "/" &&
  !(splitChar '/' rel.toList).any (fun seg => seg == ['.'] || seg == ['.', '.'])

/-! ## Term types (RML-Core §8.4) -/

def TermMap.isReferenceValued (tm : TermMap) : Bool :=
  match tm.expr with | .reference _ => true | _ => false
def TermMap.isTemplateValued (tm : TermMap) : Bool :=
  match tm.expr with | .template _ => true | _ => false
def TermMap.isConstantValued (tm : TermMap) : Bool :=
  match tm.expr with | .constant _ => true | _ => false
/-- FNML §3 "An expression map that specifies rml:functionExecution is termed a Function-valued
    Expression Map". -/
def TermMap.isFunctionValued (tm : TermMap) : Bool :=
  match tm.expr with | .function .. => true | _ => false
def TermMap.hasExpression (tm : TermMap) : Bool :=
  match tm.expr with | .none => false | _ => true
def TermMap.isStarMap (tm : TermMap) : Bool :=
  match tm.expr with | .quoted .. => true | _ => false

/-- RML-Core §8.4.1 default term types, extended by FNML §3.1:
    "rml:IRI, if it is a subject map, predicate map or graph map;
     rml:Literal, if it is an object map and at least one of the following conditions is true
     (rml:IRI, otherwise): It is a reference-valued term map. It has a rml:languageMap property
     ... It has a rml:datatypeMap property"; FNML: "rml:Literal, if it is an object map and it is
     a Function-valued Expression Map".  Language maps and plain expression maps (child, parent,
    condition, input value maps; position `value`/`language`) yield values, read as literals. -/
def defaultTermType (pos : Position) (tm : TermMap) : TermType :=
  match pos with
  | .object =>
    if tm.isReferenceValued || tm.languageMap.isSome || tm.datatypeMap.isSome ||
       tm.isFunctionValued then .literal else .iri
  | .language => .literal
  | .value => .literal
  | _ => .iri

/-- §8.4 "If the term map has an optional rml:termType property, then its term type is the value
    of that property"; otherwise the default. -/
def termTypeOf (pos : Position) (tm : TermMap) : TermType :=
  tm.termType.getD (defaultTermType pos tm)

/-- §8.4 allowed explicit term types per position: "subject map: rml:IRI, rml:URI or
    rml:BlankNode; predicate map: rml:IRI, rml:URI; object map: rml:IRI, rml:URI, rml:BlankNode,
    or rml:Literal; graph map: rml:IRI, rml:URI".  `rml:UnsafeIRI` / `rml:UnsafeURI` are admitted
    wherever `rml:IRI` / `rml:URI` are (§8.3.1 note; Observation 8). -/
def allowedTermType (pos : Position) (tt : TermType) : Bool :=
  match pos, tt with
  | .subject, .iri | .subject, .uri | .subject, .unsafeIri | .subject, .unsafeUri
  | .subject, .blankNode => true
  | .predicate, .iri | .predicate, .uri | .predicate, .unsafeIri | .predicate, .unsafeUri => true
  | .object, _ => true
  | .graph, .iri | .graph, .uri | .graph, .unsafeIri | .graph, .unsafeUri => true
  | .datatype, .iri | .datatype, .uri | .datatype, .unsafeIri | .datatype, .unsafeUri => true
  | .language, _ => true
  | .value, _ => true
  | _, _ => false

/-- §8.3.1 reference value transforming function of a template-valued term map: IRI-safe for
    `rml:IRI`, URI-safe for `rml:URI`, none otherwise ("If IRIs need to be generated without
    percent-encoding, then the term map MUST use rml:UnsafeIRI"). -/
def transformFor (tt : TermType) : String → String :=
  match tt with
  | .iri => iriSafe
  | .uri => uriSafe
  | _ => id

/-! ## Evaluation context -/

/-- What a term map evaluation needs from its triples map: the reference formulation, the base
    IRI, the `rml:null` strings of the Source (RML-IO §3.2), the triples map name and logical
    iteration index (fresh blank node identifiers). -/
structure Ctx where
  rf : Option RefFormulation
  base : String
  nulls : List String
  tmName : String
  iterIdx : Nat
  /-- position of the term map inside the triples map (for fresh blank node identifiers) -/
  path : String := ""

def ctxOf {I V : Type} (env : Env I V) (t : TriplesMap) (k : Nat) : Ctx :=
  { rf := t.logicalSource.bind (·.referenceFormulation)
    base := baseOf env t
    nulls := (t.logicalSource.map (·.source.nulls)).getD []
    tmName := t.name
    iterIdx := k }

/-- Descend into a sub-position of the current term map. -/
def Ctx.sub (c : Ctx) (s : String) : Ctx := { c with path := c.path ++ s }

/-- Fresh blank node identifier for the current term map, with suffix `pos`. -/
def Ctx.fresh (c : Ctx) (pos : String) : String :=
  c.tmName ++ "." ++ toString c.iterIdx ++ "." ++ c.path ++ pos

/-! ## RML-Core §12.2 term generation rules for one value -/

/-- RML-IO §3.2 NULL values: the data model's own NULL, or a value whose lexical form is listed by
    `rml:null`. -/
def isNullVal {V : Type} (dm : DataModel V) (nulls : List String) (v : V) : Bool :=
  dm.isNull v || nulls.contains (dm.lexical v)

/-- RML-Core §11.2 "A literal is ill-typed in RML if its datatype IRI denotes a validatable RDF
    datatype and its lexical form is not in the lexical space of the RDF datatype". -/
def illTyped (S : SyntaxEnv) (lex dt : String) : Bool := S.validatable dt && !S.inLexicalSpace dt lex

/-- §11.2 datatype-override RDF literal: "a literal whose lexical form is the natural RDF lexical
    form corresponding to v, and whose datatype IRI is dt. If the literal is ill-typed, then a
    data error is raised." -/
def datatypeOverride (S : SyntaxEnv) (lex dt : String) : Except DataError Term :=
  if illTyped S lex dt then .error (.illTyped lex dt) else .ok (.lit lex dt none)

/-- §12.2 step 2 (`rml:IRI`, `rml:UnsafeIRI`):
    "1. Let value be the natural RDF lexical form ... 2. If value is a valid absolute IRI
    [RFC3987], then return an IRI generated from value. 3. Otherwise, prepend value with the base
    IRI. If the result is a valid absolute IRI [RFC3987], then return that IRI. 4. Otherwise,
    raise a data error."  `absOk` is the IRI or URI check (step 3 uses [RFC3986]). -/
def iriRule (absOk : String → Bool) (mkErr : String → DataError) (base lex : String) :
    Except DataError Term :=
  if absOk lex then .ok (.iri lex)
  else if absOk (base ++ lex) then .ok (.iri (base ++ lex))
  else .error (mkErr (base ++ lex))

/-! ## Output records -/

/-- RML-CC collection record produced by a gather map for one logical iteration: the head node,
    whether it is named (CC §3.3), the kind, the members, and a prefix for fresh inner nodes.
    Graph placement is filled in by `genIter`. -/
structure Coll where
  head : Term
  named : Bool
  kind : GatherAs
  members : List Term
  fresh : String
  graphs : List Term := []
  deriving DecidableEq, Repr

/-- The outcome of evaluating a term map on a logical iteration: generated RDF terms, data
    errors raised, and collection records (RML-CC). -/
structure TOut where
  terms : List Term := []
  errs : List DataError := []
  colls : List Coll := []
  deriving Repr

def TOut.append (a b : TOut) : TOut := ⟨a.terms ++ b.terms, a.errs ++ b.errs, a.colls ++ b.colls⟩
def TOut.concat (l : List TOut) : TOut := l.foldr TOut.append {}

/-- Collect `Except` results into a `TOut`. -/
def TOut.ofExcepts (l : List (Except DataError Term)) : TOut :=
  { terms := l.filterMap (fun | .ok t => some t | .error _ => none)
    errs := l.filterMap (fun | .error e => some e | .ok _ => none) }

/-- One generated quad: a triple, the graph it goes to (`rml:defaultGraph` for the default graph,
    Core §10) and the logical targets it is exported to (IO §6). -/
structure Quad where
  t : Triple
  g : Term
  targets : List String
  deriving DecidableEq, Repr

/-- The outcome of applying a triples map to one logical iteration. -/
structure IterOut where
  quads : List Quad := []
  errs : List DataError := []
  colls : List Coll := []
  deriving Repr

def IterOut.append (a b : IterOut) : IterOut := ⟨a.quads ++ b.quads, a.errs ++ b.errs, a.colls ++ b.colls⟩
def IterOut.concat (l : List IterOut) : IterOut := l.foldr IterOut.append {}

def defaultGraphTerm : Term := .iri (rml "defaultGraph")

/-- FNML §4.2.1 condition filter.  "If the condition evaluates to true ... normal evaluation; If
    the condition evaluates to false, evaluates to null, or produces an error, the expression map
    generates no value".  A single condition value governs all values; a multi-valued condition
    with as many values as the expression filters pointwise (FNML §6.4 example); any other shape
    generates nothing (modelling choice, Observation 22). -/
def applyCondition {V : Type} (cs : List (Option Bool)) (vs : List V) : List V :=
  match cs with
  | [b] => if b = some true then vs else []
  | _ =>
    if cs.length = vs.length then
      (vs.zip cs).filterMap (fun p => if p.2 = some true then some p.1 else none)
    else []

/-- The logical iterations of a triples map, indexed (Core §12.1 "iterations"; a triples map
    without logical source has the single iteration `env.noSource`). -/
def itersOf {I V : Type} (env : Env I V) (t : TriplesMap) : List (Nat × I) :=
  match t.logicalSource with
  | none => [(0, env.noSource)]
  | some ls => (env.iterations ls).zipIdx.map (fun p => (p.2, p.1))

/-- Join condition test on values (RML-Core §9.2 "A join condition is satisfied if the result of
    evaluating the child map ... is equal to the result of evaluating the parent map").  Results
    are lists; they are taken to be "equal" when some child value equals some parent value
    (`sameValue`): this is what Examples 4 and 16 require (Observation 3). -/
def joinValuesMatch {V : Type} (dm : DataModel V) (cs ps : List V) : Bool :=
  cs.any (fun c => ps.any (fun p => dm.sameValue c p))

/-- Position code used in fresh blank node identifiers. -/
def sizeOfPos : Position → Nat
  | .subject => 0 | .predicate => 1 | .object => 2 | .graph => 3 | .datatype => 4
  | .language => 5 | .value => 6

section Gen
variable {I V : Type} (env : Env I V) (M : Mapping)

/-- The literal rules of §12.2 step 5 for one value with lexical form `lex` and natural datatype
    `ndt`, given the generated language tags (`langs`) or datatype IRIs (`dts`) when a language
    map or datatype map is declared. -/
def literalRule (lex ndt : String) (langs : Option (List String)) (dts : Option (List Term)) :
    List (Except DataError Term) :=
  match langs with
  | some ls => ls.map fun tag =>
      if env.syn.isLangTag tag then .ok (Term.langStr lex tag) else .error (.invalidLanguageTag tag)
  | none =>
    match dts with
    | some ds => ds.map fun
        | .iri dt => datatypeOverride env.syn lex dt
        | _ => .error .datatypeNotIRI
    | none => [.ok (.lit lex ndt none)]

/-- RML-Core §12.2 "The term generation rules define how a concrete RDF term is generated from
    each value from an expression evaluation result" for term type `tt` (steps 2–5; step 1,
    null values, is applied when the expression is evaluated).  `named` says whether the term
    map has an expression (step 4); `fresh` is the fresh blank node identifier. -/
def termRules (c : Ctx) (tt : TermType) (named : Bool) (fresh : String)
    (langs : Option (List String)) (dts : Option (List Term)) (v : V) :
    List (Except DataError Term) :=
  let lex := env.dm.lexical v
  match tt with
  | .iri | .unsafeIri => [iriRule env.syn.isAbsIRI .invalidIRI c.base lex]
  | .uri | .unsafeUri => [iriRule env.syn.isAbsURI .invalidURI c.base lex]
  | .blankNode => [.ok (.bnode (if named then lex else fresh))]
  | .literal => literalRule env lex (env.dm.datatype v) langs dts

mutual
/-- RML-Core §7.1 expression evaluation result (a naturally ordered list of values) of the
    expression map `tm` on a logical iteration, with the FNML condition applied.  Null values of
    a reference value are kept here (function inputs may test them, FNML §5.2 `rml-fn:isNull`);
    they are dropped by the term generation rules (§12.2 step 1), by join conditions and inside
    templates.  `tt` selects the reference value transforming function of
    templates (§8.3.1). -/
def evalValues : Nat → Ctx → (Nat × I) → TermMap → TermType → Except DataError (List V)
  | 0, _, _, _, _ => .ok []
  | n + 1, c, it, tm, tt =>
    let notNull : V → Bool := fun v => !isNullVal env.dm c.nulls v
    let raw : Except DataError (List V) :=
      match tm.expr with
      | .none => .ok []
      | .quoted .. => .ok []
      -- §7.1.1 "The constant value is a singleton list containing the constant expression."
      | .constant t => .ok [env.dm.ofTerm t]
      -- §7.1.2 "The reference value is the expression evaluation result obtained by evaluating
      -- the reference expression against a given logical iteration."
      | .reference r =>
        match env.eval c.rf it.2 r with
        | none => .error (.invalidReference r)
        | some vs => .ok vs
      -- §7.1.3 template value
      | .template s =>
        match parseTemplate s with
        | none => .error (.invalidTemplate s)
        | some segs =>
          let refs := Seg.refs segs
          let bad := refs.filter (fun r => (env.eval c.rf it.2 r).isNone)
          match bad with
          | r :: _ => .error (.invalidReference r)
          | [] =>
            let refValue : String → List String := fun r =>
              (((env.eval c.rf it.2 r).getD []).filter notNull).map env.dm.lexical
            match templateValue segs refValue (transformFor tt) with
            | none => .ok []
            | some ss => .ok (ss.map env.dm.ofString)
      -- FNML §4.1
      | .function fe ret => .ok (evalFunction n c it fe ret)
    match tm.condition with
    | none => raw
    | some cond =>
      match raw with
      | .error e => .error e
      | .ok vs =>
        let cs : List (Option Bool) :=
          match evalValues n c it cond .literal with
          | .ok bs => bs.map env.dm.asBool
          | .error _ => [none]
        .ok (applyCondition cs vs)

/-- FNML §4.1, §4.3, §4.4, §6.3: execute the function of a function execution.  The function IRI
    comes from the function map (§4.3.2, possibly dynamic); each input binds the IRI generated by
    its parameter map to the values of its input value map; "when an input expression yields
    multiple values ... the function execution is evaluated for each value in sequence" (the
    Cartesian product of the input value lists); the captured output is the one generated by the
    return map, or "the first return value declared in the fno:returns list" (§4.1.1).  A
    failing execution yields no value. -/
def evalFunction : Nat → Ctx → (Nat × I) → FunctionExecution → Option TermMap → List V
  | 0, _, _, _, _ => []
  | n + 1, c, it, .mk _ fm inputs, ret =>
    let iris : TOut → List String := fun o => o.terms.filterMap (fun | .iri s => some s | _ => none)
    let fns := iris (genTerms n (c.sub "f") .predicate it fm)
    let bound : List (List (String × V)) := inputs.map fun
      | .mk pm ivm =>
        match iris (genTerms n (c.sub "p") .predicate it pm) with
        | p :: _ =>
          match evalValues n c it ivm .literal with
          | .ok vs => vs.map (fun v => (p, v))
          | .error _ => []
        | [] => []
    (fns.map fun f =>
      let outName : Option String :=
        match ret with
        | some r => (iris (genTerms n (c.sub "r") .predicate it r)).head?
        | none => ((env.fnDecls f).map (·.returns)).bind List.head?
      ((cartesian bound).map fun args =>
        match env.fnImpl f args, outName with
        | some outs, some o => (outs.filter (·.1 = o)).map (·.2)
        | _, _ => []).flatten).flatten

/-- RML-Core §12.2 "The generated RDF term of a term map for a given logical iteration", with the
    extensions: CC gather maps (`genGather`) and star maps (`genStar`).
    1. constant-valued: the constant value (subject to an FNML condition);
    2. reference-valued, 3. template-valued (and FNML function-valued): the term generation rules
       applied to each value of the expression evaluation result, combined with the values of a
       language map (§8.5, T × L) or datatype map (§8.6, T × D). -/
def genTerms : Nat → Ctx → Position → (Nat × I) → TermMap → TOut
  | 0, _, _, _, _ => {}
  | n + 1, c, pos, it, tm =>
    match tm.gather with
    | some g => genGather n c pos it tm g
    | none =>
    match tm.expr with
    | .quoted q joins => genStar n c it q joins
    | .constant t =>
      match evalValues n c it tm .literal with
      | .ok [] => {}
      | .ok _ => { terms := [t] }
      | .error e => { errs := [e] }
    | _ =>
      let tt := termTypeOf pos tm
      match evalValues n c it tm tt with
      | .error e => { errs := [e] }
      | .ok vs0 =>
        -- §12.2 step 1 "If the value is null, empty or missing, then no RDF term is generated."
        let vs := vs0.filter (fun v => !isNullVal env.dm c.nulls v)
        let langs : Option (List String) :=
          tm.languageMap.map fun l =>
            match evalValues n c it l .literal with
            | .ok ls => (ls.filter (fun v => !isNullVal env.dm c.nulls v)).map env.dm.lexical
            | .error _ => []
        let dtOut : Option TOut := tm.datatypeMap.map (genTerms n (c.sub "d") .datatype it)
        let dts := dtOut.map (·.terms)
        let base : List (Except DataError Term) :=
          if tm.hasExpression then
            (vs.map (termRules env c tt true "" langs dts)).flatten
          else if tt = .blankNode then [.ok (.bnode (c.fresh (toString (sizeOfPos pos))))]
          else []
        let o := TOut.ofExcepts base
        { o with errs := o.errs ++ (dtOut.map (·.errs)).getD [] }

/-- RML-CC §5–§6: a gather map generates collections or containers.
    * members: the terms generated by each term map of `rml:gather` (nested gather maps
      contribute their head nodes; referencing object maps contribute the subjects of the joined
      parent iterations, CC §7.3);
    * `rml:append`: one collection with all members, in declaration order (§5.3.1);
      `rml:cartesianProduct`: one collection per element of the Cartesian product (§5.3.2);
    * empty collections are generated only if `rml:allowEmptyListAndContainer` is true (§5.2.4);
      an empty list is `rdf:nil` (§7.1 "MUST replace each IRI or blank node that is an empty
      list with rdf:nil");
    * the head node is a new blank node unless the gather map has an expression (§6.2); then the
      head is the term generated by that expression, and records with the same head are merged
      later (§6.3, `Output.mergeColls`). -/
def genGather : Nat → Ctx → Position → (Nat × I) → TermMap → Gather → TOut
  | 0, _, _, _, _, _ => {}
  | n + 1, c, pos, it, tm, .mk members kind strat allowEmpty =>
    let outs : List TOut := members.zipIdx.map fun
      | (.termMap m, k) => genTerms n (c.sub ("m" ++ toString k)) .object it m
      | (.refObjectMap p joins, _) => genParentSubjects n c it p joins
    let memberLists := outs.map (·.terms)
    let colls : List (List Term) :=
      match strat with
      | .append => [memberLists.flatten]
      | .cartesianProduct => cartesian memberLists
    let colls := colls.filter (fun l => allowEmpty || !l.isEmpty)
    let headOut : TOut :=
      if tm.hasExpression then genTerms n c pos it (match tm with
        | .mk e tt l d cond _ ts => .mk e tt l d cond none ts)
      else {}
    let recs : List Coll := (colls.zipIdx.map fun (ms, j) =>
      let fresh := c.fresh ("g" ++ toString j)
      if ms.isEmpty && kind = .list then
        [{ head := .iri (rdf "nil"), named := false, kind, members := [], fresh : Coll }]
      else if tm.hasExpression then
        headOut.terms.map fun h => { head := h, named := true, kind, members := ms, fresh : Coll }
      else [{ head := .bnode fresh, named := false, kind, members := ms, fresh : Coll }]).flatten
    { terms := recs.map (·.head)
      errs := (outs.map (·.errs)).flatten ++ headOut.errs
      colls := (outs.map (·.colls)).flatten ++ headOut.colls ++ recs }

/-- RML-star §4–§5: the quoted triples generated by a star map.  "The quoted triples generated by
    a Star Map are exactly those triples generated by its quoted Triples Map.  If a Star Map has
    the same logical source as its quoted Triples Map, then for each logical iteration, the quoted
    triples generated by a Star Map are those triples generated by its quoted Triples Map for the
    same logical iteration."  With join conditions: "A star map only generates quoted triples for
    combinations in which the join condition holds true." -/
def genStar : Nat → Ctx → (Nat × I) → String → List JoinCondition → TOut
  | 0, _, _, _, _ => {}
  | n + 1, c, it, q, joins =>
    match M.find? q with
    | none => { errs := [.unknownTriplesMap q] }
    | some qt =>
      let parents : List (Nat × I) :=
        if joins.isEmpty then [it]
        else (itersOf env qt).filter (fun p => joinOk n c it (ctxOf env qt p.1) p joins)
      let outs := parents.map (genIter n qt)
      { terms := nub' ((outs.map (fun o => o.quads.map (fun q => Term.quoted q.t.s q.t.p q.t.o))).flatten)
        errs := (outs.map (·.errs)).flatten }

/-- RML-Core §9.2: all join conditions are satisfied by the child iteration `it` (child context
    `c`) and the parent iteration `p` (parent context `pc`).  "If a referencing object map has
    multiple join conditions, then all of them MUST be satisfied". -/
def joinOk : Nat → Ctx → (Nat × I) → Ctx → (Nat × I) → List JoinCondition → Bool
  | 0, _, _, _, _, _ => false
  | n + 1, c, it, pc, p, joins =>
    joins.all fun
      | .mk cm pm =>
        match evalValues n c it cm .literal, evalValues n pc p pm .literal with
        | .ok cs, .ok ps =>
          joinValuesMatch env.dm (cs.filter (fun v => !isNullVal env.dm c.nulls v))
            (ps.filter (fun v => !isNullVal env.dm pc.nulls v))
        | _, _ => false

/-- RML-Core §9, §12.1: the objects a referencing object map generates for the child iteration
    `it`: the subjects generated by the parent triples map's subject map on each joined parent
    iteration.  Without join conditions the parent iteration is the child iteration itself
    (Example 15 / Example 17: effectively equal logical sources); if the logical sources are not
    effectively equal and there is no join condition, nothing is generated (the mapping violates
    the §9.2 MUST). -/
def genParentSubjects : Nat → Ctx → (Nat × I) → String → List JoinCondition → TOut
  | 0, _, _, _, _ => {}
  | n + 1, c, it, p, joins =>
    match M.find? p with
    | none => { errs := [.unknownTriplesMap p] }
    | some pt =>
      let parents : List (Nat × I) :=
        if joins.isEmpty then
          (if (M.triplesMaps.find? (·.name = c.tmName)).map (·.logicalSource) = some pt.logicalSource
           then [it] else [])
        else (itersOf env pt).filter (fun q => joinOk n c it (ctxOf env pt q.1) q joins)
      TOut.concat (parents.map fun q => genTerms n ((ctxOf env pt q.1).sub "s") .subject q pt.subjectMap.tm)

/-- RML-Core §12.1, for one logical iteration of triples map `t`: steps 1–4 (subject, subject
    graphs, class triples, predicate-object triples) and the referencing-object-map steps for the
    pairs whose child iteration is this one.  Target graphs: "If sgm is empty →
    rml:defaultGraph; otherwise → subject_graphs" (class triples); "If both sgm and pogm are
    empty → rml:defaultGraph; otherwise → union(subject_graphs, predicate_object_graphs)".
    Each quad records the logical targets of the term maps involved (IO §6). -/
def genIter : Nat → TriplesMap → (Nat × I) → IterOut
  | 0, _, _ => {}
  | n + 1, t, it =>
    let c := ctxOf env t it.1
    let sm := t.subjectMap
    let sOut := genTerms n (c.sub "s") .subject it sm.tm
    let sTargets := sm.tm.targets
    -- subject_graphs, each with the logical targets of its graph map
    let sgOuts := sm.graphMaps.zipIdx.map fun (gm, k) =>
      ((genTerms n (c.sub ("sg" ++ toString k)) .graph it gm), gm.targets)
    let sGraphs : List (Term × List String) :=
      (sgOuts.map fun (o, ts) => o.terms.map (fun g => (g, ts))).flatten
    let classGraphs := if sm.graphMaps.isEmpty then [(defaultGraphTerm, [])] else sGraphs
    let classQuads : List Quad :=
      (sOut.terms.map fun s => (sm.classes.map fun cl =>
        classGraphs.map fun (g, gts) => { t := ⟨s, .iri rdfType, .iri cl⟩, g, targets := sTargets ++ gts : Quad }).flatten).flatten
    let pomOuts : List IterOut := t.predicateObjectMaps.zipIdx.map fun (pom, j) =>
      let cj := c.sub ("pom" ++ toString j)
      let pOuts := pom.predicateMaps.zipIdx.map fun (pm, k) =>
        (genTerms n (cj.sub ("p" ++ toString k)) .predicate it pm, pm.targets)
      let preds : List (Term × List String) :=
        (pOuts.map fun (o, ts) => o.terms.map (fun p => (p, ts))).flatten
      let oOuts : List (TOut × List String) := pom.objectMaps.zipIdx.map fun
        | (.term om, k) =>
          (genTerms n (cj.sub ("o" ++ toString k)) .object it om,
           om.targets ++ (om.languageMap.map TermMap.targets).getD [] ++
             (om.datatypeMap.map TermMap.targets).getD [])
        | (.ref p joins, _) => (genParentSubjects n c it p joins, [])
      let objs : List (Term × List String) :=
        (oOuts.map fun (o, ts) => o.terms.map (fun x => (x, ts))).flatten
      let pogOuts := pom.graphMaps.zipIdx.map fun (gm, k) =>
        (genTerms n (cj.sub ("g" ++ toString k)) .graph it gm, gm.targets)
      let poGraphs : List (Term × List String) :=
        (pogOuts.map fun (o, ts) => o.terms.map (fun g => (g, ts))).flatten
      let graphs := if sm.graphMaps.isEmpty && pom.graphMaps.isEmpty then [(defaultGraphTerm, [])]
                    else sGraphs ++ poGraphs
      let quads : List Quad :=
        (sOut.terms.map fun s => (preds.map fun (p, pts) => (objs.map fun (o, ots) =>
          graphs.map fun (g, gts) =>
            { t := ⟨s, p, o⟩, g, targets := sTargets ++ pts ++ ots ++ gts : Quad }).flatten).flatten).flatten
      let gNames := graphs.map (·.1)
      { quads
        errs := (pOuts.map (·.1.errs)).flatten ++ (oOuts.map (·.1.errs)).flatten ++
                (pogOuts.map (·.1.errs)).flatten
        colls := ((pOuts.map (·.1.colls)).flatten ++ (oOuts.map (·.1.colls)).flatten).map
                   (fun cl => { cl with graphs := gNames }) }
    let sGNames := classGraphs.map (·.1)
    IterOut.append
      { quads := classQuads
        errs := sOut.errs ++ (sgOuts.map (·.1.errs)).flatten
        colls := sOut.colls.map (fun cl => { cl with graphs := sGNames }) }
      (IterOut.concat pomOuts)

end

/-- RML-Core §12.1 "The Generated RDF Triples of a Triples Map": all logical iterations. -/
def genTriplesMap (fuel : Nat) (t : TriplesMap) : IterOut :=
  IterOut.concat ((itersOf env t).map (genIter env M fuel t))

end Gen

end Owl2Verify.SemWeb.Full.Rml
