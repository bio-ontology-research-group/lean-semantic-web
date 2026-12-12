import Owl2Verify.SemWeb.Full.Shacl12.Rdf

/-!
  Owl2Verify.SemWeb.Full.Shacl12.Syntax

  SHACL 1.2 Core (WD 4 December 2026): shapes (3.1), constraint components and constraint
  declarations (3.1.1, 6.10 parameter tables), node and property shapes (3.2, 3.3), SHACL
  property paths (4), shape-expecting and list-taking parameters, "refers" and recursive shapes
  (6.7.3), the SHACL vocabulary facts stated in prose (sh:ShapeClass), the import closure
  condition of well-formed shapes graphs (1.3), owl:versionIRI-aware import resolution (6.1),
  and the prefix-declaration machinery of SHACL 1.2 SPARQL-Related Features (Document
  Conventions), which select expressions, SPARQL constraints and SPARQL rules share.
-/

namespace Owl2Verify.SemWeb.Full.Shacl12

/-! ## SHACL vocabulary facts stated in prose -/

/-- Subclass axioms of the SHACL vocabulary that the documents state in prose:
    * Core 3.1.3.3 "The class sh:ShapeClass is an rdfs:subClassOf of both sh:NodeShape and
      rdfs:Class."
    * SPARQL 4.2.1 "The class sh:Parameter is defined as a SHACL subclass of sh:PropertyShape".
    * SPARQL Document Conventions "sh:RulesGraph (which is a subclass of sh:ShapesGraph)".
    * Core 6.9.2 "sh:ValidationResult as a subclass of sh:AbstractResult".
    * Inference Rules 3 "sh:Rule, including its subclasses sh:SPARQLRule and sh:TripleRule".
    Modelling choice (Observation 1): these triples are added to the shapes graph, so that a
    graph using sh:ShapeClass without owl:imports of the SHACL vocabulary still works. -/
def vocabAxioms : Graph :=
  [ ⟨sh "ShapeClass", rdfs "subClassOf", sh "NodeShape"⟩,
    ⟨sh "ShapeClass", rdfs "subClassOf", rdfs "Class"⟩,
    ⟨sh "Parameter", rdfs "subClassOf", sh "PropertyShape"⟩,
    ⟨sh "RulesGraph", rdfs "subClassOf", sh "ShapesGraph"⟩,
    ⟨sh "ValidationResult", rdfs "subClassOf", sh "AbstractResult"⟩,
    ⟨sh "SPARQLRule", rdfs "subClassOf", sh "Rule"⟩,
    ⟨sh "TripleRule", rdfs "subClassOf", sh "Rule"⟩ ]

/-- The shapes graph extended by the vocabulary axioms (when `on`). -/
def withVocab (on : Bool) (SG : Graph) : Graph := if on then SG ++ vocabAxioms else SG

/-! ## 4 SHACL property paths -/

/-- SPARQL 1.2 property path expressions for the subset SHACL represents (4): PredicatePath,
    InversePath, SequencePath, AlternativePath, ZeroOrMorePath, OneOrMorePath, ZeroOrOnePath.
    Sequence and alternative paths are binary, as in the SPARQL algebra ("elt1", "elt2"). -/
inductive Path where
  | pred (iri : Term)
  | inv (p : Path)
  | seq (a b : Path)
  | alt (a b : Path)
  | zeroOrMore (p : Path)
  | oneOrMore (p : Path)
  | zeroOrOne (p : Path)
deriving DecidableEq, Repr

/-- Right-nested binary combination of a non-empty list of paths. -/
def foldPaths (mk : Path → Path → Path) : List Path → Option Path
  | [] => none
  | [p] => some p
  | p :: ps => (foldPaths mk ps).map (mk p)

/-- The value of predicate `q` at a blank node that is "the subject of exactly one triple". -/
def soleValue (G : Graph) (p q : Term) : Option Term :=
  if tripleCountOf G p = 1 then (match values G p q with | [v] => some v | _ => none) else none

/-- 4 path mapping `path(p,G)`, with the syntax rules of 4.1-4.7 (well-formed SHACL property
    paths).  `none` = not a well-formed SHACL property path.  `seen` holds the blank nodes on
    the current branch: 4 "A node p is not a well-formed SHACL property path if p is a blank
    node and any path mappings of p directly or transitively reference p."
    4.2 sequence: "SequencePath of path(v[1],G) as elt1, and the results of the path mapping of
    the list node of v[2] as elt2"; read with the evident base case (a one-member remainder maps
    to its member) -- see the earlier audit finding SHACL-4.  Fuel: |G| + 1. -/
def parsePath (G : Graph) : Nat → List Term → Term → Option Path
  | 0, _, _ => none
  | k + 1, seen, p =>
    match p with
    | .iri _ => some (.pred p)
    | .bnode _ =>
      if p ∈ seen then none else
      let seen' := p :: seen
      match listMembers G p with
      | some ms =>
        if ms.length < 2 then none else
        match ms.mapM (fun m => parsePath G k seen' m) with
        | some ps => foldPaths .seq ps
        | none => none
      | none =>
        match soleValue G p (sh "alternativePath") with
        | some l =>
          match listMembers G l with
          | some ms =>
            if ms.length < 2 then none else
            match ms.mapM (fun m => parsePath G k seen' m) with
            | some ps => foldPaths .alt ps
            | none => none
          | none => none
        | none =>
          match soleValue G p (sh "inversePath") with
          | some v => (parsePath G k seen' v).map .inv
          | none =>
          match soleValue G p (sh "zeroOrMorePath") with
          | some v => (parsePath G k seen' v).map .zeroOrMore
          | none =>
          match soleValue G p (sh "oneOrMorePath") with
          | some v => (parsePath G k seen' v).map .oneOrMore
          | none =>
          match soleValue G p (sh "zeroOrOnePath") with
          | some v => (parsePath G k seen' v).map .zeroOrOne
          | none => none
    | _ => none

def pathOf (G : Graph) (p : Term) : Option Path := parsePath G (G.length + 1) [] p

/-- 4 "well-formed SHACL property path". -/
def isWfPath (G : Graph) (p : Term) : Bool := (pathOf G p).isSome

/-- 4 "Two SHACL property paths are considered equivalent paths when they map to the exact
    same SPARQL property paths." -/
def equivalentPaths (G : Graph) (p q : Term) : Bool :=
  match pathOf G p, pathOf G q with
  | some a, some b => a == b
  | _, _ => false

/-- SPARQL 1.2 property-path evaluation (18.4), `fwd = false` for the inverse direction.
    Closures use |G| + 1 rounds (see `reachRounds`). -/
def pathStep (G : Graph) : Bool → Path → Term → List Term
  | true, .pred q, n => values G n q
  | false, .pred q, n => subjectsOf G q n
  | fwd, .inv a, n => pathStep G (!fwd) a n
  | true, .seq a b, n => dedup ((pathStep G true a n).flatMap (pathStep G true b))
  | false, .seq a b, n => dedup ((pathStep G false b n).flatMap (pathStep G false a))
  | fwd, .alt a b, n => dedup (pathStep G fwd a n ++ pathStep G fwd b n)
  | fwd, .zeroOrMore a, n => reachRounds (pathStep G fwd a) (G.length + 1) [n]
  | fwd, .oneOrMore a, n => reachRounds (pathStep G fwd a) (G.length + 1) (pathStep G fwd a n)
  | fwd, .zeroOrOne a, n => dedup (n :: pathStep G fwd a n)

/-- 1.1 "An RDF term n has value v for SPARQL property path expression p in an RDF graph G"
    (the nodes reachable from `n`). -/
def pathValues (G : Graph) (p : Path) (n : Term) : List Term := pathStep G true p n

/-- SPARQL surface syntax of a path (used for the $PATH substitution of SHACL-SPARQL 3.3). -/
def Path.toSparql : Path → String
  | .pred (.iri s) => "<" ++ s ++ ">"
  | .pred _ => "<>"
  | .inv a => "^(" ++ a.toSparql ++ ")"
  | .seq a b => "(" ++ a.toSparql ++ "/" ++ b.toSparql ++ ")"
  | .alt a b => "(" ++ a.toSparql ++ "|" ++ b.toSparql ++ ")"
  | .zeroOrMore a => "(" ++ a.toSparql ++ ")*"
  | .oneOrMore a => "(" ++ a.toSparql ++ ")+"
  | .zeroOrOne a => "(" ++ a.toSparql ++ ")?"

/-! ## 3.1.1 Constraint components and their parameters (6.10 tables) -/

/-- A constraint component with its mandatory and optional parameters (3.1.1). -/
structure Component where
  iri : Term
  mandatory : List Term
  optional : List Term := []
deriving DecidableEq, Repr

def comp1 (c p : String) : Component := { iri := sh c, mandatory := [sh p] }

/-- 6.10 the SHACL 1.2 Core constraint components.  NEW in 1.2: sh:singleLine (6.10.4.4),
    sh:memberShape, sh:minListLength, sh:maxListLength, sh:uniqueMembers (6.10.5),
    sh:subsetOf (6.10.6.3), sh:someValue (6.10.8.3), sh:reifierShape (6.10.8.5),
    sh:rootClass (6.10.9.4), sh:uniqueValuesFor (6.10.9.5). -/
def coreComponents : List Component :=
  [ comp1 "ClassConstraintComponent" "class",
    comp1 "DatatypeConstraintComponent" "datatype",
    comp1 "NodeKindConstraintComponent" "nodeKind",
    comp1 "MinCountConstraintComponent" "minCount",
    comp1 "MaxCountConstraintComponent" "maxCount",
    comp1 "MinExclusiveConstraintComponent" "minExclusive",
    comp1 "MinInclusiveConstraintComponent" "minInclusive",
    comp1 "MaxExclusiveConstraintComponent" "maxExclusive",
    comp1 "MaxInclusiveConstraintComponent" "maxInclusive",
    comp1 "MinLengthConstraintComponent" "minLength",
    comp1 "MaxLengthConstraintComponent" "maxLength",
    { iri := sh "PatternConstraintComponent", mandatory := [sh "pattern"], optional := [sh "flags"] },
    comp1 "SingleLineConstraintComponent" "singleLine",
    comp1 "LanguageInConstraintComponent" "languageIn",
    comp1 "UniqueLangConstraintComponent" "uniqueLang",
    comp1 "MemberShapeConstraintComponent" "memberShape",
    comp1 "MinListLengthConstraintComponent" "minListLength",
    comp1 "MaxListLengthConstraintComponent" "maxListLength",
    comp1 "UniqueMembersConstraintComponent" "uniqueMembers",
    comp1 "EqualsConstraintComponent" "equals",
    comp1 "DisjointConstraintComponent" "disjoint",
    comp1 "SubsetOfConstraintComponent" "subsetOf",
    comp1 "LessThanConstraintComponent" "lessThan",
    comp1 "LessThanOrEqualsConstraintComponent" "lessThanOrEquals",
    comp1 "NotConstraintComponent" "not",
    comp1 "AndConstraintComponent" "and",
    comp1 "OrConstraintComponent" "or",
    comp1 "XoneConstraintComponent" "xone",
    comp1 "NodeConstraintComponent" "node",
    comp1 "PropertyConstraintComponent" "property",
    comp1 "SomeValueConstraintComponent" "someValue",
    { iri := sh "QualifiedMinCountConstraintComponent",
      mandatory := [sh "qualifiedValueShape", sh "qualifiedMinCount"],
      optional := [sh "qualifiedValueShapesDisjoint"] },
    { iri := sh "QualifiedMaxCountConstraintComponent",
      mandatory := [sh "qualifiedValueShape", sh "qualifiedMaxCount"],
      optional := [sh "qualifiedValueShapesDisjoint"] },
    { iri := sh "ReifierShapeConstraintComponent", mandatory := [sh "reifierShape"],
      optional := [sh "reificationRequired"] },
    { iri := sh "ClosedConstraintComponent", mandatory := [sh "closed"],
      optional := [sh "ignoredProperties"] },
    comp1 "HasValueConstraintComponent" "hasValue",
    comp1 "InConstraintComponent" "in",
    comp1 "RootClassConstraintComponent" "rootClass",
    comp1 "UniqueValuesForConstraintComponent" "uniqueValuesFor" ]

/-- SHACL 1.2 Node Expressions 7: sh:ExpressionConstraintComponent and
    sh:NodeByExpressionConstraintComponent. -/
def nodeExprComponents : List Component :=
  [ comp1 "ExpressionConstraintComponent" "expression",
    comp1 "NodeByExpressionConstraintComponent" "nodeByExpression" ]

/-- SHACL 1.2 SPARQL 3: sh:SPARQLConstraintComponent with parameter sh:sparql. -/
def sparqlComponents : List Component := [comp1 "SPARQLConstraintComponent" "sparql"]

/-- 3.1.1 "The parameters of a constraint component are its mandatory parameters plus its
    optional parameters." -/
def Component.params (c : Component) : List Term := c.mandatory ++ c.optional

def allParams (comps : List Component) : List Term := dedup (comps.flatMap Component.params)

/-- 6.7.3 shape-expecting constraint parameters of SHACL Core (1.2 adds sh:memberShape,
    sh:reifierShape, sh:someValue). -/
def shapeExpecting : List Term :=
  [sh "and", sh "not", sh "or", sh "property", sh "qualifiedValueShape", sh "node",
   sh "memberShape", sh "reifierShape", sh "someValue", sh "xone"]

/-- 6.7.3 list-taking constraint parameters. -/
def listTaking : List Term :=
  [sh "and", sh "ignoredProperties", sh "in", sh "languageIn", sh "or", sh "xone"]

/-- 6.7.3 "In addition, sh:class, sh:datatype, sh:nodeKind, sh:rootClass and
    sh:uniqueValuesFor are list-taking constraint parameters when their value is a SHACL
    list." (new in 1.2) -/
def listTakingWhenList : List Term :=
  [sh "class", sh "datatype", sh "nodeKind", sh "rootClass", sh "uniqueValuesFor"]

/-- Is `p` list-taking for value `v` in `G`? -/
def isListTakingFor (G : Graph) (p v : Term) : Bool :=
  decide (p ∈ listTaking) || (decide (p ∈ listTakingWhenList) && v.isBlank && isShaclList G v)

/-! ## 3.1 Shapes -/

/-- 3.1 target predicates (1.2 adds sh:targetWhere). -/
def targetPredicates : List Term :=
  [sh "targetClass", sh "targetNode", sh "targetObjectsOf", sh "targetSubjectsOf", sh "targetWhere"]

/-- The shapes referenced (as values or list members) through shape-expecting parameters. -/
def shapeValuesOf (G : Graph) (s : Term) : List Term :=
  shapeExpecting.flatMap (fun p =>
    (values G s p).flatMap (fun v => if decide (p ∈ listTaking) then members G v else [v]))

/-- 3.1 "A shape is an IRI or blank node s that fulfills at least one of the following
    conditions in the shapes graph: s is a SHACL instance of sh:NodeShape or sh:PropertyShape;
    s is subject of a triple that has sh:targetClass, sh:targetNode, sh:targetObjectsOf,
    sh:targetSubjectsOf or sh:targetWhere as predicate; s is subject of a triple that has a
    parameter as predicate; s is a value of a shape-expecting, non-list-taking parameter such
    as sh:node, or a member of a SHACL list that is a value of a shape-expecting and list-taking
    parameter such as sh:or; s is a value of sh:condition."
    `params` = the parameters of all constraint components in use. -/
def isShape (SG : Graph) (params : List Term) (s : Term) : Bool :=
  s.isResource &&
  (isShaclInstance SG s (sh "NodeShape") || isShaclInstance SG s (sh "PropertyShape") ||
   SG.any (fun t => t.s = s ∧ t.p ∈ targetPredicates) ||
   SG.any (fun t => t.s = s ∧ t.p ∈ params) ||
   SG.any (fun t => decide (s ∈ shapeValuesOf SG t.s)) ||
   SG.any (fun t => t.p = sh "condition" ∧ t.o = s))

/-- All shapes of a shapes graph (candidates: the nodes of the graph). -/
def shapesOf (SG : Graph) (params : List Term) : List Term :=
  (nodes SG).filter (isShape SG params)

/-- 3.3 "A property shape is a shape in the shapes graph that is the subject of a triple that
    has sh:path as its predicate." -/
def isPropertyShape (SG : Graph) (s : Term) : Bool := SG.any (fun t => t.s = s ∧ t.p = sh "path")

/-- 3.2 "A node shape is a shape in the shapes graph that is not the subject of a triple with
    sh:path as its predicate." -/
def isNodeShape (SG : Graph) (s : Term) : Bool := !isPropertyShape SG s

/-! ## 3.1.1 Constraint declarations -/

/-- A declared constraint: its component and its parameter values (3.1.1). -/
structure Constraint where
  comp : Term
  params : List (Term × Term)
deriving DecidableEq, Repr

def Constraint.get (c : Constraint) (p : Term) : Option Term := (c.params.find? (·.1 = p)).map (·.2)

/-- 3.1.1 "a shape s in a shapes graph SG declares a constraint that has kind C with mandatory
    parameter values <p1,v1>, ... <pn,vn> in SG when s has vi as a value for pi in SG.  For
    constraint components with optional parameters, the constraint declaration consists of the
    values that the shape has for all mandatory and optional parameters of that component."
    "Some constraint components declare only a single parameter ... each value of such a
    parameter declares an individual constraint."  For components with several parameters a
    shape with more than one value for a parameter is ill-formed (multiple-parameters); the
    first value is used. -/
def constraintsOf (SG : Graph) (comps : List Component) (s : Term) : List Constraint :=
  comps.flatMap (fun c =>
    let mv := c.mandatory.map (fun p => (p, values SG s p))
    if mv.any (fun pv => pv.2.isEmpty) then []
    else match c.mandatory, c.optional with
      | [p], [] => (values SG s p).map (fun v => { comp := c.iri, params := [(p, v)] })
      | _, _ =>
        let mand := mv.filterMap (fun pv => pv.2.head?.map (fun v => (pv.1, v)))
        let opt := c.optional.filterMap (fun p => (values SG s p).head?.map (fun v => (p, v)))
        [{ comp := c.iri, params := mand ++ opt }])

/-- The triples that represent a constraint in a shape (3.1.4 "Let T be the set of triples
    that represent a constraint in a shape"). -/
def constraintTriples (s : Term) (c : Constraint) : List Triple :=
  c.params.map (fun pv => ⟨s, pv.1, pv.2⟩)

/-- RDF 1.2 reifiers of a triple in a graph: the nodes r with r rdf:reifies <<( s p o )>>. -/
def reifiersOf (G : Graph) (t : Triple) : List Term :=
  subjectsOf G (rdf "reifies") (.triple t.s t.p t.o)

/-! ## 6.7.3 Recursive shapes -/

/-- 6.7.3 "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as value for some
    non-list-taking, shape-expecting parameter of some constraint component or s2 as a member
    of the value for some list-taking, shape-expecting parameter of some constraint component,
    or if it has s2 as value for sh:targetWhere or sh:condition."  (1.2 adds sh:targetWhere and
    sh:condition.) -/
def refers (G : Graph) (s : Term) : List Term :=
  dedup (shapeValuesOf G s ++ values G s (sh "targetWhere") ++ values G s (sh "condition"))

/-- 6.7.3 "A shape in an RDF graph G is a recursive shape in G if it is related to itself by
    the transitive closure of the refers relationship in G." -/
def isRecursiveShape (G : Graph) (s : Term) : Bool :=
  decide (s ∈ reachRounds (refers G) (G.length + 1) (refers G s))

/-! ## 1.3 and 6.1 Import closure with owl:versionIRI (new in 1.2) -/

/-- A graph store: graphs retrievable by IRI (HTTP retrieval is a parameter, 6.1). -/
abbrev Store := List (Term × Graph)

def Store.get (st : Store) (u : Term) : Graph := ((st.find? (·.1 = u)).map (·.2)).getD []

/-- 6.1 "When resolving an imported IRI, if the retrieved graph contains a triple with the
    imported IRI as the object of owl:versionIRI, the processor should treat the subject of
    that triple as the shapes graph IRI of the imported graph".  The shapes graph IRI of the
    graph retrieved under `u`. -/
def seriesIRI (st : Store) (u : Term) : Term :=
  match subjectsOf (st.get u) (owl "versionIRI") u with
  | x :: _ => x
  | [] => u

/-- 6.1 "processors should use the property path ^owl:versionIRI?/owl:imports iteratively to
    resolve imports".  The retrieval IRIs of the import closure of `root`, with fuel
    (= store size + 1 rounds). -/
def importClosure (st : Store) (root : Term) : List Term :=
  reachRounds (fun u => values (st.get u) (seriesIRI st u) (owl "imports")) (st.length + 1) [root]

/-- 1.3 well-formedness condition 2: the import closure "does not contain two shapes graphs
    where: they are different versions of the same series (i.e., they share the same shapes
    graph IRI but have different owl:versionIRI values), or one contains an
    owl:incompatibleWith annotation whose value is equal to either the shapes graph IRI or the
    owl:versionIRI of the other." -/
def importClosureOK (st : Store) (root : Term) : Bool :=
  let cl := importClosure st root
  let info := cl.map (fun u =>
    let x := seriesIRI st u
    (u, x, values (st.get u) x (owl "versionIRI"), values (st.get u) x (owl "incompatibleWith")))
  info.all (fun a => info.all (fun b =>
    a.1 = b.1 ||
    (!(a.2.1 = b.2.1 && !setEq a.2.2.1 b.2.2.1) &&
     !(a.2.2.2.any (fun w => w = b.2.1 || decide (w ∈ b.2.2.1))))))

/-- The merged shapes graph of the import closure (6.1 "extend the originally provided shapes
    graph by transitively following and importing all referenced shapes graphs"). -/
def importedGraph (st : Store) (root : Term) : Graph :=
  (importClosure st root).flatMap st.get

/-! ## SHACL-SPARQL Document Conventions: prefix declarations -/

/-- SPARQL Doc. Conv. "IRIs or blank nodes that have values for both sh:prefix and
    sh:namespace are called prefix declarations." -/
def isPrefixDecl (G : Graph) (d : Term) : Bool :=
  d.isResource && !(values G d (sh "prefix")).isEmpty && !(values G d (sh "namespace")).isEmpty

/-- Lexical form of a literal. -/
def lexOf : Term → Option String
  | .lit l => some l.lex
  | _ => none

/-- The prefix mappings of a set of prefix declarations. -/
def prefixPairs (G : Graph) (decls : List Term) : List (String × String) :=
  dedup (decls.flatMap (fun d =>
    match values G d (sh "prefix"), values G d (sh "namespace") with
    | [p], [n] => match lexOf p, lexOf n with
      | some a, some b => [(a, b)]
      | _, _ => []
    | _, _ => []))

/-- One `(^owl:versionIRI)?` step. -/
def optVersion (G : Graph) (u : Term) : List Term := dedup (u :: subjectsOf G (owl "versionIRI") u)

/-- SPARQL Doc. Conv. "A SHACL processor collects a set of prefix mappings as the union of
    all individual prefix mappings that are values of the SPARQL property path
    sh:prefixes/(^owl:versionIRI)?/(owl:imports/(^owl:versionIRI)?)*/sh:declare".
    "If a SPARQL-based constraint, validator or SPARQL-based node expression has no value for
    sh:prefixes then the SHACL processor uses those prefix declarations from the shapes graph
    that are values of sh:declare at a SHACL instance of owl:Ontology, sh:DataGraph,
    sh:ShapesGraph, or sh:RulesGraph". -/
def prefixDeclsOf (G : Graph) (q : Term) : List Term :=
  match values G q (sh "prefixes") with
  | [] =>
    let hosts := (nodes G).filter (fun x =>
      isShaclInstance G x (owl "Ontology") || isShaclInstance G x (sh "DataGraph") ||
      isShaclInstance G x (sh "ShapesGraph") || isShaclInstance G x (sh "RulesGraph"))
    dedup (hosts.flatMap (fun h => values G h (sh "declare")))
  | ps =>
    let starts := dedup (ps.flatMap (optVersion G))
    let reach := reachRounds (fun u => dedup ((values G u (owl "imports")).flatMap (optVersion G)))
      (G.length + 1) starts
    dedup (reach.flatMap (fun u => values G u (sh "declare")))

/-- SPARQL Doc. Conv. "If such a collection of prefix declarations contains multiple different
    namespaces for the same value of sh:prefix, then the shapes graph is ill-formed." -/
def prefixesClash (G : Graph) (q : Term) : Bool :=
  let ps := prefixPairs G (prefixDeclsOf G q)
  ps.any (fun a => ps.any (fun b => a.1 = b.1 && a.2 ≠ b.2))

/-- SPARQL Doc. Conv. "A SHACL processor transforms the values of sh:select (and similar
    properties such as sh:ask and sh:construct) into SPARQL by prepending PREFIX declarations
    for all prefix mappings." -/
def prefixedQuery (G : Graph) (q : Term) (text : String) : String :=
  String.join ((prefixPairs G (prefixDeclsOf G q)).map (fun pn => "PREFIX " ++ pn.1 ++ ": <" ++ pn.2 ++ ">\n")) ++ text

end Owl2Verify.SemWeb.Full.Shacl12
