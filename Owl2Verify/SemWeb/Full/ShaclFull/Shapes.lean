import Owl2Verify.SemWeb.Full.ShaclFull.Sparql

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.Shapes

  SHACL 2017, Sec. 2 (shapes, constraint components and parameters, constraints, targets,
  severity, messages, deactivation, node and property shapes), 3.4.3 (shape-expecting and
  list-taking parameters, "refers", recursive shapes), 4 (the table of Core constraint
  components with their parameters), 4.7.3 (sibling shapes), 5.2.1 (prefix declarations),
  6.2 (SPARQL-based constraint components: parameter declarations, parameter names,
  validator selection).

  The shapes graph is an RDF graph; every notion is read off its triples, as the document
  does.  Whether the processor is a SHACL Core or a SHACL-SPARQL processor (1.3) is the flag
  `sparqlOn`: "SHACL Core processors that do not also support SHACL-SPARQL ignore any
  SHACL-SPARQL constructs such as sh:sparql triples."
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull

/-! ## 2.1.1 Constraint components and parameters; Sec. 4 component table -/

/-- 2.1.1 "A constraint component is an IRI.  Each constraint component has one or more
    mandatory parameters, each of which is a property.  Each constraint component has zero or
    more optional parameters ...  The parameters of a constraint component are its mandatory
    parameters plus its optional parameters." -/
structure Component where
  iri : Term
  mandatory : List Term
  optional : List Term := []
deriving DecidableEq, Repr

def Component.params (c : Component) : List Term := c.mandatory ++ c.optional

/-- Single-parameter component `sh:<Name>ConstraintComponent` with parameter `sh:<param>`. -/
def comp1 (name param : String) : Component := { iri := sh (name ++ "ConstraintComponent"), mandatory := [sh param] }

/-- Sec. 4: the SHACL Core constraint components with their parameter tables ("Unless stated
    otherwise, all these parameters are mandatory parameters"). -/
def coreComponents : List Component :=
  [ comp1 "Class" "class",                         -- 4.1.1
    comp1 "Datatype" "datatype",                   -- 4.1.2
    comp1 "NodeKind" "nodeKind",                   -- 4.1.3
    comp1 "MinCount" "minCount",                   -- 4.2.1
    comp1 "MaxCount" "maxCount",                   -- 4.2.2
    comp1 "MinExclusive" "minExclusive",           -- 4.3.1
    comp1 "MinInclusive" "minInclusive",           -- 4.3.2
    comp1 "MaxExclusive" "maxExclusive",           -- 4.3.3
    comp1 "MaxInclusive" "maxInclusive",           -- 4.3.4
    comp1 "MinLength" "minLength",                 -- 4.4.1
    comp1 "MaxLength" "maxLength",                 -- 4.4.2
    { iri := sh "PatternConstraintComponent", mandatory := [sh "pattern"], optional := [sh "flags"] }, -- 4.4.3
    comp1 "LanguageIn" "languageIn",               -- 4.4.4
    comp1 "UniqueLang" "uniqueLang",               -- 4.4.5
    comp1 "Equals" "equals",                       -- 4.5.1
    comp1 "Disjoint" "disjoint",                   -- 4.5.2
    comp1 "LessThan" "lessThan",                   -- 4.5.3
    comp1 "LessThanOrEquals" "lessThanOrEquals",   -- 4.5.4
    comp1 "Not" "not",                             -- 4.6.1
    comp1 "And" "and",                             -- 4.6.2
    comp1 "Or" "or",                               -- 4.6.3
    comp1 "Xone" "xone",                           -- 4.6.4
    comp1 "Node" "node",                           -- 4.7.1
    -- 4.7.2: the heading says "sh:PropertyShapeComponent", Appendix D and the vocabulary say
    -- sh:PropertyConstraintComponent (Observation O1); the latter is used.
    comp1 "Property" "property",                   -- 4.7.2
    { iri := sh "QualifiedMinCountConstraintComponent",              -- 4.7.3
      mandatory := [sh "qualifiedValueShape", sh "qualifiedMinCount"],
      optional := [sh "qualifiedValueShapesDisjoint"] },
    { iri := sh "QualifiedMaxCountConstraintComponent",              -- 4.7.3
      mandatory := [sh "qualifiedValueShape", sh "qualifiedMaxCount"],
      optional := [sh "qualifiedValueShapesDisjoint"] },
    { iri := sh "ClosedConstraintComponent", mandatory := [sh "closed"],   -- 4.8.1
      optional := [sh "ignoredProperties"] },
    comp1 "HasValue" "hasValue",                   -- 4.8.2
    comp1 "In" "in" ]                              -- 4.8.3

/-- Sec. 5 "Constraint Component IRI: sh:SPARQLConstraintComponent.  Parameters: sh:sparql". -/
def sparqlComponent : Component := { iri := sh "SPARQLConstraintComponent", mandatory := [sh "sparql"] }

/-! ## 6.2 SPARQL-based constraint components declared in the shapes graph -/

/-- 6.2 "A SPARQL-based constraint component is an IRI that has SHACL type
    sh:ConstraintComponent in the shapes graph." -/
def isSparqlComponent (SG : Graph) (c : Term) : Bool :=
  c.isIRI && isShaclInstance SG c (sh "ConstraintComponent")

/-- 6.2.1 "The values of sh:parameter are called parameter declarations." -/
def parameterDecls (SG : Graph) (c : Term) : List Term := values SG c (sh "parameter")

/-- 6.2.1 the parameter (property) of a parameter declaration: its value for sh:path. -/
def declPath (SG : Graph) (d : Term) : Option Term := (values SG d (sh "path")).head?

/-- 6.2.1 "If set to true then the parameter declaration declares an optional parameter." -/
def declOptional (SG : Graph) (d : Term) : Bool := decide (trueT ∈ values SG d (sh "optional"))

/-- 6.2.1 "The parameter name of a parameter declaration is defined as the local name of the
    value of sh:path." -/
def parameterName (SG : Graph) (d : Term) : Option String :=
  match declPath SG d with
  | some (.iri s) => localName s
  | _ => none

/-- Name of the variable a parameter IRI is pre-bound to (local name of the IRI). -/
def paramVarName (p : Term) : Option String :=
  match p with
  | .iri s => localName s
  | _ => none

/-- All IRIs with SHACL type sh:ConstraintComponent in the shapes graph. -/
def sparqlComponentIRIs (SG : Graph) : List Term :=
  (allSubjectsOf SG (rdf "type")).filter (isSparqlComponent SG)

/-- The component (with its declared parameters) of a SPARQL-based constraint component. -/
def declaredComponent (SG : Graph) (c : Term) : Component :=
  let ds := parameterDecls SG c
  { iri := c,
    mandatory := ds.filterMap (fun d => if declOptional SG d then none else declPath SG d),
    optional := ds.filterMap (fun d => if declOptional SG d then declPath SG d else none) }

/-- The constraint components known to a processor: the Core table, and for a SHACL-SPARQL
    processor also sh:SPARQLConstraintComponent and the components declared in the shapes
    graph (a declared component whose IRI is a Core component IRI is not added again). -/
def components (sparqlOn : Bool) (SG : Graph) : List Component :=
  if sparqlOn then
    coreComponents ++ [sparqlComponent] ++
      ((sparqlComponentIRIs SG).filter (fun c => !(coreComponents ++ [sparqlComponent]).any (fun k => k.iri = c))
        |>.map (declaredComponent SG))
  else coreComponents

/-- All parameters of all known components. -/
def allParameters (sparqlOn : Bool) (SG : Graph) : List Term :=
  dedup ((components sparqlOn SG).flatMap Component.params)

/-! ## 3.4.3 shape-expecting and list-taking parameters -/

/-- 3.4.3 "The following properties are the so-called shape-expecting constraint parameters
    in SHACL Core: sh:and sh:not sh:or sh:property sh:qualifiedValueShape sh:node sh:xone". -/
def shapeExpecting : List Term :=
  [sh "and", sh "not", sh "or", sh "property", sh "qualifiedValueShape", sh "node", sh "xone"]

/-- 3.4.3 "The following properties are the so-called list-taking constraint parameters in
    SHACL Core: sh:and sh:in sh:languageIn sh:or sh:xone". -/
def listTaking : List Term := [sh "and", sh "in", sh "languageIn", sh "or", sh "xone"]

def shapeExpectingNonList : List Term := shapeExpecting.filter (fun p => !(decide (p ∈ listTaking)))
def shapeExpectingList : List Term := shapeExpecting.filter (fun p => decide (p ∈ listTaking))

/-! ## 2.1 Shapes -/

/-- 2.1.3 the four target predicates. -/
def targetPredicates : List Term :=
  [sh "targetClass", sh "targetNode", sh "targetObjectsOf", sh "targetSubjectsOf"]

/-- 2.1 "A shape is an IRI or blank node s that fulfills at least one of the following
    conditions in the shapes graph:
    * s is a SHACL instance of sh:NodeShape or sh:PropertyShape.
    * s is subject of a triple that has sh:targetClass, sh:targetNode, sh:targetObjectsOf or
      sh:targetSubjectsOf as predicate.
    * s is subject of a triple that has a parameter as predicate.
    * s is a value of a shape-expecting, non-list-taking parameter such as sh:node, or a
      member of a SHACL list that is a value of a shape-expecting and list-taking parameter
      such as sh:or." -/
def isShape (sparqlOn : Bool) (SG : Graph) (s : Term) : Bool :=
  s.isResource &&
  (isShaclInstance SG s (sh "NodeShape") || isShaclInstance SG s (sh "PropertyShape") ||
   SG.any (fun t => t.s = s ∧ t.p ∈ targetPredicates) ||
   (let ps := allParameters sparqlOn SG; SG.any (fun t => t.s = s ∧ t.p ∈ ps)) ||
   SG.any (fun t => t.p ∈ shapeExpectingNonList ∧ t.o = s) ||
   SG.any (fun t => t.p ∈ shapeExpectingList ∧ s ∈ members SG t.o))

/-- The shapes of a shapes graph (candidates: all nodes of the graph). -/
def shapesOf (sparqlOn : Bool) (SG : Graph) : List Term := (nodes SG).filter (isShape sparqlOn SG)

/-- 2.3 "A property shape is a shape in the shapes graph that is the subject of a triple that
    has sh:path as its predicate." -/
def isPropertyShape (sparqlOn : Bool) (SG : Graph) (s : Term) : Bool :=
  isShape sparqlOn SG s && !(values SG s (sh "path")).isEmpty

/-- 2.2 "A node shape is a shape in the shapes graph that is not the subject of a triple with
    sh:path as its predicate." -/
def isNodeShape (sparqlOn : Bool) (SG : Graph) (s : Term) : Bool :=
  isShape sparqlOn SG s && (values SG s (sh "path")).isEmpty

/-- The value of sh:path of a shape, if any (the first one; more than one is ill-formed). -/
def shapePath (SG : Graph) (s : Term) : Option Term := (values SG s (sh "path")).head?

/-! ## 2.1.1 Constraints declared by a shape -/

/-- A constraint: its kind (component) and the parameter values ⟨p, v⟩ it consists of. -/
structure Constraint where
  component : Component
  params : List (Term × Term)
deriving DecidableEq, Repr

def Constraint.get (c : Constraint) (p : Term) : Option Term := (c.params.find? (fun q => q.1 = p)).map (·.2)

/-- All combinations of one value per mandatory parameter. -/
def combos : List (Term × List Term) → List (List (Term × Term))
  | [] => [[]]
  | (p, vs) :: rest => vs.flatMap (fun v => (combos rest).map (fun r => (p, v) :: r))

/-- 2.1.1 "For a constraint component C with mandatory parameters p1, ... pn, a shape s in a
    shapes graph SG declares a constraint that has kind C with mandatory parameter values
    <p1,v1>, ... <pn,vn> in SG when s has vi as a value for pi in SG.  For constraint
    components with optional parameters, the constraint declaration consists of the values
    that the shape has for all mandatory and optional parameters of that component."
    "... each value of such a parameter declares an individual constraint." -/
def declaredConstraintsOf (SG : Graph) (s : Term) (C : Component) : List Constraint :=
  let mand := C.mandatory.map (fun p => (p, values SG s p))
  let opt := C.optional.flatMap (fun p => (values SG s p).map (fun v => (p, v)))
  (combos mand).map (fun ps => { component := C, params := ps ++ opt })

/-- All constraints declared by a shape (2.1.1 "Validating an RDF term against a shape
    involves validating the term against each constraint where the shape has values for all
    mandatory parameters of the component of the constraint"). -/
def declaredConstraints (sparqlOn : Bool) (SG : Graph) (s : Term) : List Constraint :=
  (components sparqlOn SG).flatMap (declaredConstraintsOf SG s)

/-! ## 2.1.3 Targets -/

/-- 2.1.3.1 "If s is a shape in a shapes graph SG and s has value t for sh:targetNode in SG
    then { t } is a target from any data graph for s in SG." -/
def nodeTargets (SG : Graph) (s : Term) : List Term := values SG s (sh "targetNode")

/-- 2.1.3.2 "If s is a shape in a shapes graph SG and s has value c for sh:targetClass in SG
    then the set of SHACL instances of c in a data graph DG is a target from DG for s in SG." -/
def classTargets (SG DG : Graph) (s : Term) : List Term :=
  (values SG s (sh "targetClass")).flatMap (shaclInstances DG)

/-- 2.1.3.3 "If s is a SHACL instance of sh:NodeShape or sh:PropertyShape in a shapes graph SG
    and s is also a SHACL instance of rdfs:Class in SG then the set of SHACL instances of s in
    a data graph DG is a target from DG for s in SG." -/
def implicitClassTargets (SG DG : Graph) (s : Term) : List Term :=
  if (isShaclInstance SG s (sh "NodeShape") || isShaclInstance SG s (sh "PropertyShape")) &&
     isShaclInstance SG s (rdfs "Class") then shaclInstances DG s else []

/-- 2.1.3.4 "If s is a shape in a shapes graph SG and s has value p for sh:targetSubjectsOf in
    SG then the set of nodes in a data graph DG that are subjects of triples in DG with
    predicate p is a target from DG for s in SG." -/
def subjectsOfTargets (SG DG : Graph) (s : Term) : List Term :=
  (values SG s (sh "targetSubjectsOf")).flatMap (allSubjectsOf DG)

/-- 2.1.3.5 "... the set of nodes in a data graph DG that are objects of triples in DG with
    predicate p is a target from DG for s in SG." -/
def objectsOfTargets (SG DG : Graph) (s : Term) : List Term :=
  (values SG s (sh "targetObjectsOf")).flatMap (allValuesOf DG)

/-- 2.1.3 "The target of a shape is the union of all RDF terms produced by the individual
    targets that are declared by the shape in the shapes graph." -/
def targetOf (SG DG : Graph) (s : Term) : List Term :=
  dedup (nodeTargets SG s ++ classTargets SG DG s ++ implicitClassTargets SG DG s ++
         subjectsOfTargets SG DG s ++ objectsOfTargets SG DG s)

/-! ## 2.1.4 - 2.1.6 Severity, messages, deactivation -/

/-- 2.1.4 / 3.6.2.8 "The value is equal to the value of sh:severity of the shape in the shapes
    graph that caused the result, defaulting to sh:Violation if no sh:severity has been
    specified for the shape." -/
def severityOf (SG : Graph) (s : Term) : Term := ((values SG s (sh "severity")).head?).getD (sh "Violation")

/-- 2.1.4 "SHACL includes the three IRIs listed in the table below to represent severities." -/
def builtinSeverities : List Term := [sh "Info", sh "Warning", sh "Violation"]

/-- 2.1.5 "If a shape has at least one value for sh:message in the shapes graph, then all
    validation results produced as a result of the shape will have exactly these messages as
    their value of sh:resultMessage." -/
def messagesOf (SG : Graph) (s : Term) : List Term := values SG s (sh "message")

/-- 2.1.6 "A shape that has the value true for the property sh:deactivated is called
    deactivated." -/
def isDeactivated (SG : Graph) (s : Term) : Bool := decide (trueT ∈ values SG s (sh "deactivated"))

/-! ## 3.4.3 Recursion -/

/-- 3.4.3 "A shape s1 in an RDF graph G refers to shape s2 in G if it has s2 as value for some
    non-list-taking, shape-expecting parameter of some constraint component or s2 as a member
    of the value for some list-taking, shape-expecting parameter of some constraint
    component."  The shapes `s` refers to. -/
def refersTo (G : Graph) (s : Term) : List Term :=
  dedup (shapeExpectingNonList.flatMap (values G s) ++
         (shapeExpectingList.flatMap (values G s)).flatMap (members G))

/-- Transitive closure of "refers" from `s` (one or more steps). -/
def refersPlus (G : Graph) (s : Term) : List Term :=
  reachRounds (refersTo G) ((nodes G).length + 2) (refersTo G s)

/-- 3.4.3 "A shape in an RDF graph G is a recursive shape in G if it is related to itself by
    the transitive closure of the refers relationship in G." -/
def isRecursiveShape (G : Graph) (s : Term) : Bool := decide (s ∈ refersPlus G s)

/-- Some shape of the shapes graph is recursive (the validation is then "not defined in
    SHACL and is left to SHACL processor implementations"). -/
def hasRecursiveShape (sparqlOn : Bool) (SG : Graph) : Bool :=
  (shapesOf sparqlOn SG).any (isRecursiveShape SG)

/-! ## 4.7.3 Sibling shapes -/

/-- 4.7.3 "Let Q be a shape in shapes graph G that declares a qualified cardinality
    constraint (by having values for sh:qualifiedValueShape and at least one of
    sh:qualifiedMinCount or sh:qualifiedMaxCount).  Let ps be the set of shapes in G that
    have Q as a value of sh:property.  If Q has true as a value for
    sh:qualifiedValueShapesDisjoint then the set of sibling shapes for Q is defined as the set
    of all values of the SPARQL property path sh:property/sh:qualifiedValueShape for any shape
    in ps minus the value of sh:qualifiedValueShape of Q itself.  The set of sibling shapes is
    empty otherwise." -/
def siblingShapes (G : Graph) (Q : Term) : List Term :=
  let declares := !(values G Q (sh "qualifiedValueShape")).isEmpty &&
    (!(values G Q (sh "qualifiedMinCount")).isEmpty || !(values G Q (sh "qualifiedMaxCount")).isEmpty)
  if declares && decide (trueT ∈ values G Q (sh "qualifiedValueShapesDisjoint")) then
    let ps := subjectsOf G (sh "property") Q
    let all := dedup ((ps.flatMap (fun p => values G p (sh "property"))).flatMap
                 (fun q => values G q (sh "qualifiedValueShape")))
    all.filter (fun x => !(decide (x ∈ values G Q (sh "qualifiedValueShape"))))
  else []

/-! ## 5.2.1 Prefix declarations -/

/-- 5.2.1 "A SHACL processor collects a set of prefix mappings as the union of all individual
    prefix mappings that are values of the SPARQL property path
    sh:prefixes/owl:imports*/sh:declare of the SPARQL-based constraint or validator."
    A mapping is a pair of the sh:prefix and sh:namespace values (lexical forms). -/
def prefixDecls (G : Graph) (x : Term) : List Term :=
  let starts := values G x (sh "prefixes")
  let reached := reachRounds (fun n => values G n (owl "imports")) ((nodes G).length + 2) starts
  dedup (reached.flatMap (fun n => values G n (sh "declare")))

def litLex : Term → Option String
  | .lit l => some l.lex
  | _ => none

def prefixMappings (G : Graph) (x : Term) : List (String × String) :=
  dedup ((prefixDecls G x).flatMap (fun d =>
    ((values G d (sh "prefix")).filterMap litLex).flatMap (fun p =>
      ((values G d (sh "namespace")).filterMap litLex).map (fun ns => (p, ns)))))

/-- 5.2.1 "If such a collection of prefix declarations contains multiple namespaces for the
    same value of sh:prefix, then the shapes graph is ill-formed." -/
def prefixConflict (G : Graph) (x : Term) : Bool :=
  let ms := prefixMappings G x
  ms.any (fun m => ms.any (fun m' => m.1 = m'.1 ∧ m.2 ≠ m'.2))

/-- 5.2.1 "A SHACL processor transforms the values of sh:select (and similar properties such
    as sh:ask) into SPARQL by prepending PREFIX declarations for all prefix mappings.  Each
    value of sh:prefix is turned into the PNAME_NS, while each value of sh:namespace is turned
    into the IRIREF in the PREFIX declaration." -/
def withPrefixes (G : Graph) (x : Term) (query : String) : String :=
  String.join ((prefixMappings G x).map (fun m => "PREFIX " ++ m.1 ++ ": <" ++ m.2 ++ ">\n")) ++ query

/-! ## 6.2.3 Validator selection -/

/-- 6.2.3 "For a given constraint, a validator is selected from the constraint component
    using the following rules, in order: For node shapes, use one of the values of
    sh:nodeValidator, if present.  For property shapes, use one of the values of
    sh:propertyValidator, if present.  Otherwise, use one of the values of sh:validator.
    If no suitable validator can be found, a SHACL-SPARQL processor ignores the constraint."
    "one of the values" is resolved by taking the first.  The flag returned says whether the
    validator was taken from sh:nodeValidator / sh:propertyValidator (whose values "must be
    SELECT-based validators", 6.2.3.1) or from sh:validator (whose values "must be ASK-based
    validators", 6.2.3.2). -/
def selectValidator (SG : Graph) (comp : Term) (propertyShape : Bool) : Option (Term × Bool) :=
  let first (p : String) := (values SG comp (sh p)).head?
  match (if propertyShape then first "propertyValidator" else first "nodeValidator") with
  | some v => some (v, true)
  | none => (first "validator").map (fun v => (v, false))

end Owl2Verify.SemWeb.Full.ShaclFull
