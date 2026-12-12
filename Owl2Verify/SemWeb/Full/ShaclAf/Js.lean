import Owl2Verify.SemWeb.Full.ShaclAf.Rules

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Js

  Secondary document: "SHACL JavaScript Extensions" (SHACL-JS), W3C Working Group Note
  08 June 2017, https://www.w3.org/TR/shacl-js/ .  Translated at the level of its interfaces:
  * 3 the JavaScript API for RDF: term objects (test functions, attributes, equals), the
    TermFactory, triple objects, graph objects with find and the iterator protocol, $data /
    $shapes, SHACL.nodeConformsToShape;
  * 4 JavaScript executables, sh:jsFunctionName, sh:jsLibrary, sh:JSLibrary (syntax rules);
  * 5 execution of a JavaScript function (argument mapping), of an executable, of libraries
    (once per engine, cycle failure);
  * 6 JavaScript-based constraints (validator, 6.3 mapping of results);
  * 7 JavaScript-based constraint components (validator selection and validation);
  * 8 JavaScript-based functions (result conversion);
  * 9 JavaScript rules; 10 JavaScript-based targets and target types;
  * Appendix A syntax rules.
  JavaScript itself (the language, its interpreter, HTTP) is a parameter (`JsEngine`); the
  values crossing the boundary are modelled by `JsVal`, with JavaScript numbers modelled as
  finite decimals (`Dec`), not IEEE doubles.  The hooks of `Ext` (Targets.lean) are filled by
  `jsExt`, so SHACL-JS plugs into the custom targets, functions and rules of SHACL-AF.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

/-! ## JavaScript values crossing the API boundary -/

/-- JavaScript values: undefined, null, Boolean, Number (finite decimals), String, an RDF
    term Object (3.1), a Triple Object (3.2), an Array, a plain Object (fields). -/
inductive JsVal where
  | undef
  | null
  | bool (b : Bool)
  | num (n : Dec)
  | str (s : String)
  | term (t : Term)
  | triple (t : Triple)
  | arr (xs : List JsVal)
  | obj (fields : List (String × JsVal))
deriving Repr

/-- Field lookup on a plain Object; `undefined` when absent. -/
def JsVal.field : JsVal → String → JsVal
  | .obj fs, k => ((fs.find? (fun f => f.1 = k)).map (·.2)).getD .undef
  | _, _ => .undef

/-! ## 3.1 RDF terms -/

/-- 3.1 test functions ".isURI()", ".isBlankNode()", ".isLiteral()". -/
def jsIsURI : Term → Bool | .iri _ => true | _ => false
def jsIsBlankNode : Term → Bool | .bnode _ => true | _ => false
def jsIsLiteral : Term → Bool | .lit _ => true | _ => false

/-- ASCII lower-casing (BCP 47 tags are ASCII). -/
def lowerAscii (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- 3.1 attributes: uri (3.1.1 "the IRI string"), id (3.1.2 "the blank node identifier as a
    string"), language (3.1.3 "a lowercase BCP-47 string ... or an empty string"), datatype
    ("a NamedNode representing the datatype IRI ... language-tagged strings have
    rdf:langString as their datatype"), lex ("the lexical form").  "the attributes ... are
    only defined for Objects that have matching types.  For example, the result of querying
    the uri of a blank node is undefined." -/
def jsAttr : Term → String → JsVal
  | .iri s, "uri" => .str s
  | .bnode i, "id" => .str i
  | .lit l, "language" => .str (lowerAscii l.lang)
  | .lit l, "datatype" => .term (.iri (if l.lang ≠ "" then rdfNS ++ "langString" else l.dt))
  | .lit l, "lex" => .str l.lex
  | _, _ => .undef

/-- 3.1 ".equals(other) ... returns true exactly if the underlying RDF terms are equal". -/
def jsTermEquals (t u : Term) : Bool := decide (t = u)

/-! ## 3.1.4 The TermFactory -/

/-- 3.1.4 "namedNode(uri) returns a NamedNode with the IRI provided as a string via uri." -/
def tfNamedNode (uri : String) : Term := .iri uri

/-- 3.1.4 "blankNode(id) returns a BlankNode with an optional identifier provided as a string
    via id.  If the id is omitted then the system generates a unique identifier."  `fresh`
    is the engine's generator (a parameter). -/
def tfBlankNode (fresh : String) (id : Option String) : Term := .bnode (id.getD fresh)

/-- 3.1.4 "literal(lex, languageOrDatatype) returns a Literal with the lexical form provided as
    a string via lex.  The second argument languageOrDatatype must be either a non-empty
    string, in which case the literal will have that value as its language tag, or a
    JavaScript NamedNode Object representing a datatype other than rdf:langString."  Other
    arguments are an error (exception). -/
def tfLiteral (lex : String) : JsVal → Except String Term
  | .str tag => if tag ≠ "" then .ok (langLit lex tag) else .error "TermFactory.literal: empty language"
  | .term (.iri dt) => if dt ≠ rdfNS ++ "langString" then .ok (typedLit lex dt)
                       else .error "TermFactory.literal: rdf:langString datatype"
  | _ => .error "TermFactory.literal: bad languageOrDatatype"

/-! ## 3.2 Triples -/

/-- 3.2 Triple attributes subject, predicate, object. -/
def jsTripleAttr (t : Triple) : String → JsVal
  | "subject" => .term t.s
  | "predicate" => .term t.p
  | "object" => .term t.o
  | _ => .undef

/-- 3.2 "equals returns true exactly if other has values for its attributes subject, predicate
    and object that return true when compared using equals() against the corresponding
    attribute values of the first triple, and false otherwise." -/
def jsTripleEquals (t : Triple) (other : JsVal) : Bool :=
  match other.field "subject", other.field "predicate", other.field "object", other with
  | _, _, _, .triple u => jsTermEquals t.s u.s && jsTermEquals t.p u.p && jsTermEquals t.o u.o
  | .term s, .term p, .term o, _ => jsTermEquals t.s s && jsTermEquals t.p p && jsTermEquals t.o o
  | _, _, _, _ => false

/-! ## 3.3 Graphs -/

/-- 3.3 "a function find which takes three parameters of type Object, all of which are
    optional": the matching triples (null / omitted = wildcard). -/
def jsFind (G : Graph) (s p o : Option Term) : List Triple :=
  G.filter (fun t => (s.all (· = t.s)) && (p.all (· = t.p)) && (o.all (· = t.o)))

/-- 3.3 "The result of the find function is an Iterator object". -/
structure JsIterator where
  rest : List Triple
  closed : Bool := false

def jsIter (G : Graph) (s p o : Option Term) : JsIterator := { rest := jsFind G s p o }

/-- 3.3 "next() either returns a Triple or null if the iteration has been exhausted."  "Once
    close() has been called, further calls to next() cause an exception." -/
def JsIterator.next (it : JsIterator) : Except String (Option Triple × JsIterator) :=
  if it.closed then .error "Iterator closed"
  else match it.rest with
    | [] => .ok (none, it)
    | t :: ts => .ok (some t, { it with rest := ts })

/-- 3.3 "close() terminates the Iterator and releases any resources allocated by it." -/
def JsIterator.close (it : JsIterator) : JsIterator := { it with closed := true }

/-- 3.3 "The close() function MUST always be called unless the iterator has already been walked
    to completion": an iterator still owing a close() call. -/
def JsIterator.mustClose (it : JsIterator) : Bool := !it.closed && !it.rest.isEmpty

/-- Walk an iterator to completion (fuel = remaining triples + 1). -/
def JsIterator.walk : Nat → JsIterator → Except String (List Triple)
  | 0, _ => .ok []
  | f + 1, it => match it.next with
    | .error e => .error e
    | .ok (none, _) => .ok []
    | .ok (some t, it') => match JsIterator.walk f it' with
      | .ok ts => .ok (t :: ts)
      | .error e => .error e

/-- Walking a fresh iterator yields exactly the triples of find. -/
theorem walk_fresh : ∀ ts : List Triple, JsIterator.walk (ts.length + 1) { rest := ts } = .ok ts
  | [] => rfl
  | t :: ts => by
    have ih := walk_fresh ts
    simp only [List.length_cons]
    rw [JsIterator.walk.eq_2]
    simp only [JsIterator.next, Bool.false_eq_true, ite_false]
    rw [ih]

/-- 3.3.1 / 3.3.2 / 8.2 the global variables during execution: "$data points at the
    JavaScript Graph Object representing the SHACL data graph", "$shapes points at ... the
    SHACL shapes graph"; "During the execution of a JavaScript function, the variable $data
    can be used to access the current query graph, while the variable $shapes is undefined."
    (`shapes = none`). -/
structure JsCtx where
  data : Graph
  shapes : Option Graph

/-! ## The JavaScript engine as a parameter -/

/-- JavaScript as a parameter.
    * `resolve url`: the code of a library URL (5: "By default this resolution mechanism MUST
      be performing an HTTP GET request against the given script URL"); `none` = failure.
    * `paramNames code fn`: the declared parameter names of function `fn` in the loaded code
      (`none` = no such function).
    * `call code fn args ctx`: invoke `fn` with positional arguments, the engine's globals
      ($data, $shapes, TermFactory, SHACL.nodeConformsToShape) given by `ctx` and `conforms`;
      `.error` = an exception.
    * `fresh`: generator of blank node identifiers for TermFactory.blankNode().
    * `wellFormed l`: l is a well-formed literal (XSD lexical spaces, a parameter).
    * `numberLex n`: the lexical form JavaScript gives a Number. -/
structure JsEngine where
  resolve : String → Option String
  paramNames : List String → String → Option (List String)
  call : List String → String → List JsVal → JsCtx → (Term → Term → Bool) → Except String JsVal
  wellFormed : Literal → Bool
  numberLex : Dec → String

/-- 3.4 "SHACL.nodeConformsToShape(node, shape) ... The result of this function is true if and
    only if node conforms to the shape, and false otherwise." -/
def nodeConformsToShape (C : ShaclCore) (SG DG : Graph) (node shape : Term) : Bool := C.conforms SG DG node shape

/-! ## 4 Representing JavaScript in RDF -/

/-- 4 / 7.2 / 8.2 / 10: the SHACL-JS class hierarchy stated in the text: sh:JSValidator and
    sh:JSFunction are subclasses of sh:JSExecutable (7.2, 8.2), sh:JSTargetType of
    sh:TargetType (10.2). -/
def jsVocabulary : Graph :=
  [ ⟨sh "JSValidator", rdfs "subClassOf", sh "JSExecutable"⟩,
    ⟨sh "JSFunction", rdfs "subClassOf", sh "JSExecutable"⟩,
    ⟨sh "JSTargetType", rdfs "subClassOf", sh "TargetType"⟩ ]

/-- 4 "SHACL instances of this class are called JavaScript executables"; 6 "Each JavaScript-
    based constraint is also a JavaScript executable"; 9 JavaScript rules and 10 targets and
    target types "have the same syntax rules as JavaScript executables".  The executables of a
    shapes graph: values of sh:js, and SHACL instances (with the vocabulary above) of
    sh:JSExecutable, sh:JSRule, sh:JSTarget, sh:JSTargetType. -/
def jsExecutables (SG : Graph) : List Term :=
  let G := SG ++ jsVocabulary
  dedup (allValuesOf SG (sh "js") ++ (allSubjectsOf SG (rdf "type")).filter (fun x =>
    isShaclInstance G x (sh "JSExecutable") || isShaclInstance G x (sh "JSRule") ||
    isShaclInstance G x (sh "JSTarget") || isShaclInstance G x (sh "JSTargetType")))

/-- 4.1 "the property sh:jsFunctionName": the function name. -/
def jsFunctionName (SG : Graph) (x : Term) : Option String :=
  match values SG x (sh "jsFunctionName") with
  | [v] => stringValue v
  | _ => none

/-- 4.3 "The values of the property sh:jsLibraryURL are literals with datatype xsd:anyURI." -/
def isAnyURILit : Term → Bool
  | .lit l => l.dt = xsd "anyURI" && l.lang = ""
  | _ => false

/-- Appendix A of SHACL-JS: every syntax rule with its offending nodes.
    jsFunctionName-count "Every JavaScript executable must have exactly one value for the
    property sh:jsFunctionName."; jsFunctionName-datatype "... literals with datatype
    xsd:string."; jsLibrary-minCount "at least one value for the property sh:jsLibrary";
    jsLibrary-nodeKind "IRIs or blank nodes"; jsLibrary-class "well-formed SHACL instances of
    the class sh:JSLibrary"; jsLibraryURL-datatype "literals with datatype xsd:anyURI";
    JSTarget / JSTargetType "the same syntax rules as JavaScript executables" (covered by the
    executables list; "The function must return a JavaScript Array where each member is an RDF
    term Object" is a run-time condition, checked in `jsArrayTerms`). -/
def jsSyntaxViolations (SG : Graph) : List (String × List Term) :=
  let xs := jsExecutables SG
  [ ("jsFunctionName-count", xs.filter (fun x => (values SG x (sh "jsFunctionName")).length != 1)),
    ("jsFunctionName-datatype", (allValuesOf SG (sh "jsFunctionName")).filter (fun v => !isXsdString v)),
    ("jsLibrary-minCount", xs.filter (fun x => (values SG x (sh "jsLibrary")).isEmpty)),
    ("jsLibrary-nodeKind", (allValuesOf SG (sh "jsLibrary")).filter (fun v => !v.isResource)),
    ("jsLibrary-class", (allValuesOf SG (sh "jsLibrary")).filter (fun v => !isShaclInstance SG v (sh "JSLibrary"))),
    ("jsLibraryURL-datatype", (allValuesOf SG (sh "jsLibraryURL")).filter (fun v => !isAnyURILit v)) ]

/-! ## 5 Executing JavaScript -/

/-- 5 "Execution of a JavaScript function: Let args be a mapping of variable names to RDF
    nodes.  The result of the execution of a JavaScript function using args is the result of
    the invocation of the JavaScript function, matching each variable name in args to
    parameter values in the function's signature.  A JavaScript parameter matches a variable
    name if its name is equal to the concatenation of "$" and the variable name."  Unmatched
    parameters receive undefined (the example of Sec. 5). -/
def bindArgs (params : List String) (args : List (String × Term)) : List JsVal :=
  params.map (fun pn => match args.find? (fun a => "$" ++ a.1 = pn) with
    | some a => .term a.2
    | none => .undef)

/-- Engine state: the libraries already executed, and the code loaded so far. -/
structure JsState where
  libs : List Term := []
  code : List String := []

/-- 5 "Execution of a JavaScript library: Within the same JavaScript engine, the same
    JavaScript library MUST NOT be executed more than once.  When a JavaScript library is
    executed, all its values for sh:jsLibraryURL must be resolved into JavaScript code ... A
    failure MUST be reported if the SHACL processor encounters a cyclic dependency between
    libraries."  Libraries "may depend on each other by declaring further sh:jsLibrary
    triples" (4.3); dependencies are executed first (the text fixes no order, Observation 17).
    `stk` holds the libraries being executed (cycle detection). -/
def execLibList (one : Term → JsState → Except String JsState) : List Term → JsState → Except String JsState
  | [], st => .ok st
  | l :: ls, st => match one l st with
    | .error e => .error e
    | .ok st' => execLibList one ls st'

def execLibraries (E : JsEngine) (SG : Graph) : Nat → List Term → List Term → JsState → Except String JsState
  | 0, _, [], st => .ok st
  | 0, _, _ :: _, _ => .error "library nesting too deep"
  | f + 1, stk, ls, st =>
    execLibList (fun l st =>
      if decide (l ∈ stk) then .error "failure: cyclic dependency between libraries"
      else if decide (l ∈ st.libs) then .ok st
      else
        match execLibraries E SG f (l :: stk) (values SG l (sh "jsLibrary")) st with
        | .error e => .error e
        | .ok st' =>
          let urls := (values SG l (sh "jsLibraryURL")).filterMap litLex
          match mapAll E.resolve urls with
          | none => .error "failure: library URL could not be resolved"
          | some codes => .ok { libs := st'.libs ++ [l], code := st'.code ++ codes }) ls st

/-- Fuel for library execution: terms of the shapes graph plus two, times two. -/
def libFuel (SG : Graph) : Nat := 2 * ((allTerms SG).length + 2)

/-- 5 "Execution of a JavaScript executable: The execution of a JavaScript executable consists
    of executing any JavaScript libraries that are values of sh:jsLibrary (including the
    libraries referenced by those libraries), followed by the execution of the JavaScript
    function that has the same name as the value of sh:jsFunctionName.  The result of the
    latter is the result of executing the executable."  Arguments by name (`args`). -/
def execExecutable (E : JsEngine) (C : ShaclCore) (SG : Graph) (ctx : JsCtx) (st : JsState)
    (x : Term) (args : List (String × Term)) : Except String (JsVal × JsState) :=
  match execLibraries E SG (libFuel SG) [] (values SG x (sh "jsLibrary")) st with
  | .error e => .error e
  | .ok st' =>
    match jsFunctionName SG x with
    | none => .error "ill-formed: sh:jsFunctionName"
    | some fn =>
      match E.paramNames st'.code fn with
      | none => .error ("ReferenceError: " ++ fn)
      | some ps =>
        match E.call st'.code fn (bindArgs ps args) ctx (C.conforms SG ctx.data) with
        | .ok v => .ok (v, st')
        | .error e => .error e

/-- The same with positional arguments (used by 9.2 "the focus node as the first (and only)
    argument"). -/
def execExecutablePos (E : JsEngine) (C : ShaclCore) (SG : Graph) (ctx : JsCtx) (st : JsState)
    (x : Term) (args : List JsVal) : Except String (JsVal × JsState) :=
  match execLibraries E SG (libFuel SG) [] (values SG x (sh "jsLibrary")) st with
  | .error e => .error e
  | .ok st' =>
    match jsFunctionName SG x with
    | none => .error "ill-formed: sh:jsFunctionName"
    | some fn =>
      match E.call st'.code fn args ctx (C.conforms SG ctx.data) with
      | .ok v => .ok (v, st')
      | .error e => .error e

/-! ## 6 JavaScript-based constraints -/

/-- 6 "Constraint Component IRI: sh:JSConstraintComponent", parameter sh:js. -/
def jsConstraintComponent : Term := sh "JSConstraintComponent"

/-- SHACL 3.6.2 / 6.3: messages "from the shape S following the rules defined by [shacl]"
    (the values of sh:message of S). -/
def shapeMessages (SG : Graph) (s : Term) : List Term := values SG s (sh "message")

/-- 6.3 "To create a validation result ?r, ... using the provided focus node F as value for
    sh:focusNode, deriving sh:resultSeverity from the sh:severity of the shape S in the shapes
    graph (using sh:Violation as default), and setting the sh:resultPath,
    sh:sourceConstraintComponent and sh:sourceShape following the rules defined by [shacl].
    If the result is produced by a JavaScript-based constraint, then set sh:sourceConstraint
    to the value of sh:js of the constraint C in the shapes graph." -/
def jsBaseResult (SG : Graph) (s comp f : Term) (c : Option Term) : Result :=
  { focusNode := f, sourceShape := s, sourceConstraint := c, sourceConstraintComponent := comp,
    resultPath := (values SG s (sh "path")).head?,
    severity := ((values SG s (sh "severity")).head?).getD (sh "Violation") }

/-- 6.3 "If R is a JavaScript Object (not a String): Create a validation result ?r.  If R.value
    is an RDF term object ?v, add a triple ?r sh:value ?v.  If R.message is a JavaScript
    String, add a triple ?r sh:resultMessage ?s ... Otherwise, add triples ?r sh:resultMessage
    ?m from the shape S following the rules defined by [shacl].  If the shape S is a node shape
    and R.path is an RDF NamedNode object ?path, add a triple ?r sh:resultPath ?path." -/
def jsObjectResult (base : Result) (isNodeShape : Bool) (dfltMsgs : List Term) (R : JsVal) : Result :=
  let r1 := match R.field "value" with | .term v => { base with value := some v } | _ => base
  let r2 := match R.field "message" with
    | .str m => { r1 with messages := [strLit m] }
    | _ => { r1 with messages := dfltMsgs }
  match isNodeShape, R.field "path" with
  | true, .term (.iri p) => { r2 with resultPath := some (.iri p) }
  | _, _ => r2

/-- 6.3 "The following rules define how to construct validation results from a given
    JavaScript function result R in the context of a given constraint C in a shape S, a focus
    node F and a value node V."  String / Array / Object / false; any other result (true,
    undefined, null, a Number) produces no result (the text has no rule for them,
    Observation 18). -/
def jsResults (base : Result) (isNodeShape : Bool) (dfltMsgs : List Term) (V : Term) : JsVal → List Result
  | .str m => [{ base with messages := [strLit m], value := some V }]
  | .arr rs => rs.map (jsObjectResult base isNodeShape dfltMsgs)
  | .bool false => [{ base with value := some V, messages := dfltMsgs }]
  | .obj fs => [jsObjectResult base isNodeShape dfltMsgs (.obj fs)]
  | _ => []

/-- A shape is a node shape iff it has no sh:path (SHACL 2.2 / 2.3). -/
def isNodeShapeAt (SG : Graph) (s : Term) : Bool := (values SG s (sh "path")).isEmpty

/-- 6.2 TEXTUAL DEFINITION "There are no validation results if the JavaScript-based constraint
    has true as a value for the property sh:deactivated.  Otherwise, for each focus node F and
    each value node V for F, execute the constraint's JavaScript function using the argument
    mapping { "this" : F, "value" : V }.  Construct validation results for each result
    returned by these function calls.  Report a failure if the execution of the JavaScript
    function results in an exception."  `focusValues` lists each focus node with its value
    nodes (SHACL Core 3.7). -/
def jsConstraintResults (E : JsEngine) (C : ShaclCore) (SG DG : Graph) (s c : Term)
    (focusValues : List (Term × List Term)) : Except String (List Result) :=
  if isDeactivated SG c then .ok [] else
  let pairs := focusValues.flatMap (fun fv => fv.2.map (fun v => (fv.1, v)))
  let ctx : JsCtx := { data := DG, shapes := some SG }
  let one (fv : Term × Term) : Except String (List Result) :=
    match execExecutable E C SG ctx {} c [("this", fv.1), ("value", fv.2)] with
    | .error e => .error ("failure: " ++ e)
    | .ok (R, _) =>
      .ok (jsResults (jsBaseResult SG s jsConstraintComponent fv.1 (some c)) (isNodeShapeAt SG s)
        (shapeMessages SG s ++ (if (shapeMessages SG s).isEmpty then values SG c (sh "message") else [])) fv.2 R)
  (exMapAll one pairs).map List.flatten

/-! ## 7 JavaScript-based constraint components -/

/-- SHACL 6.2.3 validator selection (copied): "For node shapes, use one of the values of
    sh:nodeValidator, if present.  For property shapes, use one of the values of
    sh:propertyValidator, if present.  Otherwise, use one of the values of sh:validator."
    Restricted to JavaScript validators (SHACL instances of sh:JSValidator); the flag says
    whether the choice came from sh:propertyValidator. -/
def selectJsValidator (SG : Graph) (comp : Term) (propertyShape : Bool) : Option (Term × Bool) :=
  let js (p : String) := (values SG comp (sh p)).filter (fun v => isShaclInstance (SG ++ jsVocabulary) v (sh "JSValidator"))
  match (if propertyShape then (js "propertyValidator").head? else (js "nodeValidator").head?) with
  | some v => some (v, propertyShape)
  | none => ((js "validator").head?).map (fun v => (v, false))

/-- The parameter bindings of a constraint of component comp at shape s: parameter name ↦ the
    value of s for the parameter (first value). -/
def componentBindings (SG : Graph) (comp s : Term) : List (String × Term) :=
  (parameterDecls SG comp).filterMap (fun d =>
    match declPath SG d, parameterName SG d with
    | some p, some n => ((values SG s p).head?).map (fun v => (n, v))
    | _, _ => none)

/-- 7.3 TEXTUAL DEFINITION "Let ?E be the JavaScript executable selected for the constraint
    component ?C based on the rules outlined in section 6.2.3 of [shacl].  If the shape is a
    property shape and the shapes graph contains a triple ?C sh:propertyValidator ?E then let
    path be the value of sh:path at the shape in the shapes graph, and execute ?E for each
    focus node F using a mapping { "this" : F, "path" : path }. ... Otherwise, for each focus
    node F and each value node V, execute ?E using a mapping { "this" : F, "value" : V }."
    With `withParams = false` the mapping is exactly the text's; with `withParams = true` the
    component's parameter values are added (needed by the document's own example, whose
    function reads $maxLength: Observation 19).  Messages: the shape's sh:message, else the
    validator's with {$param} filled in (SHACL 6.2.2 / 6.3). -/
def jsComponentResults (E : JsEngine) (C : ShaclCore) (withParams : Bool) (SG DG : Graph) (s comp : Term)
    (focusValues : List (Term × List Term)) : Except String (List Result) :=
  let propShape := !isNodeShapeAt SG s
  match selectJsValidator SG comp propShape with
  | none => .ok []
  | some (ev, viaProp) =>
    let ps := if withParams then componentBindings SG comp s else []
    let msgs := if (shapeMessages SG s).isEmpty
      then (values SG ev (sh "message")).map (fun m => match stringValue m with
        | some t => strLit (fillTemplate (componentBindings SG comp s) t) | none => m)
      else shapeMessages SG s
    let ctx : JsCtx := { data := DG, shapes := some SG }
    let base (f : Term) := jsBaseResult SG s comp f none
    let calls : List (Term × Term × List (String × Term)) :=
      if propShape && viaProp then
        match (values SG s (sh "path")).head? with
        | some path => focusValues.map (fun fv => (fv.1, fv.1, [("this", fv.1), ("path", path)] ++ ps))
        | none => []
      else focusValues.flatMap (fun fv => fv.2.map (fun v => (fv.1, v, [("this", fv.1), ("value", v)] ++ ps)))
    let one (c : Term × Term × List (String × Term)) : Except String (List Result) :=
      match execExecutable E C SG ctx {} ev c.2.2 with
      | .error e => .error ("failure: " ++ e)
      | .ok (R, _) => .ok (jsResults (base c.1) (!propShape) msgs c.2.1 R)
    (exMapAll one calls).map List.flatten

/-! ## 8 JavaScript-based functions -/

/-- 8.2 "Each SHACL instance of sh:JSFunction in a shapes graph, that is an IRI, declares one
    function." -/
def isJsFunction (SG : Graph) (f : Term) : Bool := f.isIRI && isShaclInstance SG f (sh "JSFunction")

/-- Canonical lexical form of a decimal (for 8.2 "an xsd:decimal literal with the given value
    as lexical form"). -/
def decLex (d : Dec) : String :=
  let neg := decide (d.mant < 0)
  let n := d.mant.natAbs
  let digits := (toString n).toList
  let padded := List.replicate (d.exp + 1 - min digits.length (d.exp + 1)) '0' ++ digits
  let ip := padded.take (padded.length - d.exp)
  let fp := padded.drop (padded.length - d.exp)
  (if neg then "-" else "") ++ String.ofList ip ++ (if d.exp = 0 then "" else "." ++ String.ofList fp)

/-- 8.2 "The JavaScript result R of the execution of the function is turned into an RDF node
    using the following rules: If R is a String: return an xsd:string literal with the string
    as its lexical form.  If R is an Object representing an RDF node: return R.  If R is a
    Number and the function declares a sh:returnType T and the Number can be converted to a
    well-formed literal with datatype T: return a literal with datatype T and the given value
    as lexical form.  If R is a Number that can be converted to a well-formed literal with
    datatype xsd:decimal: return an xsd:decimal literal with the given value as lexical form.
    If R is a Boolean: return an xsd:boolean literal with the given value as lexical form.
    Otherwise: return no result." -/
def jsFunctionResult (E : JsEngine) (returnType : Option Term) : JsVal → Option Term
  | .str s => some (strLit s)
  | .term t => some t
  | .num n =>
    let lex := E.numberLex n
    let viaT := match returnType with
      | some (.iri T) => if E.wellFormed { lex := lex, dt := T } then some (typedLit lex T) else none
      | _ => none
    match viaT with
    | some t => some t
    | none => if E.wellFormed { lex := lex, dt := xsd "decimal" } then some (typedLit lex (xsd "decimal")) else none
  | .bool v => some (if v then trueT else falseT)
  | _ => none

/-- 8.2 a call of JavaScript-based function f: parameters "declared using sh:parameter in the
    same way as the parameters of constraint components" (order of SHACL-AF 5.2, names = local
    names), mandatory parameters as in SHACL-AF 5.2, $shapes undefined; an exception gives no
    result. -/
def callJsFunction (E : JsEngine) (C : ShaclCore) (SG DG : Graph) (f : Term) (args : List (Option Term)) : Option Term :=
  let ds := orderedParams C SG f
  if !mandatoryPresent SG ds args then none else
  match execExecutable E C SG { data := DG, shapes := none } {} f (functionPrebinding SG ds args) with
  | .ok (R, _) => jsFunctionResult E ((values SG f (sh "returnType")).head?) R
  | .error _ => none

/-! ## 9 JavaScript rules -/

/-- 9 "a rule type called JavaScript rules", sh:JSRule. -/
def jsRuleType : Term := sh "JSRule"

/-- 9.2 "If O is an Array: Infer a new triple with subject O[0], predicate O[1] and object
    O[2].  If O is another Object: Infer a new triple with subject O.subject, predicate
    O.predicate and object O.object."  Members whose positions are not RDF term Objects give
    no triple. -/
def jsTripleOf : JsVal → Option Triple
  | .arr (.term s :: .term p :: .term o :: _) => some ⟨s, p, o⟩
  | .triple t => some t
  | O => match O.field "subject", O.field "predicate", O.field "object" with
    | .term s, .term p, .term o => some ⟨s, p, o⟩
    | _, _, _ => none

/-- 9.2 TEXTUAL DEFINITION "Prior to execution, ensure that all JavaScript libraries for the
    rule (specified via sh:jsLibrary) have been executed.  For each focus node, execute the
    JavaScript function specified as the value of sh:jsFunctionName at the rule in the shapes
    graph, using the focus node as the first (and only) argument into the function.  If the
    result R of the function call is an Array then for each member O of this Array apply the
    instructions below." -/
def execJsRule (E : JsEngine) (C : ShaclCore) (SG DG : Graph) (r focus : Term) : Except String Graph :=
  match execExecutablePos E C SG { data := DG, shapes := some SG } {} r [.term focus] with
  | .error e => .error ("failure: " ++ e)
  | .ok (.arr os, _) => .ok (dedup (os.filterMap jsTripleOf))
  | .ok _ => .ok []

/-! ## 10 JavaScript-based custom targets -/

/-- 10.1 / 10.2 "The function must return a JavaScript Array where each member is an RDF term
    Object."  `none` if the result is not such an Array. -/
def jsArrayTerms : JsVal → Option (List Term)
  | .arr xs => mapAll (fun x => match x with | .term t => some t | _ => none) xs
  | _ => none

/-- 10.1 "Custom targets that are SHACL instances of sh:JSTarget are called JavaScript-based
    targets."  TEXTUAL DEFINITION "Let T be a JavaScript-based target.  The target nodes of T
    are the nodes in the Array returned by its execution against the data graph." -/
def jsTargetNodes (E : JsEngine) (C : ShaclCore) (SG DG : Graph) (t : Term) : Option (List Term) :=
  match execExecutable E C SG { data := DG, shapes := some SG } {} t [] with
  | .ok (R, _) => (jsArrayTerms R).map dedup
  | .error _ => none

/-- 10.2 "there is a class sh:JSTargetType declared as rdfs:subClassOf sh:TargetType for
    JavaScript-based target types."  The JavaScript-based target types of a target t. -/
def jsTargetTypesOf (SG : Graph) (t : Term) : List Term :=
  (shaclTypes SG t).filter (fun y => isShaclInstance SG y (sh "JSTargetType"))

/-- 10.2 TEXTUAL DEFINITION "Let T be a JavaScript-based target of target type Y.  The target
    nodes of T are the nodes in the Array returned by the execution of Y against the data
    graph. ... all parameter values of T are mapped to the JavaScript arguments by the local
    name of the parameter property (for example, ex:country is passed into the function as
    values of $country)." -/
def jsTargetTypeNodes (E : JsEngine) (C : ShaclCore) (SG DG : Graph) (y t : Term) : Option (List Term) :=
  match execExecutable E C SG { data := DG, shapes := some SG } {} y (componentBindings SG y t) with
  | .ok (R, _) => (jsArrayTerms R).map dedup
  | .error _ => none

/-! ## SHACL-JS as an extension of SHACL-AF -/

/-- The SHACL-AF extension hooks filled by SHACL-JS: JavaScript-based targets and target types
    (10), JavaScript-based functions (8), and the rule type sh:JSRule (9). -/
def jsExt (E : JsEngine) (C : ShaclCore) : Ext where
  customTarget := fun SG DG t =>
    if isShaclInstance SG t (sh "JSTarget") then jsTargetNodes E C SG DG t
    else match jsTargetTypesOf SG t with
      | [] => none
      | ys => let rs := ys.map (fun y => jsTargetTypeNodes E C SG DG y t)
              if rs.all Option.isSome then some (dedup (rs.flatMap (·.getD []))) else none
  function := fun SG DG f args => if isJsFunction SG f then some (callJsFunction E C SG DG f args) else none
  ruleType := fun T => if T = jsRuleType then some (fun SG DG r focus => execJsRule E C SG DG r focus) else none

end Owl2Verify.SemWeb.Full.ShaclAf
