import Owl2Verify.SemWeb.Full.Rml.Toy
import Owl2Verify.SemWeb.Full.Rml.Graph

/-!
  Owl2Verify.SemWeb.Full.Rml.Fnml

  Part 11: RML-FNML (Draft Community Group Report 07 December 2026).  The syntax
  (`Expr.function`, `FunctionExecution`, `Input`, `TermMap.condition`) is in `Syntax.lean`, the
  evaluation (`evalFunction`, `applyCondition`, FNML §3.1 default term type) in `Eval.lean`, the
  reading of `rml:functionExecution`, `rml:input`, `rml:function`, ... in `Graph.lean`.
  This file gives the §5.2 built-in functions, the §5.1 FnO declarations as data, and checks the
  examples of §2, §4 and §6.  FnO function implementations are a PARAMETER of the environment
  (`Env.fnImpl`); the built-ins below are one instance.
-/

namespace Owl2Verify.SemWeb.Full.Rml

/-- FNML §1.1 namespaces. -/
def fnoNs : String := "https://w3id.org/function/ontology#"
def rmlFn (l : String) : String := "http://w3id.org/rml/fn/" ++ l
def grel (l : String) : String := "http://users.ugent.be/~bjdmeest/function/grel.ttl#" ++ l

/-- FNML §5.2 built-in function declarations: `rml-fn:isNull`, `rml-fn:isNotNull` (parameter
    `rml-fn:param`), `rml-fn:equals`, `rml-fn:notEquals` (`rml-fn:param`, `rml-fn:compared`), all
    returning `rml-fn:boolOut`; `rml-fn:IF` (`rml-fn:boolParam`, `rml-fn:thenValue`,
    `rml-fn:elseValue`) returning `rml-fn:resultOut`. -/
def builtinDecls : List (String × FnDecl) :=
  [ (rmlFn "isNull", ⟨[rmlFn "param"], [rmlFn "boolOut"]⟩),
    (rmlFn "isNotNull", ⟨[rmlFn "param"], [rmlFn "boolOut"]⟩),
    (rmlFn "equals", ⟨[rmlFn "param", rmlFn "compared"], [rmlFn "boolOut"]⟩),
    (rmlFn "notEquals", ⟨[rmlFn "param", rmlFn "compared"], [rmlFn "boolOut"]⟩),
    (rmlFn "IF", ⟨[rmlFn "boolParam", rmlFn "thenValue", rmlFn "elseValue"], [rmlFn "resultOut"]⟩) ]

def argOf {V : Type} (args : List (String × V)) (p : String) : Option V :=
  (args.find? (·.1 = p)).map (·.2)

/-- FNML §5.2 built-in function semantics over a data model.
    * isNull: "Returns true if the input is null or empty; otherwise false";
    * isNotNull: "Returns true if the input is not null and not empty";
    * equals: "Returns true if the two inputs are equal according to SPARQL operator semantics"
      (SPARQL `=` is a PARAMETER: `eq`);
    * notEquals: "Returns true if the two inputs are not equal";
    * IF: "Returns thenValue if boolParam evaluates to true; otherwise returns elseValue".
    `bool b` builds the `xsd:boolean` value.  An absent required input makes the call fail. -/
def builtinImpl {V : Type} (dm : DataModel V) (eq : V → V → Bool) (bool : Bool → V)
    (f : String) (args : List (String × V)) : Option (List (String × V)) :=
  let empty (v : V) : Bool := dm.isNull v || dm.lexical v = ""
  if f = rmlFn "isNull" then
    (argOf args (rmlFn "param")).map fun v => [(rmlFn "boolOut", bool (empty v))]
  else if f = rmlFn "isNotNull" then
    (argOf args (rmlFn "param")).map fun v => [(rmlFn "boolOut", bool (!empty v))]
  else if f = rmlFn "equals" then
    match argOf args (rmlFn "param"), argOf args (rmlFn "compared") with
    | some a, some b => some [(rmlFn "boolOut", bool (eq a b))]
    | _, _ => none
  else if f = rmlFn "notEquals" then
    match argOf args (rmlFn "param"), argOf args (rmlFn "compared") with
    | some a, some b => some [(rmlFn "boolOut", bool (!eq a b))]
    | _, _ => none
  else if f = rmlFn "IF" then
    match argOf args (rmlFn "boolParam") with
    | some b =>
      if dm.asBool b = some true then (argOf args (rmlFn "thenValue")).map fun v => [(rmlFn "resultOut", v)]
      else (argOf args (rmlFn "elseValue")).map fun v => [(rmlFn "resultOut", v)]
    | none => none
  else none

/-- FNML §5.1 FnO function declaration as data ("its fno:expects property points to an RDF list of
    fno:Parameter entities; its fno:returns property points to an RDF list of fno:Output
    entities"), read from an FnO graph. -/
def readFnDecl (g : Graph) (f : Term) : FnDecl :=
  { expects := ((objs g f (fnoNs ++ "expects")).head?.map (readList g 100)).getD [] |>.map nodeName
    returns := ((objs g f (fnoNs ++ "returns")).head?.map (readList g 100)).getD [] |>.map nodeName }

/-- FNML §4.2.1 equivalence "The rml:condition property is functionally equivalent to wrapping the
    expression map in a ternary conditional function execution (rml-fn:IF)", at the level of
    one value: with a single condition result `b` and an absent else value, the condition filter
    and `rml-fn:IF` agree. -/
theorem condition_eq_IF {V : Type} (dm : DataModel V) (eq : V → V → Bool) (bool : Bool → V)
    (b v : V) :
    applyCondition [dm.asBool b] [v] =
      ((builtinImpl dm eq bool (rmlFn "IF") [(rmlFn "boolParam", b), (rmlFn "thenValue", v)]).getD []).map (·.2) := by
  unfold applyCondition builtinImpl argOf
  by_cases h : dm.asBool b = some true <;> simp [h, rmlFn]

end Owl2Verify.SemWeb.Full.Rml

namespace Owl2Verify.SemWeb.Full.Rml.FnmlExamples

open Owl2Verify.SemWeb.Full.Rml Owl2Verify.SemWeb.Full.Rml.Toy

def ex (l : String) : String := "http://example.com/" ++ l

def upper (s : String) : String := String.ofList (s.toList.map Char.toUpper)

/-- Replace every occurrence of `find` (non-empty) by `rep`. -/
def replaceAll (find rep : List Char) : Nat → List Char → List Char
  | 0, l => l
  | _ + 1, [] => []
  | n + 1, c :: cs =>
    if find ≠ [] ∧ find.isPrefixOf (c :: cs) then rep ++ replaceAll find rep n ((c :: cs).drop find.length)
    else c :: replaceAll find rep n cs

/-- A toy FnO implementation: the built-ins (SPARQL `=` on JSON values approximated by equal
    lexical forms), GREL `toUppercase`, `string_replace`, and an example address parser.  The
    non-built-in functions return no value on a null input. -/
def toyImpl (f : String) (args : List (String × JV)) : Option (List (String × JV)) :=
  let lex (p : String) : Option String := (argOf args p).map JV.lex
  if (strStartsWith f (grel "") || strStartsWith f (ex "")) && args.any (·.2 = .null) then none
  else if f = grel "toUppercase" then
    (lex (grel "valueParam")).map fun s => [(grel "stringOut", .str (upper s))]
  else if f = grel "string_replace" then
    match lex (grel "valueParam"), lex (grel "param_find"), lex (grel "param_replace") with
    | some s, some a, some b =>
      some [(grel "stringOut", .str (String.ofList (replaceAll a.toList b.toList (s.length + 1) s.toList)))]
    | _, _, _ => none
  else if f = ex "parseAddress" then
    (lex (ex "addressParam")).map fun s =>
      match splitChar ',' s.toList with
      | [a, b] => [(ex "streetOut", .str (String.ofList a)), (ex "cityOut", .str (String.ofList (b.drop 1)))]
      | _ => []
  else builtinImpl jvModel (fun a b => a.lex == b.lex) .bool f args

def toyDecls (f : String) : Option FnDecl :=
  if f = grel "toUppercase" then some ⟨[grel "valueParam"], [grel "stringOut"]⟩
  else if f = ex "parseAddress" then some ⟨[ex "addressParam"], [ex "streetOut", ex "cityOut"]⟩
  else (builtinDecls.find? (·.1 = f)).map (·.2)

def people : List It :=
  [ [("id", [.str "1"]), ("name", [.str "alice smith"]), ("fullAddress", [.str "Main St 1, Ghent"])],
    [("id", [.str "2"]), ("name", [.str "bob jones"]), ("fullAddress", [.str "High St 2, Liège"])],
    [("id", [.str "3"]), ("name", [.null]), ("fullAddress", [.null])] ]

def envP : Env It JV := mkEnv [("people.json", people)] none toyDecls toyImpl

def personTM (oms : List (String × TermMap)) : TriplesMap :=
  { name := "Person_Mapping", logicalSource := some (jsonSource "people.json" "$[*]")
    subjectMap := { tm := .tpl "http://example.com/person/{id}" }
    predicateObjectMaps := oms.map fun (p, om) =>
      { predicateMaps := [.constIRI (ex p)], objectMaps := [.term om] } }

def p (n : String) : Term := I ("http://example.com/person/" ++ n)

/-- `rml:functionExecution [ rml:function f ; rml:input [ rml:parameter q ; rml:inputValueMap iv ] ... ]`. -/
def exec (f : String) (ins : List (String × TermMap)) (name : Option String := none) : FunctionExecution :=
  .mk name (.constIRI f) (ins.map fun (q, iv) => .mk (.constIRI q) iv)

def fnMap (fe : FunctionExecution) (ret : Option String) : TermMap :=
  .ofExpr (.function fe (ret.map TermMap.constIRI))

def upperExec : FunctionExecution := exec (grel "toUppercase") [(grel "valueParam", .ref "name")]

/-- FNML §2.1: without transformation the titles are the raw names; with `grel:toUppercase` they
    are "ALICE SMITH", "BOB JONES" (§3.1: a function-valued object map defaults to rml:Literal). -/
theorem fnml_2_1 :
    (outputDataset envP { triplesMaps := [personTM [("title", .ref "name")]] } {}).dflt =
      [T (p "1") (I (ex "title")) (S "alice smith"), T (p "2") (I (ex "title")) (S "bob jones")] ∧
    (outputDataset envP { triplesMaps := [personTM [("title", fnMap upperExec (some (grel "stringOut")))]] } {}).dflt =
      [T (p "1") (I (ex "title")) (S "ALICE SMITH"), T (p "2") (I (ex "title")) (S "BOB JONES")] ∧
    termTypeOf .object (fnMap upperExec none) = .literal := by
  decide +kernel

/-- FNML §4.1.1 "If rml:returnMap and rml:return are omitted, the first return value declared in
    the fno:returns list of the referenced function is used by default." -/
theorem fnml_default_return :
    (outputDataset envP { triplesMaps := [personTM [("street", fnMap (exec (ex "parseAddress")
      [(ex "addressParam", .ref "fullAddress")]) none)]] } {}).dflt =
      [T (p "1") (I (ex "street")) (S "Main St 1"), T (p "2") (I (ex "street")) (S "High St 2")] := by
  decide +kernel

/-- FNML §4.5 Example 2: the uppercase function with the condition `rml-fn:isNotNull` on `name`;
    the third record (null name) generates nothing. -/
theorem fnml_4_5 :
    let cond := fnMap (exec (rmlFn "isNotNull") [(rmlFn "param", .ref "name")]) (some (rmlFn "boolOut"))
    (outputDataset envP { triplesMaps :=
      [personTM [("title", (fnMap upperExec (some (grel "stringOut"))).withCondition cond)]] } {}).dflt =
      [T (p "1") (I (ex "title")) (S "ALICE SMITH"), T (p "2") (I (ex "title")) (S "BOB JONES")] := by
  decide +kernel

/-- FNML §5.2 `rml-fn:isNull` sees null inputs: as a condition it selects only the record whose
    name is null. -/
theorem fnml_isNull :
    let cond := fnMap (exec (rmlFn "isNull") [(rmlFn "param", .ref "name")]) (some (rmlFn "boolOut"))
    (outputDataset envP { triplesMaps :=
      [personTM [("noName", (TermMap.const (S "unknown")).withCondition cond)]] } {}).dflt =
      [T (p "3") (I (ex "noName")) (S "unknown")] := by
  decide +kernel

/-- FNML §4.2 the condition example and its `rml-fn:IF` rewriting.  With the condition
    `isNotNull(name)`, the constant "[Default Title]" is generated for records 1 and 2.  The IF
    form as printed binds `rml-fn:expressionParam`, which is not a parameter of `rml-fn:IF`
    (§5.2: boolParam, thenValue, elseValue), so it generates nothing; with `rml-fn:thenValue` the
    two forms agree (Observation 23). -/
theorem fnml_condition_vs_IF :
    let condFE := exec (rmlFn "isNotNull") [(rmlFn "param", .ref "name")]
    let condMap := fnMap condFE (some (rmlFn "boolOut"))
    let viaCond := (TermMap.const (S "[Default Title]")).withCondition condMap
    let viaIF (q : String) := fnMap (exec (rmlFn "IF")
      [(rmlFn "boolParam", condMap), (q, .const (S "[Default Title]"))]) none
    let out (tm : TermMap) := (outputDataset envP { triplesMaps := [personTM [("t", tm)]] } {}).dflt
    out viaCond = [T (p "1") (I (ex "t")) (S "[Default Title]"), T (p "2") (I (ex "t")) (S "[Default Title]")] ∧
    out (viaIF (rmlFn "expressionParam")) = [] ∧
    out (viaIF (rmlFn "thenValue")) = out viaCond := by
  decide +kernel

/-- FNML §6.1 execution reuse: a named execution shared by two object maps with different return
    maps yields the street and the city of the same parse; an anonymous copy gives the same
    output (re-evaluation is not observable for deterministic functions). -/
theorem fnml_6_1 :
    let fe := exec (ex "parseAddress") [(ex "addressParam", .ref "fullAddress")] (some (ex "AddressExecution"))
    let fe' := exec (ex "parseAddress") [(ex "addressParam", .ref "fullAddress")]
    let m (a b : FunctionExecution) : Mapping :=
      { triplesMaps := [personTM [("street", fnMap a (some (ex "streetOut"))), ("city", fnMap b (some (ex "cityOut")))]] }
    sameTriples (outputDataset envP (m fe fe) {}).dflt
      [T (p "1") (I (ex "street")) (S "Main St 1"), T (p "2") (I (ex "street")) (S "High St 2"),
       T (p "1") (I (ex "city")) (S "Ghent"), T (p "2") (I (ex "city")) (S "Liège")] = true ∧
    (outputDataset envP (m fe fe') {}).dflt = (outputDataset envP (m fe fe) {}).dflt := by
  decide +kernel

/-- FNML §6.2 nested functions: `toUppercase(string_replace(name, " ", "-"))`. -/
theorem fnml_6_2 :
    let inner := exec (grel "string_replace")
      [(grel "valueParam", .ref "name"), (grel "param_find", .const (S " ")), (grel "param_replace", .const (S "-"))]
    let outer := exec (grel "toUppercase") [(grel "valueParam", fnMap inner (some (grel "stringOut")))]
    (outputDataset envP { triplesMaps := [personTM [("title", fnMap outer (some (grel "stringOut")))]] } {}).dflt =
      [T (p "1") (I (ex "title")) (S "ALICE-SMITH"), T (p "2") (I (ex "title")) (S "BOB-JONES")] := by
  decide +kernel

/-- FNML §6.3 multi-value processing: "If an input expression yields "a", "b", and "c", the
    function execution is evaluated against each individual item in that order". -/
theorem fnml_6_3 :
    (genTerms (mkEnv [] none toyDecls toyImpl) { triplesMaps := [] } 12
      (ctxOf (mkEnv [] none toyDecls toyImpl) (personTM []) 0) .object
      (0, [("letters", [.str "a", .str "b", .str "c"])])
      (fnMap (exec (grel "toUppercase") [(grel "valueParam", .ref "letters")]) none)).terms =
      [S "A", S "B", S "C"] := by
  decide +kernel

/-- FNML §6.4 multi-value conditions: scores [10, 0, 25] with `notEquals(scores, "0")`: "only two
    triples are emitted", for 10 and 25 (the JSON numbers keep their natural datatype here; the
    printed output writes them as plain strings, Observation 24). -/
theorem fnml_6_4 :
    let cond := fnMap (exec (rmlFn "notEquals") [(rmlFn "param", .ref "scores"), (rmlFn "compared", .const (S "0"))])
      (some (rmlFn "boolOut"))
    let tm : TriplesMap :=
      { name := "Score_Mapping", logicalSource := some (jsonSource "scores.json" "$[*]")
        subjectMap := { tm := .tpl "http://example.com/item/{id}" }
        predicateObjectMaps := [ { predicateMaps := [.constIRI (ex "validScore")],
                                   objectMaps := [.term ((TermMap.ref "scores").withCondition cond)] } ] }
    ((outputDataset (mkEnv [("scores.json", [[("id", [.str "item1"]), ("scores", [.num 10, .num 0, .num 25])]])]
        none toyDecls toyImpl) { triplesMaps := [tm] } {}).dflt.map (fun t => (t.s, t.p, t.o.isLiteral,
          match t.o with | .lit l _ _ => l | _ => ""))) =
      [(I "http://example.com/item/item1", I (ex "validScore"), true, "10"),
       (I "http://example.com/item/item1", I (ex "validScore"), true, "25")] := by
  decide +kernel

/-- FNML §6.5 joining with a function-valued child map: lower-case course codes in the child
    source are upper-cased to match the parent's codes. -/
theorem fnml_6_5 :
    let env := mkEnv [("students.json", [[("id", [.str "s1"]), ("course_code", [.str "cs101"])],
                                          [("id", [.str "s2"]), ("course_code", [.str "ma201"])]]),
                      ("courses.json", [[("code", [.str "CS101"])], [("code", [.str "PH100"])]])]
                     none toyDecls toyImpl
    let child := fnMap (exec (grel "toUppercase") [(grel "valueParam", .ref "course_code")]) (some (grel "stringOut"))
    let students : TriplesMap :=
      { name := "Student_Mapping", logicalSource := some (jsonSource "students.json" "$[*]")
        subjectMap := { tm := .tpl "http://example.com/student/{id}" }
        predicateObjectMaps := [ { predicateMaps := [.constIRI (ex "enrolledIn")],
                                   objectMaps := [.ref "Course_Mapping" [.mk child (.ref "code")]] } ] }
    let courses : TriplesMap :=
      { name := "Course_Mapping", logicalSource := some (jsonSource "courses.json" "$[*]")
        subjectMap := { tm := .tpl "http://example.com/course/{code}" } }
    (outputDataset env { triplesMaps := [students, courses] } {}).dflt =
      [T (I "http://example.com/student/s1") (I (ex "enrolledIn")) (I "http://example.com/course/CS101")] := by
  decide +kernel

/-- FNML §4.3.2 dynamic function selection: the function IRI comes from the data. -/
theorem fnml_dynamic_function :
    let fm : TermMap := (TermMap.tpl "http://w3id.org/rml/fn/{fn}")
    let fe : FunctionExecution := .mk none fm [.mk (.constIRI (rmlFn "param")) (.ref "x")]
    let env := mkEnv [("d.json", [[("id", [.str "a"]), ("fn", [.str "isNull"]), ("x", [.str "v"])],
                                  [("id", [.str "b"]), ("fn", [.str "isNotNull"]), ("x", [.str "v"])]])]
                     none toyDecls toyImpl
    let tm : TriplesMap :=
      { name := "D", logicalSource := some (jsonSource "d.json" "$[*]")
        subjectMap := { tm := .tpl "http://example.com/{id}" }
        predicateObjectMaps := [ { predicateMaps := [.constIRI (ex "r")], objectMaps := [.term (fnMap fe none)] } ] }
    ((outputDataset env { triplesMaps := [tm] } {}).dflt.map (·.o)) =
      [.lit "false" (xsd "boolean") none, .lit "true" (xsd "boolean") none] := by
  decide +kernel

/-- The FnO declaration of §5.1 Example 3, read from its RDF form. -/
theorem fno_declaration :
    let f := I (grel "toUpperCase")
    let g : Graph :=
      [ T f (I rdfType) (I (fnoNs ++ "Function")),
        T f (I (fnoNs ++ "expects")) (.bnode "e"), T (.bnode "e") (I (rdf "first")) (I (grel "valueParam")),
        T (.bnode "e") (I (rdf "rest")) (I (rdf "nil")),
        T f (I (fnoNs ++ "returns")) (.bnode "r"), T (.bnode "r") (I (rdf "first")) (I (grel "stringOut")),
        T (.bnode "r") (I (rdf "rest")) (I (rdf "nil")) ]
    readFnDecl g f = ⟨[grel "valueParam"], [grel "stringOut"]⟩ := by
  decide

end Owl2Verify.SemWeb.Full.Rml.FnmlExamples
