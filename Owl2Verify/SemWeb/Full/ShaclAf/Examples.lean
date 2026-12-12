import Owl2Verify.SemWeb.Full.ShaclAf.ExampleEngine

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Examples

  The worked examples of Sec. 3, 4, 5 and 6 of SHACL Advanced Features, run with the
  example parameters of `ExampleEngine`.  Expected values come from the document's text
  (the target nodes it describes, the report it shows, "ex:multiply(7, 8), producing 56", and
  the SPARQL patterns it gives as equivalents of node expressions).
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf.Examples

open Owl2Verify.SemWeb.Full.ShaclAf

/-! ## 3.1 SPARQL-based targets -/

def sgUS : Graph :=
  prefixDeclTriples ++
  [ a (ex "USCitizenShape") (sh "NodeShape"), tr (ex "USCitizenShape") (sh "target") (b "t"),
    a (b "t") (sh "SPARQLTarget"), tr (b "t") (sh "prefixes") (ex ""), tr (b "t") (sh "select") (strLit qUS) ]

def dgPeople : Graph :=
  [ a (ex "Alice") (ex "Person"), tr (ex "Alice") (ex "bornIn") (ex "USA"),
    a (ex "Bob") (ex "Person"), tr (ex "Bob") (ex "bornIn") (ex "Germany"),
    tr (ex "Carol") (ex "bornIn") (ex "USA") ]

/-- Observation 3: the document's prefix declaration gives sh:namespace as an IRI, so the
    SHACL 5.2.1 mechanism (which reads literals) collects no prefix mapping from it. -/
theorem ex_prefix_iri_ignored : prefixMappings sgUS (b "t") = [] := by decide +kernel

/-- 3.1 "produces all persons born in the USA": ex:Alice only (ex:Carol is no ex:Person). -/
theorem ex_us_targets : targetOf toyParams sgUS dgPeople (ex "USCitizenShape") = ([ex "Alice"], []) := by
  decide +kernel

/-- 3.1 the derived ASK query with this pre-bound decides membership in the target. -/
theorem ex_us_ask : sparqlTargetApplies toySparql sgUS dgPeople (b "t") (ex "Alice") = some true ∧
    sparqlTargetApplies toySparql sgUS dgPeople (b "t") (ex "Carol") = some false := by decide +kernel

/-- 3.1 the example target is well-formed (Appendix A rules of Sec. 3). -/
theorem ex_us_wellformed : wellFormedAf toyParams sgUS = true := by decide +kernel

/-! ## 3.2 SPARQL-based target types -/

/-- 3.2 the target type, used with its declared name (`typeName`); the document's shapes use
    ex:BornInCountryTarget although the type is declared as ex:PeopleBornInCountryTarget
    (Observation 5). -/
def sgTT (typeName : String) : Graph :=
  prefixDeclTriples ++
  [ a (ex "PeopleBornInCountryTarget") (sh "SPARQLTargetType"),
    tr (ex "PeopleBornInCountryTarget") (rdfs "subClassOf") (sh "Target"),
    tr (ex "PeopleBornInCountryTarget") (sh "labelTemplate") (strLit "All persons born in {$country}"),
    tr (ex "PeopleBornInCountryTarget") (sh "parameter") (b "p"),
    tr (b "p") (sh "path") (ex "country"), tr (b "p") (sh "class") (ex "Country"),
    tr (b "p") (sh "nodeKind") (sh "IRI"),
    tr (ex "PeopleBornInCountryTarget") (sh "prefixes") (ex ""),
    tr (ex "PeopleBornInCountryTarget") (sh "select") (strLit qTT),
    a (ex "GermanCitizenShape") (sh "NodeShape"), tr (ex "GermanCitizenShape") (sh "target") (b "g"),
    a (b "g") (ex typeName), tr (b "g") (ex "country") (ex "Germany"),
    a (ex "USCitizenShape") (sh "NodeShape"), tr (ex "USCitizenShape") (sh "target") (b "u"),
    a (b "u") (ex typeName), tr (b "u") (ex "country") (ex "USA"),
    a (ex "NoCountryShape") (sh "NodeShape"), tr (ex "NoCountryShape") (sh "target") (b "n"),
    a (b "n") (ex typeName) ]

/-- 3.2 "The set of focus nodes produced by such a target type consists of all bindings of
    the variable this ... executed with the pre-bound parameter values"; "A target that lacks
    a value for a non-optional parameter is ignored, producing no target nodes." -/
theorem ex_tt_targets :
    targetOf toyParams (sgTT "PeopleBornInCountryTarget") dgPeople (ex "GermanCitizenShape") = ([ex "Bob"], []) ∧
    targetOf toyParams (sgTT "PeopleBornInCountryTarget") dgPeople (ex "USCitizenShape") = ([ex "Alice"], []) ∧
    targetOf toyParams (sgTT "PeopleBornInCountryTarget") dgPeople (ex "NoCountryShape") = ([], []) := by
  decide +kernel

/-- Observation 5: with the type name the document's shapes actually use, the engine cannot
    handle the target and (3: "SHOULD at least report a warning") reports it. -/
theorem ex_tt_as_written :
    targetOf toyParams (sgTT "BornInCountryTarget") dgPeople (ex "GermanCitizenShape") = ([], [b "g"]) := by
  decide +kernel

/-- 3.2 sh:labelTemplate "All persons born in {$country}". -/
theorem ex_tt_label :
    targetLabel (sgTT "PeopleBornInCountryTarget") (ex "PeopleBornInCountryTarget") (b "g") =
      some "All persons born in http://example.com/ns#Germany" := by decide +kernel

/-! ## 4 Annotation properties -/

def sgAnn : Graph :=
  [ a (ex "AnnotationExample") (sh "NodeShape"), tr (ex "AnnotationExample") (sh "targetNode") (ex "ExampleResource"),
    tr (ex "AnnotationExample") (sh "sparql") (b "b1"),
    tr (b "b1") (sh "resultAnnotation") (b "ra"),
    tr (b "ra") (sh "annotationProperty") (ex "time"), tr (b "ra") (sh "annotationVarName") (strLit "time"),
    tr (b "b1") (sh "select") (strLit qAnn) ]

/-- The solution the SELECT query produces for focus node ex:ExampleResource. -/
def annSolution : Solution :=
  match toySelect [] [("this", ex "ExampleResource")] qAnn with
  | some (_, μ :: _) => μ
  | _ => []

/-- The validation result SHACL-SPARQL produces for that solution (SHACL 5.3.2). -/
def annBase : Result :=
  { focusNode := ex "ExampleResource", sourceShape := ex "AnnotationExample",
    sourceConstraint := some (b "b1"), sourceConstraintComponent := sh "SPARQLConstraintComponent",
    messages := [strLit "The message."] }

/-- 4: the report of the document has `ex:time "2015-03-27T10:58:00"^^xsd:dateTime` added. -/
theorem ex_annotation :
    (annotateResult sgAnn (b "b1") annSolution annBase).extra = [(ex "time", exampleTime)] := by
  decide +kernel

/-- 4 "If no such value exists, use the local name of the value of sh:annotationProperty as
    the variable name"; "If the variable has no binding ..., then the values of
    sh:annotationValue is used". -/
def sgAnn2 : Graph :=
  [ tr (b "b1") (sh "resultAnnotation") (b "ra"), tr (b "ra") (sh "annotationProperty") (ex "time"),
    tr (b "b1") (sh "resultAnnotation") (b "rb"), tr (b "rb") (sh "annotationProperty") (ex "source"),
    tr (b "rb") (sh "annotationValue") (strLit "default") ]

theorem ex_annotation_defaults :
    (annotateResult sgAnn2 (b "b1") annSolution annBase).extra =
      [(ex "time", exampleTime), (ex "source", strLit "default")] := by decide +kernel

theorem ex_annotation_wellformed : wellFormedAf toyParams sgAnn = true := by decide +kernel

/-! ## 5 SHACL functions -/

/-- 5.1 ex:multiply; the parameter declarations are listed op2 first, to exercise the
    ordering rule of 5.2. -/
def sgMul : Graph :=
  [ a (ex "multiply") (sh "SPARQLFunction"),
    tr (ex "multiply") (sh "parameter") (b "op2"),
    tr (b "op2") (sh "path") (ex "op2"), tr (b "op2") (sh "datatype") (.iri (xsd "integer")),
    tr (ex "multiply") (sh "parameter") (b "op1"),
    tr (b "op1") (sh "path") (ex "op1"), tr (b "op1") (sh "datatype") (.iri (xsd "integer")),
    tr (ex "multiply") (sh "returnType") (.iri (xsd "integer")),
    tr (ex "multiply") (sh "select") (strLit qMul) ]

/-- 5.2 "If none of the parameters have a value for sh:order then all of them are ordered in
    ascending order of the local names of their declared sh:path values." -/
theorem ex_param_order_names : orderedParams toyCore sgMul (ex "multiply") = [b "op1", b "op2"] := by
  decide +kernel

/-- 5.2 "If any of the parameters have a value for sh:order then all of them are ordered in
    ascending order by the parameters' numeric values of sh:order, using 0 as default". -/
theorem ex_param_order_numeric :
    orderedParams toyCore (sgMul ++ [tr (b "op1") (sh "order") (intLit 1)]) (ex "multiply") = [b "op2", b "op1"] := by
  decide +kernel

/-- 5.1 "Such engines are then able to handle expressions such as ex:multiply(7, 8),
    producing 56". -/
theorem ex_multiply : callFunction toyParams sgMul [] (ex "multiply") [some (intLit 7), some (intLit 8)] =
    some (intLit 56) := by decide +kernel

/-- 5.2 "If a function gets invoked without all its mandatory parameters then it returns no
    result node". -/
theorem ex_multiply_missing : callFunction toyParams sgMul [] (ex "multiply") [some (intLit 7), none] = none := by
  decide +kernel

theorem ex_multiply_wellformed : wellFormedAf toyParams sgMul = true := by decide +kernel

end Owl2Verify.SemWeb.Full.ShaclAf.Examples
