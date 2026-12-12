import Owl2Verify.SemWeb.Full.ShaclAf.Rules

/-!
  Owl2Verify.SemWeb.Full.ShaclAf.Syntax

  SHACL Advanced Features, Appendix A "Summary of Syntax Rules from this Document": "Nodes
  that violate these rules in a shapes graph are ill-formed."  Every rule of the table, by its
  id, as a check returning the offending nodes.  The node-expression rules
  (node-expressions-recursion, FilterShapeExpression, FunctionExpression, PathExpression,
  intersection, union) are built into `parseNE`; their offending nodes are the values of
  sh:expression, sh:subject, sh:predicate and sh:object that `parseNE` rejects.
-/

namespace Owl2Verify.SemWeb.Full.ShaclAf

section
variable (P : Params) (SG : Graph)

/-- Custom targets that are SPARQL-based targets. -/
def sparqlTargets : List Term := (allValuesOf SG (sh "target")).filter (isSparqlTarget SG)

/-- Nodes that act as SHACL functions: SPARQL-based functions and subjects of sh:returnType. -/
def functionNodes : List Term :=
  dedup ((allSubjectsOf SG (rdf "type")).filter (isSparqlFunction SG) ++ allSubjectsOf SG (sh "returnType"))

/-- All SHACL rules (values of sh:rule). -/
def allRules : List Term := allValuesOf SG (sh "rule")

def tripleRules : List Term := (allRules SG).filter (fun r => hasRuleType SG r tripleRuleType)
def sparqlRules : List Term := (allRules SG).filter (fun r => hasRuleType SG r sparqlRuleType)

/-- Rules and the shapes that carry them (subjects of sh:rule), for the sh:order rules. -/
def rulesAndShapes : List Term := dedup (allRules SG ++ allSubjectsOf SG (sh "rule"))

/-- Node-expression positions: values of sh:expression and of sh:subject / sh:predicate /
    sh:object at triple rules. -/
def exprPositions : List Term :=
  dedup (allValuesOf SG (sh "expression") ++
    (tripleRules SG).flatMap (fun r => values SG r (sh "subject") ++ values SG r (sh "predicate") ++ values SG r (sh "object")))

/-- Appendix A, every syntax rule by id with its offending nodes. -/
def syntaxViolations : List (String × List Term) :=
  [ ("target-nodeKind", (allValuesOf SG (sh "target")).filter (fun v => !v.isResource)),
    ("SPARQLTarget-select-count", (sparqlTargets SG).filter (fun t => !sparqlTargetSelectCount SG t)),
    ("SPARQLTarget-prefixes-nodeKind", (sparqlTargets SG).filter (fun t => !sparqlTargetPrefixesNodeKind SG t)),
    ("SPARQLTarget-select-sparql", (sparqlTargets SG).filter (fun t => !sparqlTargetSelectValid P.sparql SG t)),
    ("SPARQLTarget-ask-count", (sparqlTargets SG).filter (fun t => !sparqlTargetAskCount SG t)),
    ("resultAnnotation-nodeKind", (allValuesOf SG (sh "resultAnnotation")).filter (fun v => !v.isResource)),
    ("annotationProperty", (allValuesOf SG (sh "resultAnnotation")).filter (fun a => !annotationPropertyOk SG a)),
    ("annotationVarName", (allValuesOf SG (sh "resultAnnotation")).filter (fun a => !annotationVarNameOk SG a)),
    ("returnType-maxCount", (functionNodes SG).filter (fun f => !returnTypeMaxCountOk SG f)),
    ("returnType-nodeKind", (allValuesOf SG (sh "returnType")).filter (fun v => !v.isIRI)),
    ("SPARQLFunction-query", ((allSubjectsOf SG (rdf "type")).filter (isSparqlFunction SG)).filter
        (fun f => !sparqlFunctionQueryOk P.sparql SG f)),
    ("node-expressions", (exprPositions SG).filter (fun e => !isNodeExpr P.core SG e)),
    ("expression-scope", (allValuesOf SG (sh "expression")).filter (fun e => !isNodeExpr P.core SG e)),
    ("rule-type", (allRules SG).filter (fun r => !ruleTypeOk SG r)),
    ("condition-node", (allRules SG).filter (fun r => !conditionNodeOk P.core SG r)),
    ("rule-order-maxCount", (rulesAndShapes SG).filter (fun x => !orderMaxCountOk SG x)),
    ("rule-order-datatype", (rulesAndShapes SG).filter (fun x => !orderDatatypeOk SG x)),
    ("deactivated-maxCount", (allRules SG).filter (fun r => !deactivatedMaxCountOk SG r)),
    ("deactivated-in", (allRules SG).filter (fun r => !deactivatedInOk SG r)),
    ("TripleRule-subject", (tripleRules SG).filter (fun r => !tripleRulePartOk P.core SG r "subject")),
    ("TripleRule-predicate", (tripleRules SG).filter (fun r => !tripleRulePartOk P.core SG r "predicate")),
    ("TripleRule-object", (tripleRules SG).filter (fun r => !tripleRulePartOk P.core SG r "object")),
    ("construct-count", (sparqlRules SG).filter (fun r => !constructCountOk SG r)),
    ("construct-datatype", (allValuesOf SG (sh "construct")).filter (fun v => !isXsdString v)) ]

/-- Additional syntax conditions stated in prose outside Appendix A: 3.2 parameter values of
    targets of SPARQL-based target types (no blank nodes, at most one value per parameter) and
    5.2 parameter declarations of functions (SHACL 6.2.1 rules). -/
def proseViolations : List (String × List Term) :=
  [ ("3.2 target parameter values", (allValuesOf SG (sh "target")).filter (fun t =>
        !(sparqlTargetTypesOf SG t).all (fun y => targetParamValuesOk SG y t))),
    ("5.2 function parameter declarations", (functionNodes SG).filter (fun f =>
        !(functionParams SG f).all (paramDeclOk SG))) ]

/-- Appendix A: a shapes graph is ill-formed (with respect to this document) iff some rule
    has an offending node. -/
def wellFormedAf : Bool := (syntaxViolations P SG ++ proseViolations SG).all (fun r => r.2.isEmpty)

end

end Owl2Verify.SemWeb.Full.ShaclAf
