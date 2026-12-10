import Owl2Verify.SemWeb.Full.ShaclFull.Examples

/-!
  Owl2Verify.SemWeb.Full.ShaclFull.ExamplesSparql

  The SHACL-SPARQL examples of Sec. 5.1, 5.2.1, 6.2.3.1 and 6.2.3.2, run with the toy
  SPARQL evaluator of `Sparql.lean` (queries are given as algebra trees; the `parse`
  parameter is a lookup table from the query strings, with PREFIX lines, to those trees),
  and the four headline findings of the earlier fragment audit restated against the full
  model.
-/

namespace Owl2Verify.SemWeb.Full.ShaclFull.Examples

open Owl2Verify.SemWeb.Full.ShaclFull

/-! ## 5.1 / 5.2.1 SPARQL-based constraints -/

/-- 5.2.1 prefix declarations (`ex:` and `schema:`) at the ontology node `ex:`. -/
def prefixTriples : Graph :=
  [ tr (ex "") (sh "declare") (b "d1"), tr (b "d1") (sh "prefix") (strLit "ex"),
    tr (b "d1") (sh "namespace") (typedLit "http://example.com/ns#" (xsd "anyURI")),
    tr (ex "") (sh "declare") (b "d2"), tr (b "d2") (sh "prefix") (strLit "schema"),
    tr (b "d2") (sh "namespace") (typedLit "http://schema.org/" (xsd "anyURI")) ]

/-- FILTER (!isLiteral(?value) || !langMatches(lang(?value), "de")) -/
def eDe : Expr :=
  .call "||" [.call "!" [.call "isLiteral" [.var "value"]],
              .call "!" [.call "langMatches" [.call "lang" [.var "value"], .const (strLit "de")]]]

def q51Text : String :=
  "SELECT $this (ex:germanLabel AS ?path) ?value WHERE { $this ex:germanLabel ?value . " ++
  "FILTER (!isLiteral(?value) || !langMatches(lang(?value), \"de\")) }"

/-- Algebra of the 5.1 query: Project(Extend(Filter(e, BGP), ?path, ex:germanLabel)). -/
def q51 : Query :=
  { form := .select false ["this", "path", "value"],
    pattern := .extend (.filter eDe (.bgp [⟨.var "this", .term (ex "germanLabel"), .var "value"⟩])) "path"
      (.const (ex "germanLabel")) }

def q51bText : String :=
  "SELECT $this ?value WHERE { $this $PATH ?value . FILTER (!isLiteral(?value) || !langMatches(lang(?value), \"de\")) }"

/-- The property-shape variant with $PATH. -/
def q51b : Query :=
  { form := .select false ["this", "value"],
    pattern := .filter eDe (.bgp [⟨.var "this", .var "PATH", .var "value"⟩]) }

/-- The PREFIX lines the processor prepends (5.2.1). -/
def prefixLines : String := "PREFIX ex: <http://example.com/ns#>\nPREFIX schema: <http://schema.org/>\n"

def countryData : Graph :=
  [ a (ex "ValidCountry") (ex "Country"), tr (ex "ValidCountry") (ex "germanLabel") (langLit "Spanien" "de"),
    a (ex "InvalidCountry") (ex "Country"), tr (ex "InvalidCountry") (ex "germanLabel") (langLit "Spain" "en") ]

def sg51 : Graph :=
  prefixTriples ++
  [ a (ex "LanguageExampleShape") (sh "NodeShape"), tr (ex "LanguageExampleShape") (sh "targetClass") (ex "Country"),
    tr (ex "LanguageExampleShape") (sh "sparql") (b "c"), a (b "c") (sh "SPARQLConstraint"),
    tr (b "c") (sh "message") (strLit "Values are literals with German language tag."),
    tr (b "c") (sh "prefixes") (ex ""), tr (b "c") (sh "select") (strLit q51Text) ]

def sg51b : Graph :=
  prefixTriples ++
  [ a (ex "LanguageExamplePropertyShape") (sh "PropertyShape"),
    tr (ex "LanguageExamplePropertyShape") (sh "targetClass") (ex "Country"),
    tr (ex "LanguageExamplePropertyShape") (sh "path") (ex "germanLabel"),
    tr (ex "LanguageExamplePropertyShape") (sh "sparql") (b "c"), a (b "c") (sh "SPARQLConstraint"),
    tr (b "c") (sh "message") (strLit "Values are literals with German language tag."),
    tr (b "c") (sh "prefixes") (ex ""), tr (b "c") (sh "select") (strLit q51bText) ]

/-- 5.2.1 the processor prepends one PREFIX line per collected prefix mapping. -/
theorem ex_prefixes : withPrefixes sg51 (b "c") q51Text = prefixLines ++ q51Text := by decide +kernel

/-- The query table used as the `parse` parameter (SPARQL parsing is a parameter). -/
def parseTable (s : String) : Option Query :=
  if s = prefixLines ++ q51Text then some q51
  else if s = prefixLines ++ q51bText then some q51b
  else none

def P1 : Params := { P0 with sparqlOn := true, engine := toyEngine parseTable }

/-- 5.1 the document's report: one result for ex:InvalidCountry with sh:resultPath
    ex:germanLabel (bound by ?path), sh:value "Spain"@en, sh:SPARQLConstraintComponent, source
    shape ex:LanguageExampleShape, and the constraint's message; sh:sourceConstraint is the
    SPARQL-based constraint (5.3.2). -/
theorem ex_sparql_constraint :
    fullResults (validate P1 countryData sg51) = some
      [ { focusNode := ex "InvalidCountry", resultPath := some (ex "germanLabel"),
          value := some (langLit "Spain" "en"), sourceShape := ex "LanguageExampleShape",
          sourceConstraintComponent := sh "SPARQLConstraintComponent", resultSeverity := sh "Violation",
          resultMessage := [strLit "Values are literals with German language tag."],
          sourceConstraint := some (b "c") } ] := by decide +kernel

/-- 5.1 property-shape variant: $PATH is substituted by the shape's path; sh:resultPath comes
    from sh:path (5.3.2 second rule). -/
theorem ex_sparql_constraint_path :
    fullResults (validate P1 countryData sg51b) = some
      [ { focusNode := ex "InvalidCountry", resultPath := some (ex "germanLabel"),
          value := some (langLit "Spain" "en"), sourceShape := ex "LanguageExamplePropertyShape",
          sourceConstraintComponent := sh "SPARQLConstraintComponent", resultSeverity := sh "Violation",
          resultMessage := [strLit "Values are literals with German language tag."],
          sourceConstraint := some (b "c") } ] := by decide +kernel

/-- A SHACL Core processor ignores sh:sparql (1.3): the data conforms. -/
theorem ex_core_ignores_sparql : conformsOK (validate P0 countryData sg51) = true := by decide +kernel

/-- 5.3 "There are no validation results if the SPARQL-based constraint has true as a value
    for the property sh:deactivated." -/
theorem ex_sparql_deactivated :
    conformsOK (validate P1 countryData (sg51 ++ [tr (b "c") (sh "deactivated") trueT])) = true := by decide +kernel

/-! ## 6.2.3 SPARQL-based constraint components -/

/-- FILTER (!isLiteral(?value) || !langMatches(lang(?value), $lang)) -/
def eLang : Expr :=
  .call "||" [.call "!" [.call "isLiteral" [.var "value"]],
              .call "!" [.call "langMatches" [.call "lang" [.var "value"], .var "lang"]]]

def qSelText : String :=
  "SELECT DISTINCT $this ?value WHERE { $this $PATH ?value . FILTER (!isLiteral(?value) || !langMatches(lang(?value), $lang)) }"

def qSel : Query :=
  { form := .select true ["this", "value"], pattern := .filter eLang (.bgp [⟨.var "this", .var "PATH", .var "value"⟩]) }

def qAskText : String := "ASK { FILTER (isLiteral($value) && langMatches(lang($value), $lang)) }"

/-- The empty group graph pattern is the empty BGP, which pre-binding joins with Table(μ). -/
def qAsk : Query :=
  { form := .ask,
    pattern := .filter (.call "&&" [.call "isLiteral" [.var "value"],
      .call "langMatches" [.call "lang" [.var "value"], .var "lang"]]) (.bgp []) }

def parseTable2 (s : String) : Option Query :=
  if s = qSelText then some qSel else if s = qAskText then some qAsk else none

def P2 : Params := { P0 with sparqlOn := true, engine := toyEngine parseTable2 }

/-- The parameter declaration of both example components. -/
def langParam (d : Term) : Graph :=
  [ tr d (sh "path") (ex "lang"), tr d (sh "datatype") (.iri (xsd "string")), tr d (sh "minLength") (intLit 2),
    tr d (sh "name") (strLit "language") ]

/-- The shape using the component's parameter ex:lang. -/
def langShapes : Graph :=
  [ a (ex "LanguageExampleShape") (sh "NodeShape"), tr (ex "LanguageExampleShape") (sh "targetClass") (ex "Country"),
    tr (ex "LanguageExampleShape") (sh "property") (b "g"), tr (b "g") (sh "path") (ex "germanLabel"),
    tr (b "g") (ex "lang") (strLit "de"),
    tr (ex "LanguageExampleShape") (sh "property") (b "e"), tr (b "e") (sh "path") (ex "englishLabel"),
    tr (b "e") (ex "lang") (strLit "en") ]

def sgSel : Graph :=
  [ a (ex "LanguageConstraintComponentUsingSELECT") (sh "ConstraintComponent"),
    tr (ex "LanguageConstraintComponentUsingSELECT") (sh "parameter") (b "p") ] ++ langParam (b "p") ++
  [ tr (ex "LanguageConstraintComponentUsingSELECT") (sh "labelTemplate") (strLit "Values are literals with language \"{$lang}\""),
    tr (ex "LanguageConstraintComponentUsingSELECT") (sh "propertyValidator") (b "v"),
    a (b "v") (sh "SPARQLSelectValidator"),
    tr (b "v") (sh "message") (strLit "Values are literals with language \"{?lang}\""),
    tr (b "v") (sh "select") (strLit qSelText) ] ++ langShapes

def sgAsk : Graph :=
  [ a (ex "LanguageConstraintComponentUsingASK") (sh "ConstraintComponent"),
    tr (ex "LanguageConstraintComponentUsingASK") (sh "parameter") (b "p") ] ++ langParam (b "p") ++
  [ tr (ex "LanguageConstraintComponentUsingASK") (sh "validator") (ex "hasLang"),
    a (ex "hasLang") (sh "SPARQLAskValidator"),
    tr (ex "hasLang") (sh "message") (strLit "Values are literals with language \"{$lang}\""),
    tr (ex "hasLang") (sh "ask") (strLit qAskText) ] ++ langShapes

/-- 6.2.1 parameter name: the local name of ex:lang is "lang". -/
theorem ex_parameter_name : parameterName sgSel (b "p") = some "lang" := by decide +kernel

/-- 6.2.3.1 SELECT-based validator: ex:InvalidCountry's German label is tagged "en"; the
    message template {?lang} is filled with the parameter value "de". -/
theorem ex_select_component :
    fullResults (validate P2 countryData sgSel) = some
      [ { focusNode := ex "InvalidCountry", resultPath := some (ex "germanLabel"),
          value := some (langLit "Spain" "en"), sourceShape := b "g",
          sourceConstraintComponent := ex "LanguageConstraintComponentUsingSELECT",
          resultSeverity := sh "Violation",
          resultMessage := [strLit "Values are literals with language \"de\""] } ] := by decide +kernel

/-- 6.2.3.2 ASK-based validator: same outcome, solutions built from ($this, $value). -/
theorem ex_ask_component :
    fullResults (validate P2 countryData sgAsk) = some
      [ { focusNode := ex "InvalidCountry", resultPath := some (ex "germanLabel"),
          value := some (langLit "Spain" "en"), sourceShape := b "g",
          sourceConstraintComponent := ex "LanguageConstraintComponentUsingASK",
          resultSeverity := sh "Violation",
          resultMessage := [strLit "Values are literals with language \"de\""] } ] := by decide +kernel

/-- 6.2.1 Parameter-conformance: a shape whose ex:lang value is a one-character string does not
    conform to the parameter declaration (sh:minLength 2) and is ill-formed. -/
theorem ex_parameter_conformance :
    decide (("Parameter-conformance", b "g") ∈
      syntaxViolations P2 (sgSel.map (fun t => if t = tr (b "g") (ex "lang") (strLit "de")
        then tr (b "g") (ex "lang") (strLit "d") else t))) = true := by decide +kernel

/-- 6.2.1 parameter-name-not-in: a parameter named "value" is refused. -/
theorem ex_parameter_name_not_in :
    decide (("parameter-name-not-in", b "p") ∈ syntaxViolations P2
      [a (ex "C") (sh "ConstraintComponent"), tr (ex "C") (sh "parameter") (b "p"),
       tr (b "p") (sh "path") (ex "value")]) = true := by decide +kernel

/-! ## The earlier fragment audit's findings, restated against the full model -/

/-! ### SHACL-1: sibling shapes create a dependency that "refers" does not see -/

def liarSG (minOrMax : String) : Graph :=
  [ a (ex "S") (sh "NodeShape"), tr (ex "S") (sh "targetNode") (ex "x"),
    tr (ex "S") (sh "property") (ex "P"), tr (ex "S") (sh "property") (ex "R"),
    tr (ex "P") (sh "path") (ex "p"), tr (ex "P") (sh "qualifiedValueShape") (ex "Q"),
    tr (ex "P") (sh "qualifiedValueShapesDisjoint") trueT,
    tr (ex "P") (sh minOrMax) (intLit (if minOrMax = "qualifiedMinCount" then 1 else 0)),
    tr (ex "R") (sh "path") (ex "r"), tr (ex "R") (sh "qualifiedValueShape") (ex "P"),
    tr (ex "R") (sh "qualifiedMinCount") (intLit 0),
    a (ex "Q") (sh "NodeShape") ]

def liarData : Graph := [tr (ex "x") (ex "p") (ex "x")]

/-- SHACL-1 (earlier audit): the shapes graph is well-formed and has no recursive shape in the
    sense of 3.4.3, yet ex:P is its own sibling, so the validator's unfolding of "x conforms to
    P" consults "x conforms to P" again and never ends: the processor can only report a
    failure.  Both the "liar" (qualifiedMinCount 1) and the "truth-teller" (qualifiedMaxCount
    0) variants. -/
theorem shacl1_reproduced :
    wellFormed P0 (liarSG "qualifiedMinCount") = true ∧
    hasRecursiveShape false (liarSG "qualifiedMinCount") = false ∧
    siblingShapes (liarSG "qualifiedMinCount") (ex "P") = [ex "P"] ∧
    isFailure (validate P0 liarData (liarSG "qualifiedMinCount")) = true ∧
    hasRecursiveShape false (liarSG "qualifiedMaxCount") = false ∧
    isFailure (validate P0 liarData (liarSG "qualifiedMaxCount")) = true := by decide +kernel

/-! ### SHACL-2: zero-length paths at a target node absent from the data graph -/

def zeroSG : Graph :=
  [ tr (ex "S") (sh "targetNode") (ex "a"), tr (ex "S") (sh "property") (b "p"),
    tr (b "p") (sh "path") (b "z"), tr (b "z") (sh "zeroOrMorePath") (ex "p"),
    tr (b "p") (sh "minCount") (intLit 1) ]

def zeroData : Graph := [tr (ex "b") (ex "p") (ex "c")]

/-- SHACL-2 (earlier audit): under 1.1 + 3.7 the value nodes of [sh:zeroOrMorePath ex:p] at
    ex:a (not a node of the data graph) are empty, so sh:minCount 1 gives a result, while
    evaluating the path from the focus node as a constant (what implementations do) gives
    {ex:a}. -/
theorem shacl2_reproduced :
    pathValues zeroData (.zeroOrMore (.pred (ex "p"))) (ex "a") = [] ∧
    evalFrom zeroData (.zeroOrMore (.pred (ex "p"))) (ex "a") = [ex "a"] ∧
    resultsAre (validate P0 zeroData zeroSG) [(ex "a", sh "MinCountConstraintComponent", none)] = true := by
  decide +kernel

/-! ### SHACL-3: "the datatypes supported by SPARQL 1.1" -/

def dateSG : Graph :=
  [ tr (ex "S") (sh "targetNode") (ex "x"), tr (ex "S") (sh "property") (b "p"),
    tr (b "p") (sh "path") (ex "v"), tr (b "p") (sh "datatype") (.iri (xsd "date")) ]

def dateData : Graph := [tr (ex "x") (ex "v") (typedLit "2017-02-30" (xsd "date"))]

/-- A reading in which xsd:date is supported and "2017-02-30" is recognised as ill-typed. -/
def Pdate : Params :=
  { P0 with supportedDatatypes := sparql11Datatypes ++ [xsd "date"],
            illTypedExt := fun l => decide (l.dt = xsd "date") && decide (l.lex = "2017-02-30") }

/-- SHACL-3 (earlier audit): the two readings of "datatypes supported by SPARQL 1.1" give
    different reports for an ill-typed xsd:date literal; "300"^^xsd:byte is refused under the
    default reading. -/
theorem shacl3_reproduced :
    conformsOK (validate P0 dateData dateSG) = true ∧
    conformsOK (validate Pdate dateData dateSG) = false ∧
    datatypeMatches P0 { lex := "300", dt := xsd "byte" } (xsd "byte") = false := by decide +kernel

/-! ### SHACL-4: the literal path mapping of sequence paths -/

/-- SHACL-4 (earlier audit): read literally, path(p,G) of the sequence path
    ( ex:parent ex:firstName ) is undefined (the list node of v2 is a one-member list, not a
    SHACL property path), while the path is well-formed and the intended mapping exists. -/
theorem shacl4_reproduced :
    wfPath pathGraph (b "sq0") = true ∧ pathMapLiteral pathGraph (b "sq0") = none ∧
    pathOf pathGraph (b "sq0") = some (.seq (.pred (ex "parent")) (.pred (ex "firstName"))) := by
  decide +kernel

end Owl2Verify.SemWeb.Full.ShaclFull.Examples
