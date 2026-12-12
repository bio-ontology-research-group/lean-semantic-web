import Owl2Verify.SemWeb.Full.DataCube.ValidationNorm

/-!
  Owl2Verify.SemWeb.Full.DataCube.ValidationObs

  Statements about the document that the translation makes checkable (the numbered
  Observations of the coverage file): where the executable reading of a constraint differs from
  its prose, or where the prose states a requirement that no constraint checks.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-! ## Observation 11: `HAVING` in IC-17 mentions the alias `?count` of the select clause -/

/-- With the aliases of the select clause visible in `HAVING` (the lenient reading of Jena and
RDF4J, not SPARQL 1.1), IC-17 finds the point of the cube that lacks an observation for one
measure. -/
theorem ic17_with_aliases : violated dm lenientCfg v17 17 = true := by decide +kernel

/-- Under SPARQL 1.1 section 18.2.4.2 ("expressions projected by the SELECT clause are not
visible to the HAVING clause"; the default configuration since the completion pass), `?count`
is unbound in `HAVING`, the comparison is an error, and the query returns no solution on this
graph.  Confirmed on rdflib and Oxigraph by the second review (NDW-27). -/
theorem ic17_strict_reading : violated dm {havingSeesAliases := false} v17 17 = false := by
  decide +kernel

/-- Under the strict reading the query returns no solution on the verbatim Example 8, either. -/
theorem ic17_strict_example8 :
    violated dm {havingSeesAliases := false} (normalize (ex8 ++ measureTypeDecl)) 17 = false := by
  decide +kernel

/-! ## Observation 12: IC-20 and IC-21 do not tie `$p` to the hierarchy of the dimension -/

/-- Two dimensions, each coded by a hierarchical code list with its own parent-child property
(`eg:contains` and `eg:contains2`); every value is reachable from a root of its own hierarchy. -/
def twoHierCube : Graph := hierCube ++
  [(dsdB, qb "component", bn "cs5"), (bn "cs5", qb "componentProperty", eg "dim2"),
   (eg "dim2", rdfType, qb "DimensionProperty"), (eg "dim2", rdfs "range", eg "Place"),
   (eg "dim2", qb "codeList", eg "h2"),
   (eg "h2", rdfType, qb "HierarchicalCodeList"), (eg "h2", qb "hierarchyRoot", eg "w1"),
   (eg "h2", qb "parentChildProperty", eg "contains2"), (eg "w1", eg "contains2", eg "w2"),
   (o1, eg "dim2", eg "w1"), (o2, eg "dim2", eg "w2")]

/-- The intended reading of IC-20 for IRI properties: every value of a dimension whose code list
is a hierarchy with the IRI property `p` is reachable from a root of that hierarchy along `p`. -/
def hierarchicalValuesOk (g : Graph) : Bool :=
  (instancesOf g (qb "Observation")).all (fun o =>
    ((objs g o (qb "dataSet")).flatMap (fun d => (objs g d (qb "structure")).flatMap
      (fun dsd => componentsOf g dsd))).all (fun dim =>
        (objs g dim (qb "codeList")).all (fun l =>
          (objs g l (qb "parentChildProperty")).all (fun p =>
            (!p.isIri) || (objs g o dim).all (fun v => (hierarchyNodes g l p).contains v)))))

/-- Both hierarchies are respected by every observation. -/
theorem twoHierCube_intended : hierarchicalValuesOk twoHierCube = true := by decide +kernel

/-- IC-20 nevertheless reports a violation: the instance of the template for `eg:contains`
checks the values of the second dimension against the roots of its hierarchy along
`eg:contains`, not `eg:contains2`. -/
theorem twoHierCube_ic20 : violations dm {} twoHierCube = [20] := by decide +kernel

/-- With one hierarchy the two readings agree. -/
theorem hierCube_intended : hierarchicalValuesOk hierCube = true := by decide +kernel

/-- With the broken hierarchy the intended reading also fails. -/
theorem v20_intended : hierarchicalValuesOk v20 = false := by decide +kernel

/-! ## Observation 14: IC-4 is stated for dimensions "declared in a DSD", the query is not -/

/-- A dimension that no DSD declares violates IC-4. -/
theorem ic4_undeclared_dimension :
    violated dm {} v4 4 = true ∧ (componentsOf v4 dsdB).contains (eg "dim2") = false := by
  decide +kernel

/-! ## Statements of the prose that no constraint checks (Observations 5 and 8) -/

/-- 7.2: slice keys list "the component properties (which must be dimensions)".  A slice key on
a measure passes all constraints. -/
def keyOnMeasure : Graph := baseCube ++
  [(eg "sk", rdfType, qb "SliceKey"), (eg "sk", qb "componentProperty", mB),
   (dsdB, qb "sliceKey", eg "sk")]

theorem slice_key_on_measure :
    violations dm {} keyOnMeasure = [] ∧ sliceKeyNonDimensions keyOnMeasure = [mB] := by
  decide +kernel

/-- 12.10: a hierarchy "must have at least one" root; a hierarchy without roots passes. -/
def rootless : Graph := baseCube ++ [(eg "h", rdfType, qb "HierarchicalCodeList")]

theorem rootless_hierarchy :
    violations dm {} rootless = [] ∧ rootlessHierarchies rootless = [eg "h"] := by decide +kernel

/-- IC-12 sees no duplicates when the DSD declares no dimension: two observations with the same
(empty) set of dimension values are not reported. -/
def noDimension : Graph :=
  (baseCube.filter (fun t => !(t.2.1 == dimB) && !(t == (dsdB, qb "component", bn "cs1")) &&
    !(t == (bn "cs1", qb "componentProperty", dimB)))) ++ []

theorem no_dimension_no_duplicates : violations dm {} noDimension = [] := by decide +kernel

/-- IC-3 is vacuous for a data structure definition that is not typed `qb:DataStructureDefinition`. -/
theorem untyped_dsd_ic3 :
    violations dm {} (v3.filter (fun t => !(t == (dsdB, rdfType, qb "DataStructureDefinition")))) = [] := by
  decide +kernel

/-- 6.5: "In the special case of using qb:measureType as the measure dimension, the set of allowed
measures is assumed to be those measures declared within the DSD."  IC-17 counts the observations
at a point of the cube, not the declared measures among them: an observation for an undeclared
measure `eg:m3` takes the place of the missing observation for `eg:m2` (Observation 16). -/
def undeclaredMeasure : Graph := measureDimCube ++
  [(eg "e", rdfType, qb "Observation"), (eg "e", qb "dataSet", ds2),
   (eg "e", tB, typed "2010-08-01" "date"), (eg "e", qb "measureType", eg "m3"), (eg "e", eg "m3", int 1),
   (eg "f", rdfType, qb "Observation"), (eg "f", qb "dataSet", ds2),
   (eg "f", tB, typed "2010-08-01" "date"), (eg "f", qb "measureType", m1B), (eg "f", m1B, int 1)]

theorem undeclared_measure_passes : violations dm {} undeclaredMeasure = [] := by decide +kernel

/-- 10: "In normal form then the qb:Observations which make up a Data Cube have property values
for each of the required dimensions, attributes and measures as declared in the associated data
structure definition. This form for a Data Cube is termed normalized."  Read as: the
normalization algorithm adds nothing. -/
def isNormalized (g : Graph) : Bool := (normalize g).length == g.length

theorem tiny_not_normalized : isNormalized tiny = false := by decide +kernel
theorem tiny_normalization_is_normalized : isNormalized (normalize tiny) = true := by decide +kernel
theorem baseCube_is_normalized : isNormalized baseCube = true := by decide +kernel

/-! ## Phase 1 is weaker than the RDFS closure (Observation 2); Phase 2 attaches only to data sets and slices (Observation 1) -/

/-- A data set that is typed only through the domain of `qb:structure`. -/
def untypedDataSet : Graph := [(eg "ds", qb "structure", eg "dsd")]

def phase1_weaker_than_rdfs : Bool :=
  !((normalize untypedDataSet).contains (eg "ds", rdfType, qb "DataSet")) &&
  (rdfsClosure 3 (untypedDataSet ++ vocabSchema)).contains (eg "ds", rdfType, qb "DataSet")

#guard phase1_weaker_than_rdfs

/-- An attribute attached to the slice is pushed down to its observations by the second
statement of Phase 2; an attribute whose attachment is `qb:Observation` is not pushed down from
the data set. -/
def attachments : Graph := tiny ++
  [(eg "dsd", qb "component", bn "c5"), (bn "c5", qb "attribute", eg "flag"),
   (bn "c5", qb "componentAttachment", qb "Slice"), (eg "s1", eg "flag", int 7),
   (eg "dsd", qb "component", bn "c6"), (bn "c6", qb "attribute", eg "flag2"),
   (bn "c6", qb "componentAttachment", qb "Observation"), (eg "ds", eg "flag2", int 8)]

theorem slice_attribute_pushed_down :
    ((normalize attachments).contains (eg "o1", eg "flag", int 7) &&
     (normalize attachments).contains (eg "o2", eg "flag", int 7) &&
     !((normalize attachments).contains (eg "o1", eg "flag2", int 8))) = true := by
  decide +kernel

/-! ## The file is stricter than the document: disjointness (Observation 3) -/

/-- A property typed both as a dimension (with a range) and as a measure passes all constraints, but contradicts
the `owl:disjointWith` statements of the file (not of the document). -/
def dimAndMeasure : Graph := baseCube ++
  [(mB, rdfType, qb "DimensionProperty"), (mB, rdfs "range", xsd "integer")]

def disjointness_only_in_file : Bool :=
  violations dm {} dimAndMeasure == [] && (disjointViolations dimAndMeasure).eraseDups == [mB]

#guard disjointness_only_in_file

end Owl2Verify.SemWeb.Full.DataCube
