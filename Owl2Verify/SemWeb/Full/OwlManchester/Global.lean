import Owl2Verify.SemWeb.Full.OwlManchester.Translate

/-!
# OWL 2 Manchester Syntax: conditions stated in prose and delegated to other documents

* §2.1 "Prefixes should begin with lower case letters so that they do not clash with
  colon-terminated keywords introduced in future versions of this syntax" (a SHOULD);
* §2.3 "In a datatypeRestriction, the facets and restrictionValues must be valid for the
  Datatype, as in the OWL 2 Specification, after making the obvious change for the comparison
  facets": the validity relation belongs to the OWL 2 datatype map, so it is a parameter
  (`FacetValidity`), and the check collects every facet restriction of the translated axioms.
-/

namespace Owl2Verify.SemWeb.Full.OwlManchester

/-- §2.1 (SHOULD): a declared prefix name begins with a lower-case letter (the empty prefix `:`
has no first letter and is not affected). -/
def prefixLowerCase (p : Text) : Bool :=
  match p with
  | 58 :: _ => true
  | c :: _ => isLower c
  | [] => true

example : prefixLowerCase (omn! "g:") = true ∧ prefixLowerCase (omn! "G:") = false ∧
    prefixLowerCase (omn! ":") = true := by decide

/-- §2.3: the validity of a facet and value for a datatype, as defined by the OWL 2 datatype map
(Structural Specification §4); a parameter. -/
structure FacetValidity where
  /-- `valid dt facet value`. -/
  valid : IRI → IRI → Literal → Bool

mutual
/-- All `(datatype, facet, value)` triples of a data range. -/
def DataRange.facetTriples : DataRange → List (IRI × IRI × Literal)
  | .datatype _ => []
  | .intersectionOf rs | .unionOf rs => DataRange.facetTriplesList rs
  | .complementOf r => r.facetTriples
  | .oneOf _ => []
  | .restriction d fs => fs.map fun fv => (d, fv.1, fv.2)
def DataRange.facetTriplesList : List DataRange → List (IRI × IRI × Literal)
  | [] => []
  | r :: rs => r.facetTriples ++ DataRange.facetTriplesList rs
end

/-- Optional data range. -/
def optFacetTriples : Option DataRange → List (IRI × IRI × Literal)
  | none => []
  | some r => r.facetTriples

mutual
/-- All facet triples of a class expression. -/
def ClassExpr.facetTriples : ClassExpr → List (IRI × IRI × Literal)
  | .cls _ | .oneOf _ | .objHasValue _ _ | .objHasSelf _ | .dataHasValue _ _ => []
  | .intersectionOf cs | .unionOf cs => ClassExpr.facetTriplesList cs
  | .complementOf c | .objSome _ c | .objAll _ c => c.facetTriples
  | .objMin _ _ c | .objMax _ _ c | .objExact _ _ c => ClassExpr.facetTriplesOpt c
  | .dataSome _ r | .dataAll _ r => r.facetTriples
  | .dataMin _ _ r | .dataMax _ _ r | .dataExact _ _ r => optFacetTriples r
def ClassExpr.facetTriplesList : List ClassExpr → List (IRI × IRI × Literal)
  | [] => []
  | c :: cs => c.facetTriples ++ ClassExpr.facetTriplesList cs
def ClassExpr.facetTriplesOpt : Option ClassExpr → List (IRI × IRI × Literal)
  | none => []
  | some c => c.facetTriples
end

/-- All facet triples of an axiom. -/
def Axiom.facetTriples (a : Axiom) : List (IRI × IRI × Literal) :=
  match a.body with
  | .subClassOf x y => x.facetTriples ++ y.facetTriples
  | .equivalentClasses cs | .disjointClasses cs | .disjointUnion _ cs => ClassExpr.facetTriplesList cs
  | .objectPropertyDomain _ c | .objectPropertyRange _ c | .dataPropertyDomain _ c
  | .classAssertion c _ => c.facetTriples
  | .hasKey c _ _ => c.facetTriples
  | .dataPropertyRange _ r | .datatypeDefinition _ r => r.facetTriples
  | _ => []

/-- §2.3: every facet restriction in the translated axioms is valid for its datatype. -/
def facetsValid (V : FacetValidity) (axs : List Axiom) : Bool :=
  (axs.flatMap Axiom.facetTriples).all fun (d, f, v) => V.valid d f v

/-- A toy validity relation: the comparison facets only on `xsd:integer`. -/
def integerComparisonOnly : FacetValidity :=
  ⟨fun d f _ => d == xsd (omn! "integer") &&
    [xsd (omn! "minInclusive"), xsd (omn! "maxInclusive"), xsd (omn! "minExclusive"),
     xsd (omn! "maxExclusive")].elem f⟩

example : facetsValid integerComparisonOnly
    [⟨[], .datatypeDefinition [1] (.restriction (xsd (omn! "integer"))
      [(xsd (omn! "maxExclusive"), .typed [48] (xsd (omn! "integer")))])⟩] = true ∧
  facetsValid integerComparisonOnly
    [⟨[], .subClassOf (.cls [1]) (.dataSome [[2]] (.restriction (xsd (omn! "string"))
      [(xsd (omn! "maxExclusive"), .typed [48] (xsd (omn! "integer")))]))⟩] = false := by
  decide +kernel

end Owl2Verify.SemWeb.Full.OwlManchester
