import Owl2Verify.SemWeb.Full.DataCube.Completion

/-!
  Owl2Verify.SemWeb.Full.DataCube.Closure

  Section 10.1 allows "full RDFS closure in place of the update operation", and section 12
  states the meaning of the terms through `rdfs:domain`, `rdfs:range`, `rdfs:subClassOf`,
  `rdfs:subPropertyOf` and the statements `owl:equivalentClass`, `owl:equivalentProperty` and an
  `owl:unionOf` range.  This file adds to the RDFS rules of `Completion` (1) rule rdf2 of RDF
  Semantics 7.1 (well-typed XML literals), with the well-typedness of an XML literal an explicit
  parameter (it is defined by the XML specification), and (2) the consequences of the three OWL
  statements the vocabulary file uses (OWL 2 RL: cax-eqc1, cax-eqc2, prp-eqp1, prp-eqp2,
  scm-uni).  It also states the conformance clause on vocabulary terms with the judgement
  "could reasonably be used" as a parameter.
-/

namespace Owl2Verify.SemWeb.Full.DataCube

/-- A well-typed XML literal: a literal of datatype `rdf:XMLLiteral` whose lexical form is a
well-formed balanced XML content, given by the parameter `wt`. -/
def isXmlLiteral (wt : String → Bool) : Term → Bool
  | .lit lex dt _ => dt == nsRdf ++ "XMLLiteral" && wt lex
  | _ => false

/-- The members of an RDF list that starts at `h` (`rdf:first` / `rdf:rest`), by fuel. -/
def listMembers (g : Graph) : Nat → Term → List Term
  | 0, _ => []
  | n + 1, h =>
    if h == rdf "nil" then [] else
    (g.filterMap (fun t => if t.1 == h && t.2.1 == rdf "first" then some t.2.2 else none)) ++
    (g.filterMap (fun t => if t.1 == h && t.2.1 == rdf "rest" then some t.2.2 else none)).flatMap
      (listMembers g n)

/-- The OWL consequences used by the vocabulary: `owl:equivalentClass` is `rdfs:subClassOf` in
both directions, `owl:equivalentProperty` is `rdfs:subPropertyOf` in both directions, and each
member of an `owl:unionOf` list is a subclass of the union. -/
def owlStep (g : Graph) : Graph :=
  g.flatMap (fun t =>
    if t.2.1 == owl "equivalentClass" then
      [(t.1, rdfs "subClassOf", t.2.2), (t.2.2, rdfs "subClassOf", t.1)]
    else if t.2.1 == owl "equivalentProperty" then
      [(t.1, rdfs "subPropertyOf", t.2.2), (t.2.2, rdfs "subPropertyOf", t.1)]
    else if t.2.1 == owl "unionOf" then
      (listMembers g (g.length + 1) t.2.2).map (fun m => (m, rdfs "subClassOf", t.1))
    else [])

/-- One round of the RDF and RDFS rules (`rdfsFullStep`), rule rdf2 for the well-typed XML
literals (the literal stands for its blank node, as in `Completion`), and the OWL consequences. -/
def fullStep (wt : String → Bool) (g : Graph) : Graph :=
  (rdfsFullStep g).addAll
    ((g.filterMap (fun t => if isXmlLiteral wt t.2.2 then some (t.2.2, rdfType, rdf "XMLLiteral") else none))
      ++ owlStep g)

/-- The closure of `g` with the axiomatic triples under `fullStep`, with `fuel` rounds. -/
def fullClosure (wt : String → Bool) (fuel : Nat) (g : Graph) : Graph :=
  let rec go : Nat → Graph → Graph
    | 0, g => g
    | n + 1, g =>
      let g' := fullStep wt g
      if g'.length == g.length then g else go n g'
  go fuel (g.addAll (rdfsAxioms ++ containerMembershipAxioms g))

/-- Without well-typed XML literals and without OWL statements, `fullStep` is `rdfsFullStep`
(the case of the document: it has no XML literal). -/
theorem fullStep_no_xml_no_owl (g : Graph)
    (h : owlStep g = []) : fullStep (fun _ => false) g = rdfsFullStep g := by
  unfold fullStep
  have : g.filterMap (fun t => if isXmlLiteral (fun _ => false) t.2.2 then some (t.2.2, rdfType, rdf "XMLLiteral") else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro t _
    cases t.2.2 <;> simp [isXmlLiteral]
  rw [this, h]; rfl

/-- Rule rdf2 and the axiomatic triples on one example: a literal of datatype `rdf:XMLLiteral`
is of type `rdf:XMLLiteral` exactly when the parameter accepts its lexical form. -/
def xmlLit (s : String) : Term := .lit s (nsRdf ++ "XMLLiteral") ""

def rdf2_check : Bool :=
  let wt : String → Bool := fun s => s.startsWith "<" && s.endsWith ">"
  let g : Graph := [(eg "a", eg "p", xmlLit "<b>x</b>"), (eg "a", eg "q", xmlLit "not xml")]
  let c := fullClosure wt 10 g
  c.contains (xmlLit "<b>x</b>", rdfType, rdf "XMLLiteral") &&
  !(c.contains (xmlLit "not xml", rdfType, rdf "XMLLiteral"))

#guard rdf2_check

/-- The statements of the vocabulary file that the OWL rules read. -/
def owlSchema : Graph :=
  cubeTtl.filter (fun t => [rdfs "domain", rdfs "range", rdfs "subClassOf", rdfs "subPropertyOf",
    owl "equivalentClass", owl "equivalentProperty", owl "unionOf", rdf "first", rdf "rest"].contains t.2.1)


/-- The equivalences of the file (`qb:DataSet` and `scovo:Dataset`, `qb:dataSet` and
`scovo:dataset`) give subclass and subproperty statements in both directions, and the range of
`qb:codeList` (an `owl:unionOf` of three classes) contains each of the three classes as a
subclass; a `qb:codeList` value is then of the union type. -/
def owl_consequences : Bool :=
  let c := fullClosure (fun _ => false) 10 (owlSchema ++ [(eg "p", qb "codeList", eg "cl")])
  c.contains (scovo "Dataset", rdfs "subClassOf", qb "DataSet") &&
  c.contains (qb "DataSet", rdfs "subClassOf", scovo "Dataset") &&
  c.contains (scovo "dataset", rdfs "subPropertyOf", qb "dataSet") &&
  c.contains (qb "dataSet", rdfs "subPropertyOf", scovo "dataset") &&
  (objs cubeTtl (qb "codeList") (rdfs "range")).all (fun u =>
    c.contains (skos "ConceptScheme", rdfs "subClassOf", u) &&
    c.contains (skos "Collection", rdfs "subClassOf", u) &&
    c.contains (qb "HierarchicalCodeList", rdfs "subClassOf", u) &&
    c.contains (eg "cl", rdfType, u)) &&
  !(objs cubeTtl (qb "codeList") (rdfs "range")).isEmpty

#guard owl_consequences

/-! ## Section 4: terms of other vocabularies -/

/-- The terms (classes and properties) a graph uses: predicates and the objects of `rdf:type`. -/
def usedTerms (g : Graph) : List Term :=
  (g.map (fun t => t.2.1) ++ (g.filter (fun t => t.2.1 == rdfType)).map (fun t => t.2.2)).eraseDups

/-- Section 4, conformance: "it does not use terms from other vocabularies instead of ones
defined in this vocabulary that could reasonably be used (use of such terms in addition to Data
Cube terms is permissible)".  The judgement "could reasonably be used" is the parameter
`reasonable t q` (the term `t` of another vocabulary is used where the Data Cube term `q` could
reasonably be used): `g` conforms when it uses no such `t` without also using `q`. -/
def conformsNoSubstitute (reasonable : Term → Term → Prop) (g : Graph) : Prop :=
  ∀ t ∈ usedTerms g, ∀ q, reasonable t q → q ∈ usedTerms g

end Owl2Verify.SemWeb.Full.DataCube
