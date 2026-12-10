#!/usr/bin/env python3
"""Generate the 16-test W3C-DL-Ext (v0.1) OWL 2 DL conformance regression suite."""
import argparse
import json
import pathlib

_ap = argparse.ArgumentParser(description='Generate the 16-test W3C-DL-Ext conformance suite.')
_ap.add_argument('--out', default=str(pathlib.Path(__file__).resolve().parent), help='Output directory')
OUT = pathlib.Path(_ap.parse_args().out)
CASES = OUT / 'cases'
CASES.mkdir(parents=True, exist_ok=True)

P = 'http://example.org/w3c-dl-ext#'

def wrap(name, body):
    return f"""Prefix(:=<{P}>)
Prefix(owl:=<http://www.w3.org/2002/07/owl#>)
Prefix(rdf:=<http://www.w3.org/1999/02/22-rdf-syntax-ns#>)
Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)
Prefix(xsd:=<http://www.w3.org/2001/XMLSchema#>)

Ontology(<{P}{name}>
{body.strip()}
)
"""

tests = [
    (
        'Ext-Spec-01-Rgap-Reject',
        'SyntaxRejectionTest',
        'Spec/§11.2',
        'Non-regular R_gap (Example 1) admitted by literal W3C §11.2; must be rejected under Amended §11.2 / HKS Def. 2.',
        """
Declaration(ObjectProperty(:A))
Declaration(ObjectProperty(:B))
Declaration(ObjectProperty(:C))
Declaration(ObjectProperty(:D))
Declaration(ObjectProperty(:P))
Declaration(ObjectProperty(:Q))
SubObjectPropertyOf(:P :A)
SubObjectPropertyOf(:Q :B)
SubObjectPropertyOf(ObjectPropertyChain(:C :B :C) :P)
SubObjectPropertyOf(ObjectPropertyChain(:A :D) :Q)
"""
    ),
    (
        'Ext-Spec-02-EquivTrans',
        'InconsistencyTest',
        'Spec/§11.2',
        'Equivalent-role transitivity {r ⊑ s, s ⊑ r, r∘r ⊑ s} rejected by literal §11.2 but regular under Amended §11.2 / HKS Def. 2.',
        """
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:D))
Declaration(ObjectProperty(:r))
Declaration(ObjectProperty(:s))
Declaration(NamedIndividual(:a))
SubObjectPropertyOf(:r :s)
SubObjectPropertyOf(:s :r)
SubObjectPropertyOf(ObjectPropertyChain(:r :r) :s)
SubClassOf(:A ObjectSomeValuesFrom(:r ObjectSomeValuesFrom(:r :B)))
SubClassOf(ObjectSomeValuesFrom(:s :B) :D)
ClassAssertion(:A :a)
ClassAssertion(ObjectComplementOf(:D) :a)
"""
    ),
    (
        'Ext-Spec-03-EFO-NonMono',
        'InconsistencyTest',
        'Spec/Fn.2',
        'Live EFO 7-axiom non-monotonic inverse-role chain (Proposition 4, verbatim EFO IRIs).',
        """
Declaration(Class(<http://purl.obolibrary.org/obo/MONDO_0002008>))
Declaration(Class(<http://purl.obolibrary.org/obo/UBERON_0000033>))
Declaration(Class(<http://purl.obolibrary.org/obo/UBERON_0001690>))
Declaration(Class(<http://purl.obolibrary.org/obo/UBERON_0001846>))
Declaration(Class(<http://www.ebi.ac.uk/efo/EFO_0000524>))
Declaration(ObjectProperty(<http://purl.obolibrary.org/obo/BFO_0000050>))
Declaration(ObjectProperty(<http://purl.obolibrary.org/obo/RO_0004027>))
Declaration(ObjectProperty(<http://www.ebi.ac.uk/efo/EFO_0000784>))
Declaration(ObjectProperty(<http://www.ebi.ac.uk/efo/EFO_0000785>))
Declaration(NamedIndividual(:a))
SubObjectPropertyOf(<http://purl.obolibrary.org/obo/RO_0004027> <http://www.ebi.ac.uk/efo/EFO_0000784>)
InverseObjectProperties(<http://www.ebi.ac.uk/efo/EFO_0000784> <http://www.ebi.ac.uk/efo/EFO_0000785>)
SubClassOf(<http://purl.obolibrary.org/obo/MONDO_0002008> ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/RO_0004027> <http://purl.obolibrary.org/obo/UBERON_0001846>))
SubClassOf(<http://purl.obolibrary.org/obo/UBERON_0001690> ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/BFO_0000050> <http://purl.obolibrary.org/obo/UBERON_0000033>))
SubClassOf(<http://purl.obolibrary.org/obo/UBERON_0001846> ObjectSomeValuesFrom(<http://purl.obolibrary.org/obo/BFO_0000050> <http://purl.obolibrary.org/obo/UBERON_0001690>))
EquivalentClasses(<http://www.ebi.ac.uk/efo/EFO_0000524> ObjectSomeValuesFrom(<http://www.ebi.ac.uk/efo/EFO_0000784> <http://purl.obolibrary.org/obo/UBERON_0000033>))
SubObjectPropertyOf(ObjectPropertyChain(<http://purl.obolibrary.org/obo/RO_0004027> <http://purl.obolibrary.org/obo/BFO_0000050>) <http://purl.obolibrary.org/obo/RO_0004027>)
ClassAssertion(<http://purl.obolibrary.org/obo/MONDO_0002008> :a)
ClassAssertion(ObjectComplementOf(<http://www.ebi.ac.uk/efo/EFO_0000524>) :a)
"""
    ),
    (
        'Ext-Spec-04-EquivChainTrans',
        'InconsistencyTest',
        'Spec/Fn.2',
        'Equivalent-role transitivity + chain O_4 (Section 4.3).',
        """
Declaration(Class(:A))
Declaration(Class(:C))
Declaration(Class(:D))
Declaration(ObjectProperty(:P))
Declaration(ObjectProperty(:Q))
Declaration(ObjectProperty(:R))
Declaration(ObjectProperty(:S))
Declaration(NamedIndividual(:a))
SubObjectPropertyOf(:R :S)
SubObjectPropertyOf(:S :R)
TransitiveObjectProperty(:S)
SubObjectPropertyOf(ObjectPropertyChain(:P :Q) :R)
SubClassOf(:A ObjectSomeValuesFrom(:P ObjectSomeValuesFrom(:Q ObjectSomeValuesFrom(:P ObjectSomeValuesFrom(:Q :C)))))
SubClassOf(ObjectSomeValuesFrom(:R :C) :D)
ClassAssertion(:A :a)
ClassAssertion(ObjectComplementOf(:D) :a)
"""
    ),
    (
        'Ext-Calc-05-TC-NomDeadlock',
        'InconsistencyTest',
        'Calculus/CB',
        'Horn-ALCHOI 9-axiom completeness counterexample O_nom to Tena Cucala et al. IJCAI 2018 Thm. 2 (Proposition 2).',
        """
Declaration(Class(:E))
Declaration(Class(:F))
Declaration(Class(:B))
Declaration(Class(:Q1))
Declaration(Class(:Q2))
Declaration(Class(:D))
Declaration(ObjectProperty(:s))
Declaration(ObjectProperty(:sbar))
Declaration(NamedIndividual(:b))
Declaration(NamedIndividual(:c))
Declaration(NamedIndividual(:x0))
ClassAssertion(:E :b)
SubClassOf(:E ObjectSomeValuesFrom(:s :F))
SubClassOf(:F ObjectOneOf(:c))
SubClassOf(:B ObjectOneOf(:c))
SubClassOf(ObjectSomeValuesFrom(:s :B) :Q1)
SubClassOf(:Q1 ObjectOneOf(:c))
ClassAssertion(:Q2 :c)
SubObjectPropertyOf(:s ObjectInverseOf(:sbar))
SubClassOf(ObjectSomeValuesFrom(:sbar :Q2) :D)
ClassAssertion(:B :x0)
ClassAssertion(ObjectComplementOf(:D) :x0)
"""
    ),
    (
        'Ext-Calc-06-Blk-Unprio',
        'ConsistencyTest',
        'Calculus/Blocking',
        'SHIQ TBox O_blk looping under unprioritised optimised subset blocking (Proposition 3(1)).',
        """
Declaration(Class(:C))
Declaration(ObjectProperty(:R))
Declaration(ObjectProperty(:Q))
Declaration(NamedIndividual(:a))
ClassAssertion(:C :a)
SubClassOf(:C ObjectMinCardinality(2 :R :C))
SubClassOf(:C ObjectSomeValuesFrom(:Q :C))
SubObjectPropertyOf(:Q :R)
"""
    ),
    (
        'Ext-Calc-07-Blk-ABoxQueue',
        'ConsistencyTest',
        'Calculus/Blocking',
        'SHIQ ABox ontology O_abx looping under cross-depth priority preemption (Proposition 3(2)).',
        """
Declaration(Class(:C))
Declaration(Class(:F))
Declaration(Class(:G))
Declaration(ObjectProperty(:R))
Declaration(NamedIndividual(:a))
ClassAssertion(:C :a)
SubClassOf(:C :F)
SubClassOf(:C ObjectSomeValuesFrom(:R :C))
SubClassOf(:C ObjectSomeValuesFrom(ObjectInverseOf(:R) :G))
SubClassOf(:C ObjectMaxCardinality(1 ObjectInverseOf(:R) :F))
SubClassOf(:G :F)
"""
    ),
    (
        'Ext-Calc-08-Ord1-NonTrigger',
        'InconsistencyTest',
        'Calculus/CB',
        'Non-trigger predecessor-atom ordering probe O_ord1 verifying Bate et al. JAIR 2018 (Section 4.1).',
        """
Declaration(Class(:Q))
Declaration(Class(:D))
Declaration(Class(:C))
Declaration(Class(:G))
Declaration(ObjectProperty(:T))
Declaration(ObjectProperty(:R))
Declaration(NamedIndividual(:a))
SubClassOf(:Q ObjectSomeValuesFrom(ObjectInverseOf(:T) :D))
FunctionalObjectProperty(:T)
SubObjectPropertyOf(:R :T)
SubClassOf(:D ObjectUnionOf(ObjectSomeValuesFrom(:R owl:Thing) :C))
SubClassOf(:D ObjectAllValuesFrom(:R :G))
SubClassOf(:C ObjectAllValuesFrom(:T :G))
ClassAssertion(:Q :a)
ClassAssertion(ObjectComplementOf(:G) :a)
"""
    ),
    (
        'Ext-Int-09-SelfInvFunc',
        'InconsistencyTest',
        'Interaction/F2',
        'Self + inverse-functional role interaction O_1 (Section 6).',
        """
Declaration(Class(:B))
Declaration(Class(:D))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a))
InverseFunctionalObjectProperty(:r)
SubClassOf(:B ObjectHasSelf(:r))
SubClassOf(:D ObjectSomeValuesFrom(:r :B))
ClassAssertion(:D :a)
ClassAssertion(ObjectComplementOf(:B) :a)
"""
    ),
    (
        'Ext-Int-10-SelfFuncChain',
        'InconsistencyTest',
        'Interaction/F2',
        'Self + functional propagation O_2 (Section 6).',
        """
Declaration(Class(:A))
Declaration(Class(:C))
Declaration(Class(:E))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a))
FunctionalObjectProperty(:r)
SubClassOf(:A ObjectHasSelf(:r))
SubClassOf(:C ObjectSomeValuesFrom(ObjectInverseOf(:r) :A))
SubClassOf(:E ObjectSomeValuesFrom(ObjectInverseOf(:r) :C))
DisjointClasses(:C :E)
ClassAssertion(:E :a)
"""
    ),
    (
        'Ext-Int-11-EquivFunc',
        'InconsistencyTest',
        'Interaction/F2',
        'Equivalent-role functionality O_3 (Section 6).',
        """
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(Class(:C))
Declaration(ObjectProperty(:q))
Declaration(ObjectProperty(:r))
Declaration(ObjectProperty(:s))
Declaration(NamedIndividual(:a))
SubObjectPropertyOf(:q :r)
SubObjectPropertyOf(:r :q)
FunctionalObjectProperty(:r)
SubObjectPropertyOf(:s :q)
SubClassOf(:A ObjectIntersectionOf(ObjectSomeValuesFrom(:s :B) ObjectSomeValuesFrom(:s :C)))
DisjointClasses(:B :C)
ClassAssertion(:A :a)
"""
    ),
    (
        'Ext-Int-12-SymFunc',
        'InconsistencyTest',
        'Interaction/F2',
        'Symmetric + functional role interaction O_7 (Section 6).',
        """
Declaration(Class(:D))
Declaration(Class(:E))
Declaration(ObjectProperty(:r))
Declaration(ObjectProperty(:s))
Declaration(NamedIndividual(:a))
FunctionalObjectProperty(:r)
SymmetricObjectProperty(:r)
SubObjectPropertyOf(:s :r)
SubClassOf(:D ObjectSomeValuesFrom(:s :E))
SubClassOf(:E ObjectSomeValuesFrom(:s :E))
ClassAssertion(:D :a)
ClassAssertion(ObjectComplementOf(:E) :a)
"""
    ),
    (
        'Ext-Int-13-CachedSelfEdge',
        'InconsistencyTest',
        'Interaction/F2',
        'Bidirectional functional + nominal + ABox self-edge O_8 (Section 4.4).',
        """
Declaration(Class(:A))
Declaration(Class(:C))
Declaration(Class(:D))
Declaration(ObjectProperty(:r))
Declaration(NamedIndividual(:a))
Declaration(NamedIndividual(:b))
FunctionalObjectProperty(:r)
InverseFunctionalObjectProperty(:r)
SubClassOf(:A ObjectSomeValuesFrom(:r ObjectOneOf(:a)))
SubClassOf(:C ObjectIntersectionOf(ObjectSomeValuesFrom(ObjectInverseOf(:r) :A) ObjectSomeValuesFrom(ObjectInverseOf(:r) :D)))
ObjectPropertyAssertion(:r :a :a)
ClassAssertion(:C :b)
ClassAssertion(ObjectComplementOf(ObjectIntersectionOf(:A :D)) :b)
"""
    ),
    (
        'Ext-DT-14-DateTime2400',
        'InconsistencyTest',
        'Datatype/F1',
        'xsd:dateTime 24:00:00Z equality with next-day 00:00:00Z (HermiT handler bug).',
        """
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DataPropertyAssertion(:p :a "2026-01-01T24:00:00Z"^^xsd:dateTime)
NegativeDataPropertyAssertion(:p :a "2026-01-02T00:00:00Z"^^xsd:dateTime)
"""
    ),
    (
        'Ext-DT-15-LangStringVsString',
        'InconsistencyTest',
        'Datatype/F1',
        'Disjointness of rdf:langString and xsd:string value spaces O_6 (FaCT++ bug).',
        """
Declaration(DataProperty(:p))
Declaration(NamedIndividual(:a))
DataPropertyRange(:p xsd:string)
DataPropertyAssertion(:p :a "x"@en)
"""
    ),
    (
        'Ext-DT-16-DoubleFacetEquiv',
        'InconsistencyTest',
        'Datatype/F1',
        'Equivalence of identical bounded xsd:double DatatypeDefinitions (ORE 15682; Konclude bug).',
        """
Declaration(Class(:A))
Declaration(Class(:B))
Declaration(DataProperty(:p))
Declaration(Datatype(:D1))
Declaration(Datatype(:D2))
Declaration(NamedIndividual(:a))
DatatypeDefinition(:D1 DatatypeRestriction(xsd:double xsd:minInclusive "0.0"^^xsd:double xsd:maxInclusive "10000.0"^^xsd:double))
DatatypeDefinition(:D2 DatatypeRestriction(xsd:double xsd:minInclusive "0.0"^^xsd:double xsd:maxInclusive "10000.0"^^xsd:double))
EquivalentClasses(:A DataSomeValuesFrom(:p :D1))
EquivalentClasses(:B DataSomeValuesFrom(:p :D2))
ClassAssertion(:A :a)
ClassAssertion(ObjectComplementOf(:B) :a)
"""
    ),
]

manifest = []
for tid, kind, cat, desc, body in tests:
    path = CASES / f'{tid}.ofn'
    path.write_text(wrap(tid, body))
    manifest.append({'id': tid, 'kind': kind, 'category': cat, 'description': desc, 'file': f'cases/{tid}.ofn'})

(OUT / 'manifest.json').write_text(json.dumps(manifest, indent=2) + '\n')
tsv_lines = ['id\tkind\tcategory\tdescription'] + [f"{m['id']}\t{m['kind']}\t{m['category']}\t{m['description']}" for m in manifest]
(OUT / 'manifest.tsv').write_text('\n'.join(tsv_lines) + '\n')
print(f'Wrote {len(manifest)} tests to {OUT}')
