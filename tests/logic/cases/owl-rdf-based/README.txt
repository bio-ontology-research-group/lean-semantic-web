Witness graphs for defects/logic/owl-rdf-based.md. Each file is exactly T(O) (the
forward mapping of the OWL 2 Mapping to RDF Graphs, Section 2) of a small OWL 2 DL
ontology O, written in Turtle.

c1-annotated-annotation-assertion.ttl   OWLRDF-1: literal reverse mapping cannot consume the owl:Axiom node
c2-two-reifications-same-triple.ttl     OWLRDF-2: two axioms differing only in annotations share one main triple
c3-two-annotated-ontology-annotations.ttl OWLRDF-2: same for two ontology annotations

owlapi-5.1.9-output.txt: what OWL API 5.1.9 parses (it deviates from the literal
spec on c1 and c2 and recovers the ontology; on c3 it silently drops one ontology
annotation, as the literal spec's consumption order predicts).
