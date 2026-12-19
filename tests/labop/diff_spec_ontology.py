#!/usr/bin/env python3
"""Compare the class and property tables of the LabOP specification text with the ontology
files that the reference implementation loads (labop/inner/labop.ttl, uml/inner/uml.ttl).

Usage: diff_spec_ontology.py spec-model.json labop.ttl uml.ttl
"""
import json, sys
import rdflib
from rdflib import RDF, RDFS, OWL, URIRef

spec = json.load(open(sys.argv[1]))
g = rdflib.Graph()
for f in sys.argv[2:]:
    g.parse(f, format="turtle")
NS = {"labop": "http://bioprotocols.org/labop#", "uml": "http://bioprotocols.org/uml#"}
SBOL = "http://sbols.org/v3#"

def q(u):
    u = str(u)
    for p, n in list(NS.items()) + [("sbol", SBOL), ("prov", "http://www.w3.org/ns/prov#"),
                                    ("om", "http://www.ontology-of-units-of-measure.org/resource/om-2/"),
                                    ("xsd", "http://www.w3.org/2001/XMLSchema#")]:
        if u.startswith(n):
            return p + ":" + u[len(n):]
    return u

onto_classes = {q(c) for c in g.subjects(RDF.type, OWL.Class) if isinstance(c, URIRef)
                and (str(c).startswith(NS["labop"]) or str(c).startswith(NS["uml"]))}
spec_classes = {f"{c['ns']}:{c['name']}" for c in spec}
print("== Namespaces")
print("ontology files:", NS["labop"], NS["uml"])
print("specification 3.2: http://bioprotocols.org/labop/v1# http://bioprotocols.org/uml/v251#")
print("\n== Classes")
print("in specification, not in ontology:", sorted(spec_classes - onto_classes))
print("in ontology, not in specification:", sorted(onto_classes - spec_classes))

def card(cls, prop):
    lo, hi = 0, None
    for r in g.objects(cls, RDFS.subClassOf):
        if (r, OWL.onProperty, prop) in g:
            for v in g.objects(r, OWL.minCardinality): lo = max(lo, int(v))
            for v in g.objects(r, OWL.maxCardinality): hi = int(v)
            for v in g.objects(r, OWL.cardinality): lo = hi = int(v)
    return lo, hi

def props_of(cls):
    out = {}
    for r in g.objects(cls, RDFS.subClassOf):
        for p in g.objects(r, OWL.onProperty):
            out[q(p)] = p
    for p in g.subjects(RDFS.domain, cls):
        out[q(p)] = p
    return out

owned = {q(p) for p in g.subjects(RDFS.subPropertyOf, URIRef(SBOL + "directlyComprises"))}
print("\n== Properties and cardinalities (classes present in both)")
ndiff = 0
onto_props_all, spec_props_all = set(), set()
for c in spec:
    cq = f"{c['ns']}:{c['name']}"
    if cq not in onto_classes:
        continue
    cu = URIRef(NS[c["ns"]] + c["name"])
    op = props_of(cu)
    sp = {f"{c['ns']}:{p['name']}": p for p in c["properties"]}
    onto_props_all |= set(op); spec_props_all |= set(sp)
    for name in sorted(set(op) | set(sp)):
        if name not in op:
            print(f"{cq}.{name}: only in specification"); ndiff += 1; continue
        lo, hi = card(cu, op[name])
        oc = f"{lo}..{'*' if hi is None else hi}"
        if name not in sp:
            print(f"{cq}.{name}: only in ontology ({oc})"); ndiff += 1; continue
        p = sp[name]
        sc = f"{1 if p['required'] else 0}..{'*' if p['many'] else 1}"
        if sc != oc:
            print(f"{cq}.{name}: specification {sc}, ontology {oc}"); ndiff += 1
print("differences:", ndiff)
print("\n== Parents")
for c in spec:
    cq = f"{c['ns']}:{c['name']}"
    if cq not in onto_classes: continue
    cu = URIRef(NS[c["ns"]] + c["name"])
    par = sorted(q(o) for o in g.objects(cu, RDFS.subClassOf) if isinstance(o, URIRef))
    if par != [c["parent"]]:
        print(f"{cq}: specification parent {c['parent']}, ontology parents {par}")
print("\n== Ownership (composite aggregation)")
print("properties the ontology marks as owning their value (rdfs:subPropertyOf sbol:directlyComprises):", len(owned))
print(sorted(owned))
print("\n== Properties declared twice with different kinds")
for p in sorted(set(g.subjects(RDF.type, OWL.ObjectProperty)) & set(g.subjects(RDF.type, OWL.DatatypeProperty))):
    print(q(p), "is both owl:ObjectProperty and owl:DatatypeProperty; ranges:", sorted(q(o) for o in g.objects(p, RDFS.range)))
print("\n== Object properties whose range is a datatype")
for p in sorted(g.subjects(RDF.type, OWL.ObjectProperty)):
    for o in g.objects(p, RDFS.range):
        if str(o).startswith("http://www.w3.org/2001/XMLSchema#"):
            print(q(p), "range", q(o))
