#!/usr/bin/env python3
"""URI rules of section 3.1 and 3.6.1 in the reference implementation (labop on pySBOL3).

Usage: run_uris.py
"""
import logging
import sbol3, rdflib, labop, uml
logging.disable(logging.CRITICAL)
sbol3.set_namespace("https://igem.org/protocols/OD")
doc = sbol3.Document()

print("-- 3.1 rule 2: TopLevel URL as a prefix of another TopLevel URL")
a = labop.Protocol("calibration_2018"); doc.add(a)
for name in ("calibration_2018b", "calibration_2018/run102"):
    try:
        b = labop.Protocol(name); doc.add(b)
        print(f"   {b.identity}: accepted; document validation errors: {[str(e) for e in doc.validate().errors]}")
    except Exception as e:
        print(f"   {name}: rejected: {type(e).__name__}: {str(e)[:160]}")

print("-- 3.1 rule 3 and 3.1.1: URLs of child objects")
init = a.initial(); fin = a.final(); a.order(init, fin)
for n in list(a.nodes) + list(a.edges):
    print("  ", n.identity, "displayId:", n.display_id)

print("-- 3.6.1: displayId that is empty or starts with a digit")
for name in ("", "2018_calibration", "run-102"):
    try:
        c = labop.Protocol(name)
        print(f"   {name!r}: accepted as {c.identity}")
    except Exception as e:
        print(f"   {name!r}: rejected: {type(e).__name__}: {str(e)[:120]}")

print("-- 3.4: rdf:type statements of one Protocol; 3.2/3.7: namespace used for PROV")
g = rdflib.Graph().parse(data=doc.write_string("nt"), format="nt")
print("  ", sorted(str(o) for o in g.objects(rdflib.URIRef(a.identity), rdflib.RDF.type)))
print("   sbol3.PROV_NS =", sbol3.PROV_NS)
print("-- 6: serialisation formats")
for fmt in ("xml", "nt", "json-ld", "ttl"):
    try:
        print(f"   {fmt}: {len(doc.write_string(fmt))} characters")
    except Exception as e:
        print(f"   {fmt}: failed: {type(e).__name__}: {str(e)[:120]}")
