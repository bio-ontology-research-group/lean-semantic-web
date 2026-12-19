#!/usr/bin/env python3
"""Build a small LabOP protocol with a decision node in the reference implementation, execute
it, and report how the execution record relates to the rules of the specification.

Usage: run_execution.py OUT_DIR
"""
import os, sys, logging, collections
import sbol3, rdflib
from rdflib import RDF, URIRef
import labop, uml
from labop.execution.harness import ProtocolHarness

logging.disable(logging.CRITICAL)
out = os.path.abspath(sys.argv[1])
SNAP = {}

def create_protocol(doc, protocol):
    initial = protocol.initial()
    final = protocol.final()
    prim = labop.Primitive("pHMeterCalibrated")
    prim.add_output("return", "http://www.w3.org/2001/XMLSchema#boolean")
    doc.add(prim)

    def compute(inputs, parameter, sample_format, record_hash, engine):
        ex = engine.ex   # the ProtocolExecution while the protocol is still running
        SNAP["in_progress"] = dict(
            start_time=str(ex.start_time), end_time=str(ex.end_time),
            completed_normally=ex.completed_normally,
            triples_completedNormally=[str(o) for o in rdflib.Graph().parse(
                data=ex.document.write_string("nt"), format="nt").objects(
                    URIRef(ex.identity), URIRef("http://bioprotocols.org/labop#completedNormally"))],
            validation=[str(x) for x in list(ex.validate().errors)][:10])
        return True

    prim.compute_output = compute
    protocol.make_decision_node(initial, decision_input_behavior=prim,
                                outgoing_targets=[(True, final), (False, final)])
    return protocol

harness = ProtocolHarness(
    clean_output=True, base_dir=out, namespace="https://example.org/scratch/",
    execution_id="test_execution", protocol_name="decision_node_test",
    protocol_long_name=None, protocol_description=None, entry_point=create_protocol,
    agent="test_agent",
    execution_kwargs={"use_ordinal_time": True, "use_defined_primitives": False},
    artifacts=[])
harness.run(verbose=False)
print("harness errors:", harness.errors())

nt = [os.path.join(dp, f) for dp, _, fs in os.walk(out) for f in fs if f.endswith(".nt")]
print("files written:", sorted(os.path.relpath(f, out) for f in nt))
g = rdflib.Graph()
for f in nt:
    g.parse(f, format="nt")
L = "http://bioprotocols.org/labop#"; U = "http://bioprotocols.org/uml#"
S = "http://sbols.org/v3#"; P = "http://www.w3.org/ns/prov#"
def short(u):
    u = str(u)
    for a, b in ((L, "labop:"), (U, "uml:"), (S, "sbol:"), (P, "prov:"),
                 ("https://example.org/scratch/", "ex:")):
        if u.startswith(a): return b + u[len(a):]
    return u
def typ(n):
    ts = sorted(short(t) for t in g.objects(n, RDF.type))
    return [t for t in ts if not t.startswith("sbol:")] + [t for t in ts if t.startswith("sbol:")]

print("\n== 3.2 namespaces of the rdf:type values in the output")
c = collections.Counter(str(t).split("#")[0] + "#" for t in g.objects(None, RDF.type))
for k, v in sorted(c.items()): print(f"{v:5d}  {k}")
print("objects typed in http://bioprotocols.org/labop/v1# or http://bioprotocols.org/uml/v251#:",
      sum(1 for t in g.objects(None, RDF.type) if "/labop/v1#" in str(t) or "/uml/v251#" in str(t)))

print("\n== 5.6 ActivityEdgeFlow records")
rows = collections.Counter()
for f in g.subjects(RDF.type, URIRef(L + "ActivityEdgeFlow")):
    edges = list(g.objects(f, URIRef(L + "edge")))
    vals = list(g.objects(f, URIRef(L + "edgeValue")))
    ek = typ(edges[0])[0] if edges else "no edge"
    parts = []
    for v in vals:
        lits = [str(o) for p, o in g.predicate_objects(v) if str(p).startswith(U)]
        parts.append((typ(v) or ["untyped"])[0] + "=" + "|".join(lits))
    vk = ",".join(sorted(parts)) or "no value"
    rows[(ek, len(vals), vk)] += 1
for (ek, n, vk), k in sorted(rows.items()):
    print(f"{k:3d} flow(s): edge {ek}; edgeValue count {n}; value {vk}")

print("\n== 5.3 BehaviorExecution / ProtocolExecution records")
for cls in ("ProtocolExecution", "BehaviorExecution"):
    for x in sorted(g.subjects(RDF.type, URIRef(L + cls))):
        print(short(x))
        print("   rdf:type            ", typ(x))
        print("   sbol:type           ", sorted(short(o) for o in g.objects(x, URIRef(S + "type"))))
        print("   prov:type           ", sorted(short(o) for o in g.objects(x, URIRef(P + "type"))))
        print("   labop:protocol      ", sorted(short(o) for o in g.objects(x, URIRef(L + "protocol"))))
        print("   prov:startedAtTime  ", sorted(str(o) for o in g.objects(x, URIRef(P + "startedAtTime"))))
        print("   prov:endedAtTime    ", sorted(str(o) for o in g.objects(x, URIRef(P + "endedAtTime"))))
        print("   completedNormally   ", sorted(str(o) for o in g.objects(x, URIRef(L + "completedNormally"))))
        print("   prov:qualifiedAssociation", len(list(g.objects(x, URIRef(P + "qualifiedAssociation")))))
print("\nProtocolExecution while the decision primitive was running (in progress):")
for k, v in SNAP.get("in_progress", {}).items(): print("  ", k, "=", v)

print("\n== 4.7.1 / 4.8 guards on edges leaving the decision node")
for e in sorted(g.subjects(URIRef(U + "guard"), None)):
    for gd in g.objects(e, URIRef(U + "guard")):
        print(short(e), typ(e), "guard", typ(gd),
              [str(o) for p, o in g.predicate_objects(gd) if str(p).startswith(U)])
print("edges with uml:guard:", len(set(g.subjects(URIRef(U + "guard"), None))),
      "of", len(set(g.subjects(URIRef(U + "source"), None))))

print("\n== 4.4 values of uml:direction, lowerValue of parameters")
print(sorted({str(o) for o in g.objects(None, URIRef(U + "direction"))}))

print("\n== 3.6.2 which classes the implementation treats as TopLevel")
for n in ("Protocol", "Primitive", "BehaviorExecution", "ProtocolExecution", "SampleCollection",
          "SampleArray", "SampleMask", "SampleData", "ContainerSpec", "Material",
          "ParameterValue", "ActivityEdgeFlow", "ActivityNodeExecution"):
    print(f"   labop.{n}: TopLevel = {issubclass(getattr(labop, n), sbol3.TopLevel)}")
