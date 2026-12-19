#!/usr/bin/env python3
"""Sample collections in the reference implementation: which properties exist, what format the
array-valued strings have, and whether the two "dimensions MUST be identical" rules of the
specification (5.8.2 SampleMask, 5.9 SampleData) are checked.

Usage: run_samples.py
"""
import json, logging
import sbol3, rdflib
import labop, uml
logging.disable(logging.CRITICAL)

sbol3.set_namespace("https://example.org/scratch/")
doc = sbol3.Document()
spec = labop.ContainerSpec("plate_spec", name="plate",
                           queryString="cont:Plate96Well", prefixMap={"cont": "https://sift.net/container-ontology/container-ontology#"})
doc.add(spec)
print("ContainerSpec without queryString and prefixMap accepted by the constructor:", end=" ")
try:
    s2 = labop.ContainerSpec("plate_spec2"); doc.add(s2)
    print("yes; validation errors:", [str(e) for e in s2.validate().errors])
except Exception as e:
    print("no:", type(e).__name__, e)

print("\n-- SampleArray: the property of the specification (contents) and of the implementation")
for kw in ("contents", "initial_contents"):
    try:
        a = labop.SampleArray(name="arr_" + kw, container_type=spec, **{kw: json.dumps({"A1": None, "A2": None})})
        print(f"   SampleArray({kw}=...) accepted; has attribute contents: {hasattr(a, 'contents') and a.contents is not None}")
    except Exception as e:
        print(f"   SampleArray({kw}=...) rejected: {type(e).__name__}: {str(e)[:150]}")

prot = labop.Protocol("p"); doc.add(prot)
pe = labop.ProtocolExecution("pe", protocol=prot); doc.add(pe)
par = uml.Parameter(name="x", direction=uml.PARAMETER_IN, is_ordered=True, is_unique=True)

def own(obj):
    """Sample objects are not TopLevel: attach obj to the execution record so that it gets a URI."""
    pe.parameter_values.append(labop.ParameterValue(parameter=par, value=uml.LiteralIdentified(value=obj)))
    return obj

arr = own(labop.SampleArray(name="arr", container_type=spec,
                            initial_contents=json.dumps({"A1": None, "A2": None, "A3": None, "A4": None})))
print("   an array of 4 samples, URI", arr.identity, "; validation errors:", [str(e) for e in arr.validate().errors])

print("\n-- 5.8.2: mask whose dimensions differ from the source (source has 4 samples)")
for m in (json.dumps([True, False]), "this is not an array", json.dumps([[True] * 12] * 8)):
    mask = own(labop.SampleMask(source=arr, mask=m))
    print(f"   mask={m[:40]!r}: accepted; validation errors: {[str(e) for e in mask.validate().errors]}")

print("\n-- 5.9: SampleData whose values differ in dimension from the samples")
for v in (json.dumps([0.1]), "not an array"):
    try:
        d = own(labop.SampleData(from_samples=arr, values=v))
        print(f"   values={v!r}: accepted; validation errors: {[str(e) for e in d.validate().errors]}")
    except Exception as e:
        print(f"   values={v!r}: rejected: {type(e).__name__}: {str(e)[:200]}")
print("   whole document: validation errors:", [str(e) for e in doc.validate().errors][:5])

print("\n-- what the implementation writes for an empty 96-well array (start of the string)")
try:
    a96 = own(labop.SampleArray(name="a96", container_type=spec))
    a96.empty(geometry="A1:H12")
    print("  ", a96.initial_contents[:400])
except Exception as e:
    print("   could not build:", type(e).__name__, str(e)[:300])

print("\n-- 4.2: first-event flags as the timing extension stores them")
import labop_time
p1 = labop.Primitive("step1"); doc.add(p1)
p2 = labop.Primitive("step2"); doc.add(p2)
c = labop_time.precedes(p1, [10, 20], p2, units=__import__("tyto").OM.second)
print("   labop_time.precedes(step1, [10, 20], step2) ->", type(c).__name__)
for x in c.firstEvent:
    pv = x.property_value
    print(f"      firstEvent: OrderedPropertyValue index={x.index}, value {type(pv).__name__}({pv.value})")
for x in c.constrained_elements:
    print(f"      constrainedElement: OrderedPropertyValue index={x.index}")
