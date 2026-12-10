# Parse functional-syntax inputs with py-horned-owl and funowl; print the axioms they produce.
import sys, importlib.metadata as md
print("py-horned-owl", md.version("py-horned-owl"), "funowl", md.version("funowl"))
import pyhornedowl
from funowl.converters.functional_converter import to_python
for f in sys.argv[1:]:
    name = f.split("/")[-1]
    try:
        o = pyhornedowl.open_ontology(f, "ofn")
        print(name, "horned-owl OK:", sorted(str(a) for a in o.get_axioms())[:6])
    except Exception as e:
        print(name, "horned-owl ERROR:", type(e).__name__, str(e).replace("\n", " ")[:200])
    try:
        d = to_python(open(f).read())
        print(name, "funowl OK:", [str(a).replace("\n", " ") for a in d.ontology.axioms][:6])
    except Exception as e:
        print(name, "funowl ERROR:", type(e).__name__, str(e).replace("\n", " ")[:200])
