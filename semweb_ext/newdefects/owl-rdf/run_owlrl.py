# usage: python -I run_owlrl.py file.ttl  -> runs owlrl RL and RL+extras closures, prints error messages
import sys, rdflib, owlrl
from owlrl.Namespaces import ERRNS
for name, cls in [("OWLRL_Semantics", owlrl.OWLRL_Semantics), ("OWLRL_Extension", owlrl.OWLRL_Extension), ("RDFS_OWLRL_Semantics", owlrl.RDFS_OWLRL_Semantics)]:
    g = rdflib.Graph(); g.parse(sys.argv[1])
    owlrl.DeductiveClosure(cls, axiomatic_triples=False, datatype_axioms=False).expand(g)
    errs = sorted(str(o) for o in g.objects(None, ERRNS.error))
    print(f"{name}: triples={len(g)} errors={len(errs)}")
    for e in errs: print("   ", e.replace("\n", " ")[:300])
