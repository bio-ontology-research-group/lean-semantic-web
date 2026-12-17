# owlrl (OWL 2 RL rules) on the RDF form of DisjointClasses(A A B), A(a): does cax-adc fire?
import sys, rdflib, owlrl
from rdflib.namespace import RDF
print("rdflib", rdflib.__version__, "owlrl", owlrl.__version__)
g = rdflib.Graph(); g.parse(sys.argv[1], format="nt")
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
errs = [o for s, p, o in g.triples((None, rdflib.URIRef("http://www.w3.org/2002/07/owl#Thing"), None))]
for s, p, o in g:
    if "rdfs.org/ns/void" in str(p) or "error" in str(p).lower(): pass
msgs = [str(o) for s, p, o in g.triples((None, rdflib.URIRef("http://www.daml.org/2002/03/agents/agent-ont#error"), None))] \
     + [str(o) for s,p,o in g if str(p).endswith("#message")]
print("owlrl error triples:", len(msgs)); [print("  ", m.strip()[:200]) for m in msgs]
