import sys, rdflib, owlrl
g=rdflib.Graph(); g.parse(sys.argv[1], format='turtle'); g.parse(sys.argv[2], format='turtle')
owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
errs=[str(o) for s,p,o in g if str(p).endswith('#error') or 'error' in str(p).lower()]
print('owlrl', owlrl.__version__, 'error triples:', len(errs)); [print(' ',e[:200]) for e in errs[:5]]
