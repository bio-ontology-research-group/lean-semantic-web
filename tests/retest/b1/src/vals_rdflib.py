import sys, rdflib
from rdflib import Literal, XSD
print('# rdflib',rdflib.__version__)
for l in open(sys.argv[1]):
    l=l.rstrip('\n')
    if not l or l.startswith('#') or l.startswith('xp|'): continue
    t,lex=l.split('|',1)
    dt=XSD[t]
    a=Literal(lex,datatype=dt); b=Literal(lex,datatype=dt,normalize=True)
    print(l,'=> value=%r  normalized-lexical=%r'%(a.value if a.value is None else str(a.value), str(b)))
