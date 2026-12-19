import sys, rdflib
from rdflib import Dataset
from rdflib.compare import isomorphic
src = Dataset(); src.parse(sys.argv[1], format='nquads')
back = Dataset(); back.parse(sys.argv[2], format='json-ld')
print('rdflib', rdflib.__version__)
print('quads in nq input:', len(list(src.quads())), ' quads after parsing streaming-serializer JSON-LD:', len(list(back.quads())))
print('same dataset:', set(src.quads())==set(back.quads()))
print('--- rdflib own JSON-LD serializer on the same input (not streaming; groups by subject):')
print(src.serialize(format='json-ld', indent=1)[:600])
