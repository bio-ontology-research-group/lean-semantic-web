import sys, hashlib
from pyld import jsonld
import pyld
f = sys.argv[1]
src = open(f, encoding='utf-8').read()
print("PyLD", getattr(pyld, '__version__', '?'))
for alg in ['URGNA2012', 'URDNA2015']:
    r = jsonld.normalize(src, {'algorithm': alg, 'inputFormat': 'application/n-quads', 'format': 'application/n-quads'})
    print("##", alg); print(r, end='')
h = lambda s: hashlib.sha1(s.encode()).hexdigest()
print("## hand-computed SHA-1 first-degree hashes")
print("x, reference node kept as _:a :", h('<http://ex.org/s> <http://ex.org/p> <http://ex.org/o> _:a .\n'))
print("x, reference node written _:g  :", h('<http://ex.org/s> <http://ex.org/p> <http://ex.org/o> _:g .\n'))
print("y                              :", h('_:a <http://ex.org/p> "v18" .\n'))
