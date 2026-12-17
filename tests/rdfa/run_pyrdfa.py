import sys
from pyRdfa import pyRdfa
for f in sys.argv[1:]:
    print('==', f)
    g = pyRdfa(base="http://example.org/base").graph_from_source(f)
    print(g.serialize(format='nt').strip())
