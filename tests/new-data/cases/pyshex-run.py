# usage: pyshex-run.py <schema.shex> <data.ttl> <shape>   focus node is http://example.org/x/1
import sys, warnings; warnings.filterwarnings('ignore')
from pyshex import ShExEvaluator
import importlib.metadata as m
schema, data, shape = sys.argv[1:4]
r = ShExEvaluator(rdf=open(data).read(), schema=open(schema).read(), focus='http://example.org/x/1', start=shape).evaluate()
print('pyshex', m.version('PyShEx'), data.split('/')[-1], shape, 'conforms=%s' % r[0].result)
