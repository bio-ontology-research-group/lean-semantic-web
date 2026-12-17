import sys, warnings; warnings.filterwarnings('ignore')
from pyshex import ShExEvaluator
import importlib.metadata as m
schema, data, shape, focus = sys.argv[1:5]
r = ShExEvaluator(rdf=open(data).read(), schema=open(schema).read(), focus=focus, start=shape).evaluate()
print('pyshex', m.version('PyShEx'), data.split('/')[-1], 'conforms=%s' % r[0].result, (r[0].reason or '')[:150].replace('\n',' '))
