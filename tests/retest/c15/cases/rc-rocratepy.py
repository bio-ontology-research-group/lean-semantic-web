import sys, importlib.metadata as m
from rocrate.rocrate import ROCrate
print('rocrate (ro-crate-py)', m.version('rocrate'))
for d in sys.argv[1:]:
    c=ROCrate(d)
    e=c.get('survey-responses-2019.csv')
    print(d, type(e).__name__, 'contentUrl=',e.get('contentUrl'), 'contentURL=',e.get('contentURL'), 'sources of data entity:', e.source if hasattr(e,'source') else None)
