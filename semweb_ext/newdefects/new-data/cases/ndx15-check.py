import warnings; warnings.filterwarnings('ignore')
import sys, importlib.metadata as m
from pathlib import Path
from nanopub import Nanopub
for f in sys.argv[1:]:
    try:
        n = Nanopub(rdf=Path(f)); r = n.is_valid
    except Exception as e:
        r = 'MalformedNanopubError: ' + str(e).replace('\033[1m','').replace('\033[0m','')[:110]
    print('nanopub-py', m.version('nanopub'), f.split('/')[-1], 'is_valid ->', r)
