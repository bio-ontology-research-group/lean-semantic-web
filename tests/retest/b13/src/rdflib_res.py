import sys, os, rdflib
from rdflib.query import Result
for f in sys.argv[1:]:
    try:
        r = Result.parse(open(f,'rb'), format='xml')
        print(os.path.basename(f)+": OK vars=%s rows=%d" % ([str(v) for v in r.vars], len(list(r))))
    except Exception as e:
        print(os.path.basename(f)+": ERROR %s: %s" % (type(e).__name__, str(e).split('\n')[0]))
print("rdflib", rdflib.__version__)
