import sys, pyoxigraph, os
for f in sys.argv[1:]:
    try:
        r = pyoxigraph.parse_query_results(open(f,'rb').read(), format=pyoxigraph.QueryResultsFormat.XML)
        rows = list(r)
        print(os.path.basename(f)+": OK vars=%s rows=%d" % ([v.value for v in r.variables], len(rows)))
    except Exception as e:
        print(os.path.basename(f)+": ERROR %s: %s" % (type(e).__name__, str(e).split('\n')[0]))
print("pyoxigraph", pyoxigraph.__version__ if hasattr(pyoxigraph,'__version__') else '')
