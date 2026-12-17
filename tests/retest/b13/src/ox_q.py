import sys, os, glob, pyoxigraph
for q in sorted(glob.glob(os.path.join(sys.argv[1], '*.rq'))):
    st = pyoxigraph.Store(); st.load(open(q[:-3]+'.ttl','rb').read(), format=pyoxigraph.RdfFormat.TURTLE)
    try:
        res = st.query(open(q).read())
        rows = [{str(k): str(v) for k, v in zip(res.variables, sol)} for sol in res]
        print(os.path.basename(q)+': OK rows=%d %s' % (len(rows), rows))
    except Exception as e:
        print(os.path.basename(q)+': ERROR %s: %s' % (type(e).__name__, str(e).split('\n')[0][:160]))
