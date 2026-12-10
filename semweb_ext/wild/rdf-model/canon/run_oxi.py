import sys,glob,hashlib,collections,pyoxigraph as ox
for name in ['issue233','champin','hafeok_iri','control']:
    c=collections.Counter()
    for f in sorted(glob.glob(f'data/{name}/*.nq')):
        ds=ox.Dataset(ox.parse(open(f,'rb').read(),format=ox.RdfFormat.N_QUADS))
        ds.canonicalize(ox.CanonicalizationAlgorithm.RDFC_1_0)
        out=''.join(sorted(str(q)+' .\n' for q in ds))
        c[hashlib.sha256(out.encode()).hexdigest()[:12]]+=1
    print('pyoxigraph',ox.__version__ if hasattr(ox,'__version__') else '',name,len(c),'distinct',dict(c))
