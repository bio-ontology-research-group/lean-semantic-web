import sys, pyoxigraph as ox
print("pyoxigraph", ox.__version__ if hasattr(ox,'__version__') else '0.5.14')
fmt={"nt":ox.RdfFormat.N_TRIPLES,"nq":ox.RdfFormat.N_QUADS,"ttl":ox.RdfFormat.TURTLE,"trig":ox.RdfFormat.TRIG}[sys.argv[1]]
for f in sys.argv[2:]:
    try:
        qs=sorted(str(q) for q in ox.parse(open(f,'rb').read(),format=fmt))
        print(f.split('/')[-1],"OK",len(qs))
        for l in qs: print("   ",l)
    except Exception as e:
        print(f.split('/')[-1],"ERROR",type(e).__name__,str(e).replace("\n"," ")[:200])
