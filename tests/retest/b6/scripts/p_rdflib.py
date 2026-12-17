import sys, rdflib
fmt=sys.argv[1]
print("rdflib", rdflib.__version__)
for f in sys.argv[2:]:
    try:
        ds=rdflib.Dataset(); ds.parse(f, format=fmt)
        qs=sorted(" ".join((("_:"+str(x)) if isinstance(x,rdflib.BNode) else x.n3()) for x in q[:3])+" | graph "+str(q[3].identifier if hasattr(q[3],'identifier') else q[3]) for q in ds.quads())
        print(f.split('/')[-1],"OK",len(qs),"type="+type(ds).__name__)
        for l in qs: print("   ",l)
    except Exception as e:
        print(f.split('/')[-1],"ERROR",type(e).__name__,str(e).replace("\n"," ")[:200])
