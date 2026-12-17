import sys, rdflib
print("rdflib", rdflib.__version__)
for u in sys.argv[1:]:
    try:
        g=rdflib.Graph(); g.parse(u)  # format guessed from the Content-Type header
        print(u,"OK",[tuple(str(x) for x in t) for t in g])
    except Exception as e: print(u,"ERROR",type(e).__name__,str(e)[:150])
