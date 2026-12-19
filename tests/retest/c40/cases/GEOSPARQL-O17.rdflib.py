import rdflib,sys
g=rdflib.Graph().parse(sys.argv[1],format='turtle'); print("ASK =>",g.query(open(sys.argv[2]).read()).askAnswer)
