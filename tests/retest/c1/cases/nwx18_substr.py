# TREE 8.1.3: "All elements in the related node have this substring. MUST conform to the SUBSTR SPARQL function."
# Test the literal reading: a node whose members contain the value "wor" ("hello world") vs SPARQL SUBSTR / CONTAINS.
import rdflib, pyoxigraph as ox
data='<http://ex/m1> <http://ex/label> "hello world" .\n<http://ex/m2> <http://ex/label> "yellow" .\n<http://ex/m3> <http://ex/label> "worm" .\n'
qs={
 "CONTAINS(?l, \"wor\")  (what the description means)": 'SELECT ?m WHERE { ?m <http://ex/label> ?l FILTER(CONTAINS(?l,"wor")) } ORDER BY ?m',
 "SUBSTR(?l, 1, 3) = \"wor\"  (SUBSTR as defined: start position, length)": 'SELECT ?m WHERE { ?m <http://ex/label> ?l FILTER(SUBSTR(?l,1,3)="wor") } ORDER BY ?m',
 "SUBSTR(?l, \"wor\")  (value passed as the substring, as the TREE text suggests)": 'SELECT ?m WHERE { ?m <http://ex/label> ?l FILTER(SUBSTR(?l,"wor")) } ORDER BY ?m',
}
g=rdflib.Graph().parse(data=data,format="nt"); s=ox.Store(); s.load(data.encode(),format=ox.RdfFormat.N_TRIPLES)
print("rdflib",rdflib.__version__,"| pyoxigraph",ox.__version__ if hasattr(ox,"__version__") else "")
for name,q in qs.items():
    print("\nFILTER",name)
    try: print("  rdflib   :",[str(r[0]) for r in g.query(q)])
    except Exception as e: print("  rdflib   : ERROR",type(e).__name__,str(e)[:100])
    try: print("  oxigraph :",[str(r['m'].value) for r in s.query(q)])
    except Exception as e: print("  oxigraph : ERROR",type(e).__name__,str(e)[:100])
