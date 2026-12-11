import sys, rdflib, logging, io
from rdflib import Graph, Literal
print("rdflib", rdflib.__version__)
print("Literal('a',lang='EN').language =", repr(Literal('a',lang='EN').language))
print("Literal('a',lang='EN') == Literal('a',lang='en'):", Literal('a',lang='EN')==Literal('a',lang='en'))
import skosify
for f in sys.argv[1:]:
    g=Graph().parse(f)
    stream=io.StringIO(); h=logging.StreamHandler(stream); logging.getLogger().addHandler(h); logging.getLogger().setLevel(logging.INFO)
    out=skosify.skosify(g, label_lang_check=True) if False else skosify.skosify(g)
    logging.getLogger().removeHandler(h)
    P=rdflib.URIRef("http://www.w3.org/2004/02/skos/core#prefLabel")
    print("==",f,"prefLabels after skosify:",sorted(str(o)+"@"+str(o.language) for o in out.objects(None,P)))
    print("   log:", [l for l in stream.getvalue().splitlines() if 'pref' in l.lower()])
