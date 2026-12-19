# LD Patch 4.3.9 Example 24: is the graph with _:b2 removed (or _:b1 removed) equivalent to the original?
# Simple equivalence = simple entailment both ways = each graph maps into the other when blank nodes are treated as variables.
import rdflib, pyoxigraph as ox
PFX="@prefix foaf: <http://xmlns.com/foaf/0.1/> . @prefix schema: <http://schema.org/> . "
G  = PFX+'<http://ex/#> foaf:name "Alice" ; foaf:knows _:b1, _:b2 . _:b1 a foaf:Person . _:b2 a foaf:Person ; schema:workLocation _:b3 . _:b3 schema:name "W3C/MIT" .'
NO_B1 = PFX+'<http://ex/#> foaf:name "Alice" ; foaf:knows _:b2 . _:b2 a foaf:Person ; schema:workLocation _:b3 . _:b3 schema:name "W3C/MIT" .'
# text: "remove _:b2 and all its triples": triples having _:b2 as subject or object; _:b3 then only keeps its own name triple
NO_B2_triples = PFX+'<http://ex/#> foaf:name "Alice" ; foaf:knows _:b1 . _:b1 a foaf:Person . _:b3 schema:name "W3C/MIT" .'
# stronger reading: remove b2 and also everything only reachable through it (b3)
NO_B2_and_b3 = PFX+'<http://ex/#> foaf:name "Alice" ; foaf:knows _:b1 . _:b1 a foaf:Person .'
cases={"remove _:b1":NO_B1,"remove _:b2 (its triples only)":NO_B2_triples,"remove _:b2 and _:b3":NO_B2_and_b3}

def query_of(triples):
    m={}; pats=[]
    def t(x):
        if isinstance(x,rdflib.BNode): return m.setdefault(x,"?v%d"%len(m))
        return x.n3()
    for s,p,o in triples: pats.append(f"{t(s)} {t(p)} {t(o)} .")
    return "ASK { "+" ".join(pats)+" }"

def rdflib_entails(a,b):   # does graph a simply entail graph b ?
    ga=rdflib.Graph().parse(data=a,format="turtle"); gb=rdflib.Graph().parse(data=b,format="turtle")
    return bool(ga.query(query_of(gb)).askAnswer)
def ox_entails(a,b):
    sa=ox.Store(); sa.load(a.encode(),format=ox.RdfFormat.TURTLE)
    gb=rdflib.Graph().parse(data=b,format="turtle")
    return bool(sa.query(query_of(gb)))
def iso(a,b):
    from rdflib.compare import isomorphic
    return isomorphic(rdflib.Graph().parse(data=a,format="turtle"),rdflib.Graph().parse(data=b,format="turtle"))

print("rdflib",rdflib.__version__,"pyoxigraph",ox.__version__ if hasattr(ox,'__version__') else '')
for name,h in cases.items():
    print(f"\n== original vs graph with {name}")
    print("  triples:",len(rdflib.Graph().parse(data=G,format='turtle')),"vs",len(rdflib.Graph().parse(data=h,format='turtle')))
    print("  rdflib isomorphic:",iso(G,h))
    for tool,f in (("rdflib SPARQL",rdflib_entails),("pyoxigraph SPARQL",ox_entails)):
        a=f(G,h); b=f(h,G)
        print(f"  [{tool}] original entails reduced: {a}; reduced entails original: {b}; equivalent: {a and b}")
