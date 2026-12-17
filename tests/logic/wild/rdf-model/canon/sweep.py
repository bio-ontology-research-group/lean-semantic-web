import random,sys,pyoxigraph as ox
random.seed(7)
def gen(kind,nb,nq):
    B=[ox.BlankNode(f'n{i}') for i in range(nb)]
    P=[ox.NamedNode('http://e/p'),ox.NamedNode('http://e/q')]
    G=[ox.NamedNode('http://e/g')]
    qs=set()
    while len(qs)<nq:
        s=random.choice(B); o=random.choice(B)
        if s==o and random.random()<.7: continue
        if kind=='triples': g=ox.DefaultGraph()
        elif kind=='iri': g=random.choice(G+[ox.DefaultGraph()])
        else: g=random.choice(B+[ox.DefaultGraph()])
        qs.add(ox.Quad(s,random.choice(P),o,g))
    return list(qs)
def canon(qs):
    ds=ox.Dataset(qs); ds.canonicalize(ox.CanonicalizationAlgorithm.RDFC_1_0)
    return frozenset(str(q) for q in ds)
def relabel(qs):
    m={}
    def f(t):
        if isinstance(t,ox.BlankNode):
            if t.value not in m: m[t.value]=ox.BlankNode()
            return m[t.value]
        return t
    out=[ox.Quad(f(q.subject),q.predicate,f(q.object),f(q.graph_name)) for q in qs]
    random.shuffle(out); return out
N=int(sys.argv[1])
for kind in ['triples','iri','bnode']:
    for nb,nq in [(4,5),(5,7),(6,9)]:
        bad=0
        for _ in range(N):
            qs=gen(kind,nb,nq)
            forms={canon(relabel(qs)) for _ in range(8)}
            if len(forms)>1: bad+=1
        print(f'{kind:8s} bnodes={nb} quads={nq}: {bad}/{N} datasets with >1 canonical form',flush=True)
