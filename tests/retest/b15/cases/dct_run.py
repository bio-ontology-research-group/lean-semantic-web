import sys, rdflib, owlrl
from rdflib import Graph, RDFS, URIRef
DC=URIRef('http://purl.org/dc/elements/1.1/date')
data=Graph().parse('cases/dct_data.ttl')
q=open('cases/dct_q.rq').read()
print('rdflib',rdflib.__version__,'owlrl',owlrl.__version__)
for f,fmt in [('cases/dct-2020-01-20.ttl','turtle'),('cases/dct-2020-01-20.rdf','xml'),('cases/dct-current.ttl','turtle')]:
    schema=Graph().parse(f,format=fmt)
    sp=len(list(schema.triples((None,RDFS.subPropertyOf,None))))
    g=schema+data
    rows=list(g.query(q))
    # RDFS entailment: does the data graph entail  ex:doc dc:date ?
    owlrl.DeductiveClosure(owlrl.RDFS_Semantics).expand(g)
    ent=list(g.triples((URIRef('http://example.org/doc'),DC,None)))
    print(f'{f}: rdfs:subPropertyOf triples = {sp}; path query rows = {len(rows)} {[(str(a),str(b)) for a,b in rows]}; after owlrl RDFS closure, dc:date triples = {len(ent)} {[(str(o)) for _,_,o in ent]}')
