import rdflib,owlrl
V='http://www.w3.org/2006/vcard/ns#'
for v in ('vcard_file.ttl','vcard_noorg.ttl'):
    g=rdflib.Graph(); g.parse(v,format='turtle',publicID=V[:-1]); g.parse('data.ttl',format='turtle')
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
    print(v,'-> triples with vcard:org as predicate after OWL RL closure:', [(str(s).split('/')[-1],str(o)) for s,o in g.subject_objects(rdflib.URIRef(V+'org'))])
