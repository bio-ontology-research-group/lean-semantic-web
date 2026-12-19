import sys,rdflib,owlrl
V='http://www.w3.org/2006/vcard/ns#'
for d in ('data_printed.ttl','data_file.ttl'):
    g=rdflib.Graph(); g.parse('vcard.ttl',format='turtle',publicID=V[:-1]); g.parse(d,format='turtle')
    owlrl.DeductiveClosure(owlrl.OWLRL_Semantics).expand(g)
    print(d, 'organization-name values after OWL RL closure:', sorted((str(s).split('/')[-1],str(o)) for s,o in g.subject_objects(rdflib.URIRef(V+'organization-name'))))
    for n in ('organizational-unit','organization-unit','hasHonorifixSuffix','hasHonorificSuffix','hasOrganizationalUnit','hasOrganizationUnit'):
        print('   term vcard:%s declared in vcard.ttl: %s' % (n, (rdflib.URIRef(V+n),rdflib.RDF.type,None) in rdflib.Graph().parse('vcard.ttl',format='turtle',publicID=V[:-1])))
    print()
