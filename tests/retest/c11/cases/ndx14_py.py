import sys, rdflib, rfc3987
print('rdflib', rdflib.__version__, 'rfc3987', rfc3987.__version__ if hasattr(rfc3987,'__version__') else '1.3.8')
g = rdflib.Graph(); g.parse(sys.argv[1], format='turtle')
for s,p,o in sorted(g): print('rdflib parsed:', o)
for s in ['doi:10.1111/', 'urn:loinc.org:', 'http://loinc.org/rdf/']:
    d = rfc3987.parse(s, rule='IRI')
    print('rfc3987 %-24s valid IRI; authority=%r' % (s, d['authority']))
