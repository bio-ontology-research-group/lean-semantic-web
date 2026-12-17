# The six "Examples of valid IRI stems" from the FHIR RDF page, checked against RFC 3987 (rfc3987 package)
# and against the literal sentence ("scheme:" followed by an authority).
import rfc3987, importlib.metadata as m
print('rfc3987', m.version('rfc3987'))
for s in ['doi:10.1111/', 'urn:loinc.org:', 'http://loinc.org/rdf/', 'http://purl.obolibrary.org/obo/HP_',
          'https://example.org/terminologies/?action=search&id=', 'ftp://user@example.org:2222/loinc/']:
    d = rfc3987.parse(s, rule='IRI')
    print('%-55s RFC3987 IRI: valid   authority=%r' % (s, d['authority']))
