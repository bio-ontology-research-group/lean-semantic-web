# counts the terms listed per category in Table 2 of the PROV-DC text and checks them against the DCMI Terms property list (rdflib)
import re, rdflib
lines = open('txt/prov-dc.txt').read().split('\n')
start = next(i for i,l in enumerate(lines) if 'Categorization of the DC Terms' in l)
end = next(i for i,l in enumerate(lines) if 'This leaves one very special term' in l)
block = [l.strip() for l in lines[start+1:end] if l.strip()]
cats = {}; cur = None
for l in block:
    if l in ('What','Who','When','How'): cur = l; cats[cur] = ''; continue
    if cur: cats[cur] += ', ' + l
g = rdflib.Graph(); g.parse('cases/dct-terms-saved.ttl')
props = {str(s).rsplit('/',1)[1] for s in g.subjects(rdflib.RDF.type, rdflib.RDF.Property) if str(s).startswith('http://purl.org/dc/terms/')}
total = 0; listed = set()
for c, t in cats.items():
    terms = [x.strip() for x in t.split(',') if x.strip() and x.strip() not in ('Provenance',)]
    terms = [x for x in terms if re.fullmatch(r'[A-Za-z]+', x)]
    total += len(terms); listed |= set(terms)
    print(c, len(terms), 'not a dcterms property:', [x for x in terms if x not in props])
print('listed in Table 2:', total, 'plus dct:provenance =', total+1, '; dcterms properties in the saved DCMI file:', len(props))
print('properties not in Table 2:', sorted(props-listed))
