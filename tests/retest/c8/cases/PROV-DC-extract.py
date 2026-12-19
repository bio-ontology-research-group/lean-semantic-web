# cut every printed CONSTRUCT query out of the specification text (verbatim, plus a prefix header) into its own file
import re
t = open('txt/prov-dc.txt').read()
hdr = "PREFIX dct: <http://purl.org/dc/terms/>\nPREFIX prov: <http://www.w3.org/ns/prov#>\nPREFIX ex: <http://example.org/>\nPREFIX xsd: <http://www.w3.org/2001/XMLSchema#>\n"
sec = None; n = 0; pos = 0
heads = [(m.start(), m.group(1)) for m in re.finditer(r'\n\s*(3\.\d(?:\.\d)*(?:\.\d)?)\s+(?:dct:|[A-Z])', t)]
for m in re.finditer(r'CONSTRUCT\s*\{', t):
    s = m.start(); i = m.end(); depth = 1
    while depth and i < len(t):
        depth += (t[i]=='{') - (t[i]=='}'); i += 1
    w = t.find('WHERE', i); j = t.find('{', w); depth = 1; k = j+1
    while depth and k < len(t):
        depth += (t[k]=='{') - (t[k]=='}'); k += 1
    q = t[s:k]
    h = [x for p,x in heads if p < s]; label = h[-1] if h else 'x'
    n += 1
    open('cases/provdc-queries/q%02d_sec%s.rq' % (n, label), 'w').write(hdr + q + '\n')
print(n, 'queries')
