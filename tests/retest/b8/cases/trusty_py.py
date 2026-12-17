import sys, warnings; warnings.filterwarnings('ignore')
from rdflib import Literal, URIRef, XSD
from nanopub.trustyuri.rdf.RdfHasher import normalize_quads
g,s,p=URIRef('http://ex/g'),URIRef('http://ex/s'),URIRef('http://ex/p')
if sys.argv[1]=='O13':
    objs=[Literal('a',lang='en'),Literal('a',datatype=XSD.int),Literal('a'),Literal('a',datatype=XSD.string)]
else:
    objs=[Literal('a',lang=l) for l in ['EN','en','de-DE','de-de','Fr','de']]
for o in objs: print('input:',repr(o), 'lang=',o.language)
quads=[(g,s,p,o) for o in objs]
print('--- normalised string ---')
print(normalize_quads(quads).replace('\n','\\n\n'),end='')
