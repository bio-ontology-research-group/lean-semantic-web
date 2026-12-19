import rdflib,sys
from rdflib import RDF,RDFS,OWL,SKOS,URIRef
doc=rdflib.Graph().parse('cases/GEOSPARQL-O5.doc-snippets.ttl',format='turtle')
ttl=rdflib.Graph().parse('<work>/full/geosparql/src/geo.ttl',format='turtle')
G='http://www.opengis.net/ont/geosparql#'
subs=sorted({s for s in doc.subjects() if isinstance(s,URIRef) and str(s).startswith(G)})
print("terms defined in document snippets:",len(subs))
only_ttl=sorted({s for s in ttl.subjects() if isinstance(s,URIRef) and str(s).startswith(G)}-set(subs))
print("terms in geo.ttl with no document snippet (%d):"%len(only_ttl)," ".join(str(s)[len(G):] for s in only_ttl))
import re
IGN={'isDefinedBy','example','seeAlso','scopeNote','note','definition','altLabel','editorialNote','historyNote'}
def norm(o): return re.sub(r'\s+',' ',str(o))+('@'+o.language if isinstance(o,rdflib.Literal) and o.language else '')
for s in subs:
    d={(p,norm(o)) for p,o in doc.predicate_objects(s) if str(p).split('#')[-1].split('/')[-1] not in IGN and not isinstance(o,rdflib.BNode)}
    t={(p,norm(o)) for p,o in ttl.predicate_objects(s) if str(p).split('#')[-1].split('/')[-1] not in IGN and not isinstance(o,rdflib.BNode)}
    ds=sorted(d-t); ts=sorted(t-d)
    if ds or ts:
        print("== geo:"+str(s)[len(G):])
        for p,o in ds: print("   only in document:",str(p).split('#')[-1].split('/')[-1],o[:90])
        for p,o in ts: print("   only in geo.ttl :",str(p).split('#')[-1].split('/')[-1],o[:90])
