import re,glob,rdflib
from rdflib.namespace import RDF
D='http://www.w3.org/ns/dcat#'
for f in sorted(glob.glob('dcatout/ex*.hermit.txt')):
    b=f.split('/')[-1].split('.')[0]
    g=rdflib.Graph(); g.parse(f'dcatex/{b}.ttl',format='turtle')
    asserted={}
    for s,o in g.subject_objects(RDF.type): asserted.setdefault(str(s),set()).add(str(o))
    out=[]
    for line in open(f):
        m=re.match(r' TYPES (\S+) : \[(.*)\]',line)
        if not m: continue
        s=m.group(1); ts=set(x.strip() for x in m.group(2).split(',') if x.strip())
        new=sorted(t for t in ts-asserted.get(s,set()) if 'dcat#' in t or 'org#' in t or 'prov#' in t)
        if new: out.append((s,new))
    if out: print(b,out)
