import sys, glob, os, collections
from rdflib import Graph, URIRef, Literal, BNode, Namespace
from rdflib.collection import Collection
SH=Namespace("http://www.w3.org/ns/shacl#")
SHAPE_PARAMS=[SH.node,SH.property,SH.not_,SH.qualifiedValueShape] if False else [SH['node'],SH['property'],SH['not'],SH['qualifiedValueShape']]
LIST_PARAMS=[SH['and'],SH['or'],SH['xone']]
rows=[]
for f in sorted(glob.glob(sys.argv[1]+'/*')):
    g=Graph()
    try:
        fmt='turtle'
        if f.endswith('.jsonld'): fmt='json-ld'
        elif f.endswith('.nt'): fmt='nt'
        elif f.endswith(('.rdf','.owl')): fmt='xml'
        elif f.endswith('.n3'): fmt='n3'
        g.parse(f,format=fmt)
    except Exception as e:
        rows.append((os.path.basename(f),'PARSEFAIL',0,0,0)); continue
    dis=[s for s,o in g.subject_objects(SH.qualifiedValueShapesDisjoint) if o==Literal(True) or str(o).lower()=='true']
    if not dis: continue
    refers=collections.defaultdict(set)
    for p in SHAPE_PARAMS:
        for s,o in g.subject_objects(p): refers[s].add(o)
    for p in LIST_PARAMS:
        for s,o in g.subject_objects(p):
            try: refers[s].update(Collection(g,o))
            except Exception: pass
    sib=collections.defaultdict(set)
    for P in dis:
        own=set(g.objects(P,SH.qualifiedValueShape))
        for parent in g.subjects(SH['property'],P):
            for sp in g.objects(parent,SH['property']):
                for q in g.objects(sp,SH.qualifiedValueShape):
                    if q not in own: sib[P].add(q)
    def reach(start,edges):
        seen=set();st=[start]
        while st:
            n=st.pop()
            for m in edges.get(n,()):
                if m not in seen: seen.add(m); st.append(m)
        return seen
    full=collections.defaultdict(set)
    for k,v in refers.items(): full[k]|=v
    for k,v in sib.items(): full[k]|=v
    nsib=sum(1 for P in dis if sib[P])
    rec_ref=[P for P in dis if P in reach(P,refers)]
    rec_full=[P for P in dis if P in reach(P,full)]
    rows.append((os.path.basename(f),len(dis),nsib,len(rec_ref),len(rec_full)))
print('file | disjoint-true shapes | with siblings | recursive by refers | recursive incl siblings')
for r in rows: print(*r,sep=' | ')
tot=[r for r in rows if r[1]!='PARSEFAIL']
print('files with disjoint true:',len(tot),'shapes:',sum(r[1] for r in tot),'with sibling:',sum(r[2] for r in tot),'recursive refers:',sum(r[3] for r in tot),'recursive full:',sum(r[4] for r in tot))
