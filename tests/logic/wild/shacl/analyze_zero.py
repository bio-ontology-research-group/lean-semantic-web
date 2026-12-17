import sys,glob,os
from rdflib import Graph, Namespace, BNode
SH=Namespace("http://www.w3.org/ns/shacl#")
tot=0
print('file | star/opt paths | in shape with targetNode | with minCount>=1 or hasValue')
for f in sorted(glob.glob(sys.argv[1]+'/*')):
    g=Graph()
    try: g.parse(f,format='json-ld' if f.endswith('.jsonld') else 'turtle')
    except Exception: continue
    paths=[(s,o) for p in (SH.zeroOrMorePath,SH.zeroOrOnePath) for s,o in g.subject_objects(None) if False]
    ps=[]
    for pr in (SH.zeroOrMorePath,SH.zeroOrOnePath):
        for pnode in g.subjects(pr,None):
            for sh in g.subjects(SH.path,pnode): ps.append(sh)
    # also nested paths: skip
    if not ps: continue
    tn=0;mc=0
    for sh in ps:
        for parent in g.subjects(SH.property,sh):
            if (parent,SH.targetNode,None) in g: tn+=1
        if any(int(str(o))>=1 for o in g.objects(sh,SH.minCount)) or (sh,SH.hasValue,None) in g: mc+=1
    print(os.path.basename(f)[:110],'|',len(ps),'|',tn,'|',mc)
