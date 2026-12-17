import sys, collections
import xml.etree.ElementTree as ET
OWL="{http://www.w3.org/2002/07/owl#}"; RDF="{http://www.w3.org/1999/02/22-rdf-syntax-ns#}"
def val(e):
    r=e.get(RDF+"resource") or e.get(RDF+"nodeID")
    if r: return ("R",r)
    return ("L",e.get(RDF+"datatype") or e.get("{http://www.w3.org/XML/1998/namespace}lang") or "", "".join(e.itertext()))
path=sys.argv[1]
groups=collections.defaultdict(list); n=0
for ev,e in ET.iterparse(path,events=("end",)):
    kind=None
    if e.tag in (OWL+"Axiom",OWL+"Annotation"): kind=e.tag
    elif e.tag==RDF+"Description":
        t=e.find(RDF+"type")
        if t is not None and t.get(RDF+"resource") in (OWL[1:]+"Axiom"[:0]+"Axiom", "http://www.w3.org/2002/07/owl#Axiom","http://www.w3.org/2002/07/owl#Annotation"): kind=OWL+t.get(RDF+"resource").split("#")[1]
    if kind is None: continue
    s=e.find(OWL+"annotatedSource"); p=e.find(OWL+"annotatedProperty"); t=e.find(OWL+"annotatedTarget")
    if s is None or p is None or t is None: continue
    ann=[]
    for c in e:
        if c.tag in (OWL+"annotatedSource",OWL+"annotatedProperty",OWL+"annotatedTarget",RDF+"type"): continue
        ann.append((c.tag,val(c)))
    key=(kind,val(s),val(p),val(t))
    groups[key].append(tuple(sorted(ann)))
    n+=1
    e.clear()
tot=collections.Counter(k[0].split("}")[1] for k in groups)
dup=[(k,v) for k,v in groups.items() if len(v)>1]
print(path.split("/")[-1], "reification nodes:",n, "distinct reified triples:",len(groups), dict(tot))
print("  triples reified >=2 times:",len(dup), "| of which owl:Axiom:",sum(1 for k,v in dup if k[0].endswith("Axiom")), "| nodes involved:",sum(len(v) for k,v in dup))
same=sum(1 for k,v in dup if len(set(v))<len(v)); print("  of those, with byte-identical annotation sets in >=2 nodes:",same)
diff=[(k,v) for k,v in dup if len(set(v))>1]; print("  with differing annotation sets:",len(diff))
pc=collections.Counter(k[2][1] for k,v in dup)
print("  by property:",pc.most_common(6))
for k,v in diff[:3]: print("   EX",k[1][1],k[2][1].split("/")[-1],str(k[3])[:70]," ann:",[[(a[0].split('}')[1],str(a[1][-1])[:30]) for a in x] for x in v][:3])
allp=collections.Counter(k[2][1].split("#")[-1].split("/")[-1] for k in groups for _ in groups[k])
logical={"subClassOf","equivalentClass","disjointWith","type","subPropertyOf","domain","range","inverseOf","propertyChainAxiom","sameAs","differentFrom"}
aa=sum(c for p,c in allp.items() if p not in logical)
print("  reified annotation-assertion-like (property not a logical axiom property):",aa,"of",n,"; top:",allp.most_common(5))
