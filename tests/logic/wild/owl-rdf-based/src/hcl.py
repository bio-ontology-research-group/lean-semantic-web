import sys, pyhornedowl as p, collections, time
t=time.time()
o=p.open_ontology_from_file(sys.argv[1], serialization="rdf")
c=collections.Counter(); ann=0; key=0
for a in o.get_components():
    n=type(a.component if hasattr(a,"component") else a).__name__; c[n]+=1
print("parsed in %.0fs"%(time.time()-t), c.most_common(6))
n=0; hit=[]
for a in o.get_components():
    s=str(a)
    if s.startswith("AnnotationAssertion"):
        n+=1
        if "CL_4023064" in s and "CGE interneuron" in s: hit.append(s[:230])
print("AnnotationAssertion components:",n); print("\n".join(hit))
