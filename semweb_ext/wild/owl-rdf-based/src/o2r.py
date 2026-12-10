import sys, os, owlready2 as o
for c in sys.argv[1:]:
    w=o.World(); on=w.get_ontology("file://"+os.path.abspath(f"cases/{c}.rdf")).load()
    outp=f"out/owlready_{c}.rdf"; on.save(outp, format="rdfxml")
    t=open(outp).read()
    print(c, "reification nodes after save: owl:Axiom=",t.count("<owl:Axiom"), "owl:Annotation=",t.count("<owl:Annotation"), "xref/q values:", sorted(set(__import__('re').findall(r'(?:exam:q|hasDbXref)[^>]*>([^<]*)<',t))))
