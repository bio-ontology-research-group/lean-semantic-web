import sys, pyhornedowl as p
print("py-horned-owl", p.__version__)
for c in sys.argv[1:]:
    for ser,ext in (("ofn","ofn"),("rdf","rdf")):
        path=f"cases/{c}.{ext}"
        try:
            o=p.open_ontology_from_file(path, serialization=ser)
        except Exception as e:
            print("==",c,ser,"ERR",repr(e)[:300]); continue
        comps=list(o.get_components())
        print("==",c,ser,"components",len(comps))
        for a in comps:
            s=str(a)
            if "Declare" not in s: print("   ",s[:400])
        # round trip rdf
        if ser=="ofn":
            out=f"out/ph_{c}.rdf"
            o.save_to_file(out, serialization="rdf")
            o2=p.open_ontology_from_file(out, serialization="rdf")
            cs=list(o2.get_components())
            print("  -> saved rdf, reloaded components",len(cs))
            for a in cs:
                s=str(a)
                if "Declare" not in s: print("   ",s[:400])
