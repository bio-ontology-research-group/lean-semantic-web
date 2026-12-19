import json, obographs as og, curies, fastobo
conv=curies.Converter.from_prefix_map({"oboInOwl":"http://www.geneontology.org/formats/oboInOwl#","EX":"http://example.org/"})
for pred in ("hasExactSynonym","http://www.geneontology.org/formats/oboInOwl#hasExactSynonym"):
    d={"graphs":[{"id":"http://example.org/g","nodes":[{"id":"http://example.org/A","type":"CLASS","lbl":"a",
       "meta":{"synonyms":[{"pred":pred,"val":"alpha","synonymType":"http://example.org/mysyn"}]}}]}]}
    f="cases/og_syn_%s.json"%("local" if "http" not in pred else "iri"); json.dump(d,open(f,"w"))
    print(f"[pred={pred!r}]")
    try:
        doc=og.GraphDocument.model_validate(d)
        sd=og.StandardizedGraphDocument.from_obograph_raw(doc, conv)
        for s in sd.graphs[0].nodes[0].meta.synonyms: print("  obographs-python standardized synonym: predicate=",s.predicate, "type=",s.type, "text=",s.text)
    except Exception as e: print("  obographs-python standardize ERROR:",type(e).__name__,str(e)[:200])
    try:
        g=fastobo.load_graph(f)
        print("  fastobo:", [str(fr).replace("\n"," / ") for fr in g])
    except Exception as e: print("  fastobo ERROR:",type(e).__name__,str(e).replace("\n"," | ")[:200])
