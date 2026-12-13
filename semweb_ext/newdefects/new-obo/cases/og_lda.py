import json,sys,jsonschema,obographs as og
schema=json.load(open(sys.argv[1]))
for f in sys.argv[2:]:
    d=json.load(open(f))
    try: jsonschema.validate(d,schema); s="VALID"
    except Exception as e: s="INVALID "+str(e).splitlines()[0][:120]
    try:
        doc=og.GraphDocument.model_validate(d); g=doc.graphs[0]
        n=len(getattr(g,"logical_definition_axioms",None) or getattr(g,"logicalDefinitionAxioms",None) or [])
        print(f,"| jsonschema:",s,"| obographs-py graph-level logical definition axioms read:",n)
    except Exception as e: print(f,"| jsonschema:",s,"| obographs-py ERROR",type(e).__name__,str(e).replace("\n"," ")[:200])
