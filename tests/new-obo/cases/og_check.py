import json,sys,jsonschema
schema=json.load(open(sys.argv[1]))
for f in sys.argv[2:]:
    d=json.load(open(f))
    try: jsonschema.validate(d,schema); print(f,"schema: VALID")
    except Exception as e: print(f,"schema: INVALID",str(e).splitlines()[0][:150])
    try:
        import obographs as og
        doc=og.GraphDocument.model_validate(d)
        print(f,"obographs-py edges:",[(e.sub,e.pred,e.obj) for e in doc.graphs[0].edges])
    except Exception as e: print(f,"obographs-py ERROR:",type(e).__name__,str(e).replace("\n"," | ")[:250])
