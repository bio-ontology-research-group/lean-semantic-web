import json,sys,jsonschema
schema=json.load(open(sys.argv[1]))
vs={"Draft4":jsonschema.Draft4Validator,"Draft7":jsonschema.Draft7Validator,"2020-12":jsonschema.Draft202012Validator}
for f in sys.argv[2:]:
    d=json.load(open(f))
    for n,V in vs.items():
        try:
            errs=list(V(schema).iter_errors(d))
            print(f,n,"VALID" if not errs else "INVALID: "+errs[0].message[:110])
        except Exception as e: print(f,n,"ERROR",type(e).__name__,str(e)[:110])
