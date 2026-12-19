import json,sys,fastjsonschema
schema=json.load(open(sys.argv[1]))
try: v=fastjsonschema.compile(schema)
except Exception as e: print("fastjsonschema compile ERROR",type(e).__name__,str(e)[:150]); sys.exit()
for f in sys.argv[2:]:
    try: v(json.load(open(f))); print(f,"fastjsonschema VALID")
    except Exception as e: print(f,"fastjsonschema INVALID",str(e)[:110])
