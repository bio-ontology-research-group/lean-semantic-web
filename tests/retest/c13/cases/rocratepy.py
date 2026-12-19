import sys, json
from rocrate.rocrate import ROCrate
for d in sys.argv[1:]:
    print("###",d)
    try:
        c=ROCrate(d)
        for e in c.get_entities():
            print("  entity",e.id,e.type)
        for e in c.get_entities():
            for k in ('thumbnail','hasFile','mentions'):
                v=e.get(k)
                if v: print("  ",e.id,k,"->",[getattr(x,'id',x) for x in (v if isinstance(v,list) else [v])])
    except Exception as ex: print("  ERROR",type(ex).__name__,ex)
