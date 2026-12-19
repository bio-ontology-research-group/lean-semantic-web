import sys,json,glob,json5,os
from rdflib import Graph
res={}
for f in sorted(glob.glob(sys.argv[1]+'/*.json')):
    t=open(f).read(); r=[]
    try: json.loads(t); r.append('json:ok')
    except Exception as e: r.append('json:ERR')
    try: json5.loads(t); r.append('json5:ok')
    except Exception as e: r.append('json5:ERR')
    print(os.path.basename(f),*r)
