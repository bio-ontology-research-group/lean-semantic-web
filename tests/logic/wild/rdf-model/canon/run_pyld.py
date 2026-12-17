import glob,hashlib,collections
from pyld import jsonld
import pyld
for alg in ['URDNA2015','RDFC-1.0']:
  for name in ['issue233','champin','hafeok_iri','control']:
    c=collections.Counter()
    for f in sorted(glob.glob(f'data/{name}/*.nq')):
        try:
            out=jsonld.normalize(open(f).read(),{'algorithm':alg,'inputFormat':'application/n-quads','format':'application/n-quads'})
        except Exception as e: out='ERR '+str(e)[:60]
        c[hashlib.sha256(out.encode()).hexdigest()[:12]+('' if not out.startswith('ERR') else ' '+out)]+=1
    print('pyld',alg,name,len(c),'distinct',dict(c))
