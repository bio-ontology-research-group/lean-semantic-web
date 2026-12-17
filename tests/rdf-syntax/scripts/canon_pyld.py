import sys, os
from pyld import jsonld
out = sys.argv[1]
for f in sys.argv[2:]:
    n = os.path.basename(f)[:-3]
    try:
        r = jsonld.normalize(open(f, encoding='utf-8').read(), {'algorithm': 'URDNA2015', 'inputFormat': 'application/n-quads', 'format': 'application/n-quads'})
    except Exception as e:
        r = 'ERR ' + type(e).__name__ + ' ' + str(e)[:100] + '\n'
    open(f'{out}/{n}.pyld-urdna2015', 'w', encoding='utf-8', newline='').write(r)
