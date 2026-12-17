"""Run the JSON-LD framing test suite with PyLD. Usage: python -I suite_pyld.py <tests-dir> <manifest> > results.json"""
import json, os, sys
from pyld import jsonld
d, man = sys.argv[1], sys.argv[2]
m = json.load(open(man))
base = m['baseIri']
def loader(url, options=None):
    if not url.startswith(base):
        raise Exception('no document for ' + url)
    return {'contextUrl': None, 'documentUrl': url, 'document': json.load(open(os.path.join(d, url[len(base):])))}
res = {}
for t in m['sequence']:
    o = t.get('option', {})
    opts = {'documentLoader': loader}
    if not o.get('noBase'):
        opts['base'] = base + t['input']
    for k in ['processingMode', 'omitGraph', 'ordered', 'embed', 'explicit', 'requireAll', 'omitDefault', 'compactToRelative']:
        if k in o:
            opts[k] = o[k]
    try:
        inp = base + t['input'] if o.get('byUrl') else json.load(open(os.path.join(d, t['input'])))
        fr = base + t['frame'] if o.get('byUrl') else json.load(open(os.path.join(d, t['frame'])))
        res[t['@id']] = {'out': jsonld.frame(inp, fr, opts)}
    except Exception as e:
        code = getattr(e, 'code', None); c = e
        while code is None and getattr(c, 'cause', None) is not None:
            c = c.cause; code = getattr(c, 'code', None)
        res[t['@id']] = {'error': code or type(e).__name__, 'message': str(e).split('\n')[0]}
print(json.dumps(res, indent=1))
