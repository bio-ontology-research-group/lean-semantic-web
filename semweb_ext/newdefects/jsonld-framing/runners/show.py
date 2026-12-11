"""Print each case's output per tool, compactly. Usage: python3 -I show.py <manifest> <out-dir>"""
import json, sys, os
m = json.load(open(sys.argv[1])); d = sys.argv[2]
tools = ['jsonld.js', 'pyld', 'ruby-json-ld', 'titanium']
R = {t: json.load(open(os.path.join(d, t + '.json'))) for t in tools}
for c in m['sequence']:
    print('=== %s (%s): %s' % (c['@id'], c.get('observation'), c['purpose']))
    for t in tools:
        x = R[t].get(c['@id'])
        if x is None: s = 'missing'
        elif 'error' in x: s = 'ERROR %s | %s' % (x['error'], x.get('message', '')[:120])
        else:
            o = dict(x['out']); o.pop('@context', None); s = json.dumps(o, sort_keys=True)
        print('  %-13s %s' % (t, s))
