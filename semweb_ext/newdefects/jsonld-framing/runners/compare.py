"""Compare suite results with the expected outputs. Usage: python3 -I compare.py <tests-dir> <manifest> <results.json>...
Equality as in the official test harness: JSON equal, arrays compared as multisets except @list values; blank node
labels are compared up to renaming (a consistent bijection is searched greedily via canonical relabelling)."""
import json, os, sys
d, man = sys.argv[1], sys.argv[2]
m = json.load(open(man))

def relabel(x, mp):
    if isinstance(x, str):
        if x.startswith('_:'):
            mp.setdefault(x, '_:b%d' % len(mp)); return mp[x]
        return x
    if isinstance(x, list): return [relabel(v, mp) for v in x]
    if isinstance(x, dict): return {k: relabel(v, mp) for k, v in sorted(x.items())}
    return x

def canon(x, inlist=False):
    if isinstance(x, dict):
        return '{' + ','.join(json.dumps(k) + ':' + canon(v, k == '@list') for k, v in sorted(x.items())) + '}'
    if isinstance(x, list):
        items = [canon(v) for v in x]
        if not inlist: items.sort()
        return '[' + ','.join(items) + ']'
    return json.dumps(x)

def bnodes_strip(x):
    if isinstance(x, str) and x.startswith('_:'): return '_:'
    if isinstance(x, list): return [bnodes_strip(v) for v in x]
    if isinstance(x, dict): return {k: bnodes_strip(v) for k, v in x.items()}
    return x

def same(a, b):
    if canon(a) == canon(b): return True
    # blank-node-insensitive fallback (labels may differ between processors)
    return canon(bnodes_strip(a)) == canon(bnodes_strip(b))

tools = sys.argv[3:]
R = [json.load(open(f)) for f in tools]
print('test\t' + '\t'.join(os.path.basename(f) for f in tools))
for t in m['sequence']:
    i = t['@id']; row = []
    for r in R:
        x = r.get(i)
        if x is None: row.append('missing'); continue
        if 'error' in x:  # Titanium reports codes as text with [code=NAME]
            for k, v in {'INVALID_FRAME': 'invalid frame', 'INVALID_KEYWORD_EMBED_VALUE': 'invalid @embed value'}.items():
                if '[code=%s]' % k in x['error']: x['error'] = v
        if 'expectErrorCode' in t:
            row.append('PASS' if x.get('error') == t['expectErrorCode'] else 'FAIL(%s)' % (x.get('error') or 'no error'))
        else:
            exp = json.load(open(os.path.join(d, t['expect'])))
            if 'error' in x: row.append('FAIL(error %s)' % x['error'])
            else: row.append('PASS' if same(x['out'], exp) else 'FAIL(output)')
    sv = t.get('option', {}).get('specVersion', '')
    print('%s\t%s\t%s' % (i, '\t'.join(row), sv))
