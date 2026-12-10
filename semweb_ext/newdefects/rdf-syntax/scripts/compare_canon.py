import sys, glob, os, collections, hashlib
out = sys.argv[1]; sortlines = len(sys.argv) > 2 and sys.argv[2] == 'sort'
def esc(s): return s.encode('unicode_escape').decode('ascii').replace('\\n', ' | ')
cases = sorted({os.path.basename(f).rsplit('.', 1)[0] for f in glob.glob(out + '/*.*')})
for c in cases:
    res = {}
    for f in sorted(glob.glob(f'{out}/{c}.*')):
        t = os.path.basename(f).rsplit('.', 1)[1]
        s = open(f, encoding='utf-8', errors='surrogateescape').read()
        if sortlines: s = ''.join(sorted(s.splitlines(True)))
        res[t] = s
    groups = collections.defaultdict(list)
    for t, s in res.items(): groups[s].append(t)
    flag = 'SAME' if len(groups) == 1 else 'DIFF'
    print(f'{c}: {flag}')
    if flag == 'DIFF' or '-v' in sys.argv:
        for s, ts in groups.items(): print('   ', ','.join(ts), '->', esc(s)[:230])
