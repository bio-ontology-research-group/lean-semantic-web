import sys, os, pyoxigraph as ox
out = sys.argv[1]
for f in sys.argv[2:]:
    n = os.path.basename(f)[:-3]
    try:
        ds = ox.Dataset(ox.parse(open(f, 'rb').read(), format=ox.RdfFormat.N_QUADS))
        ds.canonicalize(ox.CanonicalizationAlgorithm.RDFC_1_0)
        # serialize with the library's own N-Quads writer, then sort lines (code point order of UTF-8 bytes)
        txt = ox.serialize(ds, format=ox.RdfFormat.N_QUADS).decode('utf-8')
        r = ''.join(sorted(txt.splitlines(True)))
    except Exception as e:
        r = 'ERR ' + type(e).__name__ + ' ' + str(e)[:100] + '\n'
    open(f'{out}/{n}.pyoxigraph', 'w', encoding='utf-8', newline='').write(r)
