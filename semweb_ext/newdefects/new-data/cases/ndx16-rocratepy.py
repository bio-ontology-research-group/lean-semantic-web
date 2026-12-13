import sys, json, importlib.metadata as m, tempfile, os
from rocrate.rocrate import ROCrate
for d in sys.argv[1:]:
    c = ROCrate(d)
    out = tempfile.mkdtemp(dir=os.environ['TMPDIR'])
    c.write(out)
    ctx = json.load(open(out + '/ro-crate-metadata.json'))['@context']
    print('rocrate (ro-crate-py)', m.version('rocrate'), d, 'loaded; root =', c.root_dataset.id, '; written @context is', type(ctx).__name__, ctx if isinstance(ctx, str) else '(%d keys)' % len(ctx))
