"""Run one case with pyld or rdflib. Usage: python -I run_py.py pyld|rdflib <case-dir>"""
import json
import os
import sys

tool, d = sys.argv[1], sys.argv[2]
c = json.load(open(os.path.join(d, 'case.json')))
docs = c.get('docs', {})


def read(f):
    return open(os.path.join(d, f), encoding='utf8').read()


def doc(url):
    if url not in docs:
        raise Exception('no document for ' + url)
    return json.loads(read(docs[url]))


def out_json(x):
    print(json.dumps(x, indent=1))


if tool == 'pyld':
    from pyld import jsonld

    def loader(url, options=None):
        return {'contextUrl': None, 'documentUrl': url, 'document': doc(url)}
    opts = {'documentLoader': loader}
    if c.get('base'):
        opts['base'] = c['base']
    opts.update(c.get('options', {}))
    try:
        op = c['op']
        if op == 'fromRdf':
            opts.setdefault('format', 'application/n-quads')
            out_json(jsonld.from_rdf(read(c['input']), opts))
        else:
            inp = json.loads(read(c['input']))
            if op == 'expand':
                out_json(jsonld.expand(inp, opts))
            elif op == 'compact':
                out_json(jsonld.compact(inp, json.loads(read(c['context'])), opts))
            elif op == 'frame':
                out_json(jsonld.frame(inp, json.loads(read(c['frame'])), opts))
            elif op == 'flatten':
                out_json(jsonld.flatten(inp, json.loads(read(c['context'])) if c.get('context') else None, opts))
            elif op == 'toRdf':
                opts['format'] = 'application/n-quads'
                print('\n'.join(sorted(l for l in jsonld.to_rdf(inp, opts).split('\n') if l)))
    except Exception as e:
        code = getattr(e, 'code', None)
        cause = e
        while code is None and getattr(cause, 'cause', None) is not None:
            cause = cause.cause
            code = getattr(cause, 'code', None)
        print('ERROR:', code, str(e).split('\n')[0])
elif tool == 'rdflib':
    import rdflib
    import rdflib.plugins.shared.jsonld.context as ctxmod

    def s2j(source, *a, **k):
        if isinstance(source, str) and source in docs:
            return doc(source), None
        return orig(source, *a, **k)
    orig = ctxmod.source_to_json
    ctxmod.source_to_json = s2j
    try:
        op = c['op']
        if op == 'toRdf':
            ds = rdflib.Dataset(default_union=False)
            ds.parse(data=read(c['input']), format='json-ld', base=c.get('base'))
            s = ds.serialize(format='nquads')
            print('\n'.join(sorted(l for l in s.split('\n') if l.strip())))
        elif op == 'fromRdf':
            ds = rdflib.Dataset()
            ds.parse(data=read(c['input']), format='nquads')
            print(ds.serialize(format='json-ld', **{k: v for k, v in c.get('rdflib_options', {}).items()}))
        else:
            print('NOT SUPPORTED: rdflib has no', op)
    except Exception as e:
        print('ERROR:', type(e).__name__, str(e).split('\n')[0])
