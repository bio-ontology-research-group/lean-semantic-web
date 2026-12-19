# usage: wot-validate.py <td.json>...   TD JSON Schema (python-jsonschema) + both SHACL shape files (pyshacl) on the JSON-LD form
import sys, json, os
import jsonschema, rdflib, pyshacl
D='<work>/newdefects/new-data'
schema = json.load(open('<work>/full/wot-td/src/td-schema-v1.1.json'))
ctx = json.load(open(D+'/cur/td-ctx-v11.jsonld'))['@context']
shapes = {'td-validation(main)': D+'/cur/td-validation.ttl', 'td-validation(REC1.1)': D+'/cur/td-validation-11rec.ttl'}
sg = {k: rdflib.Graph().parse(v, format='turtle') for k, v in shapes.items()}
for f in sys.argv[1:]:
    td = json.load(open(f))
    print('###', os.path.basename(f))
    errs = list(jsonschema.Draft7Validator(schema).iter_errors(td))
    print('python-jsonschema', jsonschema.__version__, 'TD JSON Schema:', 'VALID' if not errs else 'INVALID: ' + errs[0].message[:100])
    t2 = dict(td); t2['@context'] = ctx
    try:
        g = rdflib.Graph().parse(data=json.dumps(t2), format='json-ld')
    except Exception as e:
        print('rdflib JSON-LD parse error:', str(e)[:150]); continue
    print('rdflib', rdflib.__version__, 'JSON-LD triples:', len(g))
    for k, s in sg.items():
        conforms, rg, txt = pyshacl.validate(g, shacl_graph=s, inference='none')
        msgs = [str(o) for o in rg.objects(None, rdflib.URIRef('http://www.w3.org/ns/shacl#resultMessage'))]
        print('pyshacl', pyshacl.__version__, k, 'conforms=%s' % conforms, 'violations=%d' % len(msgs))
        for m in msgs[:2]: print('    ', m[:120])
