# usage: wot-validate.py <td.json>...   (env DATA = scratch dir with schema, context, shapes)
import sys, json, os
import jsonschema, rdflib, pyshacl
D = os.environ['DATA']
schema = json.load(open('<scratch>/full/wot-td/src/td-schema-v1.1.json'))
ctx = json.load(open(D+'/cur/td-ctx-v11.jsonld'))['@context']
shapes = {'td-validation(main)': D+'/cur/td-validation.ttl', 'td-validation(REC1.1)': D+'/cur/td-validation-11rec.ttl'}
sg = {k: rdflib.Graph().parse(v, format='turtle') for k, v in shapes.items()}
for f in sys.argv[1:]:
    td = json.load(open(f))
    print('###', os.path.basename(f))
    errs = list(jsonschema.Draft7Validator(schema).iter_errors(td))
    print('python-jsonschema', jsonschema.__version__, 'TD JSON Schema:', 'VALID' if not errs else 'INVALID: ' + errs[0].message[:100])
    t2 = dict(td); t2['@context'] = ctx
    g = rdflib.Graph().parse(data=json.dumps(t2), format='json-ld')
    for k, s in sg.items():
        conforms, rg, txt = pyshacl.validate(g, shacl_graph=s, inference='none')
        msgs = [str(o) for o in rg.objects(None, rdflib.URIRef('http://www.w3.org/ns/shacl#resultMessage'))]
        paths = [str(o) for o in rg.objects(None, rdflib.URIRef('http://www.w3.org/ns/shacl#resultPath'))]
        print('pyshacl', pyshacl.__version__, k, 'conforms=%s' % conforms, 'violations=%d' % len(msgs), sorted(set(paths))[:4])
        for m in msgs[:3]: print('    ', m[:120])
