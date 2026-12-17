# python -I run_assert.py <wpt annotation-model dir> <doc.json>... : same assertions with python-jsonschema (Draft 4 + format checker)
import sys, json, os, jsonschema, referencing, referencing.jsonschema
root = sys.argv[1]
reg = referencing.Registry()
for f in os.listdir(os.path.join(root, 'definitions')):
    s = json.load(open(os.path.join(root, 'definitions', f))); s.pop('id', None)
    reg = reg.with_resource(f, referencing.Resource.from_contents(s, default_specification=referencing.jsonschema.DRAFT4))
print("jsonschema", jsonschema.__version__)
for docf in sys.argv[2:]:
    doc = json.load(open(docf))
    for a in ['annotations/3.3.1-annotationCreatedValidated.json', 'annotations/bodiesTargets/3.3.1-bodyCreatedValidated.json', 'annotations/bodiesTargets/3.3.1-targCreatedValidated.json']:
        s = json.load(open(os.path.join(root, a))); s.pop('id', None)
        v = jsonschema.Draft4Validator(s, registry=reg, format_checker=jsonschema.Draft4Validator.FORMAT_CHECKER)
        print(os.path.basename(docf), '|', os.path.basename(a), '=>', 'valid' if v.is_valid(doc) else 'INVALID')
