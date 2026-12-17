# Usage: python run_pyjsonschema.py <case.json>...  (Draft 2020-12 validator with format checking)
import json, sys, os
from jsonschema import Draft202012Validator
from referencing import Registry, Resource
here = os.path.dirname(os.path.abspath(__file__))
S = {k: json.load(open(os.path.join(here, f))) for k, f in [('c', 'verifiable-credential-schema.json'), ('p', 'verifiable-presentation-schema.json')]}
R = Registry().with_resources([(S[k]['$id'], Resource.from_contents(S[k])) for k in S])  # local copies; the $id URLs return 404
for f in sys.argv[1:]:
    b = os.path.basename(f); doc = json.load(open(f))
    v = Draft202012Validator(S[b[0]], format_checker=Draft202012Validator.FORMAT_CHECKER, registry=R)
    errs = sorted(v.iter_errors(doc), key=lambda e: list(e.path))
    print(b + '\n  python-jsonschema ' + ('valid' if not errs else 'INVALID ' + '; '.join('/'.join(map(str, e.path)) + ' ' + e.message[:120] for e in errs)))
