import json,sys,jsonschema
from importlib.metadata import version
print('jsonschema',version('jsonschema'),'(Draft 2020-12 validator); schema = VerifiablePresentationRequest component of the VCALM OpenAPI description')
s=json.load(open(sys.argv[1])); v=jsonschema.Draft202012Validator(s)
for f in sys.argv[2:]:
    errs=[e.message+' at /'+'/'.join(map(str,e.absolute_path)) for e in v.iter_errors(json.load(open(f)))]
    print(f.split('/')[-1],'->','VALID' if not errs else 'INVALID: '+'; '.join(errs))
