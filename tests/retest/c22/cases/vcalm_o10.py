import json, sys, yaml, copy
import importlib.metadata as md
from openapi_schema_validator import OAS30Validator
W = sys.argv[1]
ex = json.loads(open(W+'/cases/VCALM-O10.example15.raw.txt').read(), strict=False)  # strict=False: the example has raw line breaks inside a string
vpr = ex['steps']['didAuthRequest']['verifiablePresentationRequest']
doc = yaml.safe_load(open('<work>/tests/new-did/cases/vcalm_VerifiablePresentationRequest.yml'))
schema = doc['components']['schemas']['VerifiablePresentationRequest']
json.dump(schema, open(W+'/cases/VCALM-O10.vpr-schema.json','w'), indent=1)
json.dump(vpr, open(W+'/cases/VCALM-O10.example15-vpr.json','w'), indent=1)
v2 = copy.deepcopy(vpr); v2['query'] = [v2['query']]                       # query wrapped in an array, type still a string
v3 = copy.deepcopy(v2); v3['query'][0]['type'] = [v3['query'][0]['type']]   # also type as an array
print('openapi-schema-validator', md.version('openapi-schema-validator'), 'jsonschema', md.version('jsonschema'))
for name, inst in [('Example 15 as printed (query is an object, type is a string)', vpr), ('query wrapped in an array, type still a string', v2), ('query array and type array (what the printed table asks for)', v3)]:
    errs = list(OAS30Validator(schema).iter_errors(inst))
    print('OAS30Validator:', name, '->', 'VALID' if not errs else 'INVALID: ' + errs[0].message[:110] + ' (at ' + '/'.join(map(str, errs[0].absolute_path)) + ')')
for n, i in [('v1', vpr), ('v2', v2), ('v3', v3)]:
    json.dump(i, open(W+'/cases/VCALM-O10.inst-'+n+'.json','w'))
