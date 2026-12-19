import json
from referencing import Registry, Resource
from referencing.jsonschema import DRAFT202012
from referencing.exceptions import NoSuchResource
from jsonschema import Draft202012Validator
cred = json.load(open('cases/vcjs_example18.json')); schema = json.load(open('cases/vcjs_example19.json'))
sid = cred['credentialSchema']['id']
print('credentialSchema.id in Example 18:', sid); print('$id in Example 19                 :', schema['$id'])
reg = Registry().with_resource(schema['$id'], Resource.from_contents(schema))
for u in (sid, schema['$id']):
    try: reg.get_or_retrieve(u); print('python referencing: lookup of', u, '-> found')
    except Exception as e: print('python referencing: lookup of', u, '->', type(e).__name__)
v = Draft202012Validator({'$ref': sid}, registry=reg)
try: print('jsonschema validate via $ref to credentialSchema.id: errors =', len(list(v.iter_errors(cred))))
except Exception as e: print('jsonschema validate via $ref to credentialSchema.id: raised', type(e).__name__)
v = Draft202012Validator({'$ref': schema['$id']}, registry=reg)
print('jsonschema validate via $ref to $id of Example 19: errors =', len(list(v.iter_errors(cred))))
