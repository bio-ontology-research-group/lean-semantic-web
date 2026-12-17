import json, yaml, sys, importlib.metadata as md
from jsonschema import Draft202012Validator
from openapi_schema_validator import OAS30Validator
here=sys.argv[1]
qbe=json.load(open(here+'/qbe.json'))
vpr=yaml.safe_load(open(here+'/vcalm_VerifiablePresentationRequest.yml'))['components']['schemas']['VerifiablePresentationRequest']
print('jsonschema',md.version('jsonschema'),'openapi-schema-validator',md.version('openapi-schema-validator'))
ISS={'string URL (3.4.2 item 1)':'did:web:different-issuer.example',
 'object {id} (item 2)':{'id':'did:web:authority.example'},
 'recognizedIn, type RecognizedEntityCredential (3.4.2 prose)':{'recognizedIn':{'id':'https://url.example/list.vc','type':'RecognizedEntityCredential'}},
 'recognizedIn, type VerifiableRecognitionCredential (qbe.json)':{'recognizedIn':{'id':'https://url.example/list.vc','type':'VerifiableRecognitionCredential'}},
 'object {issuer} (3.6 tables)':{'issuer':'did:web:authority.example'},
 'nested list of URLs ("lists that contain items")':['did:web:a.example','did:web:b.example'],
}
def doc(item, qtype):
    return {'query':[{'type':qtype,'credentialQuery':{'reason':'x','example':{'@context':['https://www.w3.org/ns/credentials/v2'],'type':'ExampleAlumniCredential'},'acceptedIssuers':[item]}}],'challenge':'c','domain':'d.example'}
for name,item in ISS.items():
    # qbe.json wraps the request in a verifiablePresentationRequest member and wants type as a string
    e1=list(Draft202012Validator(qbe).iter_errors({'verifiablePresentationRequest':doc(item,'QueryByExample')}))
    # the VPR schema printed in 3.6 wants type as an array; use that so only acceptedIssuers is under test
    e2=list(OAS30Validator(vpr).iter_errors(doc(item,['QueryByExample'])))
    print(f'{name:62s} qbe.json: {"VALID" if not e1 else "INVALID"}   3.6 VPR schema: {"VALID" if not e2 else "INVALID ("+e2[0].message[:50]+")"}')
