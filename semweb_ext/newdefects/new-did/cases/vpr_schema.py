import yaml, json, sys
import jsonschema, openapi_schema_validator as osv
from openapi_schema_validator import OAS30Validator
here=sys.argv[1]
doc=yaml.safe_load(open(here+"/vcalm_VerifiablePresentationRequest.yml"))
schema=doc["components"]["schemas"]["VerifiablePresentationRequest"]
# Examples 2/3 of VCALM 3.4.1 (type is a string, as in prose and every example)
vpr_string={"query":[{"type":"QueryByExample","credentialQuery":{"reason":"Please present your mDL.","example":{"@context":["https://www.w3.org/ns/credentials/v2"],"type":"Iso18013DriversLicense"}}}],"domain":"domain.example","challenge":"f63cb0d2-760e-11f0-a2b1-67febb854a5f"}
vpr_array=json.loads(json.dumps(vpr_string)); vpr_array["query"][0]["type"]=["QueryByExample"]
import importlib.metadata as md
print("openapi-schema-validator",md.version("openapi-schema-validator"),"jsonschema",md.version("jsonschema"))
for name,inst in [("type as string (prose, examples)",vpr_string),("type as array (printed schema)",vpr_array)]:
    errs=list(OAS30Validator(schema).iter_errors(inst))
    print("OAS30Validator:",name,"->","VALID" if not errs else "INVALID: "+errs[0].message)
