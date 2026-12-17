import json, importlib.metadata as md
from jsonschema import Draft7Validator
print('jsonschema',md.version('jsonschema'))
printed={'type':'object','properties':{'credentialTemplateIndex':{'type':'string'}},'required':['credentialTemplateIndex']}
bedrock={'type':'object','oneOf':[{'required':['credentialTemplateId']},{'required':['credentialTemplateIndex']}],'additionalProperties':False,'properties':{'issuerInstanceId':{'type':'string'},'credentialTemplateId':{'type':'string'},'credentialTemplateIndex':{'type':'number'},'result':{'type':'string'}}}
for n,item in [('Example 31 verbatim (integer 0)',{'credentialTemplateIndex':0,'result':'r'}),('string "0" as the table prints',{'credentialTemplateIndex':'0','result':'r'})]:
    print(n.ljust(36),'| printed table schema:','VALID' if Draft7Validator(printed).is_valid(item) else 'INVALID','| bedrock schema:','VALID' if Draft7Validator(bedrock).is_valid(item) else 'INVALID')
