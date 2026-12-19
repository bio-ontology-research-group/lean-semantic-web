import uritemplate, jsonschema, importlib.metadata as m
print('python uritemplate', m.version('uritemplate'), '| jsonschema', m.version("jsonschema"))
t32='http://example.org/weather/{?lat,long}'
print('Ex32 template', t32)
print('  variables as the template names them  lat=35,long=139 ->', uritemplate.expand(t32, {'lat':35,'long':139}))
print('  variables as the prose names them     lat=35,lon=139  ->', uritemplate.expand(t32, {'lat':35,'lon':139}))
t40a='https://mything.example.com/properties{?unitSystem}'; t40b='https://mylamp.example.com/properties{?propertyNames,unitSystem}'
print('Ex40 templates', t40a, t40b)
print('  unitSystem=metric ->', uritemplate.expand(t40a, {'unitSystem':'metric'}))
print('  unitSystem=metric_value ->', uritemplate.expand(t40a, {'unitSystem':'metric_value'}))
sch={"type":"string","enum":["metric_value","imperial_value","uscustomary_value"]}
for v in ('metric','metric_value'):
    errs=list(jsonschema.Draft7Validator(sch).iter_errors(v))
    print('  value %r against the uriVariables schema of Example 40:'%v, 'VALID' if not errs else 'INVALID ('+errs[0].message+')')
