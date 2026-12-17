import sys
from lxml import etree
schema = etree.XMLSchema(etree.parse('BLDRule.xsd'))
for f in sys.argv[1:]:
    d = etree.parse(f)
    ok = schema.validate(d)
    print(f, 'VALID' if ok else 'INVALID: ' + str(schema.error_log.last_error))
