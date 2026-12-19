import sys, elementpath, xmlschema
from xml.etree import ElementTree as ET
from elementpath.xpath31 import XPath31Parser
from elementpath.xpath_context import XPathContext
sch=xmlschema.XMLSchema(sys.argv[1])
print("xmlschema", xmlschema.__version__, "elementpath", elementpath.__version__)
root=ET.XML('<r/>')
parser=XPath31Parser(namespaces={'t':'urn:t','xs':'http://www.w3.org/2001/XMLSchema'}, schema=sch.xpath_proxy)
for line in open(sys.argv[2]).read().splitlines():
    if not line.strip(): continue
    try:
        r=parser.parse(line).evaluate(XPathContext(root))
        print(f"{line}  =>  {r!r}")
    except Exception as e: print(f"{line}  =>  ERROR {type(e).__name__}: {str(e)[:200]}")
