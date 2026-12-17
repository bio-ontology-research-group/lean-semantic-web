# Validate attribute values against the live xhtml-datatypes-1.xsd with lxml (libxml2) and xmlschema.
import sys, lxml, xmlschema
from lxml import etree
cases = ['about=""', 'curies=""', 'term="a/b"', 'term="ab"', 'any="a/b"', 'any="ab"', 'curie=""', 'curie="a"']
xsd = sys.argv[1]
ls = etree.XMLSchema(etree.parse(xsd))
xs = xmlschema.XMLSchema(xsd)
print("lxml", lxml.__version__, "libxml2", etree.LIBXML_VERSION, "xmlschema", xmlschema.__version__)
for c in cases:
    doc = "<t %s/>" % c
    a = ls.validate(etree.fromstring(doc))
    b = xs.is_valid(doc)
    print(c, "lxml:", "valid" if a else "invalid", " xmlschema:", "valid" if b else "invalid")
