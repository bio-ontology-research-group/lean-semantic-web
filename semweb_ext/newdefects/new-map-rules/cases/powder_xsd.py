import sys
from lxml import etree
import lxml
rows=[l.rstrip("\n").split("\t",1) for l in open(sys.argv[1]) if l.strip()]
print("lxml",lxml.__version__,"libxml2",".".join(map(str,etree.LIBXML_VERSION)))
for name,pat in rows:
    pat_x=pat.replace("&","&amp;").replace("<","&lt;").replace('"',"&quot;")
    xsd=('<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema"><xs:element name="r"><xs:simpleType>'
         '<xs:restriction base="xs:string"><xs:pattern value="%s"/></xs:restriction></xs:simpleType></xs:element></xs:schema>')%pat_x
    try:
        etree.XMLSchema(etree.fromstring(xsd.encode())); print(name,"SCHEMA-OK")
    except Exception as e:
        print(name,"SCHEMA-ERROR",str(e).replace("\n"," ")[:110])
