import elementpath
from elementpath import XPathContext
from elementpath.xpath2 import XPath2Parser
import xml.etree.ElementTree as ET
root=ET.XML('<a/>')
for tz in ("+05:00","Z"):
    for q in ('xs:date("2000-10-30") - xs:date("1999-11-28Z")','xs:date("2000-10-30") - xs:date("1999-11-28")'):
        ctx=XPathContext(root, timezone=tz)
        try: print("implicit tz",tz,q,'->',XPath2Parser().parse(q).evaluate(ctx))
        except Exception as e: print(tz,q,'ERR',e)
