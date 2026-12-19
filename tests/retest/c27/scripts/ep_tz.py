import sys, elementpath
from xml.etree import ElementTree as ET
from elementpath import XPathContext
from elementpath.xpath31 import XPath31Parser
from elementpath.datatypes import Timezone
import datetime
root=ET.XML('<r/>')
for tzs,td in (("-05:00",datetime.timedelta(hours=-5)),("+00:00",datetime.timedelta(0))):
    ctx=XPathContext(root, timezone=Timezone(td))
    print("# context implicit timezone", tzs)
    for line in open(sys.argv[1]).read().splitlines():
        if not line.strip(): continue
        try: print(f"{line}  =>  {elementpath.select(root,line,parser=XPath31Parser,timezone=Timezone(td))!r}")
        except Exception as e: print(f"{line}  =>  ERROR {type(e).__name__}: {str(e)[:150]}")
