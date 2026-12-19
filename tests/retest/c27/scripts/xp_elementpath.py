import sys, elementpath
from xml.etree import ElementTree as ET
from elementpath.xpath31 import XPath31Parser
root = ET.XML('<r/>')
print("elementpath", elementpath.__version__ if hasattr(elementpath,'__version__') else '?')
for line in open(sys.argv[1]).read().splitlines():
    if not line.strip(): continue
    try:
        r = elementpath.select(root, line, parser=XPath31Parser)
        print(f"{line}  =>  {r!r}")
    except Exception as e:
        print(f"{line}  =>  ERROR {type(e).__name__}: {str(e)[:150]}")
