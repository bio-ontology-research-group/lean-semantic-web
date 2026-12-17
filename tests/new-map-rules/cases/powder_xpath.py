import sys, elementpath
import xml.etree.ElementTree as ET
from elementpath import XPath2Parser
print("elementpath",elementpath.__version__)
rows=[l.rstrip("\n").split("\t",1) for l in open(sys.argv[1]) if l.strip()]
p=XPath2Parser()
for name,pat in rows:
    q="matches('http://www.example.com/x', '%s')"%pat.replace("'","''")
    try:
        print(name,"RESULT",elementpath.select(ET.XML("<r/>"),q,parser=XPath2Parser))
    except Exception as e:
        print(name,"ERROR",type(e).__name__,str(e).replace("\n"," ")[:100])
