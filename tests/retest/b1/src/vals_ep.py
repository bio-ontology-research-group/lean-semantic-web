import sys, elementpath, xml.etree.ElementTree as ET
from elementpath.xpath31 import XPath31Parser
print('# elementpath',elementpath.__version__)
root=ET.fromstring('<a/>')
for l in open(sys.argv[1]):
    l=l.rstrip('\n')
    if not l or l.startswith('#'): continue
    if l.startswith('xp|'): e=l[3:]
    else:
        t,lex=l.split('|',1); e="string(xs:%s('%s'))"%(t,lex)
    try: print(l,'=>',elementpath.select(root,e,parser=XPath31Parser))
    except Exception as ex: print(l,'=> ERROR',type(ex).__name__,str(ex).replace('\n',' ')[:100])
