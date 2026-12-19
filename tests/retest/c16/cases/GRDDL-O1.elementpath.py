import elementpath
import xml.etree.ElementTree as ET
root = ET.parse('cases/GRDDL-O1.html').getroot()
for name in ['cases/GRDDL-O1.xpath.txt','cases/GRDDL-O1.xpath.repaired.txt']:
    x = open(name).read().strip()
    print('==',name)
    try:
        r = elementpath.select(root, x); print('elementpath', elementpath.__version__, 'OK', len(r), 'elements')
    except Exception as e: print('elementpath', elementpath.__version__, 'ERROR', type(e).__name__, e)
