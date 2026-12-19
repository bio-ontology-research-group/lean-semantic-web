from lxml import etree
doc = etree.parse('cases/GRDDL-O1.html')
for name in ['cases/GRDDL-O1.xpath.txt','cases/GRDDL-O1.xpath.repaired.txt']:
    x = open(name).read().strip()
    print('==',name)
    try:
        r = doc.getroot().xpath(x); print('lxml', etree.LXML_VERSION, 'libxml2', etree.LIBXML_VERSION, 'OK', len(r), 'elements')
    except Exception as e: print('lxml', etree.LXML_VERSION, 'libxml2', etree.LIBXML_VERSION, 'ERROR', type(e).__name__, e)
