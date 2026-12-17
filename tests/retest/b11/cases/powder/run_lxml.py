import sys
from lxml import etree
x=etree.XSLT(etree.parse('powderBase2powderS.xsl'))
print('lxml', etree.LXML_VERSION, 'libxslt', etree.LIBXSLT_VERSION)
for c in ['valid','dateonly','text','impossible','empty']:
    print('===',c)
    out=str(x(etree.parse(c+'.xml')))
    for l in out.splitlines():
        if any(k in l for k in ('issued>','validFrom','validUntil','issued/','/>')) and 'wdrs:issuedby' not in l and 'rdf:' not in l.split('wdrs')[0]: print(l)
