import re, html, elementpath, xml.etree.ElementTree as ET
t=open('../outputs/NMRX-P.powder2base.saxon.xml').read()
sets={m.group(1):re.findall(r'<(includeregex|excluderegex)>(.*?)</\1>',m.group(2)) for m in re.finditer(r'<iriset id="(\w+)">(.*?)</iriset>',t)}
cands={'hosts':["http://example.com/","http://www.example.com/x","http://evil.example.net/?r=://example.com/","http://evil.example.net/x"],
 'ports':["http://www.example.com/","http://www.example.com:80/","http://www.example.com:8080/"],
 'exq':["http://x.org/p?a=1","http://x.org/p?b=2","http://x.org/p?a=1&b=2","http://x.org/p?c=3"],
 'inq':["http://x.org/p?a=1","http://x.org/p?a=1&b=2"]}
print("elementpath",elementpath.__version__)
def m(u,r):
    return elementpath.select(ET.XML("<r/>"),"matches($u,$r)",variables={'u':u,'r':r})
for name,cs in cands.items():
    for u in cs:
        try:
            ok=all((m(u,html.unescape(r)) if k=='includeregex' else not m(u,html.unescape(r))) for k,r in sets[name])
        except Exception as e: ok="ERROR %s"%type(e).__name__
        print(name,u,ok,sep="\t")
