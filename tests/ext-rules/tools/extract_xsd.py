import sys, re, html
src = open(sys.argv[1], encoding='utf-8', errors='replace').read()
pres = re.findall(r'<pre[^>]*>(.*?)</pre>', src, re.S)
n=0
for p in pres:
    t = html.unescape(re.sub(r'<[^>]+>', '', p))
    if '<xs:schema' in t:
        n+=1
        open(f"{sys.argv[2]}_{n}.xsd","w").write(t.strip()+"\n")
print(n)
