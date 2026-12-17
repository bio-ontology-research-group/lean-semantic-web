import re,sys
rx=r'(([^:/\?\.]+):)?(//)?([^:/\?#@]+)(:([0-9]+))?'
for v in ['localhost:8080','http://localhost:8080','example.com:8080','http://example.com:8080','*.example.org:8080']:
    m=re.fullmatch(rx,v)
    print(v,'->', ('scheme=%r host=%r port=%r'%(m.group(2),m.group(4),m.group(6))) if m else 'NO FULL MATCH')
