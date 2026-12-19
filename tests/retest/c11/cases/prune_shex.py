# Keep only the shapes of fhir.shex reachable from a start shape (verbatim text of each shape; nothing is edited).
import re,sys
src=open(sys.argv[1]).read(); start=sys.argv[2]; stubs=set('<%s>'%x for x in sys.argv[4:])
head=src.split('IMPORT')[0]
body=src[len(head):]
# split into top-level definitions: a definition starts at a line beginning with '<Name>' or 'fhirvs:'-ish identifier
parts=re.split(r'(?m)^(?=(?:<[A-Za-z0-9_.]+>|fhirvs:[A-Za-z0-9\-_.]+)\s)',body)
defs={}
for p in parts:
    m=re.match(r'(<[A-Za-z0-9_.]+>|fhirvs:[A-Za-z0-9\-_.]+)\s',p)
    if m: defs[m.group(1)]=p
reach=set(); todo=['<%s>'%start]
while todo:
    n=todo.pop()
    if n in reach or n not in defs: continue
    if n in stubs: continue
    reach.add(n)
    for r in re.findall(r'@(<[A-Za-z0-9_.]+>|fhirvs:[A-Za-z0-9\-_.]+)',defs[n]): todo.append(r)
    for r in re.findall(r'EXTENDS\s+@(<[A-Za-z0-9_.]+>)',defs[n]): todo.append(r)
missing=set()
out=head+'\n'+''.join(defs[n] for n in defs if n in reach)
for n in re.findall(r'@(<[A-Za-z0-9_.]+>)',out):
    if n not in defs: missing.add(n)
for n in stubs: missing.add(n)
for n in missing: out+='\n%s {}  # stub: not defined in the saved fhir.shex\n'%n
open(sys.argv[3],'w').write(out)
print('shapes kept:',len(reach),'stubs:',sorted(missing))
