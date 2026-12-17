import re
rx=[l.rstrip('\n').split('\t') for l in open('pw.tsv')]
for u in open('pw.urls').read().split('\n'):
    if u: print(u, *['%s=%s'%(n,'match' if re.search(r,u) else 'no') for n,r in rx], sep='\t')
