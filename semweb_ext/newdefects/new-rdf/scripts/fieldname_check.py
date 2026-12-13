import re, sys
# RFC 5646 section 3.1.1: field-name = (ALPHA / DIGIT) [*(ALPHA / DIGIT / "-") (ALPHA / DIGIT)]
FN = re.compile(r'^[A-Za-z0-9](?:[A-Za-z0-9-]*[A-Za-z0-9])?$')
names = {}
for line in open(sys.argv[1], encoding='utf-8'):
    m = re.match(r'^([^\s:][^:]*?)\s*:', line)
    if m: names[m.group(1)] = names.get(m.group(1), 0) + 1
for n, c in names.items():
    print("%-14s x%-3d field-name production: %s" % (n, c, "matches" if FN.match(n) else "DOES NOT MATCH"))
