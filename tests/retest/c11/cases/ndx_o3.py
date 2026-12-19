import re,sys,platform
R=open(sys.argv[1]).read().rstrip('\n')
print('Python', platform.python_version(), 're; regex =', R)
for v in open(sys.argv[2]).read().split('\n'):
    if v: print('  %-8s fullmatch: %s' % (v, bool(re.fullmatch(R,v))))
