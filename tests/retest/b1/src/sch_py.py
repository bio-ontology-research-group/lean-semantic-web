import sys, glob, os
which, prefix = sys.argv[1], sys.argv[2]
if which in ('xmlschema11','xmlschema10'):
    import xmlschema; print('# xmlschema',xmlschema.__version__,'(%s)'%which)
else:
    import lxml.etree as et; print('# lxml',et.__version__,'libxml2',et.LIBXML_VERSION,'(XSD 1.0 only)')
for f in sorted(glob.glob('cases/xsd/%s*.xsd'%prefix)):
    n=os.path.basename(f)[:-4]
    try:
        if which=='xmlschema11': s=xmlschema.XMLSchema11(f); v=lambda x: s.is_valid(x)
        elif which=='xmlschema10': s=xmlschema.XMLSchema10(f); v=lambda x: s.is_valid(x)
        else: s=et.XMLSchema(et.parse(f)); v=lambda x: s.validate(et.fromstring(x))
    except Exception as e:
        print(n,'SCHEMA REJECTED:',type(e).__name__,str(e).replace('\n',' ')[:140]); continue
    res=[]
    for l in open(f[:-4]+'.inst'):
        l=l.strip()
        if l: res.append('%s -> %s'%(l,'valid' if v(l) else 'invalid'))
    print(n,'SCHEMA OK;',' ; '.join(res))
