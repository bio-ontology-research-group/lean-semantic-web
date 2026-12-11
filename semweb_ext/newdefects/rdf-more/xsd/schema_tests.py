import sys, glob, os
which=sys.argv[1]; d=sys.argv[2]
inst={'s01_gmonthday.xsd':['--02-29','--02-30','--03-01'],'s13_daytimeduration.xsd':['P1D','PT1H','P','P1Y','PT','-P1DT2H'],'s12_yearmonthduration.xsd':['P0Y','P0M','PT0S'],
      's23a_minEx_eq_maxEx.xsd':['5'],'s15b_ws_replace_to_collapse.xsd':[' a  b ']}
for f in sorted(glob.glob(d+'/s*.xsd')):
    n=os.path.basename(f)
    try:
        if which=='xmlschema11':
            import xmlschema; s=xmlschema.XMLSchema11(f); v=lambda x: s.is_valid('<e>%s</e>'%x)
        elif which=='xmlschema10':
            import xmlschema; s=xmlschema.XMLSchema10(f); v=lambda x: s.is_valid('<e>%s</e>'%x)
        else:
            from lxml import etree; s=etree.XMLSchema(etree.parse(f)); v=lambda x: s.validate(etree.fromstring('<e>%s</e>'%x))
        print(n,'SCHEMA OK', ' '.join('%r:%s'%(x, 'valid' if v(x) else 'invalid') for x in inst.get(n,[])))
    except Exception as e:
        print(n,'SCHEMA ERROR',type(e).__name__,str(e).replace('\n',' ')[:160])
