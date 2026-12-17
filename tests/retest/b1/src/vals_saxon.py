import sys
from saxonche import PySaxonProcessor
with PySaxonProcessor(license=False) as p:
    print('# '+p.version)
    xp=p.new_xpath_processor()
    for l in open(sys.argv[1]):
        l=l.rstrip('\n')
        if not l or l.startswith('#'): continue
        if l.startswith('xp|'): e=l[3:]
        else:
            t,lex=l.split('|',1); e="string(xs:%s('%s'))"%(t,lex)
        try: print(l,'=>',str(xp.evaluate(e)))
        except Exception as ex: print(l,'=> ERROR',str(ex).replace('\n',' ')[:110])
