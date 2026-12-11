import sys
lines=[l.strip() for l in open(sys.argv[2]) if l.strip()]
if sys.argv[1]=='saxon':
    from saxonche import PySaxonProcessor
    with PySaxonProcessor(license=False) as p:
        print('# SaxonC-HE', p.version)
        xp=p.new_xpath_processor()
        for e in lines:
            try: r=xp.evaluate(e); print(e,'=>',str(r))
            except Exception as ex: print(e,'=> ERROR',str(ex).replace('\n',' ')[:150])
else:
    import elementpath
    from elementpath import XPath2Parser, select
    print('# elementpath', elementpath.__version__, '(XPath 3.1 parser)')
    from elementpath.xpath31 import XPath31Parser
    for e in lines:
        try: r=elementpath.select(__import__('xml.etree.ElementTree',fromlist=['x']).fromstring('<a/>'), e, parser=XPath31Parser); print(e,'=>',r if not isinstance(r,list) else r)
        except Exception as ex: print(e,'=> ERROR',type(ex).__name__,str(ex)[:150])
