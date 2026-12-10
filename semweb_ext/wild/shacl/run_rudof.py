import pyrudof, sys, signal
C='/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/cases/'
for mode in ['Native','Sparql']:
  for l in open('/mnt/data2/leechuck/owl2verify-semweb/semweb_ext/wild/shacl/tests.txt'):
    n,s,d=l.split(); print('===',mode,n, flush=True)
    try:
        r=pyrudof.Rudof(pyrudof.RudofConfig())
        r.read_data(C+d); r.read_shacl(C+s)
        rep=r.validate_shacl(mode=getattr(pyrudof.ShaclValidationMode,mode))
        print(' conforms=',rep.conforms, 'n=',len(list(rep.results())) if hasattr(rep,'results') else '?', flush=True)
        for e in (rep.results() if hasattr(rep,'results') else []): print('  ',str(e)[:200])
    except BaseException as e: print(' ERR',type(e).__name__,str(e)[:300], flush=True)
