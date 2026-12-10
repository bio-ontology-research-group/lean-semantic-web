import pyrudof,re
C='/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/cases/'
for mode in ['Native','Sparql']:
    r=pyrudof.Rudof(pyrudof.RudofConfig()); r.read_data(C+'datatype-multi-data.ttl'); r.read_shacl(C+'datatype-multi-shapes.ttl')
    rep=r.validate_shacl(mode=getattr(pyrudof.ShaclValidationMode,mode)); print(mode,'conforms',rep.conforms,'nviol',len(rep.violations))
    s=r.serialize_shacl_validation_results(format=pyrudof.ResultShaclValidationFormat.Turtle); print(s)
