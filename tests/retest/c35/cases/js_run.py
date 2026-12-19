import json,sys
import warnings; warnings.simplefilter("ignore")
import jsonschema, jsonschema_rs
from jsonschema import Draft202012Validator, FormatChecker, validators
def load(f): return json.load(open('cases/'+f))
def pj(name,schema,inst):
    s=load(schema); i=load(inst)
    out=[]
    # python-jsonschema: validator chosen from $schema, as the spec asks implementers to do
    try:
        cls=validators.validator_for(s)   # default is newest draft if no $schema
        v=cls(s)
        errs=[e.message[:90] for e in v.iter_errors(i)]
        out.append(("jsonschema(py) default [%s]"%cls.__name__, "INVALID "+str(errs) if errs else "valid"))
        v=cls(s,format_checker=FormatChecker())
        errs=[e.message[:90] for e in v.iter_errors(i)]
        out.append(("jsonschema(py) +format_checker", "INVALID "+str(errs) if errs else "valid"))
    except Exception as e:
        out.append(("jsonschema(py)","ERROR %s: %s"%(type(e).__name__,str(e)[:150])))
    try:
        ok=jsonschema_rs.is_valid(s,i)
        out.append(("jsonschema_rs default","valid" if ok else "INVALID"))
        v=jsonschema_rs.validator_for(s,validate_formats=True)
        out.append(("jsonschema_rs validate_formats=True","valid" if v.is_valid(i) else "INVALID"))
    except Exception as e:
        out.append(("jsonschema_rs","ERROR %s: %s"%(type(e).__name__,str(e)[:150])))
    print("== %s: schema=%s instance=%s"%(name,schema,inst))
    for a,b in out: print("  %-40s %s"%(a,b))
from importlib.metadata import version
print("jsonschema",version("jsonschema"),"jsonschema_rs",version("jsonschema_rs"))
case=sys.argv[1]
C={
 'O3':[('ex9 + Example 11 VC','ex9_schema.json','ex11_vc.json'),('control: ex9 + Example 10 VC','ex9_schema.json','ex10_vc.json')],
 'O4':[('ex14 + realistic VC (validUntil string)','ex14_schema.json','ex14_vc_ok.json'),('ex14 + VC with validUntil object','ex14_schema.json','ex14_vc_obj.json')],
 'O5':[('ex15 + extra member','ex15_schema.json','ex15_vc_extra.json'),('ex15 + member named additionalProperties','ex15_schema.json','ex15_vc_additionalProperties_member.json')],
 'O6':[('ex16 (no $schema at top) + good VC','ex16_schema.json','ex17_vc.json'),('schema without $schema + Example 11 VC','noschema_email.json','ex11_vc.json')],
 'O7b':[('ex16 + top-level $schema added, Example 17 VC','ex16_with_toplevel_schema.json','ex17_vc.json'),('same schema, Example 17 VC with bad email, no names','ex16_with_toplevel_schema.json','ex17_vc_bad.json')],
 'O7':[('ex16 + Example 17 VC','ex16_schema.json','ex17_vc.json'),('ex16 + Example 17 VC with bad email, no names','ex16_schema.json','ex17_vc_bad.json')],
}
for t in C[case]: pj(*t)
