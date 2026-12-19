import {wf,compile} from './vcdload.mjs';
const validate=compile({schema:wf.steps()});
const check=(label,step)=>{ const r=validate({a:step}); console.log(label.padEnd(78),'->',r.valid?'ACCEPTED':'REJECTED'); };
const cases=JSON.parse(process.argv[2]);
for(const [label,step] of cases) check(label,step);
