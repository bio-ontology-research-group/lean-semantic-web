import {wf,compile} from './vcdload.mjs'; import {readFileSync} from 'fs';
// the real @bedrock/vc-delivery 7.22.0 step schemas, compiled with @bedrock/validation's own compile() (ajv, strict:false)
const d=JSON.parse(readFileSync(process.argv[2]));
const validate=compile({schema:wf.steps()});
const r=validate(d.steps); console.log('Example 32 "steps" object checked against vc-delivery steps() schema ->',r.valid?'VALID':'INVALID',r.valid?'':JSON.stringify(r.error?.details?.errors?.slice?.(0,2)??r.error.message).slice(0,300));
