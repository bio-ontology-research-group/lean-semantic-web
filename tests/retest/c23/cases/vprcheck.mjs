import Ajv from 'ajv'; import {readFileSync} from 'fs';
import {createRequire} from 'module'; const require=createRequire(import.meta.url);
console.log('ajv', require('ajv/package.json').version, '; schema = VerifiablePresentationRequest component of the VCALM OpenAPI (VC API) description');
const schema=JSON.parse(readFileSync('../cases/vpr.schema.json')); const ajv=new Ajv({strict:false}); const v=ajv.compile(schema);
for(const f of process.argv.slice(2)){ const d=JSON.parse(readFileSync(f)); console.log(f.split('/').pop(),'->',v(d)?'VALID':'INVALID: '+ajv.errorsText(v.errors)); }
// variant: query item type given as a string, as 3.4.1 and every example write it
const s2=JSON.parse(JSON.stringify(schema)); s2.properties.query.items.properties.type={type:'string'};
const v2=ajv.compile(s2);
for(const f of process.argv.slice(2)){ const d=JSON.parse(readFileSync(f)); console.log('[query type: string]',f.split('/').pop(),'->',v2(d)?'VALID':'INVALID: '+ajv.errorsText(v2.errors)); }
