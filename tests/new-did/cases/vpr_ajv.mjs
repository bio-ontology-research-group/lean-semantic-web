import Ajv from 'ajv'; import {readFileSync} from 'fs'; import {createRequire} from 'module';
const require=createRequire(import.meta.url);
const schema={type:'object',properties:{query:{type:'array',items:{type:'object',properties:{type:{type:'array',items:{type:'string'}}}}}}};
const ajv=new Ajv(); const v=ajv.compile(schema);
console.log('ajv',require('ajv/package.json').version);
for (const [n,t] of [['type as string','QueryByExample'],['type as array',['QueryByExample']]]) { const ok=v({query:[{type:t}]}); console.log('ajv:',n,'->',ok?'VALID':'INVALID: '+ajv.errorsText(v.errors)); }
