// VC-SCHEMA-BARCODES-O9: Example 18's credentialSchema.id vs Example 19's $id (3.1.1: id and $id are RECOMMENDED to match)
import fs from 'node:fs';
import Ajv2020 from 'ajv/dist/2020.js';
import {Validator} from '@cfworker/json-schema';
const cred = JSON.parse(fs.readFileSync(new URL('./vcjs_example18.json', import.meta.url)));
const schema = JSON.parse(fs.readFileSync(new URL('./vcjs_example19.json', import.meta.url)));
const sid = cred.credentialSchema.id;
console.log('credentialSchema.id in Example 18:', sid);
console.log('$id in Example 19                 :', schema.$id);
// ajv: schemas are stored by $id; a verifier asks for the schema named by credentialSchema.id
const ajv = new Ajv2020({strict: false});
ajv.addSchema(schema);
const byCredId = ajv.getSchema(sid);
console.log('ajv', ajv.constructor.name, 'getSchema(credentialSchema.id):', byCredId ? 'found' : 'not found');
console.log('ajv getSchema($id)                :', ajv.getSchema(schema.$id) ? 'found' : 'not found');
// @cfworker/json-schema: a $ref to credentialSchema.id with the schema registered through addSchema
const v = new Validator({$ref: sid}, '2020-12', false);
v.addSchema(schema);
let res;
try { res = v.validate(cred); console.log('cfworker validate via $ref to credentialSchema.id: valid =', res.valid, res.errors.slice(0, 1).map(e => e.error).join('')); }
catch (e) { console.log('cfworker validate via $ref to credentialSchema.id: threw', e.message); }
const v2 = new Validator({$ref: schema.$id}, '2020-12', false); v2.addSchema(schema);
console.log('cfworker validate via $ref to $id of Example 19: valid =', v2.validate(cred).valid);
