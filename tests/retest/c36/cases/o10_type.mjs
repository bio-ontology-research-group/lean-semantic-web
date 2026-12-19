// VC-SCHEMA-BARCODES-O10: "The type property MUST be JsonSchemaCredential." for the credential holding the schema.
import fs from 'node:fs';
import {_checkCredential as checkDB} from '@digitalbazaar/vc';
import {_checkCredential as checkDC} from '@digitalcredentials/vc';
const base = JSON.parse(fs.readFileSync(new URL('./vcjs_example4.json', import.meta.url)));
const variants = {
  'type as in the spec examples: ["VerifiableCredential","JsonSchemaCredential"]': {...base},
  'type read literally: "JsonSchemaCredential" only': {...base, type: 'JsonSchemaCredential'},
  'type read literally, as array: ["JsonSchemaCredential"]': {...base, type: ['JsonSchemaCredential']},
};
for (const [name, cred] of Object.entries(variants)) {
  for (const [lib, f] of [['@digitalbazaar/vc 7.3.0', checkDB], ['@digitalcredentials/vc 10.0.2', checkDC]]) {
    try { f({credential: cred, mode: 'verify'}); console.log(`${lib} | ${name}: accepted`); }
    catch (e) { console.log(`${lib} | ${name}: REJECTED: ${e.message}`); }
  }
}
