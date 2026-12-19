import Ajv from 'ajv'; import addFormats from 'ajv-formats'; import {readFileSync} from 'fs';
import w3c from '@bedrock/validation/schemas/w3cDateTime.js';
const d=JSON.parse(readFileSync(process.argv[2]));
const ajv=new Ajv({strict:false}); addFormats(ajv);
const vDT=ajv.compile({type:'string',format:'date-time'}); const vBed=ajv.compile(w3c());
for(const [k,v] of [['expires',d.expires],['created',d.proof.created]]){
  console.log('value',k,v);
  console.log('  Date.parse ->',Date.parse(v));
  console.log('  ajv-formats date-time ->',vDT(v)?'valid':'INVALID');
  console.log('  @bedrock/validation w3cDateTime schema ->',vBed(v)?'valid':'INVALID');
}
