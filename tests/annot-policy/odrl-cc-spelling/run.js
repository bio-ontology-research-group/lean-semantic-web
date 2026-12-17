// node run.js <node_modules>: validate the two spellings against definitions/Action of the Dataspace Protocol schema (ajv 2019-09)
const path=require('path'), fs=require('fs'); const nm=process.argv[2];
const Ajv=require(path.join(nm,'ajv/dist/2019')).default; const ajv=new Ajv({strict:false});
const s=JSON.parse(fs.readFileSync(path.join(__dirname,'dsp-contract-schema.json'))); ajv.addSchema(s,'dsp');
const v=ajv.getSchema('dsp#/definitions/Action');
for (const a of ['cc:CommercialUse','cc:CommericalUse']) console.log(a, v(a)?'valid':'INVALID '+JSON.stringify(v.errors[0].message));
