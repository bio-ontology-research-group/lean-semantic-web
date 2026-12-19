const fs=require('fs');const schema=JSON.parse(fs.readFileSync(process.argv[2]));
const Ajv=require('ajv');const Ajv4=require('ajv-draft-04');
for(const [n,C] of [['ajv-draft07',Ajv],['ajv-draft04',Ajv4]]){
 let v; try{ v=new C({strict:false,allErrors:false}).compile(schema);}catch(e){console.log(n,'compile ERROR',String(e.message).slice(0,140));continue}
 for(const f of process.argv.slice(3)){const ok=v(JSON.parse(fs.readFileSync(f)));console.log(f,n,ok?'VALID':'INVALID '+JSON.stringify(v.errors[0]).slice(0,120));}
}
