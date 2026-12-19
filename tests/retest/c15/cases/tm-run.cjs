// usage: node tm-run.cjs <tm.json> [map.json] [uri=file ...]   (node-wot td-tools 0.9.0 ThingModelHelpers)
const fs=require('fs');
const {ThingModelHelpers}=require('@node-wot/td-tools');
const args=process.argv.slice(2);
const tm=JSON.parse(fs.readFileSync(args[0],'utf8'));
let map; const store={};
for(const a of args.slice(1)){ if(a.includes('=')){const i=a.indexOf('=');store[a.slice(0,i)]=JSON.parse(fs.readFileSync(a.slice(i+1),'utf8'));} else map=JSON.parse(fs.readFileSync(a,'utf8')); }
const resolver={fetch: async (u)=>{ const k=u.split('#')[0]; if(!(k in store)) throw new Error('no such uri '+u); console.error('[resolver] fetch',u); return JSON.parse(JSON.stringify(store[k])); }};
const h=new ThingModelHelpers(resolver);
console.log('validateThingModel:',JSON.stringify(ThingModelHelpers.validateThingModel(tm)));
h.getPartialTDs(tm,{map}).then(r=>console.log(JSON.stringify(r,null,1))).catch(e=>console.log('ERROR:',e.message));
