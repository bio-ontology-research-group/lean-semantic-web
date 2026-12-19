const jsonld=require('jsonld'),fs=require('fs');
const AS='https://www.w3.org/ns/activitystreams';
const ctx=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const loader=async(u)=>{if(u===AS)return{contextUrl:null,document:ctx,documentUrl:u};throw new Error('no '+u)};
(async()=>{for(const f of process.argv.slice(3)){
 const doc=JSON.parse(fs.readFileSync(f,'utf8'));
 const nq=await jsonld.toRDF(doc,{format:'application/n-quads',documentLoader:loader});
 const ex=await jsonld.expand(doc,{documentLoader:loader});console.log('## '+f.split('/').pop()+'\nN-Quads:\n'+(nq.trim()||'(no triples)')+'\nexpanded: '+JSON.stringify(ex));
}})();
