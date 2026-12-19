const jsonld=require('jsonld'),fs=require('fs');
const ctx=JSON.parse(fs.readFileSync('<work>/full/ro-crate/src/context.jsonld','utf8'));
const documentLoader=async(url)=>{ if(url.startsWith('https://w3id.org/ro/crate/1.2/context')) return {contextUrl:null,document:ctx,documentUrl:url}; throw new Error('unexpected fetch '+url)};
(async()=>{const doc=JSON.parse(fs.readFileSync(process.argv[2]+'/ro-crate-metadata.json','utf8'));
const nq=await jsonld.toRDF(doc,{format:'application/n-quads',documentLoader,base:'http://example.org/crate/'});
process.stdout.write(nq)})().catch(e=>{console.log('ERROR',e.message)});
