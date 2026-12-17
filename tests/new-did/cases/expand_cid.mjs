import jsonld from 'jsonld'; import {readFileSync} from 'fs';
const dir=process.argv[2];
const ctx=JSON.parse(readFileSync(dir+'/cid-v1-context.jsonld'));
const documentLoader=async url=>{ if(url==='https://www.w3.org/ns/cid/v1') return {contextUrl:null,document:ctx,documentUrl:url}; throw new Error('no '+url);};
const doc=JSON.parse(readFileSync(dir+'/cid_doc.json'));
const quads=await jsonld.toRDF(doc,{format:'application/n-quads',documentLoader});
const preds=[...new Set(quads.split('\n').filter(Boolean).map(l=>l.split(' ')[1]))].sort();
console.log('jsonld.js',JSON.parse(readFileSync(new URL('./node_modules/jsonld/package.json',import.meta.url))).version);
console.log(preds.join('\n'));
