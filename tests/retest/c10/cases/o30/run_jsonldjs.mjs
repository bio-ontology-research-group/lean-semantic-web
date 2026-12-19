import fs from 'fs';
import {createRequire} from 'module';
const require=createRequire('../c1/npm/');
const jsonld=require('jsonld');
const served=JSON.parse(fs.readFileSync('served_context.jsonld','utf8'));
// offline stand-in for http://www.w3.org/2006/vcard/ns : the copy saved from there
const loader=async(url)=>{ if(url==='http://www.w3.org/2006/vcard/ns') return {contextUrl:null,document:served,documentUrl:url}; throw new Error('not local: '+url); };
for (const f of ['corky.jsonld','corky.vocab.jsonld']) {
  const doc=JSON.parse(fs.readFileSync(f,'utf8'));
  const nq=await jsonld.toRDF(doc,{format:'application/n-quads',documentLoader:loader,base:'http://example.com/doc'});
  const lines=nq.trim().split('\n').map(l=>l.replace(/_:b\d+/g,'_:b')).sort();
  console.log('### jsonld.js on',f,'-> quads:',lines.length); lines.forEach(l=>console.log(l));
}
