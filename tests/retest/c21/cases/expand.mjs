import jsonld from 'jsonld';
import {readFileSync} from 'fs';
const S='<work>/full/did-core/src/';
const map={'https://www.w3.org/ns/did/v1':'did-v1-context.jsonld','https://w3id.org/security/suites/ed25519-2018/v1':'ctx-ed25519-2018.jsonld','https://w3id.org/security/suites/ed25519-2020/v1':'ctx-ed25519-2020.jsonld','https://w3id.org/security/suites/x25519-2019/v1':'ctx-x25519-2019.jsonld','https://w3id.org/security/suites/secp256k1-2019/v1':'ctx-secp256k1-2019.jsonld','https://w3id.org/security/suites/jws-2020/v1':'ctx-jws-2020.jsonld'};
const documentLoader=async url=>{ if(!map[url]) throw new Error('no local copy of '+url); return {contextUrl:null,documentUrl:url,document:JSON.parse(readFileSync(S+map[url],'utf8'))};};
const [,,file,base]=process.argv;
const doc=JSON.parse(readFileSync(file,'utf8'));
const opts={documentLoader}; if(base) opts.base=base;
try{
  const ex=await jsonld.expand(doc,opts);
  console.log("jsonld.js expand ok; top-level keys:",JSON.stringify(ex.map(n=>Object.keys(n))));
  console.log(JSON.stringify(ex));
}catch(e){console.log("jsonld.js ERROR",e.name,e.message, e.details?JSON.stringify(e.details).slice(0,300):'');}
