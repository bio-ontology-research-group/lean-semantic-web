import * as DidWeb from '@digitalbazaar/did-method-web';
import {readFileSync} from 'fs';
console.log("@digitalbazaar/did-method-web",JSON.parse(readFileSync('./node_modules/@digitalbazaar/did-method-web/package.json')).version);
let served=null, log=[];
globalThis.fetch=async(url,init)=>{ const u=String(url?.url||url); log.push(u); const body=JSON.stringify(served);
  return new Response(body,{status:200,headers:{'content-type':'application/json'}}); };
const driver=DidWeb.driver();
const run=async(did,doc)=>{served=doc;log=[];
  try{const d=await driver.get({did}); return `ACCEPTED id=${d.id}; url=${log[0]}`;}catch(e){return `ERROR ${(e.name||'')}: ${e.message.slice(0,90)}; url=${log[0]||'(no request)'}`;}};
const did="did:web:example.com";
const vm={id:did+"#k",type:"Multikey",controller:did,publicKeyMultibase:"z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"};
console.log("#### O19");
for (const d of ["did:web:example.com","did:web:example.com:user:alice","did:web:example.com:","did:web:example.com::alice","did:web:example.com:..:secret"]) console.log(d.padEnd(34),await run(d,{"@context":["https://www.w3.org/ns/did/v1"],id:d,verificationMethod:[{...vm,id:d+"#k",controller:d}]}));
console.log("#### O20");
for (const [l,c] of [["only DID 1.0 context",["https://www.w3.org/ns/did/v1"]],["only DID 1.1 context",["https://www.w3.org/ns/did/v1.1"]],["unrelated context only",["https://example.org/other"]],["no @context",undefined]]){const doc={id:did,verificationMethod:[vm]}; if(c)doc["@context"]=c; console.log(l.padEnd(26),await run(did,doc));}
console.log("#### O21");
for (const [l,doc] of [["absolute (control)",{"@context":["https://www.w3.org/ns/did/v1"],id:did,verificationMethod:[vm],authentication:[did+"#k"]}],["relative authentication '#k'",{"@context":["https://www.w3.org/ns/did/v1"],id:did,verificationMethod:[vm],authentication:["#k"]}],["relative vm id '#k'",{"@context":["https://www.w3.org/ns/did/v1"],id:did,verificationMethod:[{...vm,id:"#k"}],authentication:["#k"]}]]) console.log(l.padEnd(30),await run(did,doc));
