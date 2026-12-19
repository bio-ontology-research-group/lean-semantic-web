import {Resolver} from 'did-resolver';
import * as WebDid from 'web-did-resolver';
import {DidWeb} from '@web5/dids';
import {readFileSync} from 'fs';
const v=n=>JSON.parse(readFileSync(`./node_modules/${n}/package.json`)).version;
console.log("web-did-resolver",v('web-did-resolver'),"did-resolver",v('did-resolver'),"@web5/dids",v('@web5/dids'));
let served=null, log=[];
const fakeFetch=async(url)=>{ log.push(String(url)); if(!served) return {status:404,statusText:'none',json:async()=>{throw new Error('x')},text:async()=>''};
  const body=JSON.stringify(typeof served==='function'?served(String(url)):served);
  return {status:200,ok:true,statusText:'OK',headers:new Headers({'content-type':'application/json'}),json:async()=>JSON.parse(body),text:async()=>body,clone(){return this;}}; };
globalThis.fetch=fakeFetch;   // no network: both resolvers get their document from here
const wdr=new Resolver(WebDid.getResolver({fetch:fakeFetch}));
const run=async(did,doc)=>{
  served=doc; 
  let a; log=[]; try{const r=await wdr.resolve(did); a=`error=${r.didResolutionMetadata?.error||'none'} url=${log[0]||'(no request)'}`;}catch(e){a='THROWS '+e.message.slice(0,60)+' url='+(log[0]||'(none)')}
  let b; log=[]; try{const r=await DidWeb.resolve(did); b=`error=${r.didResolutionMetadata?.error||'none'} url=${log[0]||'(no request)'}`;}catch(e){b='THROWS '+e.message.slice(0,60)+' url='+(log[0]||'(none)')}
  return [a,b];
};
const echoDoc=(did)=>({"@context":["https://www.w3.org/ns/did/v1"],"id":did});
const did="did:web:example.com";
const vm={id:did+"#k",type:"Multikey",controller:did,publicKeyMultibase:"z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK"};
console.log("\n#### O20: @context handling (served document has id did:web:example.com)");
for (const [label,ctx] of [["@context = only DID 1.0 context (control)",["https://www.w3.org/ns/did/v1"]],["@context = only DID 1.1 context",["https://www.w3.org/ns/did/v1.1"]],["@context = unrelated context only",["https://example.org/other"]],["no @context (plain JSON)",undefined]]) {
  const doc={id:did,verificationMethod:[vm]}; if(ctx) doc["@context"]=ctx;
  const [a,b]=await run(did,doc); console.log(label.padEnd(44),"\n   web-did-resolver:",a.split(' url=')[0],"\n   @web5/dids      :",b.split(' url=')[0]);
}
console.log("\n#### O21: relative DID URLs inside the served document");
for (const [label,doc] of [
 ["all DID URLs absolute (control)",{"@context":["https://www.w3.org/ns/did/v1"],id:did,verificationMethod:[vm],authentication:[did+"#k"]}],
 ["authentication uses relative '#k'",{"@context":["https://www.w3.org/ns/did/v1"],id:did,verificationMethod:[vm],authentication:["#k"]}],
 ["verification method id is relative '#k'",{"@context":["https://www.w3.org/ns/did/v1"],id:did,verificationMethod:[{...vm,id:"#k"}],authentication:["#k"]}]]) {
  const [a,b]=await run(did,doc); console.log(label.padEnd(44),"\n   web-did-resolver:",a.split(' url=')[0],"\n   @web5/dids      :",b.split(' url=')[0]);
}
