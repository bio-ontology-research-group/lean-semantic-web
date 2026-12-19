import {readFileSync} from 'fs'; import jsonld from 'jsonld';
import {findVerificationMethod} from '@digitalbazaar/did-io';
import * as Multikey from '@digitalbazaar/ed25519-multikey';
const doc=JSON.parse(readFileSync('../cases/CIDO13.json'));
const ctx=JSON.parse(readFileSync('../cases/cid-v1-context.jsonld'));
const loader=async url=>{ if(url==="https://www.w3.org/ns/cid/v1") return {contextUrl:null,document:ctx,documentUrl:url}; throw new Error("no "+url)};
const m=findVerificationMethod({doc,methodId:"https://controller.example/123#key-1"});
console.log("did-io findVerificationMethod: found method with keys",JSON.stringify(Object.keys(m||{})));
const ex=await jsonld.expand(doc,{documentLoader:loader}); console.log("jsonld.js expand: accepted; verificationMethod node properties:",Object.keys(ex[0]["https://w3id.org/security#verificationMethod"][0]).map(k=>k.split('#').pop()).join(", "));
try{ const k=await Multikey.from(m); console.log("ed25519-multikey from():","returned key"); }catch(e){console.log("ed25519-multikey from(): throws",e.constructor.name+": "+e.message.slice(0,100));}
