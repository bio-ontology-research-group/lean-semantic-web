import {readFileSync} from 'fs'; import jsonld from 'jsonld';
import {findVerificationMethod} from '@digitalbazaar/did-io';
const doc=JSON.parse(readFileSync('../cases/CID-example12.json'));
const ctx=JSON.parse(readFileSync('../cases/cid-v1-context.jsonld'));
const loader=async url=>{ if(url==="https://www.w3.org/ns/cid/v1") return {contextUrl:null,document:ctx,documentUrl:url}; throw new Error("no "+url)};
const ex=await jsonld.expand(doc,{documentLoader:loader});
const a=ex[0]["https://w3id.org/security#authenticationMethod"];
console.log("jsonld.js expand: accepted; authentication entries:",a.length,"->",a.map(x=>x["@id"]+(Object.keys(x).length>1?" (embedded node with "+(Object.keys(x).length-1)+" more properties)":" (reference only)")).join(" | "));
const nq=await jsonld.toRDF(doc,{format:'application/n-quads',documentLoader:loader}); console.log("jsonld.js toRDF triples:",nq.trim().split("\n").length);
for (const id of ["https://controllerA.example/123456789abcdefghi#keys-2","https://controllerB.example/123456789abcdefghi#keys-1"]) {
  const m=findVerificationMethod({doc,methodId:id}); console.log("did-io findVerificationMethod",id,"->",m?"found embedded method (type "+m.type+")":"undefined");
}
const first=findVerificationMethod({doc,purpose:"authentication"}); console.log("did-io first method for purpose authentication ->",first===undefined?"undefined (first entry is a reference to another document)":first.id);
