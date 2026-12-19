import {readFileSync} from 'fs';
const {match}=await import('./lib/presentations.js');
const vpr=JSON.parse(readFileSync(process.argv[2]));
const holds=process.argv[3].split(',');   // credential types the wallet holds
const creds=holds.map((t,i)=>({meta:{id:'rec'+i},content:{'@context':['https://www.w3.org/ns/credentials/v2'],type:['VerifiableCredential',t],issuer:'did:example:i',credentialSubject:{id:'did:example:s'}}}));
const credentialStore={local:{},remote:{
  convertVPRQuery:async({vprQuery})=>({queries:[vprQuery]}),
  find:async({query})=>{ const want=query.credentialQuery.example.type; return {documents:creds.filter(r=>r.content.type.includes(want))}; }}};
const log=console.log; console.log=()=>{}; console.warn=()=>{};
const res=await match({requestOrigin:'https://example.com',verifiablePresentationRequest:vpr,credentialStore});
console.log=log;
console.log('wallet holds credentials of type:',holds.join(', '));
for(const [gid,r] of res.groupResults){
  const per=r.and.map(a=>`${a.query.credentialQuery.example.type}: ${a.matches.reduce((n,m)=>n+m.matches.length,0)} match(es)`);
  const sat=r.and.every(a=>a.matches.some(m=>m.matches.length>0));
  console.log(`group ${gid===undefined?'(undefined, i.e. no group value)':JSON.stringify(gid)}: ${per.join('; ')} -> group satisfied: ${sat}`);
}
console.log('groups handled separately:',[...res.groupResults.keys()].map(k=>k===undefined?'undefined':k).join(', '),'| group returned as the default result:',res.and.map(a=>a.query.credentialQuery.example.type).join(','));
