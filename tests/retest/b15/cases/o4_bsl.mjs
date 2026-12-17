// VC-EXTRAS-O4: where do statusSize / statusMessage(s) live (entry per 2.1, list credential per 2.2 and 3.2 steps 9, 14)?
import {BitstreamStatusList,checkStatus as check4} from '@4sure-tech/vc-bitstring-status-lists';
import {checkStatus as checkDB} from '@digitalbazaar/vc-bitstring-status-list';
const msgs=[{status:'0x0',message:'pending'},{status:'0x1',message:'accepted'},{status:'0x2',message:'rejected'},{status:'0x3',message:'blocked'}];
const msgsId=msgs.map(m=>({id:m.status,message:m.message}));
const list=new BitstreamStatusList({statusSize:2}); list.setStatus(5,2);   // entry 5 has status 0x2 = rejected
const encodedList=await list.encode();
const mkList=(subj)=>({'@context':['https://www.w3.org/ns/credentials/v2'],id:'https://ex.org/l',type:['VerifiableCredential','BitstringStatusListCredential'],issuer:'did:example:i',
  credentialSubject:{id:'https://ex.org/l#list',type:'BitstringStatusList',statusPurpose:'message',encodedList,...subj}});
const mkCred=(entry)=>({'@context':['https://www.w3.org/ns/credentials/v2'],id:'urn:uuid:1',type:['VerifiableCredential'],issuer:'did:example:i',credentialSubject:{id:'did:example:s'},
  credentialStatus:{type:'BitstringStatusListEntry',statusPurpose:'message',statusListIndex:'5',statusListCredential:'https://ex.org/l',...entry}});
const cases={
 'A entry has statusSize+statusMessage (2.1), list has none':[{},{statusSize:2,statusMessage:msgs}],
 'B entry has statusSize+statusMessage(id form), list has none':[{},{statusSize:2,statusMessage:msgsId}],
 'C list has statusSize+statusMessages (2.2), entry has none':[{statusSize:2,statusMessages:msgs},{}],
 'D list has statusSize+statusMessages, entry has statusSize only':[{statusSize:2,statusMessages:msgs},{statusSize:2}],
 'E both places (2.1 and 2.2), message objects use "status" as the spec says':[{statusSize:2,statusMessages:msgs},{statusSize:2,statusMessage:msgs}],
 'F both places, message objects use "id":':[{statusSize:2,statusMessages:msgsId},{statusSize:2,statusMessage:msgsId}],
};
for(const [label,[subj,entry]] of Object.entries(cases)){
  const l=mkList(subj),c=mkCred(entry);
  const r=await check4({credential:c,getStatusListCredential:async()=>l});
  console.log('['+label+']\n   @4sure-tech:',JSON.stringify({verified:r.verified,status:r.status,statusMessage:r.statusMessage,error:r.error?.message}));
}
// @digitalbazaar/vc-bitstring-status-list on the same list (case E)
const l=mkList(cases['E both places (2.1 and 2.2), message objects use "status" as the spec says'][0]),c=mkCred(cases['E both places (2.1 and 2.2), message objects use "status" as the spec says'][1]);
const r=await checkDB({credential:c,documentLoader:async(u)=>({document:l,documentUrl:u}),verifyBitstringStatusListCredential:false,verifyMatchingIssuers:false});
console.log('[E] @digitalbazaar/vc-bitstring-status-list:',JSON.stringify({verified:r.verified,error:r.error?.message,results:r.results?.map(x=>({status:x.status}))}));
