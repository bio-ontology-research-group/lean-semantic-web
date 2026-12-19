import {ExchangeProcessor,future} from './common.mjs';
const {setVariable}=await import('@bedrock/vc-delivery/lib/helpers.js');
let ex;
const fakeIssue=async ({issueRequestsParams, verifiablePresentation})=>{ for(const p of issueRequestsParams){ const vc={id:'urn:vc:1'};
  if(p.result){ try{ setVariable({variables:ex.variables,name:p.result,value:vc}); console.log('   stored under result =',JSON.stringify(p.result)); }catch(e){ console.log('   storing under',JSON.stringify(p.result),'failed:',e.message); throw e;} }
  else (verifiablePresentation.verifiableCredential??=[]).push(vc);} };
for(const result of ['x','/x','','/']){
  const wf={id:'https://example.com/workflows/w1',credentialTemplates:[{id:'t1',type:'jsonata',template:'{"type":["VerifiableCredential"]}'}],steps:{a:{issueRequests:[{credentialTemplateIndex:0,result}]}}};
  ex={id:'ex1',state:'pending',sequence:0,variables:{},step:'a',expires:future()};
  const p=new ExchangeProcessor({workflow:wf,exchangeRecord:{exchange:ex,meta:{created:Date.now(),updated:Date.now()}},issue:fakeIssue});
  try{ const r=await p.process(); console.log('result =',JSON.stringify(result),'=> response to client has credential:',!!r.verifiablePresentation?.verifiableCredential?.length,'| exchange variables:',JSON.stringify(ex.variables)); }
  catch(e){ console.log('result =',JSON.stringify(result),'=> ERROR',e.name,e.message); }
}
