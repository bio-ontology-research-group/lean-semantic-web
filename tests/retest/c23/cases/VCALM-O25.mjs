import {ExchangeProcessor,future} from './common.mjs';
const templates=[{id:'t1',type:'jsonata',template:'{"type":["VerifiableCredential"]}'}];
const fakeIssue=async ({issueRequestsParams, verifiablePresentation})=>{
  // stand-in for the zcap call to an issuer: issue one VC per request; the processor passes `result` through
  for(const p of issueRequestsParams){ const vc={id:'urn:vc:'+(p.result??'delivered')};
    if(p.result){ const {setVariable}=await import('@bedrock/vc-delivery/lib/helpers.js'); setVariable({variables:ex.variables,name:p.result,value:vc}); }
    else (verifiablePresentation.verifiableCredential??=[]).push(vc); } };
let ex;
for(const [label,ir] of [['A. one issue request, no result',[{credentialTemplateIndex:0}]],['B. one issue request with result "stored"',[{credentialTemplateIndex:0,result:'stored'}]],['C. two issue requests, one of them with result "stored"',[{credentialTemplateIndex:0},{credentialTemplateIndex:0,result:'stored'}]]]){
  const wf={id:'https://example.com/workflows/w1',credentialTemplates:templates,steps:{a:{issueRequests:ir}}};
  ex={id:'ex1',state:'pending',sequence:0,variables:{},step:'a',expires:future()};
  const p=new ExchangeProcessor({workflow:wf,exchangeRecord:{exchange:ex,meta:{created:Date.now(),updated:Date.now()}},issue:fakeIssue});
  try{ const r=await p.process(); console.log(label,'=> response sent to client',JSON.stringify(r),'| stored in exchange variables:',JSON.stringify(ex.variables.stored??null)); }
  catch(e){console.log(label,'=> ERROR',e.name,e.message);}
}
