// VC-EXTRAS-O17: DID Resolution 5.1.3 Services Step; selected service has two types, each defining a (different) handling strategy.
import {dereference, functionResolver} from '../dud/lib/index.js';
const DID='did:example:123';
const doc={'@context':['https://www.w3.org/ns/did/v1.1'],id:DID,
  service:[{id:DID+'#s',type:['PathHandler','TypeA','TypeB'],path:'/',serviceEndpoint:'https://example.com/x'},
           {id:DID+'#t',type:['TypeB','TypeA'],serviceEndpoint:'https://example.com/y'}]};
const catalogue=(priority)=>({serviceTypes:{TypeA:{strategy:'strategyA',definedBy:'https://example.org/A'},TypeB:{strategy:'strategyB',definedBy:'https://example.org/B'}},...(priority?{priority}:{})});
const handlers={strategyA:async()=>({content:'HANDLED-BY-A'}),strategyB:async()=>({content:'HANDLED-BY-B'})};
const mk=(priority)=>({resolvers:{byMethod:{example:functionResolver(()=>({didResolutionMetadata:{contentType:'application/did'},didDocument:doc,didDocumentMetadata:{}}))}},fetch:{enabled:false},safety:'literal',strategies:catalogue(priority),handlers});
for(const [label,prio,url] of [['types [PathHandler,TypeA,TypeB], no priority',null,DID+'?service=s'],['types [TypeB,TypeA], no priority',null,DID+'?service=t'],['types [TypeB,TypeA], priority [strategyA]',['strategyA'],DID+'?service=t']]){
  const o=await dereference(url,mk(prio));
  console.log(label,'|',url,'->',o.status,JSON.stringify(o.content??o.error),'| warnings:',JSON.stringify(o.warnings??[]));
}
