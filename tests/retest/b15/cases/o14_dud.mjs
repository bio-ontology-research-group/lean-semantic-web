// VC-DATA-INTEGRITY-O14: CID 3.4 step 3, "canonicalDocumentUrl with fragmentIdentifier appended"
import {dereference, functionResolver, resolveFragment} from '../dud/lib/index.js';
const DID='did:example:123';
const doc={'@context':['https://www.w3.org/ns/did/v1.1'], id:DID,
  verificationMethod:[{id:DID+'#key-1',type:'Multikey',controller:DID},{id:'#key-2',type:'Multikey',controller:DID}]};
const opts={resolvers:{byMethod:{example:functionResolver(()=>({didResolutionMetadata:{contentType:'application/did'},didDocument:doc,didDocumentMetadata:{}}))}},fetch:{enabled:false},safety:'literal'};
for(const frag of ['key-1','key-2']){
  const o=await dereference(DID+'#'+frag,opts);
  console.log('DID URL ...#'+frag,'->',o.status, JSON.stringify(o.content??o.error));
}
console.log('resolveFragment(doc,"key-1") =',JSON.stringify(resolveFragment(doc,'key-1')));
