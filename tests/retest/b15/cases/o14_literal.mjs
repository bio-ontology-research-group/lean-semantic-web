// literal transcription of CID 3.4 (no '#' inserted); fragmentIdentifier given as URL fragment component (without '#') and with '#'
const DID='did:example:123';
const doc={id:DID,verificationMethod:[{id:DID+'#key-1'},{id:'#key-2'},{id:'key-3'}]};
function cid34(document,fragmentIdentifier){
  let documentFragment=null; const canonicalDocumentUrl=document.id;
  const fullyQualifiedFragment=canonicalDocumentUrl+fragmentIdentifier;
  (function walk(v){ if(documentFragment) return; if(Array.isArray(v)) return v.forEach(walk);
    if(v&&typeof v==='object'){ if(v.id===fullyQualifiedFragment||v.id===fragmentIdentifier){documentFragment=v;return;} Object.values(v).forEach(walk);} })(document);
  return documentFragment;
}
for(const f of ['key-1','#key-1','key-2','#key-2','key-3']) console.log('fragmentIdentifier',JSON.stringify(f),'->',JSON.stringify(cid34(doc,f)));
