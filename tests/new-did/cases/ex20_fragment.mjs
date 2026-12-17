// CID 1.0 section 3.3 (steps 2-3, 7) and 3.4 executed on Example 20, with the fragment taken three ways
const doc={"@context":"https://www.w3.org/ns/cid/v1","id":"https://controller.example/123",
 "verificationMethod":[{"id":"https://controller.example/123#key-456","type":"Multikey","controller":"https://controller.example/123","publicKeyMultibase":"z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu"}],
 "authentication":["https://controller.example/123#key-456"]};
function fragmentResolution(document,fragmentIdentifier){            // 3.4 steps 1-5 verbatim
  let documentFragment=null; const fq=document.id+fragmentIdentifier;  // step 3: "appended to it"
  (function walk(n){ if(documentFragment||n===null||typeof n!=='object')return;
    if(!Array.isArray(n)&&(n.id===fq||n.id===fragmentIdentifier)){documentFragment=n;return;}
    for(const v of Object.values(n)) walk(v);})(document);
  return documentFragment;}
const vm='https://controller.example/123#key-456';
const u=new URL(vm);
const forms={'RFC 3986 fragment, no "#" (3.3 step 3 "the fragment identifier")':vm.split('#')[1],
             'WHATWG URL .hash, with "#"':u.hash,
             'URL Standard .hash minus "#"':u.hash.slice(1)};
for(const [k,f] of Object.entries(forms)){const r=fragmentResolution(doc,f);console.log(JSON.stringify(f).padEnd(10),k.padEnd(62),'->',r?('found '+r.id):'NOT FOUND (3.3 step 8 would raise INVALID_VERIFICATION_METHOD)');}
