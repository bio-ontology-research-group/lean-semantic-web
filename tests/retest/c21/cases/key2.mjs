import {DidKey as W5Key, Did} from '@web5/dids';
const did='did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK';
console.log("== @web5/dids 1.2.0 DidKey.resolve with enableEncryptionKeyDerivation (the spec's Document Creation algorithm)");
for (const fmt of ['Ed25519VerificationKey2020','JsonWebKey2020']) {
  try { const r=await W5Key.resolve(did,{enableEncryptionKeyDerivation:true,publicKeyFormat:fmt});
    const d=r.didDocument; console.log(" publicKeyFormat",fmt,"error:",r.didResolutionMetadata?.error||'none');
    console.log("  verificationMethod:",JSON.stringify((d?.verificationMethod||[]).map(m=>m.id.split('#')[1].slice(0,12)+'.. '+m.type)));
    console.log("  keyAgreement:",JSON.stringify(d?.keyAgreement?.map(m=>typeof m==='string'?'ref '+m.split('#')[1]:'EMBEDDED')));
  } catch(e){console.log(" format",fmt,"ERROR",e.message.slice(0,150));}
}
