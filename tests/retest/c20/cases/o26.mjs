import {writeFileSync} from 'fs'; import {base58btc} from 'multiformats/bases/base58';
import * as Multikey from '@digitalbazaar/ed25519-multikey';
import {importJWK} from 'jose';
const x="VCpo2LMLhn6iWku8MKvSLg2ZAoC-nlOyPVQaO3FxVeQ";
const raw=Buffer.from(x,'base64url'); const mb=base58btc.encode(Uint8Array.from([0xed,0x01,...raw]));
const other="z6MkmM42vxfqZQsv4ehtTjFFxQ4sQKS2w6WR7emozFAn5cxu";
const base={id:"did:example:123#k1",type:"Multikey",controller:"did:example:123"};
const cases={ same_key:{...base,publicKeyMultibase:mb,publicKeyJwk:{kty:"OKP",crv:"Ed25519",x}},
              different_keys:{...base,publicKeyMultibase:other,publicKeyJwk:{kty:"OKP",crv:"Ed25519",x}} };
writeFileSync('../cases/o26_cases.json',JSON.stringify(cases,null,1));
for (const [n,vm] of Object.entries(cases)) {
  try { const k=await Multikey.from(vm); console.log("ed25519-multikey from()",n,"-> accepted, uses publicKeyMultibase",k.publicKeyMultibase.slice(0,12)+"..."); } catch(e){console.log("ed25519-multikey from()",n,"-> throws",e.message.slice(0,100));}
}
