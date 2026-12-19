import {parse} from 'did-resolver';
import * as Ed from '@digitalbazaar/ed25519-multikey';
import {base58btc} from 'multiformats/bases/base58';
for (const u of ["did:example:123?hl=zQmWvQ","did:example:123?hl=h\u00e9llo","did:example:123?hl=a%20b","did:example:123?hl=\u2603"]) console.log(JSON.stringify(u),"did-resolver parse ->",JSON.stringify(parse(u)));
const good='z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK';
for (const k of [good,"not multibase at all!!","z0OIl","","\u00e9\u00e9"]) {
  try{ const key=await Ed.from({id:'did:example:123#k',type:'Multikey',controller:'did:example:123',publicKeyMultibase:k}); console.log("ed25519-multikey publicKeyMultibase",JSON.stringify(k),"-> ACCEPTED");}
  catch(e){console.log("ed25519-multikey publicKeyMultibase",JSON.stringify(k),"-> REJECTED:",e.message.slice(0,100));}
}
