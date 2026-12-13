import * as DidKey from '@digitalbazaar/did-method-key';
import {Resolver} from 'did-resolver';
import * as KeyDid from 'key-did-resolver';
import {base58btc} from 'multiformats/bases/base58';
import {base64url} from 'multiformats/bases/base64';
import {readFileSync} from 'fs';
const pkg=n=>JSON.parse(readFileSync(new URL(`./node_modules/${n}/package.json`,import.meta.url))).version;
console.log("did-method-key",pkg('@digitalbazaar/did-method-key'),"key-did-resolver",pkg('key-did-resolver'));
const mc=base58btc.decode('z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK'); // example key from did:key spec
const zId='did:key:'+base58btc.encode(mc);
const uId='did:key:'+base64url.encode(mc);   // multibase 'u'
console.log("z-did:",zId); console.log("u-did:",uId);
import * as Ed25519Multikey from '@digitalbazaar/ed25519-multikey';
const driver=DidKey.driver();
driver.use({multibaseMultikeyHeader:'z6Mk',fromMultibase:Ed25519Multikey.from});
// digitalbazaar: Multikey (default) and legacy
for (const id of [zId,uId]) {
  try { const d=await driver.get({did:id}); console.log("digitalbazaar get",id.slice(0,24),"->",JSON.stringify(d)); }
  catch(e){ console.log("digitalbazaar get",id.slice(0,24),"-> ERROR",e.message.slice(0,140)); }
}
const r=new Resolver(KeyDid.getResolver());
for (const id of [zId,uId]) {
  try { const res=await r.resolve(id); console.log("key-did-resolver",id.slice(0,24),"-> error",res.didResolutionMetadata?.error||'none',"doc",JSON.stringify(res.didDocument)); }
  catch(e){ console.log("key-did-resolver",id.slice(0,24),"-> THROW",e.message.slice(0,140)); }
}
