import {base58btc} from 'multiformats/bases/base58';
import {base64url} from 'multiformats/bases/base64';
import {Resolver} from 'did-resolver';
import * as KeyDid from 'key-did-resolver';
import {DidKey as W5Key} from '@web5/dids';
import * as DidKey from '@digitalbazaar/did-method-key';
import * as Ed from '@digitalbazaar/ed25519-multikey';
const hex=b=>Buffer.from(b).toString('hex');
const x=base58btc.decode('z6LSj72tK8brWgZja8NLRwPigth2T9QRiG1uH9oKZuKjdh9p'); // X25519 key from spec test vector
console.log("## O17: decoded spec test vector keyAgreement value: first bytes =",hex(x.slice(0,3)),"length",x.length,"(0xec varint-encoded is ec01)");
const raw=new Uint8Array(1+32); raw[0]=0xec; raw.set(x.slice(2),1);
const vi=new Uint8Array(2+32); vi[0]=0xec; vi[1]=1; vi.set(x.slice(2),2);
const zRaw=base58btc.encode(raw), zVar=base58btc.encode(vi);
console.log("literal reading (multicodecValue 0xec as one byte + key):",zRaw);
console.log("varint reading (ec 01 + key):                          ",zVar,"== test vector:",zVar==='z6LSj72tK8brWgZja8NLRwPigth2T9QRiG1uH9oKZuKjdh9p');
const ed=base58btc.decode('z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK');
console.log("Ed25519 test key header bytes:",hex(ed.slice(0,2)),"(0xed varint = ed01)");
const edRaw=new Uint8Array(1+32); edRaw[0]=0xed; edRaw.set(ed.slice(2),1);
// ---- O18 cases
const cases={
 "valid Ed25519 (control)":'did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK',
 "X25519 header as raw single byte 0xec (literal reading of 17)":'did:key:'+zRaw,
 "Ed25519 header as raw single byte 0xed (no varint continuation)":'did:key:'+base58btc.encode(edRaw),
 "not base58-btc characters after z":'did:key:z0OIl0OIl',
 "base64url value with prefix u":'did:key:'+base64url.encode(ed),
 "no multibase prefix at all":'did:key:6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK',
 "truncated varint (only continuation byte 0xff)":'did:key:'+base58btc.encode(new Uint8Array([0xff,0xff])),
 "empty value after z":'did:key:z',
};
const r=new Resolver(KeyDid.getResolver());
const driver=DidKey.driver(); driver.use({multibaseMultikeyHeader:'z6Mk',fromMultibase:Ed.from});
for (const [label,d] of Object.entries(cases)) {
  console.log("\n## O18 case:",label,"\n   did:",d.length>70?d.slice(0,70)+'..':d);
  try{ const res=await r.resolve(d); const vm=res.didDocument?.verificationMethod?.[0]; console.log("   key-did-resolver 4.0.0: error =",res.didResolutionMetadata?.error||'none',vm?('; vm.type='+vm.type):'');}catch(e){console.log("   key-did-resolver THROWS",e.message.slice(0,90));}
  try{ const res=await W5Key.resolve(d,{publicKeyFormat:'JsonWebKey2020'}); console.log("   @web5/dids 1.2.0: error =",res.didResolutionMetadata?.error||'none',res.didResolutionMetadata?.errorMessage?('; msg='+res.didResolutionMetadata.errorMessage.slice(0,80)):'');}catch(e){console.log("   @web5/dids THROWS",e.message.slice(0,90));}
  try{ const doc=await driver.get({did:d}); console.log("   digitalbazaar did-method-key 5.3.0: ACCEPTED, vm.type =",doc.verificationMethod?.[0]?.type);}catch(e){console.log("   digitalbazaar did-method-key 5.3.0: THROWS",(e.name||'')+': '+e.message.slice(0,90));}
}
