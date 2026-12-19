import * as DidKey from '@digitalbazaar/did-method-key';
import * as Ed from '@digitalbazaar/ed25519-multikey';
import {Resolver} from 'did-resolver';
import * as KeyDid from 'key-did-resolver';
import {DidKey as W5Key} from '@web5/dids';
import {readFileSync} from 'fs';
const v=n=>JSON.parse(readFileSync(`./node_modules/${n}/package.json`)).version;
console.log("did-method-key",v('@digitalbazaar/did-method-key'),"key-did-resolver",v('key-did-resolver'),"@web5/dids",v('@web5/dids'));
const did='did:key:z6MkhaXgBZDvotDkL5257faiztiGiC2QtKLGpbnnEGta2doK';
const show=(doc)=>{ console.log("  verificationMethod ids:",JSON.stringify((doc.verificationMethod||[]).map(m=>m.id.split('#')[1].slice(0,12)+'.. '+m.type)));
  console.log("  keyAgreement:",JSON.stringify((doc.keyAgreement||[]).map(m=>typeof m==='string'?'ref '+m.split('#')[1].slice(0,12)+'..':'EMBEDDED '+m.id.split('#')[1].slice(0,12)+'.. '+m.type)));
  console.log("  @context:",JSON.stringify(doc['@context'])); };
{ console.log("== key-did-resolver (decentralized-identity)"); const r=new Resolver(KeyDid.getResolver()); const res=await r.resolve(did); show(res.didDocument); }
{ console.log("== @digitalbazaar/did-method-key (encryption derivation on)");
  const driver=DidKey.driver(); driver.use({multibaseMultikeyHeader:'z6Mk',fromMultibase:Ed.from});
  try{ const d=await driver.get({did}); show(d);}catch(e){console.log("  ERROR",e.message.slice(0,150));} }
{ console.log("== @web5/dids DidKey.resolve"); const r=await W5Key.resolve(did); show(r.didDocument); }
