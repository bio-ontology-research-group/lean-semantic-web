import * as Bls from '@digitalbazaar/bls12-381-multikey';
import {base58btc} from 'multiformats/bases/base58';
import {readFileSync} from 'fs';
const v = JSON.parse(readFileSync(new URL('./node_modules/@digitalbazaar/bls12-381-multikey/package.json', import.meta.url))).version;
console.log('@digitalbazaar/bls12-381-multikey', v);
const kp = await Bls.generateBbsKeyPair({algorithm: Bls.ALGORITHMS.BBS_BLS12381_SHA256});
const ex = await kp.export({publicKey: true, secretKey: true});
const sk = base58btc.decode(ex.secretKeyMultibase), pk = base58btc.decode(ex.publicKeyMultibase);
const hex = b => Buffer.from(b).toString('hex');
console.log('generated secret key: prefix', hex(sk.slice(0, 2)), 'total', sk.length, 'bytes, key data', sk.length - 2, 'bytes');
console.log('generated public key: prefix', hex(pk.slice(0, 2)), 'total', pk.length, 'bytes, key data', pk.length - 2, 'bytes');
// literal reading of the spec row: prefix 0x8030, then 96 bytes of "compressed public key data" (98 bytes total)
const lit = new Uint8Array(98); lit.set([0x80, 0x30], 0); lit.set(pk.slice(2), 2);
const literal = 'z' + base58btc.encode(lit).slice(1);
const mk = (s) => ({id: 'did:example:1#k', controller: 'did:example:1', type: 'Multikey', publicKeyMultibase: ex.publicKeyMultibase, secretKeyMultibase: s});
for (const [label, s] of [['spec-literal secret key (0x8030 + 96 public-key bytes, 98 bytes)', base58btc.encode(lit)], ['generated secret key (2-byte prefix + 32 bytes)', ex.secretKeyMultibase]]) {
  try { const k = await Bls.from(mk(s)); console.log(label, '-> accepted, has signer:', !!k.signer); }
  catch (e) { console.log(label, '-> rejected:', e.message.split('\n')[0]); }
}
