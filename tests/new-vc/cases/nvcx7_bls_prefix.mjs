// NVCX-7: CID 2.2.2 says the BLS12-381 G2 secret key prefix is 0x8030 "(the varint expression of 0x130a)"
import varint from 'varint';
import {base58btc} from 'multiformats/bases/base58';
import * as bls from '@digitalbazaar/bls12-381-multikey';
const hex = b => Buffer.from(b).toString('hex');
console.log('varint(0x130a) =', hex(varint.encode(0x130a)), ' (CID text says 8030)');
console.log('varint(0x1800) =', hex(varint.encode(0x1800)), ' (0x8030 decodes to', varint.decode(Buffer.from('8030','hex')), ')');
console.log('varint(0x1309) =', hex(varint.encode(0x1309)), ' varint(0xeb) =', hex(varint.encode(0xeb)));
const kp = await bls.generateBbsKeyPair({algorithm: bls.ALGORITHMS.BBS_BLS12381_SHA256});
const ex = await kp.export({publicKey: true, secretKey: true});
const sk = base58btc.decode(ex.secretKeyMultibase);
const pk = base58btc.decode(ex.publicKeyMultibase);
console.log('library secret key: prefix', hex(sk.slice(0,2)), 'total length', sk.length, '(2 + key bytes', sk.length-2, ')');
console.log('library public key: prefix', hex(pk.slice(0,2)), 'total length', pk.length);
