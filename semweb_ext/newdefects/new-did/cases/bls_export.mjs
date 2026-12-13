import * as Bls from '@digitalbazaar/bls12-381-multikey';
import {base58btc} from 'multiformats/bases/base58';
import {readFileSync} from 'fs';
console.log('@digitalbazaar/bls12-381-multikey',JSON.parse(readFileSync(new URL('./node_modules/@digitalbazaar/bls12-381-multikey/package.json',import.meta.url))).version);
const kp=await Bls.generateBbsKeyPair({algorithm:Bls.ALGORITHMS.BBS_BLS12381_SHA256});
const ex=await kp.export({publicKey:true,secretKey:true});
const sk=base58btc.decode(ex.secretKeyMultibase), pk=base58btc.decode(ex.publicKeyMultibase);
console.log('secretKeyMultibase prefix bytes:',Buffer.from(sk.slice(0,2)).toString('hex'),'total length',sk.length,'(spec 2.2.2 text: prefix 0x8030, 96 key bytes, 98 total)');
console.log('publicKeyMultibase prefix bytes:',Buffer.from(pk.slice(0,2)).toString('hex'),'total length',pk.length,'(spec: eb01, 96 key bytes, 98 total)');
