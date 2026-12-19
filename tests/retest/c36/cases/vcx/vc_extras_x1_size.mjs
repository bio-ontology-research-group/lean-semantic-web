// VC-EXTRAS-X1: BSL 3.2 step 10 "position ... credentialIndex multiplied by the size" -- 'size' is not defined; statusSize is meant.
import {BitstreamStatusList} from '@4sure-tech/vc-bitstring-status-lists';
const list = new BitstreamStatusList({statusSize: 2});
list.setStatus(5, 3);   // entry index 5, 2-bit value 3 -> bits 10 and 11 if position = index * statusSize
list.setStatus(6, 1);   // entry index 6 -> bits 12, 13 = 0 1
const enc = await list.encode();
const dec = await BitstreamStatusList.decode({encodedList: enc, statusSize: 2});
console.log('4sure: statusSize 2; set index 5 -> 3, index 6 -> 1');
for (const i of [4, 5, 6, 7]) console.log(`  getStatus(${i}) = ${dec.getStatus(i)}`);
// raw bits of the expanded bitstring
import zlib from 'node:zlib';
const raw = zlib.gunzipSync(Buffer.from(enc.slice(1), 'base64url'));
const bits = [...raw.subarray(0, 3)].map(b => b.toString(2).padStart(8, '0')).join('');
console.log('  first 24 bits of the expanded bitstring:', bits);
console.log('  bits 10-11 (index 5 x 2):', bits.slice(10, 12), '  bits 12-13 (index 6 x 2):', bits.slice(12, 14));
console.log('Interop @interop/vc-bitstring-status-list exports:', Object.keys(await import('@interop/vc-bitstring-status-list')).join(', '));
