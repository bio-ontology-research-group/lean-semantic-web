// vc-extras Obs 1 and 2 (ids NVCX-9 and NVCX-10): Bitstring Status List with statusSize > 1
// Implementation: @4sure-tech/vc-bitstring-status-lists 0.1.0
import {BitstreamStatusList} from '@4sure-tech/vc-bitstring-status-lists';
const MIN_BITS = 131072;
for(const size of [1, 2, 3]) {
  const list = new BitstreamStatusList({statusSize: size});
  list.setStatus(0, 1);
  const enc = await list.encode();               // generator pads to the 16KB minimum of 3.3 step 1
  let dec, err = null;
  try { dec = await BitstreamStatusList.decode({encodedList: enc, statusSize: size}); } catch(e) { err = e; }
  const entries = Math.floor(MIN_BITS / size);
  console.log(`statusSize ${size}: list generated at 16KB = ${MIN_BITS} bits = ${entries} entries`);
  console.log(`   literal 3.2 step 9: ${entries} < minimumNumberOfEntries 131072 ? ${entries < 131072 ? 'STATUS_LIST_LENGTH_ERROR' : 'ok'}`);
  console.log(`   implementation decode: ${err ? err.constructor.name + ': ' + err.message : 'accepted, getLength() = ' + dec.getLength()}`);
}
// Obs 2: statusSize 3, 131072 bits -> 43690 whole entries (0..43689); index 43690 starts at bit 131070 and needs bits 131070..131072
const l3 = await BitstreamStatusList.decode({encodedList: await new BitstreamStatusList({statusSize: 3}).encode(), statusSize: 3});
for(const idx of [43689, 43690]) {
  const first = idx * 3;
  let res;
  try { res = 'status ' + l3.getStatus(idx); } catch(e) { res = e.constructor.name + ': ' + e.message; }
  console.log(`index ${idx}: first bit ${first} (<${MIN_BITS}, passes literal first-bit test: ${first < MIN_BITS}), last bit ${first + 2} (exists: ${first + 2 < MIN_BITS}) -> implementation: ${res}`);
}
