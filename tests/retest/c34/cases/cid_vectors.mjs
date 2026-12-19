// O9/O10: CID 1.0 section 3 Base Encode / Base Decode (JavaScript copied from Examples 18/19 of the spec, cid_base.cjs)
// against independent implementations (base58-universal 2.0.0, multiformats 14.0.8; python base58 and py-multibase run separately).
import {createRequire} from 'module';
import {base58btc} from 'multiformats/bases/base58';
import {base64url} from 'multiformats/bases/base64';
import * as b58u from 'base58-universal';
const require = createRequire(import.meta.url);
const {baseEncode, baseDecode} = require('./cid_base.cjs');
const A58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const A64 = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const hex = b => Buffer.from(b).toString('hex');
// --- O10: leading zero bytes in decoding
console.log('== O10: decode with leading zero bytes (base58btc); the text says "offset = number of zeroes plus 1"');
for (const h of ['00', '0000', '000001', '00000102', '0001020304', 'ff', '00ff00']) {
  const bytes = Uint8Array.from(Buffer.from(h, 'hex'));
  const enc = baseEncode(bytes, 58, A58);
  const specJs = hex(baseDecode(enc, 58, A58));
  const mf = hex(base58btc.baseDecode(enc));
  const bu = hex(await b58u.decode(enc));
  console.log(`bytes ${h.padEnd(10)} enc ${enc.padEnd(8)} spec-JS-decode ${specJs.padEnd(10)} multiformats ${mf.padEnd(10)} base58-universal ${bu}`);
}
// --- O9: float size computation vs real encodings, all lengths 0..600 (base64url only for lengths divisible by 3, where Multibase and the radix algorithm agree), base 58 and base 64, several fill patterns
console.log('== O9: encodings by the spec JavaScript (floating point log) against libraries, lengths 0..600 (base64url only for lengths divisible by 3, where Multibase and the radix algorithm agree)');
let diffs = 0, checked = 0, sizeShort = 0;
const patterns = {ff: i => 0xff, zero_then_ff: i => (i < 3 ? 0 : 0xff), mixed: i => (i * 131 + 7) & 0xff};
for (const [pn, f] of Object.entries(patterns)) for (let n = 0; n <= 600; n++) {
  const bytes = Uint8Array.from({length: n}, (_, i) => f(i));
  const e58 = baseEncode(bytes, 58, A58), e64 = n % 3 === 0 && pn !== 'zero_then_ff' ? baseEncode(bytes, 64, A64) : '';
  const l58 = base58btc.baseEncode(bytes), l64 = n % 3 === 0 && pn !== 'zero_then_ff' ? base64url.baseEncode(bytes) : '';
  checked += 2;
  if (e58 !== l58) { diffs++; if (diffs < 4) console.log('DIFF base58 pattern', pn, 'n', n); }
  if (e64 !== l64) { diffs++; if (diffs < 4) console.log('DIFF base64 pattern', pn, 'n', n, '\n spec:', e64.slice(0, 40), '\n lib :', l64.slice(0, 40)); }
}
console.log(`compared ${checked} encodings, differing: ${diffs}`);
// where is the floating-point size different from the exact integer size floor(8n / log2(base)) + 1 ?
let sizeDiff = {58: 0, 64: 0, 16: 0};
for (const base of [58, 64, 16]) for (let n = 1; n <= 1000; n++) {
  const fsize = Math.floor(n * (Math.log(256) / Math.log(base)) + 1);
  // exact: smallest digit count k with base^k > 256^n - 1 ... digits needed = ceil(n*8/log2(base)) computed with BigInt
  let k = 0n, lim = 256n ** BigInt(n), p = 1n; while (p < lim) { p *= BigInt(base); k++; }
  if (fsize < Number(k)) sizeShort++;           // allocated too small: would break encoding
  if (fsize !== Number(k) + 1) sizeDiff[base]++; // differs from "digits needed + 1"
}
console.log('lengths 1..1000 where the floating-point size is SMALLER than the digits needed:', sizeShort);
console.log('lengths where the floating-point size differs from (exact digits needed + 1), by base:', JSON.stringify(sizeDiff));
