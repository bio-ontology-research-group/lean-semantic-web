// VC-SCHEMA-BARCODES-O18: decode the ZZA payload of Barcodes Example 13 (printed as "base64url") and Example 21.
import fs from 'node:fs';
import {base64url} from 'multiformats/bases/base64';
import b64u from 'base64url';
const payload = n => { const t = fs.readFileSync(new URL(`./example${n}.bin`, import.meta.url)).toString('latin1'); const i = t.indexOf('ZZZZA') + 5; return t.slice(i, t.indexOf('\r', i)); };
const p13 = payload(13), p21 = payload(21);
console.log('Example 13 payload has "+" or "/":', /[+/]/.test(p13), '; has "-" or "_":', /[-_]/.test(p13));
console.log('Example 21 payload has "+" or "/":', /[+/]/.test(p21), '; has "-" or "_":', /[-_]/.test(p21));
const strip = s => s.replace(/=+$/, '');
const attempts = {
  'multiformats base64url.baseDecode (no padding)': s => base64url.baseDecode(strip(s)),
  'multiformats base64urlpad.baseDecode (with padding)': null,
  'node Buffer.from(s, "base64url")': s => new Uint8Array(Buffer.from(s, 'base64url')),
  'npm base64url package toBuffer': s => new Uint8Array(b64u.toBuffer(s)),
};
import {base64urlpad} from 'multiformats/bases/base64';
attempts['multiformats base64urlpad.baseDecode (with padding)'] = s => base64urlpad.baseDecode(s);
const hex = u => Buffer.from(u).toString('hex');
for (const [name, f] of Object.entries(attempts)) {
  for (const [lab, p] of [['Ex13', p13], ['Ex21', p21]]) {
    try { const r = f(p); console.log(`${name} | ${lab}: ok, ${r.length} bytes, sha-prefix ${hex(r).slice(0, 16)}...${hex(r).slice(-8)}`); }
    catch (e) { console.log(`${name} | ${lab}: ERROR ${e.message}`); }
  }
}
