// NVCX-16: Barcodes 3.1.1/3.1.2 call CID "Base Encode"/"Base Decode" with base 45; Example 20 of the spec is the test vector
import {createRequire} from 'node:module';
import {readFileSync} from 'node:fs';
import base45 from 'base45';
const require = createRequire(import.meta.url);
const {baseEncode, baseDecode} = require('./cid_base.cjs');
const ALPHA = '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ $%*+-./:';
const text = readFileSync(new URL('./vcb_example20.txt', import.meta.url), 'utf8');
const b45 = text.slice(5);                     // remove "VC1-R"
const hex = b => Buffer.from(b).toString('hex');
const rfc = base45.decode(b45);
console.log('Example 20 text length', text.length, '| base45 payload characters', b45.length);
console.log('RFC 9285 decode (npm base45 2.0.1): bytes =', rfc.length, '| first bytes', hex(rfc.slice(0, 6)), '(d9cb1d = CBOR tag 0xcb1d, the CBOR-LD tag)');
const cid = baseDecode(b45, 45, ALPHA);
console.log('CID 3.2 decode (Example 19 code)  : bytes =', cid.length, '| first bytes', hex(cid.slice(0, 6)));
console.log('same bytes:', hex(rfc) === hex(cid));
console.log('RFC re-encode equals spec text :', base45.encode(Buffer.from(rfc)) === b45);
console.log('CID encode of RFC-decoded bytes equals spec text:', baseEncode(rfc, 45, ALPHA) === b45);
console.log('CID encode of those bytes begins:', baseEncode(rfc, 45, ALPHA).slice(0, 40));
console.log('spec text payload begins        :', b45.slice(0, 40));
