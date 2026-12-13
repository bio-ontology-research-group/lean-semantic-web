// NVCX-6: CID 3.1/3.2 radix conversion (verbatim Example 18/19) vs RFC 4648 base64url
import {createRequire} from 'node:module';
import {base64url} from 'multiformats/bases/base64';
const require = createRequire(import.meta.url);
const {baseEncode, baseDecode} = require('./cid_base.cjs');
const ALPHA = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const hex = b => Buffer.from(b).toString('hex');
for(const msg of ['Hello world', 'Hello', 'Hel', 'H']) {
  const bytes = new TextEncoder().encode(msg);
  console.log(JSON.stringify(msg), 'len', bytes.length,
    '| CID  u' + baseEncode(bytes, 64, ALPHA),
    '| RFC4648(node Buffer)  u' + Buffer.from(bytes).toString('base64url'),
    '| multiformats base64url ' + base64url.encode(bytes));
}
// ECDSA-SD Example 76 blank node label (HMAC-SHA256 label, 43 characters after the u)
const label = '3Lv2QpFgo-YAegc1cQQKWJFW2sEjQF6FfuZ0VEoMKHg';
console.log('label chars', label.length);
console.log('RFC 4648 decode -> bytes', Buffer.from(label, 'base64url').length);
console.log('multiformats decode -> bytes', base64url.decode('u' + label).length);
const cidDec = baseDecode(label, 64, ALPHA);
console.log('CID 3.2 decode -> bytes', cidDec.length);
console.log('CID decode then CID encode round trip equal:', baseEncode(cidDec, 64, ALPHA) === label);
console.log('CID encode of RFC-decoded bytes:', 'u'+baseEncode(Buffer.from(label,'base64url'),64,ALPHA), 'vs label u'+label);
