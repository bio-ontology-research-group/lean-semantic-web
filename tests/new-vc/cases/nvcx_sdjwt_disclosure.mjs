// vc-extras Obs 9 (NVCX-13): disclosure format of Example 4 of vc-jose-cose, decoded by @sd-jwt/core 0.25.1
import {Disclosure} from '@sd-jwt/core';
import {createHash} from 'node:crypto';
const hasher = (data, alg) => createHash(alg.replace('sha-', 'sha')).update(data).digest();
const enc = 'WyJKdFFSbm1pbF9rb3BRbXVQcTk0VmZnIiwgInR5cGUiLCAiRXhhbXBsZUJhY2hlbG9yRGVncmVlIl0';
console.log('raw base64url decode :', Buffer.from(enc, 'base64url').toString());
const d = await Disclosure.fromEncode(enc, {hasher: (data) => createHash('sha256').update(data).digest(), alg: 'sha-256'});
console.log('library: salt =', d.salt, '| key =', d.key, '| value =', JSON.stringify(d.value));
console.log('library digest        :', d._digest ?? d.digest);
console.log('digest printed in spec: rhMUp99l11L_m5aclao8ee-vnOQqWCtrVvRJmhFHC-0');
