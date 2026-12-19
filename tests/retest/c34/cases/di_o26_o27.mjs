// O26: ECDSA 3.6.1 step 6 "Let proof.proofValue be a base64-url-encoded Multibase value of the proofBytes"
//      while 3.6.5 already returns the u-prefixed string. O27: ECDSA 3.4.1 step 3: are relabelled N-Quads re-sorted?
import {makeIssuer, documentLoader, unsigned, DataIntegrityProof, sd, jsigs, purpose} from './harness.mjs';
import * as base64url from 'base64url-universal';
import {createHmac, labelReplacementCanonicalizeJsonLd, createHmacIdLabelMapFunction, canonicalize} from '@digitalbazaar/di-sd-primitives';
const hex = b => Buffer.from(b).toString('hex');
const A = await makeIssuer(1);
const signSuite = new DataIntegrityProof({signer: A.keyPair.signer(), cryptosuite: sd.createSignCryptosuite({mandatoryPointers: ['/issuer']})});
const base = await jsigs.sign(unsigned(), {suite: signSuite, purpose: purpose(), documentLoader});
const derived = await jsigs.derive(base, {suite: new DataIntegrityProof({cryptosuite: sd.createDiscloseCryptosuite({selectivePointers: ['/credentialSubject/name']})}), purpose: purpose(), documentLoader});
for (const [label, d] of [['base proof (3.5.2)', base], ['derived proof (3.6.1)', derived]]) {
  const pv = d.proof.proofValue;
  const once = base64url.decode(pv.slice(1));
  console.log(`O26 ${label}: proofValue starts "${pv.slice(0, 8)}", first char "${pv[0]}"; decoded once the bytes start ${hex(once.slice(0, 3))} (CBOR tag d95d00 = base, d95d01 = derived); second char of proofValue after decoding once is not "u": ${String.fromCharCode(once[0]) !== 'u'}`);
}
const r = await jsigs.verify(derived, {suite: new DataIntegrityProof({cryptosuite: sd.createVerifyCryptosuite()}), purpose: purpose(), documentLoader});
console.log('O26 derived proof verifies (single multibase layer):', r.verified);
// --- O27: a document whose blank nodes sort differently before and after HMAC relabelling
const doc = {'@context': {'@vocab': 'https://example.org/v#'}, '@id': 'https://example.org/s',
  p: [{q: 'a'}, {q: 'b'}, {q: 'c'}, {q: 'd'}, {q: 'e'}, {q: 'f'}]};
const hmac = await createHmac({key: new Uint8Array(32).fill(7)});
const labelMapFactoryFunction = createHmacIdLabelMapFunction({hmac});
const relabelled = await labelReplacementCanonicalizeJsonLd({document: doc, labelMapFactoryFunction, options: {documentLoader}});
const canon = (await canonicalize(doc, {documentLoader})).split('\n').slice(0, -1).map(l => l + '\n');
console.log('canonical N-Quads (RDFC-1.0, before relabelling), first 3 lines:\n' + canon.slice(0, 3).join(''));
console.log('O27 library output after relabelling, in the order returned:\n' + relabelled.map(l => l.slice(0, 80).trimEnd()).join('\n'));
const sorted = [...relabelled].sort();
console.log('O27 library output is sorted after relabelling:', JSON.stringify(sorted) === JSON.stringify(relabelled));
// what you would get if the labels were replaced but the order of the canonical output kept
const labelMap = relabelled.length ? null : null;
const same = JSON.stringify(canon.map(l => l.replace(/_:c14n\d+/g, 'X'))) === JSON.stringify(relabelled.map(l => l.replace(/_:u[\w-]+/g, 'X')));
console.log('O27 same line order as before relabelling (ignoring the label text):', same);
