// NVCX-1 / NVCX-2: verification of a proof set (two proofs, issuers A and B) in jsonld-signatures 11.6.0
// with @digitalbazaar/data-integrity 2.5.0 and ecdsa-rdfc-2019.
import {makeIssuer, documentLoader, unsigned, rdfcSuite, verifySuite, purpose, jsigs} from './harness.mjs';
const A = await makeIssuer(1), B = await makeIssuer(2);
let doc = await jsigs.sign(unsigned(), {suite: rdfcSuite(A.keyPair.signer()), purpose: purpose(), documentLoader});
doc = await jsigs.sign(doc, {suite: rdfcSuite(B.keyPair.signer()), purpose: purpose(), documentLoader});
console.log('proofs in document:', doc.proof.length, doc.proof.map(p => p.verificationMethod));
const show = async (label, d) => {
  const r = await jsigs.verify(d, {suite: verifySuite(), purpose: purpose(), documentLoader});
  console.log(label, '-> verified =', r.verified, '| per-proof:', JSON.stringify((r.results ?? []).map(x => x.verified)),
    '| keys of result:', Object.keys(r).join(','), '| has "status":', 'status' in r, '| has "document":', 'document' in r);
};
await show('both proofs intact       ', doc);
// corrupt the SECOND proof (flip one byte of its proofValue)
const bad = structuredClone(doc);
const pv = bad.proof[1].proofValue; bad.proof[1].proofValue = pv.slice(0, -2) + (pv.at(-2) === 'A' ? 'B' : 'A') + pv.at(-1);
await show('second proof corrupted   ', bad);
const bad0 = structuredClone(doc);
const pv0 = bad0.proof[0].proofValue; bad0.proof[0].proofValue = pv0.slice(0, -2) + (pv0.at(-2) === 'A' ? 'B' : 'A') + pv0.at(-1);
await show('first proof corrupted    ', bad0);
// tamper with the document content: both proofs must fail
const bad2 = structuredClone(doc); bad2.credentialSubject.name = 'Mallory';
await show('document content changed ', bad2);
