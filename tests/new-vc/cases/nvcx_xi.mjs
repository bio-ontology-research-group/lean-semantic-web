// vc-barcodes Obs 14 and 15 (ids NVCX-17 and NVCX-18): ecdsa-xi-2023 in @digitalbazaar/ecdsa-xi-2023-cryptosuite 1.2.0
import {makeIssuer, documentLoader, unsigned, DataIntegrityProof, jsigs, purpose} from './harness.mjs';
import {createCryptosuite} from '@digitalbazaar/ecdsa-xi-2023-cryptosuite';
const A = await makeIssuer(1);
const optical = new TextEncoder().encode('M1UTOPIA<<SAMPLE<<<<<<<<<<<<<<<<<<<<<<<');   // stand-in for the MRZ / PDF417 bytes
const xi = () => createCryptosuite({extraInformation: optical});
const signSuite = new DataIntegrityProof({signer: A.keyPair.signer(), cryptosuite: xi()});
const signed = await jsigs.sign(unsigned(), {suite: signSuite, purpose: purpose(), documentLoader});
console.log('NVCX-17 Add Proof with ecdsa-xi-2023 succeeded; proof.type =', signed.proof.type, '| cryptosuite =', signed.proof.cryptosuite);
const ver = async (label, d, extra = optical) => {
  const r = await jsigs.verify(d, {suite: new DataIntegrityProof({cryptosuite: createCryptosuite({extraInformation: extra})}), purpose: purpose(), documentLoader});
  console.log(label.padEnd(60), '-> verified =', r.verified, r.verified ? '' : '| ' + (r.error?.errors?.[0]?.message ?? r.error?.message ?? JSON.stringify(r.error).slice(0, 150)));
};
await ver('verify, correct optical data', signed);
await ver('verify, wrong optical data', signed, new TextEncoder().encode('tampered'));
const wrongType = structuredClone(signed); wrongType.proof.type = 'Ed25519Signature2020';
await ver('NVCX-18 proof.type changed, cryptosuite still ecdsa-xi-2023', wrongType);
