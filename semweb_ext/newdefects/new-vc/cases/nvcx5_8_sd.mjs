// NVCX-5 and NVCX-8: ecdsa-sd-2023 with @digitalbazaar/ecdsa-sd-2023-cryptosuite 3.4.1
import {makeIssuer, documentLoader, unsigned, DataIntegrityProof, sd, jsigs, purpose, EcdsaMultikey} from './harness.mjs';
import * as base64url from 'base64url-universal';
import * as base58 from 'base58-universal';
import * as cborg from 'cborg';
const PV = new URL('../node_modules/@digitalbazaar/ecdsa-sd-2023-cryptosuite/lib/proofValue.js', import.meta.url).pathname.replace('/cases/../', '/');
const {parseDisclosureProofValue, serializeDisclosureProofValue} = await import(PV);
const hex = b => Buffer.from(b).toString('hex');

const A = await makeIssuer(1), B = await makeIssuer(2);
const signSuite = new DataIntegrityProof({signer: A.keyPair.signer(),
  cryptosuite: sd.createSignCryptosuite({mandatoryPointers: ['/issuer']})});
const base = await jsigs.sign(unsigned(), {suite: signSuite, purpose: purpose(), documentLoader});
const derived = await jsigs.derive(base, {suite: new DataIntegrityProof({cryptosuite: sd.createDiscloseCryptosuite({selectivePointers: ['/credentialSubject/name']})}),
  purpose: purpose(), documentLoader});
const verify = async (label, d) => {
  const r = await jsigs.verify(d, {suite: new DataIntegrityProof({cryptosuite: sd.createVerifyCryptosuite()}), purpose: purpose(), documentLoader});
  console.log(label.padEnd(58), '-> verified =', r.verified, r.verified ? '' : '| ' + (r.error?.errors?.[0]?.message ?? r.error?.message ?? ''));
  return r;
};

// ---- NVCX-5: decode the derived proof of the implementation and look at the component lengths
const pv = derived.proof.proofValue;
const raw = base64url.decode(pv.slice(1));
console.log('derived proofValue header bytes:', hex(raw.slice(0, 3)));
const comps = cborg.decode(raw.slice(3), {useMaps: true});
console.log('component lengths: baseSignature', comps[0].length, '| publicKey', comps[1].length,
  '| signatures', comps[2].length, 'x', comps[2][0]?.length, '| mandatoryIndexes', JSON.stringify(comps[4]));
console.log('publicKey bytes start with', hex(comps[1].slice(0, 2)), '(0x8024 = P-256 multikey header)');
console.log('spec 3.5.8 step 4 demands "a byte array of length 36"; literal check passes:', comps[1].length === 36);
await verify('NVCX-5 honest derived proof (implementation, 35-byte publicKey)', derived);

// ---- NVCX-8: which key verifies the baseSignature?
const vcs = sd.createVerifyCryptosuite();
const rawVerifyData = async (doc) => {
  const {proof, ...rest} = doc;
  return vcs.createVerifyData({cryptosuite: vcs, document: rest, proof, documentLoader});
};
const literal = async (doc) => {   // ECDSA 3.6.7 as written: baseSignature and signatures checked with the proof-scoped key only
  const vd = await rawVerifyData(doc);
  const ps = await EcdsaMultikey.from({publicKeyMultibase: 'z' + base58.encode(vd.publicKey)});
  const {verify} = ps.verifier();
  const toVerify = new Uint8Array([...vd.proofHash, ...vd.publicKey, ...vd.mandatoryHash]);
  const okBase = await verify({data: toVerify, signature: vd.baseSignature});
  const enc = new TextEncoder();
  const oks = await Promise.all(vd.signatures.map((s, i) => verify({data: enc.encode(vd.nonMandatory[i]), signature: s})));
  return okBase && oks.every(Boolean);
};
console.log('literal 3.6.7 (proof-scoped key only) on honest derived proof:', await literal(derived));
// moved verification method: implementation must fail, a literal reading that never retrieves the key would not notice
const moved = structuredClone(derived); moved.proof.verificationMethod = B.id;
await verify('NVCX-8 honest proof, verificationMethod switched to issuer B', moved);

// forged derived proof: attacker uses own proof-scoped key for everything, changes the claim
const forgedDoc = structuredClone(derived); forgedDoc.credentialSubject.name = 'Mallory';
const vd = await rawVerifyData(forgedDoc);
const atk = await EcdsaMultikey.generate({curve: 'P-256'});
const atkPub = base58.decode((await atk.export({publicKey: true})).publicKeyMultibase.slice(1));
const toSign = new Uint8Array([...vd.proofHash, ...atkPub, ...vd.mandatoryHash]);
const {sign} = atk.signer();
const enc = new TextEncoder();
const sigs = await Promise.all(vd.nonMandatory.map(nq => sign({data: enc.encode(nq)})));
const parsed = await parseDisclosureProofValue({proof: derived.proof});
const forgedPV = serializeDisclosureProofValue({baseSignature: await sign({data: toSign}), publicKey: atkPub,
  signatures: sigs, labelMap: parsed.labelMap, mandatoryIndexes: parsed.mandatoryIndexes});
forgedDoc.proof = {...derived.proof, proofValue: forgedPV};
console.log('claim in forged document:', forgedDoc.credentialSubject.name);
console.log('literal 3.6.7 on forged proof (signed only by attacker key):', await literal(forgedDoc));
await verify('NVCX-8 forged derived proof (attacker key, name=Mallory)', forgedDoc);
