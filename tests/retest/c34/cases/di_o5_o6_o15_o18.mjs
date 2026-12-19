// Data Integrity (digitalbazaar): O5 proof configuration gets the document's @context; O6 type/cryptosuite check;
// O15 error types; O18 verification relationship used when retrieving the verification method.
import {makeIssuer, documentLoader, unsigned, DataIntegrityProof, ecdsaRdfc2019, jsigs, purpose, rdfcSuite, verifySuite, AssertionProofPurpose, EcdsaMultikey} from './harness.mjs';

const A = await makeIssuer(1);
const hex = b => Buffer.from(b).toString('hex');
const msg = e => (e?.errors?.[0]?.message ?? e?.message ?? String(e)).toString().replace(/\s+/g, ' ').slice(0, 170);
// ---------- O5
console.log('== O5: is the document context part of the canonical proof configuration?');
const suite = rdfcSuite(A.keyPair.signer());
const proof = {type: 'DataIntegrityProof', cryptosuite: 'ecdsa-rdfc-2019', created: '2026-01-01T00:00:00Z',
  verificationMethod: A.id, proofPurpose: 'assertionMethod', myTerm: 'x'};
for (const [label, ctx] of [
  ['document context defines myTerm as https://example.org/a#myTerm', [{myTerm: 'https://example.org/a#myTerm'}]],
  ['document context defines myTerm as https://example.org/b#myTerm', [{myTerm: 'https://example.org/b#myTerm'}]],
  ['document context does not define myTerm', []],
]) {
  const document = {'@context': ['https://www.w3.org/ns/credentials/v2', ...ctx], type: ['VerifiableCredential'], issuer: A.controller};
  try {
    const c14n = await suite.canonizeProof({...proof}, {document, documentLoader});
    const line = c14n.split('\n').find(l => l.includes('myTerm')) ?? '(no myTerm line)';
    console.log(`- ${label}:\n    canonical proof configuration line: ${line}`);
  } catch (e) { console.log(`- ${label}:\n    ERROR: ${msg(e)}`); }
}
// ---------- O6
console.log('== O6: proof whose type is wrong but cryptosuite right (and the reverse): rejected or accepted?');
const goodDoc = await jsigs.sign(structuredClone(unsigned()), {suite: rdfcSuite(A.keyPair.signer()), purpose: purpose(), documentLoader});
const ver = async (label, mutate) => {
  const d = structuredClone(goodDoc); mutate(d.proof);
  const r = await jsigs.verify(d, {suite: verifySuite(), purpose: purpose(), documentLoader});
  console.log(`- ${label}: proof.type=${d.proof.type}, proof.cryptosuite=${d.proof.cryptosuite} -> verified=${r.verified}${r.verified ? '' : ' | ' + msg(r.error)}`);
};
await ver('both right (control)', p => {});
await ver('type wrong only', p => { p.type = 'SomethingElseProof'; });
await ver('cryptosuite wrong only', p => { p.cryptosuite = 'ecdsa-rdfc-2099'; });
await ver('both wrong', p => { p.type = 'SomethingElseProof'; p.cryptosuite = 'ecdsa-rdfc-2099'; });
await ver('signature damaged only (control for the message of a bad signature)', p => { p.proofValue = p.proofValue.slice(0, -3) + 'AAA'; });
// ---------- O15
console.log('== O15: errors raised for unparseable input and for dropped data');
const good = goodDoc;
const trials = {
  'secured document without a proof': (() => { const d = structuredClone(good); delete d.proof; return d; })(),
  'proof is not a map (a string)': {...structuredClone(good), proof: 'not-a-proof'},
};
for (const [label, d] of Object.entries(trials)) {
  const r = await jsigs.verify(d, {suite: verifySuite(), purpose: purpose(), documentLoader});
  console.log(`- ${label}: verified=${r.verified} | error name=${r.error?.name} message=${msg(r.error)}`);
}
// undefined term in the document: data would be dropped by JSON-LD processing
const lossy = {...unsigned(), undefinedTermXyz: 'dropped?'};
try {
  await jsigs.sign(lossy, {suite: rdfcSuite(A.keyPair.signer()), purpose: purpose(), documentLoader});
  console.log('- document with an undefined term: signed without error (data silently dropped)');
} catch (e) { console.log(`- document with an undefined term: signing raised error name=${e.name} code=${e.details?.code ?? e.code} message=${msg(e)}`); }
// ---------- O18
console.log('== O18: relationship used when retrieving the verification method');
// controller document lists the key only under "authentication"
const onlyAuthn = 'https://example.edu/issuers/9';
const kp = await EcdsaMultikey.generate({curve: 'P-256', id: onlyAuthn + '#key-1', controller: onlyAuthn});
const store = new Map();
const exported = await kp.export({publicKey: true, includeContext: true});
const dl2 = async url => {
  if (url.startsWith(onlyAuthn + '#')) return {contextUrl: null, documentUrl: url, document: {'@context': 'https://w3id.org/security/multikey/v1', ...exported}};
  if (url === onlyAuthn) return {contextUrl: null, documentUrl: url, document: {'@context': {id: '@id', type: '@type',
    assertionMethod: {'@id': 'https://w3id.org/security#assertionMethod', '@type': '@id', '@container': '@set'},
    authentication: {'@id': 'https://w3id.org/security#authenticationMethod', '@type': '@id', '@container': '@set'}},
    id: onlyAuthn, authentication: [onlyAuthn + '#key-1']}};
  return documentLoader(url);
};
const d2 = {...unsigned(), issuer: onlyAuthn};
const signed2 = await jsigs.sign(d2, {suite: rdfcSuite(kp.signer()), purpose: purpose(), documentLoader: dl2});
const r2 = await jsigs.verify(signed2, {suite: verifySuite(), purpose: purpose(), documentLoader: dl2});
console.log(`- proofPurpose=assertionMethod, key listed only under authentication -> verified=${r2.verified} | ${msg(r2.error)}`);
const {purposes: {AuthenticationProofPurpose}} = jsigs;
const signed3 = await jsigs.sign({...unsigned(), issuer: onlyAuthn}, {suite: rdfcSuite(kp.signer()), purpose: new AuthenticationProofPurpose({challenge: 'c1', domain: 'example.org'}), documentLoader: dl2});
const r3 = await jsigs.verify(signed3, {suite: verifySuite(), purpose: new AuthenticationProofPurpose({challenge: 'c1', domain: 'example.org'}), documentLoader: dl2});
console.log(`- proofPurpose=authentication, same key listed under authentication -> verified=${r3.verified}`);
