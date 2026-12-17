// Shared set-up for the Data Integrity tests: offline document loader, two issuer keys.
import * as EcdsaMultikey from '@digitalbazaar/ecdsa-multikey';
import {DataIntegrityProof} from '@digitalbazaar/data-integrity';
import {cryptosuite as ecdsaRdfc2019} from '@digitalbazaar/ecdsa-rdfc-2019-cryptosuite';
import * as sd from '@digitalbazaar/ecdsa-sd-2023-cryptosuite';
import jsigs from 'jsonld-signatures';
import {contexts as credCtx} from '@digitalbazaar/credentials-context';
import diCtx from '@digitalbazaar/data-integrity-context';
import mkCtx from '@digitalbazaar/multikey-context';

export {EcdsaMultikey, DataIntegrityProof, ecdsaRdfc2019, sd, jsigs};
export const {purposes: {AssertionProofPurpose}} = jsigs;

const store = new Map();
const addCtxs = m => { for(const [k, v] of (m instanceof Map ? m : Object.entries(m))) { store.set(k, v); } };
addCtxs(credCtx);
addCtxs(diCtx.contexts);
addCtxs(mkCtx.contexts);

export async function makeIssuer(n) {
  const controller = `https://example.edu/issuers/${n}`;
  const id = `${controller}#key-1`;
  const keyPair = await EcdsaMultikey.generate({curve: 'P-256', id, controller});
  const exported = await keyPair.export({publicKey: true, includeContext: true});
  store.set(id, {'@context': 'https://w3id.org/security/multikey/v1', ...exported});
  store.set(controller, {
    '@context': {id: '@id', type: '@type',
      assertionMethod: {'@id': 'https://w3id.org/security#assertionMethod', '@type': '@id', '@container': '@set'},
      authentication: {'@id': 'https://w3id.org/security#authenticationMethod', '@type': '@id', '@container': '@set'}},
    id: controller, assertionMethod: [id], authentication: [id]});
  return {controller, id, keyPair};
}
export async function documentLoader(url) {
  const base = url.split('#')[0];
  const doc = store.get(url) ?? store.get(base);
  if(!doc) { throw new Error('NotFoundError ' + url); }
  if(url.includes('#') && store.has(url)) { return {contextUrl: null, documentUrl: url, document: doc}; }
  return {contextUrl: null, documentUrl: url, document: doc};
}
export const unsigned = () => ({
  '@context': ['https://www.w3.org/ns/credentials/v2'],
  id: 'urn:uuid:7b0a1c5e-0000-4000-8000-000000000001',
  type: ['VerifiableCredential'],
  issuer: 'https://example.edu/issuers/1',
  validFrom: '2026-01-01T00:00:00Z',
  credentialSubject: {id: 'did:example:alice', name: 'Alice', description: 'BSc'}
});
export const rdfcSuite = signer => new DataIntegrityProof({signer, cryptosuite: ecdsaRdfc2019});
export const verifySuite = () => new DataIntegrityProof({cryptosuite: ecdsaRdfc2019});
export const purpose = () => new AssertionProofPurpose();
