// NVCX-14: VC-JOSE-COSE 5.2 "Verifying a Credential or Presentation Secured with SD-JWT"
// The algorithm accepts only inputMediaType vc+sd-jwt. Does a real implementation verify an SD-JWT-secured
// presentation as well? @transmute/verifiable-credentials 0.3.4 + @transmute/vc-jwt-sd (built for the VC-JOSE-COSE drafts).
import sdm from '@transmute/vc-jwt-sd'; const sd = sdm.default ?? sdm;
import * as transmute from '@transmute/verifiable-credentials';
const alg = 'ES384';
const issuerRole = await sd.key.generate(alg);
const issuerId = 'https://university.example/issuers/565049', issuerKeyId = issuerId + '#key-42';
const holderRole = await sd.key.generate(alg);
const holderId = 'did:example:ebfeb1f712ebc6f1c276e12ec21', holderKeyId = `${holderId}#${holderRole.publicKeyJwk.kid}`;
const claimset = `
"@context": [https://www.w3.org/ns/credentials/v2]
id: http://university.example/credentials/3732
type: [VerifiableCredential]
issuer: ${issuerId}
validFrom: 2015-05-10T12:30:00Z
credentialSubject:
  id: ${holderId}
  name: !sd Alice
`;
const vc = await sd.issuer({alg, iss: issuerId, kid: issuerKeyId, typ: 'application/vc-ld+sd-jwt',
  signer: await sd.jws.signer(issuerRole.privateKeyJwk)}).issue({kid: holderKeyId, claimset});
const vp = await sd.holder({alg, iss: holderId, kid: holderKeyId, signer: await sd.jws.signer(holderRole.privateKeyJwk)})
  .issue({token: vc, disclosure: `
"@context": [https://www.w3.org/ns/credentials/v2]
id: http://university.example/credentials/3732
type: [VerifiableCredential]
issuer: ${issuerId}
validFrom: 2015-05-10T12:30:00Z
credentialSubject:
  id: ${holderId}
  name: true
`, audience: 'aud-1', nonce: 'n-1'});

import * as jose from 'jose';
const enc = s => new TextEncoder().encode(s), dec = b => new TextDecoder().decode(b);
const jwkRes = jwk => ({type: 'application/jwk+json', content: enc(JSON.stringify(jwk))});
// (a) the SD-JWT library itself, key chosen by kid (as in its README)
const lib = sd.verifier({resolver: {resolve: async kid => {
  if (kid === issuerKeyId) return issuerRole.publicKeyJwk;
  if (kid === holderKeyId) return holderRole.publicKeyJwk;
  throw new Error('Unsupported kid: ' + kid); }}});
for (const [label, tok] of [['(a) SD-JWT library, credential', vc], ['(a) SD-JWT library, presentation with key binding', vp]]) {
  try { const r = await lib.verify({token: tok, audience: 'aud-1', nonce: 'n-1'});
    console.log(label, '-> VERIFIED, typ header =', r.protectedHeader?.typ, ', claimset.type =', JSON.stringify(r.claimset?.type)); }
  catch (e) { console.log(label, '-> ERROR:', String(e.message).slice(0, 160)); }
}
// (b) the VC-JOSE-COSE layer: a presentation secured as SD-JWT by the holder, then verified by media type
const holderPriv = await transmute.key.importKeyLike({type: 'application/jwk+json', content: enc(JSON.stringify(holderRole.privateKeyJwk))});
const vpSd = await transmute.holder({alg, type: 'application/vp-ld+sd-jwt'}).issue({
  presentation: {'@context': ['https://www.w3.org/ns/credentials/v2'], type: ['VerifiablePresentation'], holder: holderId},
  disclosures: [{credential: enc(vc), disclosure: enc(`
"@context": [https://www.w3.org/ns/credentials/v2]
id: http://university.example/credentials/3732
type: [VerifiableCredential]
issuer: ${issuerId}
validFrom: 2015-05-10T12:30:00Z
credentialSubject:
  id: ${holderId}
  name: true
`), audience: 'aud-1', nonce: 'n-1'}],
  signer: {sign: async bytes => enc(await new jose.CompactSign(bytes).setProtectedHeader({alg, kid: holderKeyId, typ: 'application/vp-ld+sd-jwt'}).sign(holderPriv))}});
const v = transmute.verifier({resolver: {resolve: async () => jwkRes(holderRole.publicKeyJwk)}});
for (const [label, type, tok] of [
  ['(b) VC-JOSE-COSE layer, holder-secured presentation as application/vp-ld+sd-jwt', 'application/vp-ld+sd-jwt', vpSd],
  ['(b) same presentation as application/vc-ld+sd-jwt (the only type 5.2 accepts)', 'application/vc-ld+sd-jwt', vpSd],
]) {
  try { const r = await v.verify({type, content: tok, audience: 'aud-1', nonce: 'n-1'});
    console.log(label, '-> VERIFIED, type =', JSON.stringify(r.type)); }
  catch (e) { console.log(label, '-> ERROR:', String(e.message).slice(0, 160)); }
}
