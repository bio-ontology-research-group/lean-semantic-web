// NWX-11 / NWX-12 against lwsd 0.0.7 (a LWS server implementing lws10-authn-ssi-cid)
import http from 'node:http';
import { generateKeyPairSync, sign } from 'node:crypto';
import { spawn } from 'node:child_process';
import { mkdirSync } from 'node:fs';

const CIDPORT = 18941, LWSPORT = 18942;
const names=['a','b','c','d','e','f','g'];
const subOf=(k)=>`http://127.0.0.1:${CIDPORT}/alice-${k}`;   // one subject per scenario (the server caches subject documents for 5 minutes)
let sub=subOf('a');
const docs={};  // subject -> document or null
const { publicKey, privateKey } = generateKeyPairSync('ec', { namedCurve: 'P-256' });
const jwk = publicKey.export({ format: 'jwk' }); jwk.kid = 'c1f52577';       // as in Example 1 of the suite: kid is a bare string
const b64 = (x) => Buffer.from(typeof x === 'string' ? x : JSON.stringify(x)).toString('base64url');
function jwt(kid) {
  const h = { alg: 'ES256', typ: 'JWT', ...(kid ? { kid } : {}) };
  const now = Math.floor(Date.now() / 1000);
  const c = { iss: sub, sub, client_id: sub, aud: `http://127.0.0.1:${LWSPORT}/lws/`, iat: now, exp: now + 600 };
  const si = b64(h) + '.' + b64(c);
  return si + '.' + sign('SHA256', Buffer.from(si), { key: privateKey, dsaEncoding: 'ieee-p1363' }).toString('base64url');
}
const cidDoc = (vmId, authn = true) => ({
  '@context': ['https://www.w3.org/ns/cid/v1'], id: sub,
  verificationMethod: [{ id: vmId, type: 'JsonWebKey', controller: sub, publicKeyJwk: jwk }],
  ...(authn ? { authentication: [vmId] } : {}),
});
const cidServer = http.createServer((q, r) => {
  const d = docs['http://127.0.0.1:'+CIDPORT+q.url];
  if (!d) { r.writeHead(404); return r.end('gone'); }
  r.writeHead(200, { 'content-type': 'application/ld+json' }); r.end(JSON.stringify(d));
});
await new Promise((r) => cidServer.listen(CIDPORT, '127.0.0.1', r));

mkdirSync('data', { recursive: true });
const srv = spawn('node', ['node_modules/lwsd/index.js', '-p', String(LWSPORT), '-h', '127.0.0.1', '-r', 'data'], {
  env: { ...process.env, LWS_WRITERS: names.map(subOf).join(','), LWS_CID_ALLOW_LOOPBACK: '1' }, stdio: ['ignore', 'pipe', 'pipe'] });
let log = ''; srv.stdout.on('data', (d) => log += d); srv.stderr.on('data', (d) => log += d);
for (let i = 0; i < 60; i++) { try { await fetch(`http://127.0.0.1:${LWSPORT}/lws/`); break; } catch { await new Promise((r) => setTimeout(r, 500)); } }

let n = 0;
async function attempt(label, k, doc, kid) {
  sub = subOf(k); docs[sub] = doc ? doc(sub) : null;
  const r = await fetch(`http://127.0.0.1:${LWSPORT}/lws/`, { method: 'POST', headers: { Slug: 'r' + (++n), 'Content-Type': 'text/plain', Authorization: 'Bearer ' + jwt(kid) }, body: 'x' });
  console.log(`${label}\n   -> HTTP ${r.status}`);
}
const std = (s) => cidDoc(s + '#c1f52577');
console.log('Subjects are http://127.0.0.1:%d/alice-<x>; the server lists all of them as trusted writers; each key has jwk.kid = c1f52577', CIDPORT);
console.log('\n### NWX-12: how kid selects the verification method');
await attempt('A. kid = "c1f52577" (bare key id as in the suite Example 1, not a URL); method id is <subject>#c1f52577', 'a', std, 'c1f52577');
await attempt('B. kid = the full verification method URL <subject>#c1f52577', 'b', std, subOf('b') + '#c1f52577');
await attempt('C. kid = "unknown-key"', 'c', std, 'unknown-key');
await attempt('D. no kid header at all', 'd', std, null);
await attempt('E. kid = "c1f52577"; document has only method <subject>#other, whose key has jwk.kid = zzz', 'e', (s) => ({ ...cidDoc(s + '#other'), verificationMethod: [{ id: s + '#other', type: 'JsonWebKey', controller: s, publicKeyJwk: { ...jwk, kid: 'zzz' } }] }), 'c1f52577');
console.log('\n### NWX-11: the subject is on the storage\'s own list of trusted writers (stand-in for a pre-existing trust relationship)');
await attempt('F. trusted subject, CID document reachable, valid credential', 'f', std, 'c1f52577');
await attempt('G. trusted subject, CID document NOT reachable (404), otherwise valid credential', 'g', null, 'c1f52577');
await new Promise((r) => setTimeout(r, 3000));
srv.kill(); cidServer.close();
process.exit(0);
