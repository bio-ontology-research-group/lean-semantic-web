import { generateChallenge } from './npm/node_modules/@dwk/websub/dist/index.js';
import { parseVerification, acknowledge } from './npm/node_modules/@sdxc/websub/dist/subscriber.js';
const intended = /^[+\x2D-\x39=A-Z_a-z]+$/;
const c = generateChallenge();
console.log('@dwk/websub 1.0.0-beta.2 generateChallenge example:', c, '| inside intended set:', intended.test(c));
// subscriber side: what challenge values does the subscriber library accept and echo?
const probes = [['plain ok','abc123'],['uses + - . / = _','a+b-c.d/e=f_g'],['space','a b'],['tilde','a~b'],['hash sign','a#b'],['colon','a:b'],['question mark','a?b'],['non-ASCII','a\u00e9b'],['very long (5000 chars)','x'.repeat(5000)]];
for (const [l,v] of probes) {
  const u = new URL('http://subscriber.example/cb'); u.searchParams.set('hub.mode','subscribe'); u.searchParams.set('hub.topic','http://t.example/feed'); u.searchParams.set('hub.challenge',v); u.searchParams.set('hub.lease_seconds','100');
  const r = parseVerification(u);
  if (r.status === 'failure') { console.log('@sdxc/websub 2026.12.15 subscriber,', l, '=> rejected:', r.error.message); continue; }
  const resp = acknowledge(r.data); const body = await resp.text();
  console.log('@sdxc/websub 2026.12.15 subscriber,', l, '=> accepted, status', resp.status, ', echoed body equals challenge:', body===v);
}
