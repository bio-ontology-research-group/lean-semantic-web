import { createRequire } from 'node:module';
import fs from 'node:fs';
const require = createRequire(import.meta.url);
const jsonld = require('<work>/newdefects/jsonld/node/node_modules/jsonld');
import { parseNotification } from './npm/node_modules/@dwk/ldn/dist/index.js';
const inbox = 'http://localhost:3821/inbox/';
const body = fs.readFileSync('./cases/ldn4_notif.jsonld','utf8');
// 1. send it to the inbox server
const r = await fetch(inbox, {method:'POST', headers:{'Content-Type':'application/ld+json'}, body});
console.log('POST', r.status, 'Location:', r.headers.get('location'));
const loc = new URL(r.headers.get('location'), inbox).href;
// 2. fetch the stored notification back, as a consumer would
const g = await fetch(loc, {headers:{Accept:'application/ld+json'}});
const stored = await g.text();
console.log('GET', loc, g.status, g.headers.get('content-type'));
console.log('stored @id field:', JSON.stringify(JSON.parse(stored)['@id']));
// 3. JSON-LD expansion of the stored document under the two candidate base URLs
for (const [label, base] of [['sender view: base = Inbox URL (the POST target)', inbox], ['consumer view: base = notification URL (the GET URL)', loc]]) {
  const e = await jsonld.expand(JSON.parse(stored), {base});
  console.log('jsonld.js 9.0.0,', label, '-> @id =', e[0]['@id']);
}
// 4. a receiver library: the caller must say which base to use
for (const [label, base] of [['baseIRI = inbox', inbox], ['baseIRI = notification URL', loc]]) {
  const {quads} = await parseNotification(body, 'application/ld+json', {baseIRI: base});
  console.log('@dwk/ldn 1.0.0-beta.2 parseNotification,', label, '-> subject =', JSON.stringify(quads[0].subject ?? quads[0]));
}
