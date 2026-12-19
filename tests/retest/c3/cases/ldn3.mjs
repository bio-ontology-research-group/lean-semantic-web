import { postNotification } from './npm/node_modules/@dokieli/notifications/dist/index.js';
import fs from 'node:fs';
const body = fs.readFileSync('./cases/ldn4_notif.jsonld','utf8');
for (const [label,url] of [['real server ldn-inbox-server 1.12.0','http://localhost:3821/inbox/'],['mock: 201 + Location header','http://localhost:3841/a'],['mock: 201 + Link header rel="Location" only','http://localhost:3841/b']]) {
  try { const r = await postNotification(url, body, {contentType:'application/ld+json'}); console.log('@dokieli/notifications 1.1.0 sender,', label, '=>', JSON.stringify(r)); }
  catch(e){ console.log('@dokieli/notifications 1.1.0 sender,', label, 'ERROR', e.message); }
}
