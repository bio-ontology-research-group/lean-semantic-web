import { discoverInbox } from './npm/node_modules/@dokieli/notifications/dist/index.js';
import { parseInboxLinks, discoverInboxIris } from './npm/node_modules/@dwk/ldn/dist/index.js';
const port = process.argv[2];
for (const u of [`http://localhost:${port}/doc-linkonly`, `http://localhost:${port}/doc-linkonly#frag`]) {
  try { console.log('@dokieli/notifications discoverInbox', u, '=>', await discoverInbox(u)); } catch(e){ console.log('@dokieli/notifications discoverInbox', u, 'ERROR', e.message); }
}
