import { discoverHubs } from './npm/node_modules/@pubmahub/feeds/dist/index.js';
for (const p of ['literal','fixed']) {
  const url = 'http://localhost:3851/'+p;
  const r = await fetch(url, {headers:{'Accept-Language':'de-DE'}});
  const bytes = new Uint8Array(await r.arrayBuffer());
  console.log(`== /${p}: status ${r.status}; Link header seen by the HTTP client: ${JSON.stringify(r.headers.get('link'))}`);
  console.log('   body starts:', JSON.stringify(new TextDecoder().decode(bytes).slice(0,60)));
  try { console.log('   @pubmahub/feeds 0.1.1 discoverHubs =>', JSON.stringify(discoverHubs({bytes, headers:r.headers, url}))); } catch(e){ console.log('   discoverHubs ERROR', e.message); }
}
