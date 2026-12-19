const start = require('./ap_server.cjs');
(async () => {
  const { stop, apex } = await start(18951);
  const B = 'http://127.0.0.1:18951';
  const ct = { 'Content-Type': 'application/ld+json; profile="https://www.w3.org/ns/activitystreams"' };
  let r = await fetch(B + '/outbox/alice', { method: 'POST', headers: ct, body: JSON.stringify({ '@context': 'https://www.w3.org/ns/activitystreams', type: 'Note', content: 'hello', to: ['https://www.w3.org/ns/activitystreams#Public'] }) });
  console.log(r.status, r.headers.get('location'));
  r = await fetch(B + '/outbox/alice', {headers:{Accept:'application/activity+json'}}); console.log(r.status, (await r.text()).slice(0, 1500));
  await stop(); process.exit(0);
})();
