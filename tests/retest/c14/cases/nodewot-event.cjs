// usage: node nodewot-event.cjs <td.json>   (node-wot core 0.9.2): subscribe to the event overheating, then stop the subscription; a stub http client records what it was asked to do
const fs = require('fs');
const { Servient } = require('@node-wot/core');
(async () => {
  const log = [];
  const client = {
    toString() { return 'stub'; },
    readResource: async () => { throw new Error('n/a'); }, writeResource: async () => {}, invokeResource: async () => {},
    unlinkResource: async (form) => { log.push('unsubscribe via form op=' + JSON.stringify(form.op)); },
    subscribeResource: async (form, next, err, complete) => { log.push('subscribe via form op=' + JSON.stringify(form.op)); return { unsubscribe() {}, active: true }; },
    requestThingDescription: async () => { throw new Error('n/a'); },
    start: async () => {}, stop: async () => {}, setSecurity: () => true,
  };
  const servient = new Servient();
  servient.addClientFactory({ scheme: 'https', contentTypes: ['application/json'], getClient: () => client, init: () => true, destroy: () => true });
  const WoT = await servient.start();
  const td = JSON.parse(fs.readFileSync(process.argv[2], 'utf8'));
  const thing = await WoT.consume(td);
  try {
    const sub = await thing.subscribeEvent('overheating', () => {}, (e) => {});
    log.push('subscribeEvent ok');
    try { await sub.stop(); log.push('stop (unsubscribe) ok'); } catch (e) { log.push('stop (unsubscribe) FAILED: ' + e.message); }
  } catch (e) { log.push('subscribeEvent FAILED: ' + e.message); }
  console.log(process.argv[2].split('/').pop()); for (const l of log) console.log('  ' + l);
  await servient.shutdown();
})().catch(e => { console.log('error', e.message); process.exit(1); });
