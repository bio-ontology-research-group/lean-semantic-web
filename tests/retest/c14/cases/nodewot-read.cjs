// usage: node nodewot-read.cjs <td.json> <uriVariables-json>  : readProperty('status') through a stub https client that prints the href it receives
const fs = require('fs');
const { Servient } = require('@node-wot/core');
(async () => {
  const seen = [];
  const client = { toString() { return 'stub'; },
    readResource: async (form) => { seen.push(form.href); return { type: 'application/json', toBuffer: async () => Buffer.from('"ok"'), body: require('stream').Readable.from([Buffer.from('"ok"')]) }; },
    writeResource: async () => {}, invokeResource: async () => {}, unlinkResource: async () => {}, subscribeResource: async () => ({ unsubscribe() {}, active: true }),
    requestThingDescription: async () => { throw new Error('n/a'); }, start: async () => {}, stop: async () => {}, setSecurity: () => true };
  const servient = new Servient();
  servient.addClientFactory({ scheme: 'https', contentTypes: ['application/json'], getClient: () => client, init: () => true, destroy: () => true });
  const WoT = await servient.start();
  const thing = await WoT.consume(JSON.parse(fs.readFileSync(process.argv[2], 'utf8')));
  let res;
  try { await thing.readProperty('status', { uriVariables: JSON.parse(process.argv[3]) }); res = 'client received href ' + seen[0]; }
  catch (e) { res = 'readProperty failed: ' + e.message.slice(0, 260) + (seen.length ? '; client received href ' + seen[0] : ''); }
  console.log(process.argv[2].split('/').pop() + ' uriVariables=' + process.argv[3] + ' -> ' + res);
  await servient.shutdown();
})();
