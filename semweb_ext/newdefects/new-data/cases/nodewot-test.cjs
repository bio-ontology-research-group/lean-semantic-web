// usage: node nodewot-test.cjs <td.json>   (node-wot td-tools 0.9.0, core 0.9.2)
const fs = require('fs');
const {parseTD, serializeTD} = require('@node-wot/td-tools');
const ProtocolHelpers = require('@node-wot/core').ProtocolHelpers;
const td = fs.readFileSync(process.argv[2], 'utf8');
const thing = parseTD(td);
for (const [n, p] of Object.entries(thing.properties || {})) {
  console.log('property', n, 'readOnly=', p.readOnly, 'writeOnly=', p.writeOnly);
  console.log('  getPropertyOpValues ->', JSON.stringify(ProtocolHelpers.getPropertyOpValues(p)));
}
for (const [n, e] of Object.entries(thing.events || {})) {
  console.log('event', n, 'data=', JSON.stringify(e.data));
}
