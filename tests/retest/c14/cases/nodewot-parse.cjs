// usage: node nodewot-parse.cjs <jsonpath-like key list> <td.json>...  (node-wot td-tools 0.9.0 parseTD); prints the selected members of the parsed Thing
const fs = require('fs');
const { parseTD } = require('@node-wot/td-tools');
const path = process.argv[2].split('.');
for (const f of process.argv.slice(3)) {
  let out;
  try {
    const thing = parseTD(fs.readFileSync(f, 'utf8'));
    let v = thing; for (const k of path) v = v == null ? undefined : v[k];
    out = 'parsed; ' + process.argv[2] + ' = ' + JSON.stringify(v);
  } catch (e) { out = 'REJECTED: ' + e.message.slice(0, 120); }
  console.log(f.split('/').pop() + ' node-wot td-tools 0.9.0: ' + out);
}
