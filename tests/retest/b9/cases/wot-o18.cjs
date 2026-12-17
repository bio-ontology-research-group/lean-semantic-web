const path = process.argv[2]; // "node-wot" or "thingweb"
const fs = require('fs');
const lib = path === 'node-wot' ? require('@node-wot/td-tools') : require('@thingweb/thing-model');
const pkg = require((path === 'node-wot' ? '@node-wot/td-tools' : '@thingweb/thing-model') + '/package.json');
(async () => {
  const H = lib.ThingModelHelpers;
  const resolver = { fetch: async (uri) => JSON.parse(fs.readFileSync(uri.replace('file://','').split('#')[0],'utf8')) };
  const h = new H(resolver);
  console.log(path, pkg.version);
  for (const f of ['lampThingModel.tm.jsonld','ex63.tm.jsonld']) {
    const tm = JSON.parse(fs.readFileSync(__dirname + '/WOT-TD-O18/' + f, 'utf8'));
    try {
      const out = await h.getPartialTDs(tm, {});
      for (const o of out) console.log(f, '-> title:', JSON.stringify(o.title), '| tm:optional:', JSON.stringify(o['tm:optional']), '| events:', Object.keys(o.events||{}).join(','), '| links:', JSON.stringify(o.links));
    } catch (e) { console.log(f, 'ERROR', e.message); }
  }
})();
