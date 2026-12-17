// Run one case with jsonld.js. Usage: node run_jsonldjs.js <case-dir>
// The module path is taken from JSONLD_JS (the installed package directory).
const fs = require('fs');
const path = require('path');
const jsonld = require(process.env.JSONLD_JS);

const dir = process.argv[2];
const c = JSON.parse(fs.readFileSync(path.join(dir, 'case.json'), 'utf8'));
const docs = c.docs || {};
const loader = async (url) => {
  if (docs[url] === undefined) throw new Error('no document for ' + url);
  return {contextUrl: null, documentUrl: url,
    document: JSON.parse(fs.readFileSync(path.join(dir, docs[url]), 'utf8'))};
};
const read = (f) => fs.readFileSync(path.join(dir, f), 'utf8');
(async () => {
  const opts = Object.assign({documentLoader: loader, safe: false}, c.options || {});
  if (c.base) opts.base = c.base;
  try {
    let out;
    if (c.op === 'fromRdf') {
      out = await jsonld.fromRDF(read(c.input), Object.assign({format: 'application/n-quads'}, opts));
    } else {
      const input = JSON.parse(read(c.input));
      if (c.op === 'expand') out = await jsonld.expand(input, opts);
      else if (c.op === 'compact') out = await jsonld.compact(input, JSON.parse(read(c.context)), opts);
      else if (c.op === 'frame') out = await jsonld.frame(input, JSON.parse(read(c.frame)), opts);
      else if (c.op === 'flatten') out = await jsonld.flatten(input, c.context ? JSON.parse(read(c.context)) : null, opts);
      else if (c.op === 'toRdf') { out = await jsonld.toRDF(input, Object.assign({format: 'application/n-quads'}, opts)); process.stdout.write(out.split('\n').filter(x => x).sort().join('\n') + '\n'); return; }
    }
    process.stdout.write(JSON.stringify(out, null, 1) + '\n');
  } catch (e) {
    process.stdout.write('ERROR: ' + (e.code || (e.details && e.details.code) || '') + ' ' + e.message.split('\n')[0] + '\n');
  }
})();
