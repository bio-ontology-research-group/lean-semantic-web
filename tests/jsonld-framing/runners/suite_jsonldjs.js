// Run the JSON-LD framing test suite with jsonld.js. Usage: node suite_jsonldjs.js <tests-dir> <manifest> > results.json
// Documents are read from <tests-dir>; the loader maps baseIri + path to local files (no network).
const fs = require('fs'), path = require('path');
const jsonld = require(process.env.JSONLD_JS);
const [dir, manifest] = process.argv.slice(2);
const m = JSON.parse(fs.readFileSync(manifest, 'utf8'));
const base = m.baseIri;
const loader = async (url) => {
  if (!url.startsWith(base)) throw new Error('no document for ' + url);
  return {contextUrl: null, documentUrl: url, document: JSON.parse(fs.readFileSync(path.join(dir, url.slice(base.length)), 'utf8'))};
};
(async () => {
  const res = {};
  for (const t of m.sequence) {
    const o = Object.assign({}, t.option || {});
    const opts = {documentLoader: loader, safe: false};
    if (!o.noBase) opts.base = base + t.input;
    for (const k of ['processingMode', 'omitGraph', 'ordered', 'embed', 'explicit', 'requireAll', 'omitDefault', 'compactToRelative']) if (k in o) opts[k] = o[k];
    try {
      const input = o.byUrl ? base + t.input : JSON.parse(fs.readFileSync(path.join(dir, t.input), 'utf8'));
      const frame = o.byUrl ? base + t.frame : JSON.parse(fs.readFileSync(path.join(dir, t.frame), 'utf8'));
      res[t['@id']] = {out: await jsonld.frame(input, frame, opts)};
    } catch (e) {
      res[t['@id']] = {error: (e.details && e.details.code) || e.code || e.name, message: String(e.message).split('\n')[0]};
    }
  }
  process.stdout.write(JSON.stringify(res, null, 1));
})();
