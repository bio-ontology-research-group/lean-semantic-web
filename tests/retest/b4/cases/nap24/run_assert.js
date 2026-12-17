// node run_assert.js <node_modules> <wpt annotation-model dir> <doc.json> : apply the three 3.3.1 "created" assertions of the W3C annotation-model tests
const path = require('path'), fs = require('fs');
const [nm, root, docf] = process.argv.slice(2);
const Ajv = require(path.join(nm, 'ajv-draft-04')).default; const addFormats = require(path.join(nm, 'ajv-formats'));
const ajv = new Ajv({strict: false, allErrors: true, validateSchema: false}); addFormats(ajv);
for (const f of fs.readdirSync(path.join(root, 'definitions'))) { const s = JSON.parse(fs.readFileSync(path.join(root, 'definitions', f))); delete s.id; delete s.$id; ajv.addSchema(s, f); }
const doc = JSON.parse(fs.readFileSync(docf));
for (const a of ['annotations/3.3.1-annotationCreatedValidated.json', 'annotations/bodiesTargets/3.3.1-bodyCreatedValidated.json', 'annotations/bodiesTargets/3.3.1-targCreatedValidated.json']) {
  const s = JSON.parse(fs.readFileSync(path.join(root, a))); delete s.id;
  console.log(path.basename(docf), '|', path.basename(a), '=>', ajv.validate(s, doc) ? 'valid' : 'INVALID');
}
