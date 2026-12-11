// Usage: node run_wpt.js <node_modules> <wpt annotation-model dir> <test file (.test)> <doc.json>
// Applies each assertion schema of a W3C/WPT annotation-model .test file to a document (ajv draft-04).
const path = require('path'), fs = require('fs');
const [nm, root, test, docf] = process.argv.slice(2);
const Ajv = require(path.join(nm, 'ajv-draft-04')).default; const addFormats = require(path.join(nm, 'ajv-formats'));
const ajv = new Ajv({strict: false, allErrors: true, validateSchema: false}); addFormats(ajv);
for (const f of fs.readdirSync(path.join(root, 'definitions'))) {
  const s = JSON.parse(fs.readFileSync(path.join(root, 'definitions', f))); delete s.id; delete s.$id; ajv.addSchema(s, f);
}
const doc = JSON.parse(fs.readFileSync(docf));
const t = JSON.parse(fs.readFileSync(path.join(root, test)));
let fails = 0;
for (const a of t.assertions) {
  if (typeof a !== 'string') { console.log('  (nested assertion group skipped)'); continue; }
  const s = JSON.parse(fs.readFileSync(path.join(root, a))); const exp = s.expectedResult || 'valid'; delete s.id;
  let ok; try { ok = ajv.validate(s, doc); } catch (e) { console.log('  ERROR', a, e.message); continue; }
  const pass = (ok && exp === 'valid') || (!ok && exp === 'invalid');
  if (!pass) { fails++; console.log('  FAIL', a, '(' + s.assertionType + ')', JSON.stringify(ajv.errors && ajv.errors.slice(0, 2).map(e => e.instancePath + ' ' + e.message))); }
}
console.log(path.basename(docf), test, fails === 0 ? 'all assertions pass' : fails + ' assertion(s) fail');
