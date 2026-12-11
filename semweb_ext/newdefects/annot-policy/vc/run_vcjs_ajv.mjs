// Usage: node run_vcjs_ajv.mjs <node_modules dir> <case.json>...  (c-* = credential, p-* = presentation)
import fs from 'fs'; import path from 'path'; import {createRequire} from 'module';
const nm = process.argv[2]; const require = createRequire(path.join(nm, 'x.js'));
const Ajv2020 = require('ajv/dist/2020').default; const addFormats = require('ajv-formats');
const vc = await import(path.join(nm, '@digitalbazaar/vc/lib/index.js'));
const here = path.dirname(new URL(import.meta.url).pathname);
const ajv = new Ajv2020({strict: false, allErrors: true}); addFormats(ajv);
const vcS = ajv.compile(JSON.parse(fs.readFileSync(path.join(here, 'verifiable-credential-schema.json'))));
const vpS = ajv.compile(JSON.parse(fs.readFileSync(path.join(here, 'verifiable-presentation-schema.json'))));
for (const f of process.argv.slice(3)) {
  const doc = JSON.parse(fs.readFileSync(f)); const isVP = path.basename(f).startsWith('p-');
  const v = isVP ? vpS : vcS; const ok = v(doc);
  const errs = ok ? '' : ' ' + v.errors.map(e => `${e.instancePath||'/'} ${e.message}`).join('; ');
  let r;
  try { if (isVP) vc._checkPresentation(doc); else vc._checkCredential({credential: doc, now: '2026-12-11T00:00:00Z'}); r = 'accepted'; }
  catch (e) { r = 'rejected: ' + e.message; }
  console.log(`${path.basename(f)}\n  ajv ${ok ? 'valid' : 'INVALID'}${errs}\n  vc.js ${r}`);
}
