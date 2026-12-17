// usage: node ajv-validate.mjs <td.json>...   (run from a dir where ajv is installed; TD_SCHEMA env = schema file)
import Ajv from 'ajv'; import addFormats from 'ajv-formats'; import fs from 'fs';
import {createRequire} from 'module'; const require = createRequire(import.meta.url);
const schema = JSON.parse(fs.readFileSync(process.env.TD_SCHEMA));
const ajv = new Ajv({strict:false, allErrors:false}); addFormats(ajv);
const v = ajv.compile(schema);
for (const f of process.argv.slice(2)) {
  const ok = v(JSON.parse(fs.readFileSync(f)));
  console.log(f.split('/').pop(), 'ajv', require('ajv/package.json').version, ok ? 'VALID' : 'INVALID '+JSON.stringify(v.errors[0]).slice(0,140));
}
