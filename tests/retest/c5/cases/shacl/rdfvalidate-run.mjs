import fs from 'node:fs'; import rdf from '@zazuko/env'; import ParserN3 from '@rdfjs/parser-n3'; import SHACLValidator from 'rdf-validate-shacl';
const load = async f => { const p = new ParserN3({factory: rdf}); return rdf.dataset().import(p.import(fs.createReadStream(f))); };
const [d, s] = process.argv.slice(2);
try { const v = new SHACLValidator(await load(s), {factory: rdf}); const r = await v.validate(await load(d));
  console.log('conforms:', r.conforms); for (const x of r.results) console.log(' violation at', x.focusNode.value, x.sourceConstraintComponent?.value, x.path?.value ?? ''); }
catch (e) { console.log('EXCEPTION:', e.message.slice(0,400)); }
