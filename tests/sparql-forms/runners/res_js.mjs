import fs from 'fs'; import path from 'path'; import { createRequire } from 'module';
const require = createRequire(process.argv[2] + '/');
const { SparqlJsonParser } = require('sparqljson-parse'); const { SparqlXmlParser } = require('sparqlxml-parse');
const { Readable } = require('stream');
const dir = process.argv[3];
const t = v => !v ? 'UNBOUND' : v.termType==='BlankNode' ? '_:b' : v.termType==='Literal' ? ('"'+v.value+'"'+(v.language? '@'+v.language : '^^<'+v.datatype.value+'>')) : '<'+v.value+'>';
for (const f of fs.readdirSync(dir).sort()) {
  const p = path.join(dir, f); const txt = fs.readFileSync(p, 'utf8'); let out;
  try {
    if (f.endsWith('.srj')) {
      const jp = new SparqlJsonParser(); const j = JSON.parse(txt);
      if ('boolean' in j) out = 'BOOLEAN=' + jp.parseJsonBoolean(j);
      else { const rows = jp.parseJsonResults(j); out = 'rows=' + JSON.stringify(rows.map(r => Object.keys(r).sort().map(k => k+'='+t(r[k])).join(' '))); }
    } else if (f.endsWith('.srx')) {
      const xp = new SparqlXmlParser();
      if (txt.includes('<boolean')) out = 'BOOLEAN=' + await xp.parseXmlBooleanStream(Readable.from([txt]));
      else { const rows = []; await new Promise((res, rej) => xp.parseXmlResultsStream(Readable.from([txt])).on('data', d => rows.push(d)).on('error', rej).on('end', res)); out = 'rows=' + JSON.stringify(rows.map(r => Object.keys(r).sort().map(k => k+'='+t(r[k])).join(' '))); }
    } else continue;
  } catch (e) { out = 'ERROR ' + String(e.message).replace(/\n/g,' ').slice(0,160); }
  console.log(f + ': ' + out);
}
