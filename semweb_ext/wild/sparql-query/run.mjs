import { QueryEngine } from '@comunica/query-sparql-rdfjs-lite';
import { Store, Parser } from 'n3';
import fs from 'fs';
const dir = process.argv[2];
const eng = new QueryEngine();
for (const f of fs.readdirSync(dir).filter(x=>x.endsWith('.rq')).sort()) {
  const b = dir + '/' + f.slice(0,-3);
  const store = new Store(new Parser().parse(fs.readFileSync(b+'.ttl','utf8')));
  const q = fs.readFileSync(b+'.rq','utf8');
  try {
    const res = await eng.queryBindings(q, { sources: [store] });
    const rows = (await res.toArray()).map(r => [...r].map(([k,v]) => k.value+'='+(v.termType==='BlankNode'?'_:bnode':v.value)).sort().join(',')).sort();
    console.log(f+': rows='+JSON.stringify(rows));
  } catch (e) { console.log(f+': ERROR '+String(e.message).replace(/\n/g,' ').slice(0,160)); }
}
