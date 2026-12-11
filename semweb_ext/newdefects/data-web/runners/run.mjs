import { QueryEngine } from '@comunica/query-sparql-rdfjs-lite';
import { Store, Parser } from 'n3';
import fs from 'fs';
const dir = process.argv[2];
const eng = new QueryEngine();
const t = v => !v ? 'UNBOUND' : v.termType==='BlankNode' ? '_:bnode' : v.termType==='Literal' ? ('"'+v.value+'"'+(v.language? '@'+v.language : '^^<'+v.datatype.value+'>')) : '<'+v.value+'>';
for (const f of fs.readdirSync(dir).filter(x=>x.endsWith('.rq')||x.endsWith('.ru')).sort()) {
  const b = dir + '/' + f.slice(0,-3);
  const store = new Store(fs.existsSync(b+'.ttl') ? new Parser({baseIRI:'http://example.org/base/'}).parse(fs.readFileSync(b+'.ttl','utf8')) : []);
  const q = fs.readFileSync(dir+'/'+f,'utf8');
  const ordered = /ORDER\s+BY/i.test(q);
  try {
    if (f.endsWith('.ru')) { await eng.queryVoid(q, { sources: [store] }); console.log(f+': UPDATE OK, triples now '+store.size); continue; }
    const res = await eng.query(q, { sources: [store] });
    if (res.resultType === 'bindings') {
      const bs = await (await res.execute()).toArray();
      const vars = (await res.metadata()).variables.map(v=>(v.variable ? v.variable.value : v.value));
      let rows = bs.map(r => vars.map(n => n+'='+t(r.get(n))).join(' '));
      if (!ordered) rows.sort();
      console.log(f+': rows('+rows.length+')='+JSON.stringify(rows));
    } else if (res.resultType === 'boolean') {
      console.log(f+': ASK='+(await res.execute()));
    } else {
      const qs = (await (await res.execute()).toArray()).map(q=>t(q.subject)+' '+t(q.predicate)+' '+t(q.object)).sort();
      console.log(f+': triples('+qs.length+')='+JSON.stringify(qs));
    }
  } catch (e) { console.log(f+': ERROR '+String(e.message).replace(/\n/g,' ').slice(0,200)); }
}
