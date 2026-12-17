import {Parser} from 'n3'; import fs from 'fs';
for (const f of process.argv.slice(2)) {
  try { const q = new Parser({format: 'N3'}).parse(fs.readFileSync(f, 'utf8'));
    console.log(f.split('/').pop(), 'OK', q.length);
    q.forEach(x => console.log('    ' + [x.subject, x.predicate, x.object].map(t => t.termType=='Literal' ? JSON.stringify(t.value)+'^^<'+t.datatype.value+'>' : t.termType=='BlankNode' ? '_:'+t.value : '<'+t.value+'>').join(' ')));
  } catch (e) { console.log(f.split('/').pop(), 'ERROR', e.message.replace(/\n/g,' ').slice(0,160)); }
}
