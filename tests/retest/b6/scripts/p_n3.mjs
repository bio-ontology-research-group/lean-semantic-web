import {Parser} from 'n3'; import fs from 'fs';
const fmt=process.argv[2];
for (const f of process.argv.slice(3)) {
  try { const q=new Parser({format:fmt}).parse(fs.readFileSync(f,'utf8'));
    console.log(f.split('/').pop(),'OK',q.length);
    q.map(x=>[x.subject,x.predicate,x.object].map(t=>t.termType=='BlankNode'?'_:'+t.value:t.termType=='Literal'?JSON.stringify(t.value)+(t.language?'@'+t.language:'')+(t.datatype&&!t.language?'^^<'+t.datatype.value+'>':''):'<'+t.value+'>').join(' ')+' | graph '+(x.graph.value||'(default)')).sort().forEach(l=>console.log('    '+l));
  } catch(e){console.log(f.split('/').pop(),'ERROR',e.message.replace(/\n/g,' ').slice(0,200));}
}
