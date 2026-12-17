import {Parser} from 'n3'; import fs from 'fs'; import pk from 'n3/package.json' with {type:'json'};
for (const [f,fmt] of [['../lang/lang.nt','N-Triples'],['../lang/lang.ttl','Turtle']]){
 const q=new Parser({format:fmt}).parse(fs.readFileSync(f,'utf8')); const st=new Set(q.map(x=>x.object.value+'@'+x.object.language));
 console.log('N3.js',pk.version,fmt,'quads parsed',q.length,'distinct',st.size,[...st]);
 const {Store}=await import('n3'); const s=new Store(q); console.log('  Store size',s.size,[...s].map(x=>x.object.language));}
