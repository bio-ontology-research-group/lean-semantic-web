const N3=require('<work>/newdefects/new-web/npm/node_modules/n3');
const fs=require('fs');
const txt=fs.readFileSync(process.argv[2],'utf8');
const fmt=process.argv[3]||'Turtle';
try{ const q=new N3.Parser({format:fmt, baseIRI:'http://example.org/doc'}).parse(txt); console.log('PARSED',q.length,'triples'); q.forEach(x=>console.log(x.subject.value,x.predicate.value,x.object.value)); }catch(e){console.log('ERROR:',e.message.split('\n')[0]);}
