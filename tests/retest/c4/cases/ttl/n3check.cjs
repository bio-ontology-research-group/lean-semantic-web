const N3=require('./tools/npm/node_modules/n3'); const fs=require('fs');
const t=fs.readFileSync(process.argv[2],'utf8'); const qs=[];
new N3.Parser({baseIRI:'https://bob.example.org/acl'}).parse(t,(e,q)=>{ if(e){console.log('n3.js ERROR:',e.message);process.exit(0)} if(q) qs.push(q); else {console.log('n3.js parsed',qs.length,'triples'); qs.forEach(q=>console.log(q.subject.value,q.predicate.value,q.object.value))}});
