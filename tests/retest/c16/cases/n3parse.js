const N3=require('n3'),fs=require('fs');
console.log('n3', require('n3/package.json').version);
for (const f of process.argv.slice(2)) { try { const q=new N3.Parser({baseIRI:'http://example.org/'}).parse(fs.readFileSync(f,'utf8')); console.log(f,'OK',q.length,'triples'); } catch(e){ console.log(f,'ERROR',e.message.replace(/\n/g,' ')); } }
