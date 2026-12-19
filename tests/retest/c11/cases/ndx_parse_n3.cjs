const N3=require('n3'),fs=require('fs');
try { const q=new N3.Parser({format:'Turtle'}).parse(fs.readFileSync(process.argv[2],'utf8')); console.log('N3.js parsed OK:',q.length,'triples'); }
catch(e){ console.log('N3.js ERROR:', e.message.split('\n')[0]); }
