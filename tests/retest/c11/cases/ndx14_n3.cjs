const N3=require('n3'),fs=require('fs');
for (const q of new N3.Parser({format:'Turtle'}).parse(fs.readFileSync(process.argv[2],'utf8'))) console.log('N3.js parsed:', q.object.value);
