// Streaming JSON-LD serializer fed with a dataset in the worst order the five recommendations allow.
const N3 = require('n3'); const fs=require('fs');
const { JsonLdSerializer } = require('jsonld-streaming-serializer');
const quads = new N3.Parser({format:'N-Quads'}).parse(fs.readFileSync(process.argv[2],'utf8'));
const s = new JsonLdSerializer({space:' '});
let out=''; s.on('data',d=>out+=d); s.on('end',()=>{console.log(out);});
for (const q of quads) s.write(q); s.end();
