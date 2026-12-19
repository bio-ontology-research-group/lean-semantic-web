const N3 = require(process.argv[2] + '/old/node_modules/n3'); const fs = require('fs');
const { extractMetadata } = require(process.argv[2] + '/old/node_modules/@treecg/tree-metadata-extraction');
const quads = new N3.Parser().parse(fs.readFileSync(process.argv[3], 'utf8'));
(async()=>{ const m = await extractMetadata(quads);
console.log(Object.keys(m), JSON.stringify(m, (k,v)=> v instanceof Map ? Object.fromEntries(v) : v, 1));})();
