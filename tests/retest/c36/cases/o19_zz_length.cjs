// VC-SCHEMA-BARCODES-O19: read the ZZ subfile of Barcodes Example 21 with two independent AAMVA readers.
const fs = require('fs');
const bin = fs.readFileSync(__dirname + '/example21.bin');
const text = bin.toString('latin1');
const mod = process.argv[2];
function show(label, s) {
  console.log(label + ': length ' + s.length + ', last 12 chars ' + JSON.stringify(s.slice(-12)));
}
(async () => {
  console.log('Header says: ZZ offset 0275, length 0202. Actual bytes from offset 275 to the final CR: ' + (bin.length - 275));
  console.log('Text cut at the declared length (275..477): last 12 chars ' + JSON.stringify(text.slice(275, 275 + 202).slice(-12)));
  if (mod === 'aamvajs') {
    const AAMVA = require('aamvajs');
    const doc = AAMVA.raw(text);
    for (const sf of doc.subfiles) {
      console.log('aamvajs subfile', sf.type, 'offset', sf.offset, 'length', sf.length, 'fields', sf.data.length);
      if (sf.type === 'ZZ') { for (const f of sf.data) show('  aamvajs ZZ field', f); }
    }
  } else if (mod === 'dbcanon') {
    const {aamva} = await import('@digitalbazaar/pdf417-dl-canonicalizer');
    const dec = aamva.decode({data: new Uint8Array(bin)});
    for (const sf of dec.subfiles) {
      console.log('pdf417-dl-canonicalizer subfile', sf.type, 'fields', Object.keys(sf.data).length);
      if (sf.type === 'ZZ') { for (const [k, v] of Object.entries(sf.data)) show('  canonicalizer ZZ field ' + k, v); }
    }
  }
})();
