import * as varint from 'varint';
import {readFileSync} from 'fs';
const enc=n=>Buffer.from(varint.default.encode(n)).toString('hex');
const rows=[['P-256 pub',0x1200,'8024'],['P-384 pub',0x1201,'8124'],['Ed25519 pub',0xed,'ed01'],['BLS G2 pub',0xeb,'eb01'],['SM2 pub',0x1206,'8624'],
 ['P-256 secret',0x1306,'8626'],['P-384 secret',0x1307,'8726'],['Ed25519 secret',0x1300,'8026'],['BLS G2 secret',0x130a,'8030'],['SM2 secret',0x1310,'9026']];
for(const [n,code,spec] of rows) console.log(n.padEnd(15),'code 0x'+code.toString(16),'varint',enc(code),'spec prefix',spec, enc(code)===spec?'ok':'MISMATCH');
console.log('decode 0x8030 ->','0x'+varint.default.decode(Buffer.from('8030','hex')).toString(16));
