import {createRequire} from 'node:module';
import {base16} from 'multiformats/bases/base16'; import {base58btc} from 'multiformats/bases/base58';
const require = createRequire(import.meta.url);
const {baseDecode} = require('./cid_base.cjs');
const hex = b => Buffer.from(b).toString('hex'); const toInt = b => BigInt('0x'+(hex(b)||'0'));
const A58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
for (const h of ['f0000ab','f00ab','fab']) {
  const b = base16.decode(h);
  console.log('multiformats base16', h, '-> bytes', hex(b), '(length '+b.length+') | integer', toInt(b));
}
for (const bytes of [[0,0,0xab],[0,0xab],[0xab]]) {
  const u = Uint8Array.from(bytes); const s = base58btc.encode(u);
  console.log('bytes', hex(u), '-> multiformats base58btc', s, '-> multiformats decode', hex(base58btc.decode(s)), '| CID Example 19 decoder', hex(baseDecode(s.slice(1), 58, A58)), '| integer', toInt(u));
}
