import {base64url} from 'multiformats/bases/base64';
import {base58btc} from 'multiformats/bases/base58';
import {readFileSync} from 'fs'; import {createRequire} from 'module';
const require=createRequire(import.meta.url);
console.log('multiformats',JSON.parse(readFileSync(new URL('./node_modules/multiformats/package.json',import.meta.url))).version);
const B64='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_';
const B58='123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
// CID 1.0 Example 18, verbatim logic; literalStep5=true uses the prose of 3.1 step 5 ("does not equal 0")
function baseEncode(bytes,targetBase,baseAlphabet,literalStep5=false){
  let zeroes=0,length=0,begin=0,end=bytes.length;
  while(begin!==end&&bytes[begin]===0){begin++;zeroes++;}
  const f=Math.log(256)/Math.log(targetBase);
  let size=Math.floor((end-begin)*f+1);
  let baseValue=new Uint8Array(size);
  while(begin!==end){let carry=bytes[begin];let i=0;
    for(let p=size-1;(carry!==0||i<length)&&(p!==-1);p--,i++){carry+=Math.floor(256*baseValue[p]);baseValue[p]=Math.floor(carry%targetBase);carry=Math.floor(carry/targetBase);}
    length=i;begin++;}
  let pos=size-length;
  if(literalStep5){while(pos!==size&&baseValue[pos]!==0)pos++;} else {while(pos!==size&&baseValue[pos]===0)pos++;}
  let out=baseAlphabet.charAt(0).repeat(zeroes);
  for(;pos<size;++pos)out+=baseAlphabet.charAt(baseValue[pos]);
  return out;}
const te=new TextEncoder();
const inputs=[['f',te.encode('f')],['fo',te.encode('fo')],['foo',te.encode('foo')],['foobar',te.encode('foobar')],['Hello world',te.encode('Hello world')],
 ['00 00 ff',Uint8Array.of(0,0,255)],['ed01+32 bytes',Uint8Array.of(0xed,1,...Array(32).fill(7))]];
console.log('--- base64url-no-pad: CID 3.1 algorithm vs RFC 4648 (multiformats base64url, header u stripped)');
for(const [n,b] of inputs){const a=baseEncode(b,64,B64),r=base64url.encode(b).slice(1);console.log(n.padEnd(14),'CID3.1=',a.padEnd(24),'RFC4648=',r.padEnd(24),a===r?'same':'DIFFERENT');}
console.log('--- base58btc: CID 3.1 algorithm (intended step 5) vs multiformats base58btc; literal step 5 as in the prose');
for(const [n,b] of inputs){const a=baseEncode(b,58,B58),l=baseEncode(b,58,B58,true),r=base58btc.encode(b).slice(1);console.log(n.padEnd(14),'CID3.1=',a.padEnd(36),'literalStep5=',JSON.stringify(l).padEnd(10),'multiformats=',r,a===r?'same':'DIFFERENT');}
console.log('--- decode a CID-3.1 style u value with an RFC 4648 decoder');
const ours=baseEncode(te.encode('f'),64,B64);
try{console.log('u'+ours,'-> RFC decode bytes',Buffer.from(base64url.decode('u'+ours)).toString('hex'),'(expected 66)');}catch(e){console.log('decode error',e.message);}
