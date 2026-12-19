import {parse} from 'did-resolver';
import {Did} from '@web5/dids';
import {readFileSync} from 'fs';
const v=n=>JSON.parse(readFileSync(`./node_modules/${n}/package.json`)).version;
console.log("did-resolver",v('did-resolver'),"@web5/dids",v('@web5/dids'));
for (const s of ["did:example:123","DID:example:123","Did:example:123","did:EXAMPLE:123","did:example:ABC","did:example:","did:example:a:b:","did:example:a#frag","DID:example:123#k"]) {
  let a; try{a=JSON.stringify(parse(s));}catch(e){a="THROWS "+e.message}
  let b; try{const u=Did.parse(s); b=JSON.stringify({method:u.method,id:u.id});}catch(e){b="THROWS "+String(e.message).slice(0,60)}
  console.log(JSON.stringify(s).padEnd(22),"did-resolver:",a.slice(0,90).padEnd(92),"web5:",b);
}
