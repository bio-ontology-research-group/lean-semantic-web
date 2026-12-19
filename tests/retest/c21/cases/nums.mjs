import jsonld from 'jsonld'; import {readFileSync} from 'fs';
const t=readFileSync('../cases/nums.json','utf8'); const d=JSON.parse(t);
console.log("node JS typeof:",Object.fromEntries(Object.entries(d).filter(([k])=>k[0]!='@').map(([k,v])=>[k,Number.isInteger(v)?'integer-valued number':'non-integer number'])));
const ex=(await jsonld.expand(d))[0];
for (const [k,v] of Object.entries(ex)) if(k[0]!='@') console.log("jsonld.js",k.split('#')[1],"->",JSON.stringify(v));
