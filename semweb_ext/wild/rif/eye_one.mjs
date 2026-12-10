import { n3reasoner } from 'eyereasoner';
const [,, f, b] = process.argv;
const out=await n3reasoner(`@prefix : <http://example.org/>.\n:s :p ${f}.\n{?x :p ${b}} => {?x :q :yes}.`,undefined,{output:'deductive_closure'});
console.log(out.includes(':q :yes')?'MATCH':'no match','| fact stored as:',(out.match(/:s :p ([^.]*) \./)||[])[1]);
