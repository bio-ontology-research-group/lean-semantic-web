import { n3reasoner } from 'eyereasoner';
const mode=process.argv[2];
const data=`@prefix : <http://example.org/>. @prefix math: <http://www.w3.org/2000/10/swap/math#>.\n:s :a 1.\n{:s :a ?x. (?x 1) math:sum ?y} => {:s :a ?y}.\n`;
if(mode==='closure'){ const t=Date.now(); const o=await n3reasoner(data,undefined,{output:'deductive_closure'}); console.log('finished after ms',Date.now()-t,o.length); }
else { const q=`@prefix : <http://example.org/>.\n{:s :a 3} => {:s :a 3}.`; const o=await n3reasoner(data,q); console.log('query a(3):',o.replace(/\s+/g,' ')); }
