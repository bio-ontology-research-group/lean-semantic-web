// VC-DATA-INTEGRITY-O23: ECDSA 3.4.5/3.4.6/3.4.8 urnScheme default "custom-scheme:"
import {skolemizeNQuads,deskolemizeNQuads,skolemizeCompactJsonLd} from '@digitalbazaar/di-sd-primitives';
import {documentLoader} from './harness.mjs';
const nq=['_:b0 <http://schema.org/name> "A" .\n','<urn:ex:1> <http://schema.org/knows> _:b0 .\n'];
console.log('input:',JSON.stringify(nq));
console.log('impl skolemizeNQuads({nquads}):',JSON.stringify(skolemizeNQuads({nquads:nq})));
console.log('impl skolemizeNQuads({nquads, urnScheme:"custom-scheme:"}):',JSON.stringify(skolemizeNQuads({nquads:nq,urnScheme:'custom-scheme:'})));
const sk=await skolemizeCompactJsonLd({document:{'@context':{'@vocab':'http://schema.org/'},name:'A',knows:{name:'B'}},options:{documentLoader}});
console.log('impl skolemizeCompactJsonLd blank node ids:',JSON.stringify([sk.compact['@id'],sk.compact.knows?.['@id']]));
// literal transcription of 3.4.5 with default urnScheme "custom-scheme:"
const skLit=(q,urnScheme='custom-scheme:')=>q.map(s=>s.replace(/(_:([^\s]+))/g,(m,a,id)=>`<urn:${urnScheme}:${id}>`));
const deLit=(q,urnScheme='custom-scheme:')=>q.map(s=>s.replace(new RegExp(`<urn:${urnScheme}:([^>]+)>`,'g'),'_:$1'));
console.log('literal 3.4.5 transcription (default scheme):',JSON.stringify(skLit(nq)));
console.log('spec regex example in 3.4.5 (<urn:custom-scheme:$2>):',JSON.stringify(nq.map(s=>s.replace(/(_:([^\s]+))/g,'<urn:custom-scheme:$2>'))));
console.log('literal round trip with default scheme works:',JSON.stringify(deLit(skLit(nq)))===JSON.stringify(nq));
console.log('literal-skolemized output deskolemized by the spec example regex (3.4.6):',JSON.stringify(skLit(nq).map(s=>s.replace(/(<urn:custom-scheme:([^>]+)>)/g,'_:$2'))));
