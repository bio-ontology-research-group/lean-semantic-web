import {isDeepStrictEqual} from 'util';
import {encode, decode} from '@digitalbazaar/cborld';
const XD='http://www.w3.org/2001/XMLSchema#date';
const ctxs = {
 'https://ex.org/base': {'@context': {'@vocab':'http://ex/','x':'http://ex/x'}},
 'https://ex.org/with-import': {'@context': {'@import':'https://ex.org/base','y':'http://ex/y'}},
 'https://ex.org/merged': {'@context': {'@vocab':'http://ex/','x':'http://ex/x','y':'http://ex/y'}},
 'https://ex.org/dates': {'@context': {'@vocab':'http://ex/','day':{'@id':'http://ex/day','@type':XD}}},
 'https://ex.org/scoped': {'@context': {'@version':1.1,'@vocab':'http://ex/','T':{'@id':'http://ex/T'},'p':{'@id':'http://ex/p','@context':{'q':'http://ex/q-from-p'}},'plain':{'@id':'http://ex/plain'},'q':'http://ex/q-global'}},
};
const documentLoader = async url => { if(ctxs[url]) return {contextUrl:null, documentUrl:url, document:ctxs[url]}; throw new Error('no '+url); };
const hex = b => Buffer.from(b).toString('hex');
async function rt(name, doc, {table, tableDec, id=1}={}) {
  console.log('== '+name);
  console.log('input  : '+JSON.stringify(doc));
  try {
    const typeTableLoader = async () => table;
    const bytes = await encode({jsonldDocument: doc, documentLoader, registryEntryId: table?2:1, typeTableLoader});
    console.log('cbor   : '+hex(bytes));
    const dl = async () => tableDec||table;
    const out = await decode({cborldBytes: bytes, documentLoader, typeTableLoader: dl});
    console.log('decoded: '+JSON.stringify(out));
    console.log('same document (ignoring key order): '+isDeepStrictEqual(out,doc));
  } catch(e) { console.log('ERROR  : '+e.name+' '+e.message); }
}
const w=process.argv[2];
if(w==='O16') {
  await rt('context with @import (term x from import, y own)', {'@context':'https://ex.org/with-import', x:'a', y:'b'});
  await rt('same merged context written out without @import', {'@context':'https://ex.org/merged', x:'a', y:'b'});
  await rt('embedded context with @import', {'@context':{'@import':'https://ex.org/base','y':'http://ex/y'}, x:'a', y:'b'});
  await rt('embedded context, same terms, no @import', {'@context':{'@vocab':'http://ex/','x':'http://ex/x','y':'http://ex/y'}, x:'a', y:'b'});
}
if(w==='O17') {
  await rt('property-scoped context on p; sibling without @context; nested node without @context', {'@context':'https://ex.org/scoped', plain:{q:'1'}, p:{q:'2', p:{q:'3'}}, q:'4'});
}
if(w==='O18') {
  await rt('no @context anywhere (input, term defs, types)', {'@type':'T', plain:'1'});
  await rt('context with only plain term definitions, typed node, property without @context in def', {'@context':'https://ex.org/scoped', '@type':'T', plain:'1', p:{q:'2'}});
}
if(w==='O21') {
  const A = new Map([[XD, new Map([['2000-01-02', 5],['2001-03-04', 6]])]]);
  const B = new Map([[XD, new Map([['2000-01-02', 6],['2001-03-04', 5]])]]);
  await rt('same table on both sides', {'@context':'https://ex.org/dates', day:'2000-01-02'}, {table:A});
  await rt('encoder table A, decoder table B (same registry entry id 2)', {'@context':'https://ex.org/dates', day:'2000-01-02'}, {table:A, tableDec:B});
}
