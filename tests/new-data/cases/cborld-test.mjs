// Tests of CBOR-LD defects against @digitalbazaar/cborld 8.1.0.  Run: node cborld-test.mjs <case>
import {encode, decode} from '@digitalbazaar/cborld';
const XD='http://www.w3.org/2001/XMLSchema#date', XDT='http://www.w3.org/2001/XMLSchema#dateTime';
const ctxs = {
  'https://example.org/ctx/a': {'@context': {'@vocab':'http://ex/','when':{'@id':'http://ex/when','@type':XDT},'day':{'@id':'http://ex/day','@type':XD}}},
  'https://example.org/ctx/p0': {'@context': {'@protected': false, 'p': 'http://ex/p'}},
  'https://example.org/ctx/p1': {'@context': {'p': 'http://ex/p2'}},
  'https://example.org/ctx/base': {'@context': {'@vocab':'http://ex/', 'a':'http://ex/a', 'b':'http://ex/b'}},
  'https://example.org/ctx/np': {'@context': {'@version':1.1,'@vocab':'http://ex/','T':{'@id':'http://ex/T','@context':{'t':'http://ex/t'}},'p':{'@id':'http://ex/p','@context':{'@propagate':false,'t':'http://ex/tp'}}}},
  'https://example.org/ctx/nul': {'@context': {'a': null}},
};
const documentLoader = async url => { if(ctxs[url]) return {contextUrl:null, documentUrl:url, document:ctxs[url]}; throw new Error('no '+url); };
const hex = b => Buffer.from(b).toString('hex');
async function rt(name, doc, table) {
  console.log('== '+name);
  console.log('input  : '+JSON.stringify(doc));
  try {
    const typeTableLoader = async () => table;
    const bytes = await encode({jsonldDocument: doc, documentLoader, registryEntryId: table?2:1, typeTableLoader});
    console.log('cbor   : '+hex(bytes));
    const out = await decode({cborldBytes: bytes, documentLoader, typeTableLoader});
    console.log('decoded: '+JSON.stringify(out));
    console.log('lossless: '+(JSON.stringify(out)===JSON.stringify(doc)));
  } catch(e) { console.log('ERROR  : '+e.name+' '+e.message); }
}
const which = process.argv[2];
if(which==='10') {
  await rt('dateTime with ms', {'@context':'https://example.org/ctx/a', when:'2022-08-08T12:00:00.123Z'});
  await rt('dateTime without ms', {'@context':'https://example.org/ctx/a', when:'2022-08-08T12:00:00Z'});
}
if(which==='11') {
  const table = new Map([[XD, new Map([['2000-01-02', 5]])]]);
  await rt('date string in dictionary', {'@context':'https://example.org/ctx/a', day:'2000-01-02'}, table);
  await rt('integer 5 in xsd:date term, dictionary maps 2000-01-02 to 5', {'@context':'https://example.org/ctx/a', day:5}, table);
  await rt('integer -1 in xsd:date term', {'@context':'https://example.org/ctx/a', day:-1}, table);
}
if(which==='15') {
  await rt('@protected false in first context, term redefined in second', {'@context':['https://example.org/ctx/p0','https://example.org/ctx/p1'], p:'x'});
}
if(which==='14') {
  // embedded context after referenced context: inherited term b
  await rt('inherited terms after embedded context', {'@context':'https://example.org/ctx/base', a:'1', c:{'@context':{'d':'http://ex/d'}, d:'2', b:'3'}});
  await rt('term set to null in embedded context', {'@context':'https://example.org/ctx/base', c:{'@context':{'a':null}, a:'1'}});
}

if(which==='13') {
  await rt('type-scoped t (non-propagating), then property-scoped non-propagating t, then property p again', {'@context':'https://example.org/ctx/np', '@type':'T', p:{p:{x:'y'}}});
}
