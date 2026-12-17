// NWX-4 (AP null in partial update), NWX-6 (AS1 terms under the AS2 context), NWX-5 ({} document)
// usage: node nwx-jsonld-as2.cjs <path to jsonld package dir> <path to AS2 context.jsonld>
const jsonld = require(process.argv[2]);
const fs = require('fs');
const ctx = JSON.parse(fs.readFileSync(process.argv[3], 'utf8'));
const AS = 'https://www.w3.org/ns/activitystreams';
const loader = async (url) => { if (url === AS) return { contextUrl: null, document: ctx, documentUrl: url }; throw new Error('no ' + url); };
(async () => {
  const show = async (label, doc) => {
    const exp = await jsonld.expand(doc, { documentLoader: loader });
    const cmp = await jsonld.compact(doc, AS, { documentLoader: loader });
    console.log(`## ${label}\ninput    : ${JSON.stringify(doc)}\nexpanded : ${JSON.stringify(exp)}\ncompacted: ${JSON.stringify(cmp)}`);
  };
  await show('NWX-4: Update with partial object, summary set to null (ActivityPub 6.3.1)',
    { '@context': AS, type: 'Update', actor: 'https://a.example/u', object: { id: 'https://a.example/n1', summary: null, content: 'x' } });
  await show('NWX-6: AS1 terms displayName, verb, objectType, title under the AS2 context',
    { '@context': AS, id: 'https://a.example/n2', displayName: 'Alice', verb: 'post', objectType: 'person', title: 'T', name: 'ok' });
  await show('NWX-5: empty document {}', { '@context': AS });
  await show('NWX-5: only id', { '@context': AS, id: 'http://example.org/foo' });
})();
