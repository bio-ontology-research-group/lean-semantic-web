import as from 'activitystrea.ms';
const C='https://www.w3.org/ns/activitystreams';
const run = async (label, doc) => {
  console.log(`## ${label}\ninput : ${JSON.stringify(doc)}`);
  try {
    const o = await as.import(doc);
    console.log(`parsed: type=${JSON.stringify(o.type)} id=${JSON.stringify(o.id)} name=${JSON.stringify(o.name ? [...o.name] : null)}`);
    console.log(`output: ${JSON.stringify(o.toJSON ? o.toJSON() : o)}`);
  } catch (e) { console.log(`ERROR: ${e.message}`); }
};
await run('NWX-5 context only', {'@context':C});
await run('NWX-5 totally empty object', {});
await run('NWX-5 only an id', {'@context':C,id:'http://example.org/foo'});
await run('NWX-5 foreign vocabulary only, no Activity Vocabulary term', {'@context':{'ex':'http://example.org/'},'ex:foo':'bar'});
await run('NWX-6 AS1 terms', {'@context':C,id:'https://a.example/n2',displayName:'Alice',verb:'post',objectType:'person',title:'T',name:'ok'});
