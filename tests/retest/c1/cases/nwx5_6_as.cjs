// NWX-5 / NWX-6 with activitystrea.ms (AS2 parser) and pyld run separately
const as = require('activitystrea.ms');
const run = async (label, doc) => {
  try {
    const o = await as.import(doc);
    console.log(`## ${label}\ninput : ${JSON.stringify(doc)}\nparsed: type=${JSON.stringify(o.type)} id=${JSON.stringify(o.id)} name=${JSON.stringify(o.name && [...o.name])} displayName-prop=${JSON.stringify(o.get && o.get('displayName'))}\nserialised: ${await o.prettyWrite ? JSON.stringify(JSON.parse(await new Promise((res,rej)=>o.write((e,d)=>e?rej(e):res(d))))) : ''}`);
  } catch (e) { console.log(`## ${label}\ninput : ${JSON.stringify(doc)}\nERROR: ${e.message}`); }
};
(async()=>{
  const C='https://www.w3.org/ns/activitystreams';
  await run('NWX-5 empty object with context only', {'@context':C});
  await run('NWX-5 totally empty object', {});
  await run('NWX-5 only an id', {'@context':C,id:'http://example.org/foo'});
  await run('NWX-5 no AS vocabulary at all (foreign vocabulary only)', {'@context':{'ex':'http://example.org/'},'ex:foo':'bar'});
  await run('NWX-6 AS1 terms', {'@context':C,id:'https://a.example/n2',displayName:'Alice',verb:'post',objectType:'person',title:'T',name:'ok'});
})();
