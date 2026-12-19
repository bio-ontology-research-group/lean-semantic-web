const jsonld=require('jsonld'); const fs=require('fs');
(async()=>{ console.log('jsonld.js', require('jsonld/package.json').version);
 for(const f of process.argv.slice(2)){ const doc=JSON.parse(fs.readFileSync(f,'utf8'));
  const nq=await jsonld.toRDF(doc,{format:'application/n-quads',base:'http://example.org/crate/'});
  console.log(f); nq.split('\n').filter(l=>l.includes('survey-responses-2019.csv')).forEach(l=>console.log('  ',l)); }})();
