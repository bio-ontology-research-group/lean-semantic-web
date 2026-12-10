import canonize from 'rdf-canonize';
import fs from 'fs';import crypto from 'crypto';
const pk=JSON.parse(fs.readFileSync('node_modules/rdf-canonize/package.json'));
for (const wf of [1,Infinity]) for (const name of ['issue233','champin','hafeok_iri','control']) {
  const c={};let errs=0;
  for (const f of fs.readdirSync(`../data/${name}`).sort()) {
    let out;
    try{ out=await canonize.canonize(fs.readFileSync(`../data/${name}/${f}`,'utf8'),{algorithm:'RDFC-1.0',inputFormat:'application/n-quads',maxWorkFactor:wf});}catch(e){errs++;out='ERR'}
    const h=crypto.createHash('sha256').update(out).digest('hex').slice(0,12);c[h]=(c[h]||0)+1;
  }
  console.log('rdf-canonize',pk.version,'maxWorkFactor',wf,name,'errors',errs,Object.keys(c).length,'distinct',JSON.stringify(c));
}
