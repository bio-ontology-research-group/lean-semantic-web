import rdf from 'rdf-ext'; import N3 from 'n3'; import SHACLValidator from 'rdf-validate-shacl'; import fs from 'fs';
const C='/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/cases/';
const P=f=>{const d=rdf.dataset(); for(const t of new N3.Parser().parse(fs.readFileSync(C+f,'utf8'))) d.add(rdf.quad(t.subject,t.predicate,t.object,rdf.defaultGraph())); return d};
const r=await new SHACLValidator(P('datatype-multi-shapes.ttl')).validate(P('datatype-multi-data.ttl'));
const data=P('datatype-multi-data.ttl');
for (const x of r.results) console.log(x.path?.value.split('/').pop());
