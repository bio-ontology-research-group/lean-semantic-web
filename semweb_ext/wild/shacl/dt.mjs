import rdf from 'rdf-ext'; import N3 from 'n3'; import SHACLValidator from 'rdf-validate-shacl'; import fs from 'fs';
const C='/mnt/data2/leechuck/owl2verify-semweb/semweb_ext/cases/shacl/';
const P=(s)=>{const d=rdf.dataset(); for(const t of new N3.Parser().parse(s)) d.add(rdf.quad(t.subject,t.predicate,t.object,rdf.defaultGraph())); return d};
const sh=P(fs.readFileSync(C+'datatype-date-shapes.ttl','utf8'));
for (const lit of ['"2017-02-30"^^xsd:date','"hello"^^xsd:date','"2017-02-28"^^xsd:date','"300"^^xsd:byte','"abc"^^xsd:integer']) {
 const data=P(`@prefix ex: <http://example.org/> . @prefix xsd: <http://www.w3.org/2001/XMLSchema#> . ex:i ex:d ${lit} .`);
 const sh2 = lit.includes('xsd:date')? sh : P(fs.readFileSync(C+'datatype-date-shapes.ttl','utf8').replace('xsd:date',lit.split('^^')[1]));
 const r=await new SHACLValidator(sh2).validate(data); console.log(lit, 'conforms='+r.conforms);
}
