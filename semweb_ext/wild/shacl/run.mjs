import rdf from 'rdf-ext'; import fs from 'fs'; import N3 from 'n3'; import SHACLValidator from 'rdf-validate-shacl';
const C='/mnt/data2/leechuck/semweb-audit-scratch/shacl/wild/cases/';
const load=f=>{const q=new N3.Parser({baseIRI:'http://example.org/base/'}).parse(fs.readFileSync(C+f,'utf8')); const d=rdf.dataset(); for(const t of q) d.add(rdf.quad(t.subject,t.predicate,t.object,rdf.defaultGraph())); return d};
const tests=fs.readFileSync('/mnt/data2/leechuck/owl2verify-semweb/semweb_ext/wild/shacl/tests.txt','utf8').trim().split('\n').map(l=>l.split(' '));
for(const [n,s,d] of tests){ console.log('=== '+n); try{ const v=new SHACLValidator(load(s)); const r=await v.validate(load(d)); console.log('conforms='+r.conforms); for(const x of r.results) console.log(' ',x.focusNode?.value, x.sourceConstraintComponent?.value, x.term?.value, String(x.message?.map?.(m=>m.value))); }catch(e){console.log('ERROR',e.constructor.name,String(e.message).slice(0,200));} }
