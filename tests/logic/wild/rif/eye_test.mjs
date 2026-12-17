import { n3reasoner } from 'eyereasoner';
const pre=`@prefix : <http://example.org/>. @prefix xsd: <http://www.w3.org/2001/XMLSchema>. @prefix math: <http://www.w3.org/2000/10/swap/math#>.\n`;
const data=pre.replace('XMLSchema>','XMLSchema#>')+`:s :p "01"^^<http://www.w3.org/2001/XMLSchema#integer>.\n`;
const rules={
 'literal "1"^^xsd:integer in body': `{?x :p "1"^^<http://www.w3.org/2001/XMLSchema#integer>} => {?x :q :yes}.`,
 'bare 1 in body': `{?x :p 1} => {?x :q :yes}.`,
 'same spelling "01"': `{?x :p "01"^^<http://www.w3.org/2001/XMLSchema#integer>} => {?x :q :yes}.`,
 'math:equalTo 1': `{?x :p ?v. ?v math:equalTo 1} => {?x :q :yes}.`,
 'math:sum (?v 0) 1': `{?x :p ?v. (?v 0) math:sum 1} => {?x :q :yes}.`,
};
for (const [k,r] of Object.entries(rules)) {
  const out = await n3reasoner(data+r, undefined, {output:'deductive_closure'});
  console.log(k.padEnd(36),'->', /:q\s+:yes|q> <[^>]*yes/.test(out) || out.includes(':q :yes') ? 'DERIVED' : 'not derived', ' | closure:', out.replace(/\s+/g,' ').slice(0,200));
}
