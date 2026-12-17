import { QueryEngine } from '@comunica/query-sparql-rdfjs';
import { Store, Parser } from 'n3';
const P="PREFIX ex: <http://example.org/> ";
const DATA="@prefix ex: <http://example.org/> . ex:a ex:p 1 . ex:b ex:p 1 .";
const cases = {
 "A anon [] 2 distinct sols": "INSERT { ex:k ex:r [] } WHERE { ?s ex:p ?v }",
 "C anon [] duplicate VALUES(1 1)": "INSERT { ex:k ex:r [] } WHERE { VALUES ?v { 1 1 } }",
 "D anon [] subselect project ?v (dup)": "INSERT { ex:k ex:r [] } WHERE { { SELECT ?v { ?s ex:p ?v } } }",
 "E anon [] UNION of 2 identical": "INSERT { ex:k ex:r [] } WHERE { { BIND(1 AS ?v) } UNION { BIND(1 AS ?v) } }",
 "F _:x subselect (dup)": "INSERT { _:x ex:q ?v } WHERE { { SELECT ?v { ?s ex:p ?v } } }",
};
const eng = new QueryEngine();
for (const [n,u] of Object.entries(cases)) {
  const store = new Store(new Parser().parse(DATA));
  await eng.queryVoid(P+u, { sources:[store] });
  const out = store.getQuads().filter(q=>q.predicate.value!=="http://example.org/p");
  console.log(n.padEnd(40), "triples inserted =", out.length, "distinct bnodes =", new Set(out.map(q=>q.subject.termType==='BlankNode'?q.subject.value:q.object.value)).size);
}
// COUNT under no entailment, for reference
const store = new Store(); 
const r = await (await eng.queryBindings(P+"SELECT (COUNT(*) AS ?c) WHERE { [] a <http://www.w3.org/1999/02/22-rdf-syntax-ns#Property> }", {sources:[store]})).toArray();
console.log("Comunica COUNT [] a rdf:Property on empty:", r[0].get('c').value);
